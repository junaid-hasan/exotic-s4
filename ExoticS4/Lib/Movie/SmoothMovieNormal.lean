module

public import ExoticS4.Lib.Movie.SmoothMoviePerturbation
public import ExoticS4.Lib.Movie.SmoothFramedMovies
public import ExoticS4.Lib.Movie.TimeSubdivision

/-! # Transporting the full normal equation through a regular cut (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M} (D : Motion m n)

local notation "V" => FlagAmbientSpace

theorem inverse_tendsto {t : I} (S : Set V)
    (h : D.family.embed t '' D.family.core = S) :
    Tendsto (D.motion.timeSlice t).symm (𝓝ˢ S) (𝓝ˢ m.surface.carrier) := by
  apply (D.motion.timeSlice t).symm.continuous.tendsto_nhdsSet
  rw [← h, D.image]
  rintro _ ⟨x, hx, rfl⟩
  rwa [Diffeomorph.symm_apply_apply]

theorem normal_rank (φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V) (x : V) :
    Surjective (fderiv ℝ φ.symm (φ x)) := by
  have h : φ.symm ∘ φ = id := funext φ.symm_apply_apply
  have he := fderiv_comp x (φ.symm.contMDiff.contDiff.differentiable (by simp) _)
    (φ.contMDiff.contDiff.differentiable (by simp) _)
  rw [h, fderiv_id] at he
  exact fun y => ⟨fderiv ℝ φ x y, DFunLike.congr_fun he.symm y⟩

/-- Transport the entire normal equation by the ambient time slice.
Both the regularity test and the zero set use the continued embedding
(F l.596–601). -/
def framing (t : I) (f : SmoothNormalFraming m.surface) :
    SmoothNormalFraming (D.surface t) where
  equation := f.equation ∘ (D.motion.timeSlice t).symm
  smooth := by
    have ht := D.inverse_tendsto _ (D.surface_carrier t).symm
    filter_upwards [ht.eventually f.smooth] with x hx
    exact hx.comp x (D.motion.timeSlice t).symm.contMDiff.contDiff.contDiffAt
  zeros := by
    have ht := D.inverse_tendsto _ (D.surface_carrier t).symm
    filter_upwards [ht.eventually f.zeros] with x hx
    rw [comp_apply, hx]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, (D.trace t p).trans ((congrArg (D.motion.timeSlice t) hp).trans
        ((D.motion.timeSlice t).apply_symm_apply x))⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, ((D.motion.timeSlice t).symm_apply_apply (m.surface.embed p)).symm.trans
        (congrArg (D.motion.timeSlice t).symm (D.trace t p).symm)⟩
  regular p hp := by
    rw [D.surface_band, D.core] at hp
    have he : (D.surface t).embed p = D.motion.timeSlice t (m.surface.embed p) := D.trace t p
    have hs := (f.at_carrier p hp).2.1.differentiableAt (by simp)
    rw [he, fderiv_comp _ (by rw [Diffeomorph.symm_apply_apply]; exact hs)
      ((D.motion.timeSlice t).symm.contMDiff.contDiff.differentiable (by simp) _),
      Diffeomorph.symm_apply_apply]
    exact (f.regular _ hp).comp (normal_rank _ _)

theorem framing_eq (t : I) (f : SmoothNormalFraming m.surface) (x : V) :
    (D.framing t f).equation (D.motion.timeSlice t x) = f.equation x :=
  congrArg f.equation ((D.motion.timeSlice t).symm_apply_apply x)

end ExoticS4.Movie.SmoothDiagramMovie.Motion
