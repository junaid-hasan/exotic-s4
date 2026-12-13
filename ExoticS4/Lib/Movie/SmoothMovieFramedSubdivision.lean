module

public import ExoticS4.Lib.Movie.SmoothMovieDisplacement
public import ExoticS4.Lib.Movie.SmoothFramedMovies
public import ExoticS4.Lib.Movie.TimeSubdivision

/-! # Subdivision preserving the full normal germ (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Transporting the full normal equation through a regular cut -/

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

/-! ## Framed comparisons on a subinterval -/

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

open FlagFamily

variable {m n l r : FramedSmoothDiagramMovie M} (D : Motion m.movie n.movie)
  {a b : I}

/-- The carrier and the full normal germ match those transported by the
motion from the initial surface (F l.596–601). -/
def Carries (a : I) (l : FramedSmoothDiagramMovie M) : Prop :=
  D.family.embed a '' D.family.core = l.movie.surface.carrier ∧
  ∀ᶠ x in 𝓝ˢ m.movie.surface.carrier,
    l.framing.equation (D.motion.timeSlice a x) = m.framing.equation x

theorem increment_final (a b : I) (x : FlagAmbientSpace) :
    (D.motion.reparam (intervalTime a b)).final x =
      D.motion.timeSlice b ((D.motion.timeSlice a).symm x) := by
  rw [Diffeotopy.final_reparam, intervalTime_zero, intervalTime_one]
  rfl

theorem increment_relative (hl : D.Carries a l) (hr : D.Carries b r) :
    l.movie.surface.RealizesIsotopyRelEnds r.movie.surface
      (D.motion.reparam (intervalTime a b)) := by
  obtain ⟨⟨ε, he, hf⟩, ⟨K, hk, hs⟩, _⟩ := D.relative
  have fixed (x) (h : ∀ u, D.motion (u, x) = x) (t : I) :
      D.motion.reparam (intervalTime a b) (t, x) = x := by
    rw [Diffeotopy.reparam_apply, intervalTime_zero, D.motion.symm_apply_eq_self_iff.mpr (h _)]
    exact h _
  refine ⟨⟨ε, he, fun t x hx => fixed x (fun u => hf u x hx) t⟩,
    ⟨K, hk, fun t x hx => fixed x (fun u => hs u x hx) t⟩, ?_⟩
  rw [← hr.1, ← hl.1, D.image, D.image, image_image]
  apply congrArg (· '' m.movie.surface.carrier)
  funext x
  rw [D.increment_final, Diffeomorph.symm_apply_apply]

theorem increment_trace (a b t : I) (p : M) :
    D.family.embed (elapsed a b t) p = D.motion.reparam (intervalTime a b)
      (t, D.family.embed a p) := by
  have he : elapsed a b t = (intervalTime a b t : ℝ) := by
    change (a : ℝ) + ((b : ℝ) - a) * t = (1 - (t : ℝ)) * a + t * b
    ring
  rw [he, D.trace, D.trace, Diffeotopy.reparam_apply, intervalTime_zero,
    Diffeotopy.timeSlice_apply, Diffeotopy.timeSlice_apply, Diffeotopy.symm_apply_apply_mk]

theorem increment_normal (hl : D.Carries a l) (hr : D.Carries b r) :
    ∀ᶠ x in 𝓝ˢ l.movie.surface.carrier,
      r.framing.equation ((D.motion.reparam (intervalTime a b)).final x) =
      l.framing.equation x := by
  have ht := D.inverse_tendsto _ hl.1
  filter_upwards [ht.eventually hl.2, ht.eventually hr.2] with x hx hy
  rw [D.increment_final, hy, ← hx, Diffeomorph.apply_symm_apply]

/-- On a one-event interval the same ambient motion supplies the geometric
comparison, its trace and the ordered defining germ (F l.596–601). -/
def framedStep (hg : FlagGeneric D.family) (hab : a < b)
    (h₀ : D.family.IsNonexceptional a) (h₁ : D.family.IsNonexceptional b)
    (hu : ∀ p q : ExceptionalPoint D.family, p.parameter ∈ Ioo (a : ℝ) b →
      q.parameter ∈ Ioo (a : ℝ) b → p = q)
    (hl : D.Carries a l) (hr : D.Carries b r) :
    FramedSmoothDiagramMovie.ElementaryComparison l r where
  geometric := D.comparison hg a.property.1 hab b.property.2 h₀ h₁ hu hl.1 hr.1
  motion := D.motion.reparam (intervalTime a b)
  relative := D.increment_relative hl hr
  trace t p _ := by
    change D.family.embed (elapsed a b t) p = D.motion.reparam (intervalTime a b)
      (t, D.family.embed (elapsed a b 0) p)
    rw [elapsed_zero, D.increment_trace]
  normal := D.increment_normal hl hr

end ExoticS4.Movie.SmoothDiagramMovie.Motion

/-! ## Subdivision with prescribed normal germs -/

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

open FlagFamily

variable {m n l r : FramedSmoothDiagramMovie M} (D : Motion m.movie n.movie)
  {a b : I}

/-- The ordinary and the framed movie relations admit the same subdivision
when the ambient family is retained. The latter also requires the prescribed
endpoint normal equation (F l.596–601). -/
theorem framedEqvGen (hg : FlagGeneric D.family)
    (hn : ∀ᶠ x in 𝓝ˢ m.movie.surface.carrier,
      n.framing.equation (D.motion.final x) = m.framing.equation x) :
    Relation.EqvGen FramedSmoothDiagramMovie.Step m n := by
  let P (s t : ℝ) := ∀ a b : I, (a : ℝ) = s → (b : ℝ) = t →
    ∀ l r : FramedSmoothDiagramMovie M, D.Carries a l → D.Carries b r →
      Relation.EqvGen FramedSmoothDiagramMovie.Step l r
  have h₀ : D.Carries 0 m := ⟨D.left, Eventually.of_forall fun x =>
    congrArg m.framing.equation ((D.motion.timeSlice_apply 0 x).trans (D.motion.apply_zero x))⟩
  have h₁ : D.Carries 1 n := ⟨D.right, by rwa [Diffeotopy.final_def] at hn⟩
  suffices h : P 0 1 from h 0 1 rfl rfl m n h₀ h₁
  apply subdivide hg P
  · rintro _ _ _ hab _ hs ht hu a b rfl rfl l r hl hr
    exact .rel _ _ ⟨D.framedStep hg hab hs ht hu hl hr⟩
  · intro a t b ha hat htb hb ht hl hr s v hs hv l r hu hw
    let u : I := ⟨t, ha.trans hat.le, htb.le.trans hb⟩
    let x : FramedSmoothDiagramMovie M :=
      ⟨D.slice hg u ht, D.framing u m.framing⟩
    have he : D.Carries u x :=
      ⟨(D.surface_carrier u).symm, Eventually.of_forall (D.framing_eq u _)⟩
    exact .trans _ x _ (hl s u hs rfl l x hu he) (hr u v rfl hv x r he hw)

theorem framedEqvGen_of_perturbation (hg : D.AdmitsGenericPerturbation)
    (hn : ∀ᶠ x in 𝓝ˢ m.movie.surface.carrier,
      n.framing.equation (D.motion.final x) = m.framing.equation x) :
    Relation.EqvGen FramedSmoothDiagramMovie.Step m n := by
  obtain ⟨u, hu, h⟩ := hg
  apply (D.perturb hu).framedEqvGen h
  simpa only [perturb, final_perturb] using hn

end ExoticS4.Movie.SmoothDiagramMovie.Motion

namespace ExoticS4.Movie

open Set Function Filter
open scoped Manifold ContDiff Topology

/-- Relative general position for the fixed projection and height. The
initial isotopy is stopped on its first and last quarters. The perturbation
is relative to the parameter ends and physical collars (F l.587–601). -/
def RelativeMovieGeneralPosition (M : Type*) [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] : Prop :=
  ∀ (m n : SmoothDiagramMovie M)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace)
    (h : m.surface.RealizesIsotopyRelEnds n.surface Φ),
    (SmoothDiagramMovie.Motion.ofIsotopy Φ h).AdmitsGenericPerturbation

namespace RelativeMovieGeneralPosition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- Unframed completeness from relative general position for the continued
family. This uses the actual analytic incidence tests (F l.587–601). -/
theorem complete (h : RelativeMovieGeneralPosition M) :
    SmoothDiagramMovie.Complete (M := M) := by
  rintro m n ⟨Φ, hΦ⟩
  exact (SmoothDiagramMovie.Motion.ofIsotopy Φ hΦ).eqvGen_of_perturbation (h _ _ Φ hΦ)

/-- Full normal-germ completeness from the same relative general position
theorem. This preserves the entire final ambient diffeomorphism, so no
separate homotopy of normal equations is needed (F l.596–601, 1272–1302). -/
theorem framedComplete (h : RelativeMovieGeneralPosition M) :
    FramedSmoothDiagramMovie.Complete (M := M) := by
  rintro m n ⟨Φ, hΦ, hn⟩
  apply (SmoothDiagramMovie.Motion.ofIsotopy Φ hΦ).framedEqvGen_of_perturbation (h _ _ Φ hΦ)
  simpa only [SmoothDiagramMovie.Motion.ofIsotopy, SmoothDiagramMovie.Motion.stopped_final] using hn

end RelativeMovieGeneralPosition

end ExoticS4.Movie
