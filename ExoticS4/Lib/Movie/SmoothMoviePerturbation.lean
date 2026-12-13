module

public import ExoticS4.Lib.Movie.SmoothMovieDisplacement

/-! # Supported perturbations of continued movies (F l.587–601). -/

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
variable {u : ℝ × V → V} (h : RelativeDisplacement u)

theorem final_perturb : (D.motion.trans h.motion).final = D.motion.final := by
  rw [Diffeotopy.final_trans]
  exact Diffeomorph.ext (fun x => h.final_apply _)

/-- A small space-time displacement gives an actual relative motion realizing
the perturbed family, including the ordered time parameter (F l.587–601). -/
def perturb : Motion m n where
  motion := D.motion.trans h.motion
  relative := by
    obtain ⟨⟨ε, he, hf⟩, ⟨K, hk, hs⟩, hr⟩ := D.relative
    obtain ⟨δ, hd, hg⟩ := h.collars
    have hc : IsCompact (tsupport u) := h.compact
    refine ⟨⟨min ε δ, lt_min he hd, ?_⟩,
      ⟨K ∪ Prod.snd '' tsupport u, hk.union (hc.image continuous_snd), ?_⟩, ?_⟩
    · intro t x hx
      have h₁ := hx.imp (fun he => he.trans (min_le_left _ _))
        fun he => (sub_le_sub_left (min_le_left _ _) _).trans he
      have h₂ := hx.imp (fun he => he.trans (min_le_right _ _))
        fun he => (sub_le_sub_left (min_le_right _ _) _).trans he
      rw [Diffeotopy.trans_apply, hf t x h₁, h.motion_apply, hg _ x h₂, add_zero]
    · intro t x hx
      rw [mem_union, not_or] at hx
      have hnot : ((t : ℝ), x) ∉ tsupport u := fun h' => hx.2 ⟨_, h', rfl⟩
      rw [Diffeotopy.trans_apply, hs t x hx.1, h.motion_apply,
        image_eq_zero_of_notMem_tsupport hnot, add_zero]
    · rwa [D.final_perturb]
  family := D.family.displace u h.smooth h.spatial
  trace t p := by
    rw [Diffeotopy.timeSlice_trans]
    change _ = h.motion.timeSlice t (D.motion.timeSlice t (m.surface.embed p))
    rw [← D.trace, Diffeotopy.timeSlice_apply, h.motion_apply]
    rfl
  core := D.core

/-- The relative general position problem for one given continued motion
(F l.587–601, CRS Theorem 3.3.3). -/
def AdmitsGenericPerturbation : Prop :=
  ∃ (u : ℝ × V → V) (h : RelativeDisplacement u),
    FlagGeneric (D.family.displace u h.smooth h.spatial)

/-- The geometry of subdivision and fixed ends reduces the comparison of
the two movies to relative general position for the continued motion
(F l.599–601, CRS Theorem 3.3.3). -/
theorem eqvGen_of_perturbation (hg : D.AdmitsGenericPerturbation) :
    Relation.EqvGen Step m n := by
  obtain ⟨u, h, hu⟩ := hg
  exact (D.perturb h).eqvGen hu

end ExoticS4.Movie.SmoothDiagramMovie.Motion
