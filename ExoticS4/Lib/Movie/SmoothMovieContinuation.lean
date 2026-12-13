module

public import ExoticS4.Lib.Movie.SmoothMovieSubdivision
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-! # Smooth continuation of a relative isotopy (F l.587–601). -/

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

/-- Stop on the initial and final quarters of the parameter interval
(F l.587–601). -/
def stoppedTime : C^∞⟮𝓡∂ 1, I; 𝓡∂ 1, I⟯ :=
  ⟨fun t => collaredSmoothTransitionUnit t,
    (contMDiff_collaredSmoothTransitionUnit le_rfl).comp
      (contMDiff_subtypeVal_Icc (x := 0) (y := 1))⟩

theorem stoppedTime_zero : stoppedTime 0 = 0 :=
  collaredSmoothTransitionUnit_eq_zero_of_le (by norm_num)

theorem stoppedTime_one : stoppedTime 1 = 1 :=
  collaredSmoothTransitionUnit_eq_one_of_ge (by norm_num)

variable (Φ : Diffeotopy 𝓘(ℝ, V) ∞ V)

theorem stopped_final : (Φ.reparam stoppedTime).final = Φ.final := by
  rw [Φ.final_reparam, stoppedTime_zero, stoppedTime_one, Φ.timeSlice_zero, Φ.final_def]
  rfl

/-- The jointly smooth family on the continued surface, constant in the
parameter near both ends of the isotopy (F l.587–601). -/
def continuedFamily (m : SmoothDiagramMovie M) : FlagFamily M where
  embed t p := Φ.timeSlice (collaredSmoothTransitionUnit t) (m.surface.embed p)
  smooth := by
    simp only [Diffeotopy.timeSlice_apply]
    exact Φ.contMDiff.comp
      (((contMDiff_collaredSmoothTransitionUnit le_rfl).comp contMDiff_fst).prodMk
        (m.surface.smooth.comp contMDiff_snd))
  embedding t := (Φ.timeSlice _).toHomeomorph.isEmbedding.comp m.surface.embedding
  immersion t p := ((Φ.timeSlice _).mfderiv_diffeomorph_comp_injective_iff
    (K := 𝓘(ℝ, FlagSourcePlane)) (by simp)).mpr (m.surface.immersion p)
  core := m.surface.band
  compact_core := m.surface.compact_band

/-- Extend the given motion without altering the final ambient diffeomorphism,
its compact support bound, or its fixed physical collars (F l.587–601). -/
def ofIsotopy (h : m.surface.RealizesIsotopyRelEnds n.surface Φ) : Motion m n where
  motion := Φ.reparam stoppedTime
  relative := by
    obtain ⟨⟨ε, he, hf⟩, ⟨K, hk, hs⟩, hr⟩ := h
    exact ⟨⟨ε, he, fun t x hx =>
      (Φ.reparam_apply_of_map_zero stoppedTime_zero _).trans (hf _ _ hx)⟩,
      ⟨K, hk, fun t x hx =>
        (Φ.reparam_apply_of_map_zero stoppedTime_zero _).trans (hs _ _ hx)⟩,
      by rwa [stopped_final]⟩
  family := continuedFamily Φ m
  trace t p := by
    rw [Diffeotopy.timeSlice_apply, Φ.reparam_apply_of_map_zero stoppedTime_zero]
    exact Φ.timeSlice_apply _ _
  core := rfl

end ExoticS4.Movie.SmoothDiagramMovie.Motion
