module

public import ExoticS4.Lib.Movie.SmoothMovieNormal

/-! # Framed comparisons on a subinterval (F l.587–601). -/

@[expose] public noncomputable section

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
