module

public import ExoticS4.Lib.Movie.Completeness.Endpoints.Deformation
public import ExoticS4.Lib.Movie.Completeness.Replacement.Resolution
public import ExoticS4.Lib.Movie.Completeness.Subdivision.Framing

/-! # Relative smooth completeness with normal equations (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Relative smooth movie completeness with normal equations -/

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter
open scoped Manifold ContDiff Topology unitInterval

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open FramedSmoothDiagramMovie SmoothDiagramMovie.Motion

/-- Pull the whole defining equation along each local branch
resolution, including the continuation through each end level
(F l.596–601). -/
theorem Resolvable.normalizeFramed (h : Resolvable M) (m : SmoothDiagramMovie M)
    (f : SmoothNormalFraming m.surface) :
    ∃ n : FramedSmoothDiagramMovie M, Transverse n.movie ∧
      IsotopicRelEnds ⟨m, f⟩ n ∧ Relation.EqvGen Step ⟨m, f⟩ n := by
  induction m using h.induction with
  | base m hm => exact ⟨⟨m, f⟩, hm, IsotopicRelEnds.refl _, .refl _⟩
  | step m D ih =>
    let n : FramedSmoothDiagramMovie M := ⟨D.result, D.motion.framing 1 f⟩
    have he : ∀ᶠ x in 𝓝ˢ m.surface.carrier,
        n.framing.equation (D.ambient.final x) = f.equation x := by
      rw [TauCeti.Diffeotopy.final_def]
      exact Eventually.of_forall (D.motion.framing_eq 1 f)
    have hj : IsotopicRelEnds ⟨m, f⟩ n := ⟨_, D.relative, he⟩
    have hs : Relation.EqvGen Step ⟨m, f⟩ n :=
      D.motion.framedEqvGen (OrdinaryFamily.generic D.models) he
    obtain ⟨l, hl, hl', e⟩ := ih n.framing
    exact ⟨l, hl, hj.trans hl', .trans _ _ _ hs e⟩

theorem Transverse.framedComparison {m n : FramedSmoothDiagramMovie M}
    (hm : Transverse m.movie) (hn : Transverse n.movie) (h : m.IsotopicRelEnds n) :
    Relation.EqvGen Step m n := by
  obtain ⟨Φ, hΦ, he⟩ := h
  apply (ofIsotopy Φ hΦ).framedEqvGen_of_perturbation (hm.perturbation hn hΦ)
  simpa only [ofIsotopy, stopped_final] using he

/-- Smooth framed completeness for the analytic generating relation.
On the middle isotopy the perturbation fixes the entire final
diffeomorphism, so the prescribed normal germ is unchanged
(F l.596–601, 1272–1302). -/
theorem framedComplete : Complete (M := M) := by
  intro m n hi
  have h : Resolvable M := Smoothing.planarResolution.resolvable
  obtain ⟨l, hl, h₁, e₁⟩ := h.normalizeFramed m.movie m.framing
  obtain ⟨r, hr, h₂, e₂⟩ := h.normalizeFramed n.movie n.framing
  exact .trans _ _ _ e₁ (.trans _ _ _ (hl.framedComparison hr (h₁.symm.trans (hi.trans h₂)))
    (.symm _ _ e₂))

end ExoticS4.Movie.BranchEnd
