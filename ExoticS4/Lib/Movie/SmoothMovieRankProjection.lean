module

public import ExoticS4.Lib.Movie.SmoothMovieRank
public import ExoticS4.Lib.Movie.FlagJetQuadruple

/-! # Relative projection transversality for a smooth movie isotopy (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open TauCeti MeasureTheory MixedFlagSites

/-- The seven projection incidence conditions from `FlagGeneric` that
concern rank, double and triple charts, and the crossing requirements
at triple folds and quadruple points (F l.587–601). -/
def FlagFamily.TransverseMultiples (A : FlagFamily M) : Prop :=
  (∀ q : A.multiple 2, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
    Nonempty (FlagStratumChart (A.multiple 2) q FlagSourcePlane)) ∧
  (∀ q : A.multiple 3, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
    Nonempty (FlagStratumChart (A.multiple 3) q ℝ)) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ q : A.multiple (k + 1),
    q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) → A.IsRegularMultiple q) ∧
  (∀ q : A.multiple 4, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
    ∀ i : Fin 3 ↪ Fin 4, A.IsRegularTripleAtTime q.val.1 (q.val.2 ∘ i)) ∧
  (∀ q : A.multiple 4, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
    ∀ i : Fin 2 ↪ Fin 4, A.IsTransverseStillPair q.val.1 (q.val.2 ∘ i)) ∧
  (∀ q : A.multiple 5, q.val.1 ∈ Icc (0 : ℝ) 1 → ¬∀ i, q.val.2 i ∈ A.core) ∧
  (∀ q : A.multiple 3, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
    ∀ d : FlagStratumChart (A.multiple 3) q ℝ, deriv d.time 0 = 0 →
      ∀ pair : Fin 2 ↪ Fin 3, A.IsTransverseStillPair q.val.1 (q.val.2 ∘ pair))

namespace SmoothDiagramMovie.Motion

local notation "V" => FlagAmbientSpace

variable {m n : SmoothDiagramMovie M} {Φ : Diffeotopy 𝓘(ℝ, V) ∞ V}
  {h : m.surface.RealizesIsotopyRelEnds n.surface Φ} (w : (ofIsotopy Φ h).Window)

/-- The full-measure conclusion can be intersected with further
transversality tests on the identical displacement (F l.587–601). -/
theorem Window.ae_transverseMultiples {ι : Type*} [Fintype ι] {d : ℕ} (hd : 7 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        ((ofIsotopy Φ h).perturb hu).family.TransverseMultiples := by
  let F := (ofIsotopy Φ h).family
  filter_upwards [w.ae_multipleRank (d := d) (by omega) e hb hs, ae_quadruple F e hb hd,
    ae_triple_fold F e hb (d := d) (by omega)] with a hm hq ht
  intro hu hf
  let B := ((ofIsotopy Φ h).perturb hu).family
  have hr := hm hu hf
  have quad (q : B.multiple 4) (hs' : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ B.core) :
      (∀ i : Fin 3 ↪ Fin 4, B.IsRegularTripleAtTime q.val.1 (q.val.2 ∘ i)) ∧
      (∀ i : Fin 2 ↪ Fin 4, B.IsTransverseStillPair q.val.1 (q.val.2 ∘ i)) := by
    rcases w.active_or_fixedRank hu hf (k := 3) (by decide) q hs' hc with ha | he
    · exact hq hu q hc fun i => show _ ∈ support (b ∘ e) from hs.symm ▸ ha i
    · exact (FlagFamily.quadruple_not_regular_at_time _ he).elim
  refine ⟨fun q ht hc => (hr 1 le_rfl (by decide) q ht hc).double_chart,
    fun q ht hc => (hr 2 (by decide) (by decide) q ht hc).triple_chart,
    fun k h₁ h₂ => hr k h₁ (by omega), fun q ht hc => (quad q ht hc).1,
    fun q ht hc => (quad q ht hc).2, hr.no_quintuple, ?_⟩
  intro q hs' hc c he
  rcases w.active_or_fixedRank hu hf (k := 2) (by decide) q hs' hc with ha | hr'
  · exact (ht hu q hc (fun i => show _ ∈ support (b ∘ e) from hs.symm ▸ ha i)).2.2 c he
  · exact (FlagFamily.triple_time_regular hr' c he).elim

/-- For any relative isotopy, select a single compactly supported ambient
perturbation satisfying the seven incidence conditions. It preserves the
final diffeomorphism as well as the physical collars (F l.587–601). -/
theorem exists_transverseMultiples (h : m.surface.RealizesIsotopyRelEnds n.surface Φ) :
    ∃ (u : ℝ × V → V) (hu : RelativeDisplacement u),
      ((ofIsotopy Φ h).perturb hu).family.TransverseMultiples := by
  obtain ⟨w⟩ := (ofIsotopy Φ h).exists_window
  let test (u : ℝ × V → V) := ∀ hu : RelativeDisplacement u,
    w.FlatOff u → ((ofIsotopy Φ h).perturb hu).family.TransverseMultiples
  obtain ⟨u, hu, hf, ht⟩ := w.exists_displacement (d := 7) Window.euclidean test
    (fun _ hb hs => w.ae_transverseMultiples le_rfl _ hb hs)
  exact ⟨u, hu, ht hu hf⟩

end SmoothDiagramMovie.Motion

end ExoticS4.Movie
