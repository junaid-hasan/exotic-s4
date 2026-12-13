module

public import ExoticS4.Lib.Movie.FlagAffineTime

/-! # Transport of incidence charts under changes of isotopy time (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A B : FlagFamily M} (c : AffineTime A B)

variable {k : ℕ}

/-- Affine change of time on configurations of `k` ordered sources (F l.587–601). -/
def ambient (k : ℕ) : (ℝ × (Fin k → M)) ≃ₜ (ℝ × (Fin k → M)) :=
  Homeomorph.prodCongr
    { c.time with
      continuous_toFun := c.smooth.continuous
      continuous_invFun := c.symm.smooth.continuous }
    (Homeomorph.refl _)

theorem multiple_iff (q : ℝ × (Fin k → M)) :
    q ∈ A.multiple k ↔ c.ambient k q ∈ B.multiple k := by
  change _ ↔ (c.time q.1, q.2) ∈ B.multiple k
  simp only [multiple, mem_ofPred, c.projection]

theorem closure_iff (q : ℝ × (Fin k → M)) :
    q ∈ closure (A.multiple k) ↔ c.ambient k q ∈ closure (B.multiple k) := by
  rw [← mem_preimage, Homeomorph.preimage_closure,
    show (c.ambient k) ⁻¹' B.multiple k = A.multiple k from
      Set.ext fun _ => (c.multiple_iff _).symm]

/-- Transfer ordered incidence to the same sources at the new parameter (F l.587–601). -/
def multipleMap (k : ℕ) : (A.multiple k) ≃ₜ (B.multiple k) :=
  (c.ambient k).subtype c.multiple_iff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem immersed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ × F} (hf : ContDiffAt ℝ ∞ f 0) (hi : Injective (fderiv ℝ f 0))
    (L : E ≃L[ℝ] E) :
    ContDiffAt ℝ ∞ (fun v => (c.time (f (L v)).1, (f (L v)).2)) 0 ∧
    Injective (fderiv ℝ (fun v => (c.time (f (L v)).1, (f (L v)).2)) 0) := by
  have hd : HasFDerivAt (f ∘ L) ((fderiv ℝ f 0).comp (L : _ →L[ℝ] _)) 0 := by
    apply HasFDerivAt.comp _ _ L.hasFDerivAt
    rw [map_zero]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hfl : ContDiffAt ℝ ∞ (f ∘ L) 0 := by
    exact ContDiffAt.comp _ (by rwa [map_zero]) L.contDiff.contDiffAt
  refine ⟨(c.smooth.contDiffAt.comp _ hfl.fst).prodMk hfl.snd, ?_⟩
  change Injective (fderiv ℝ ((fun w : ℝ × F => (c.time w.1, w.2)) ∘ f ∘ L) 0)
  rw [((c.hasFDerivAt _).comp _ hd).fderiv]
  exact (c.tangent F).injective.comp (hi.comp L.injective)

variable {X Y : Set (ℝ × (Fin k → M))}

/-- Transport an immersed stratum chart, allowing linear changes of its coordinates.
This applies also on the diagonal of the closed double locus (F l.587–601). -/
def chart (h : ∀ q, q ∈ X ↔ c.ambient k q ∈ Y) {q : X}
    (d : FlagStratumChart X q E) (L : E ≃L[ℝ] E) :
    FlagStratumChart Y ((c.ambient k).subtype h q) E where
  chart := (L.toHomeomorph.transOpenPartialHomeomorph d.chart).transHomeomorph
    ((c.ambient k).subtype h)
  zero_mem := by
    change L 0 ∈ d.chart.source
    rw [map_zero]
    exact d.zero_mem
  centered := by
    change (c.ambient k).subtype h (d.chart (L 0)) = _
    rw [map_zero, d.centered]
  smooth := (c.immersed d.smooth d.immersion L).1
  immersion := (c.immersed d.smooth d.immersion L).2

/-- Keep the original chart variables for tests intrinsic to the stratum (F l.599–601). -/
def stratum {q : A.multiple k} (d : FlagStratumChart (A.multiple k) q E) :
    FlagStratumChart (B.multiple k) (c.multipleMap k q) E :=
  c.chart c.multiple_iff d (.refl ℝ E)

theorem chart_height (h : ∀ q, q ∈ X ↔ c.ambient k q ∈ Y) {q : X}
    (d : FlagStratumChart X q E) (L : E ≃L[ℝ] E) (i : Fin k) :
    (c.chart h d L).height B i = fun u => d.height A i (L u) := by
  funext u
  exact congrFun (c.height (d.time (L u))) ((d.chart (L u)).val.2 i)

theorem stratum_time {q : A.multiple k} (d : FlagStratumChart (A.multiple k) q E) :
    (c.stratum d).time = fun u => c.time (d.time u) := rfl

theorem stratum_height {q : A.multiple k} (d : FlagStratumChart (A.multiple k) q E)
    (i : Fin k) : (c.stratum d).height B i = d.height A i :=
  c.chart_height c.multiple_iff d (.refl ℝ E) i

theorem differences (x : Fin (k + 1) → M) (s : ℝ) (z : Fin (k + 1) → FlagSourcePlane) :
    B.multipleDifference x (c.time s, z) = A.multipleDifference x (s, z) := by
  funext i
  simp only [multipleDifference, c.projection]

theorem regularMultiple {q : A.multiple (k + 1)} (h : A.IsRegularMultiple q) :
    B.IsRegularMultiple (c.multipleMap _ q) :=
  c.rank (c.differences q.val.2) h

theorem fixedMultiple {s : ℝ} {x : Fin (k + 1) → M} (h : A.IsRegularMultipleAtTime s x) :
    B.IsRegularMultipleAtTime (c.time s) x := by
  simpa only [IsRegularMultipleAtTime, c.differences] using h

theorem transversePair {s : ℝ} {x : Fin 2 → M} (h : A.IsTransverseStillPair s x) :
    B.IsTransverseStillPair (c.time s) x := by
  simpa only [IsTransverseStillPair, c.differences, c.height] using h

end ExoticS4.Movie.FlagFamily.AffineTime
