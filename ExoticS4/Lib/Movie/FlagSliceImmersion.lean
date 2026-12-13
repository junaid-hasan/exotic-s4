module

public import ExoticS4.Lib.Movie.FlagSliceChart

/-! # Immersion of the fixed-time incidence chart (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagStratumChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {k : ℕ} {X Y : Set (ℝ × (Fin k → M))} {q : X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : FlagStratumChart X q E}

namespace TimeCoordinate

variable (t : TimeCoordinate d)

theorem immersed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ × F} (hf : ContDiffAt ℝ ∞ f 0) (hi : Injective (fderiv ℝ f 0))
    (ht : ∀ᶠ z in 𝓝 0, (f z).1 = q.val.1 + t.proj z) :
    ContDiffAt ℝ ∞ (fun z => (t.proj z, (f (t.fibre z)).2)) 0 ∧
    Injective (fderiv ℝ (fun z => (t.proj z, (f (t.fibre z)).2)) 0) := by
  refine ⟨t.proj.contDiff.contDiffAt.prodMk
    ((ContDiffAt.comp _ (by rwa [map_zero]) t.fibre.contDiff.contDiffAt).snd), ?_⟩
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt (f ∘ t.fibre) ((fderiv ℝ f 0).comp t.fibre) 0 := by
    apply HasFDerivAt.comp _ _ t.fibre.hasFDerivAt
    rwa [map_zero]
  have he : (ContinuousLinearMap.fst ℝ ℝ F).comp (fderiv ℝ f 0) = t.proj :=
    hd.fst.unique ((t.proj.hasFDerivAt.const_add _).congr_of_eventuallyEq ht)
  have df := (t.proj.hasFDerivAt.prodMk hd'.snd).fderiv
  rw [show fderiv ℝ (fun z => (t.proj z, (f (t.fibre z)).2)) 0 = _ from df]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have ht' : t.proj v = 0 := congrArg Prod.fst hv
  have hs : (fderiv ℝ f 0 (t.fibre v)).2 = 0 := congrArg Prod.snd hv
  rw [t.fibre_apply, ht', zero_smul, sub_zero] at hs
  exact (injective_iff_map_eq_zero _).mp hi v <|
    Prod.ext ((DFunLike.congr_fun he v).trans ht') hs

/-- The fixed-time sources and independent time give coordinates on the
stationary incidence set. The two inclusion tests apply both to the actual
multiple locus and to its closure at a branch (F l.587–601). -/
theorem exists_chart (hin : ∀ y ∈ Y, (q.val.1, y.2) ∈ X)
    (hout : ∀ᶠ x in 𝓝 0, t.frozen x ∈ Y) {y : Y} (hy : y.val = (0, q.val.2)) :
    ∃ D : FlagStratumChart Y y E, ∀ᶠ x in 𝓝 0, (D.chart x).val = t.frozen x := by
  obtain ⟨e, he, hf⟩ := t.exists_homeomorph hin hout
  let coord (z : ℝ × (Fin k → M)) :=
    (z.1, fun i => chartAt FlagSourcePlane (q.val.2 i) (z.2 i))
  have h : (fun x => coord (e x).val) =ᶠ[𝓝 0] fun x => coord (t.frozen x) :=
    hf.mono fun _ hx => congrArg coord hx
  have hm := t.immersed d.smooth d.immersion t.time_eq
  refine ⟨⟨e, he, Subtype.ext ((hf.self_of_nhds.trans t.center).trans hy.symm),
    ?_, ?_⟩, hf⟩
  · rw [hy]
    exact hm.1.congr_of_eventuallyEq h
  · rw [hy, h.fderiv_eq]
    exact hm.2

end TimeCoordinate

end ExoticS4.Movie.FlagStratumChart
