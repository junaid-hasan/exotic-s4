module

public import ExoticS4.Lib.Movie.SmoothDiagramMovies
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-! # Immersed incidence charts on a stationary slice (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Coordinates on an incidence stratum at fixed time -/

namespace ExoticS4.Movie.FlagStratumChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {k : ℕ} {X Y : Set (ℝ × (Fin k → M))} {q : X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair of continuous local inverses gives a chart after restricting the
neighborhoods of the two centers (F l.587–601). -/
theorem of_local_inverses {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {x : U} {y : V} (f : U → V) (g : V → U) (he : f x = y)
    (hf : ∀ᶠ u in 𝓝 x, ContinuousAt f u ∧ g (f u) = u)
    (hg : ∀ᶠ v in 𝓝 y, ContinuousAt g v ∧ f (g v) = v) :
    ∃ e : OpenPartialHomeomorph U V, x ∈ e.source ∧ ⇑e = f := by
  obtain ⟨S, hS, ho, hx⟩ := mem_nhds_iff.mp hf
  obtain ⟨T, hT, hp, hy⟩ := mem_nhds_iff.mp hg
  let e : OpenPartialHomeomorph U V :=
    { toFun := f
      invFun := g
      source := S ∩ f ⁻¹' T
      target := T ∩ g ⁻¹' S
      map_source' := fun u h => ⟨h.2, show g (f u) ∈ S by rw [(hS h.1).2]; exact h.1⟩
      map_target' := fun v h => ⟨h.2, show f (g v) ∈ T by rw [(hT h.1).2]; exact h.1⟩
      left_inv' := fun _ h => (hS h.1).2
      right_inv' := fun _ h => (hT h.1).2
      continuousOn_toFun := fun _ h => (hS h.1).1.continuousWithinAt
      continuousOn_invFun := fun _ h => (hT h.1).1.continuousWithinAt
      open_source := isOpen_iff_mem_nhds.mpr fun _ h =>
        inter_mem (ho.mem_nhds h.1) ((hS h.1).1 (hp.mem_nhds h.2))
      open_target := isOpen_iff_mem_nhds.mpr fun _ h =>
        inter_mem (hp.mem_nhds h.1) ((hT h.1).1 (ho.mem_nhds h.2)) }
  exact ⟨e, ⟨hx, show f x ∈ T from he.symm ▸ hy⟩, rfl⟩

/-- At an ordinary time the signed double and triple loci both admit a
local parameter equal to elapsed time (F l.587–601). -/
structure TimeCoordinate (d : FlagStratumChart X q E) where
  /-- The linear time coordinate in this chart (F l.587–601). -/
  proj : E →L[ℝ] ℝ
  /-- The unit vector for elapsed time (F l.587–601). -/
  axis : E
  unit : proj axis = 1
  time_eq : ∀ᶠ z in 𝓝 0, d.time z = q.val.1 + proj z

namespace TimeCoordinate

variable {d : FlagStratumChart X q E} (t : TimeCoordinate d)

/-- Project onto the fixed-time fiber in the source of the chart (F l.587–601). -/
def fibre : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - t.proj.smulRight t.axis

theorem fibre_apply (x : E) : t.fibre x = x - t.proj x • t.axis := rfl

theorem proj_fibre (x : E) : t.proj (t.fibre x) = 0 := by
  simp [t.fibre_apply, t.unit]

theorem fibre_add (u : ℝ) (x : E) : t.fibre (u • t.axis + x) = t.fibre x := by
  simp [map_add, t.fibre_apply, t.unit, add_smul]

theorem time_fibre : ∀ᶠ x in 𝓝 (0 : E), d.time (t.fibre x) = q.val.1 := by
  have ht : Tendsto t.fibre (𝓝 0) (𝓝 0) := t.fibre.continuous.tendsto' _ _ (map_zero _)
  filter_upwards [ht.eventually t.time_eq] with x hx
  rw [hx, t.proj_fibre, add_zero]

/-- Keep the sources at the chosen time while the new parameter varies
independently (F l.587–601). -/
def frozen (x : E) : ℝ × (Fin k → M) :=
  (t.proj x, (d.chart (t.fibre x)).val.2)

theorem center : t.frozen 0 = (0, q.val.2) := by
  simp only [frozen, map_zero, d.centered]

theorem continuous_frozen : ∀ᶠ x in 𝓝 0, ContinuousAt t.frozen x := by
  have ht : Tendsto t.fibre (𝓝 0) (𝓝 0) := t.fibre.continuous.tendsto' _ _ (map_zero _)
  filter_upwards [ht.eventually (d.chart.open_source.mem_nhds d.zero_mem)] with x hx
  exact t.proj.continuous.continuousAt.prodMk
    (continuous_subtypeVal.continuousAt.comp
      ((d.chart.continuousAt hx).comp t.fibre.continuous.continuousAt)).snd

end TimeCoordinate

end ExoticS4.Movie.FlagStratumChart

/-! ## An incidence chart on a stationary slice -/

namespace ExoticS4.Movie.FlagStratumChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {k : ℕ} {X Y : Set (ℝ × (Fin k → M))} {q : X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : FlagStratumChart X q E}

namespace TimeCoordinate

variable (t : TimeCoordinate d)

theorem exists_homeomorph (hin : ∀ y ∈ Y, (q.val.1, y.2) ∈ X)
    (hout : ∀ᶠ x in 𝓝 0, t.frozen x ∈ Y) :
    ∃ e : OpenPartialHomeomorph E Y, 0 ∈ e.source ∧
      ∀ᶠ x in 𝓝 0, (e x).val = t.frozen x := by
  classical
  let y : Y := ⟨t.frozen 0, hout.self_of_nhds⟩
  let f (x : E) : Y := if h : t.frozen x ∈ Y then ⟨_, h⟩ else y
  let b (z : Y) : X := ⟨_, hin z.val z.property⟩
  let g (z : Y) := z.val.1 • t.axis + d.chart.symm (b z)
  have ef : (Subtype.val ∘ f) =ᶠ[𝓝 0] t.frozen :=
    hout.mono fun x hx => by simp only [f, comp_apply, dite_eq_left hx]
  have e₀ : f 0 = y := Subtype.ext ef.self_of_nhds
  have cb : Continuous b :=
    (continuous_const.prodMk continuous_subtypeVal.snd).subtype_mk _
  have eqn : b y = q := by
    apply Subtype.ext
    have e := congrArg Prod.snd t.center
    exact Prod.ext rfl e
  have cr : Tendsto b (𝓝 y) (𝓝 q) := cb.tendsto' _ _ eqn
  have cq : q ∈ d.chart.target := by
    simpa only [d.centered] using d.chart.map_source d.zero_mem
  have ns : d.chart.symm q = 0 :=
    (congrArg d.chart.symm d.centered.symm).trans (d.chart.left_inv d.zero_mem)
  have cs : Tendsto (d.chart.symm ∘ b) (𝓝 y) (𝓝 0) :=
    by simpa only [ns] using (d.chart.symm.continuousAt cq).tendsto.comp cr
  have cg : ∀ᶠ z in 𝓝 y, ContinuousAt g z := by
    filter_upwards [cr.eventually (d.chart.open_target.mem_nhds cq)] with z hz
    exact (continuousAt_subtypeVal.fst.smul continuousAt_const).add
      ((d.chart.symm.continuousAt hz).comp cb.continuousAt)
  have cg₀ : Tendsto g (𝓝 y) (𝓝 0) := by
    have ey : y.val.1 = 0 := congrArg Prod.fst t.center
    have eg₀ : g y = 0 := by simp only [g, ey, eqn, ns, zero_smul, zero_add]
    exact eg₀ ▸ cg.self_of_nhds.tendsto
  have cf : ∀ᶠ x in 𝓝 0, ContinuousAt f x := by
    filter_upwards [ef.eventuallyEq_nhds, t.continuous_frozen] with x hx h
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (h.congr hx.symm)
  have hf : ∀ᶠ x in 𝓝 0, ContinuousAt f x ∧ g (f x) = x := by
    have htf : Tendsto t.fibre (𝓝 0) (𝓝 0) := t.fibre.continuous.tendsto' _ _ (map_zero _)
    filter_upwards [cf, ef, t.time_fibre,
      htf.eventually (d.chart.eventually_left_inverse d.zero_mem)] with x hx he ht hl
    have he' := congrArg Prod.snd he
    have e : b (f x) = d.chart (t.fibre x) :=
      Subtype.ext (Prod.ext ht.symm he')
    refine ⟨hx, ?_⟩
    have et := congrArg Prod.fst he
    change (f x).val.1 = t.proj x at et
    unfold g
    rw [e, hl, et, t.fibre_apply]
    abel
  have hg : ∀ᶠ z in 𝓝 y, ContinuousAt g z ∧ f (g z) = z := by
    filter_upwards [cg, cg₀.eventually ef, cr.eventually (d.chart.eventually_right_inverse cq),
      cs.eventually t.time_eq] with z hz hf hrt ht
    have hp : t.proj (d.chart.symm (b z)) = 0 := by
      have e : q.val.1 = q.val.1 + t.proj (d.chart.symm (b z)) :=
        (congrArg (fun u : X => u.val.1) hrt).symm.trans ht
      exact (add_left_cancel (e.symm.trans (add_zero _).symm))
    refine ⟨hz, Subtype.ext (hf.trans (Prod.ext ?_ ?_))⟩
    · change t.proj (g z) = _
      simp only [g, map_add, map_smul, t.unit, hp, smul_eq_mul, mul_one, add_zero]
    · change (d.chart (t.fibre (z.val.1 • t.axis + d.chart.symm (b z)))).val.2 = _
      rw [t.fibre_add, t.fibre_apply, hp, zero_smul, sub_zero, hrt]
  obtain ⟨e, he, h⟩ := of_local_inverses f g e₀ hf hg
  exact ⟨e, he, by rw [h]; exact ef⟩

end TimeCoordinate

end ExoticS4.Movie.FlagStratumChart

/-! ## Immersion of the fixed-time incidence chart -/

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

/-! ## Normalizing the time coordinate at an ordinary event -/

namespace ExoticS4.Movie.FlagStratumChart

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {k : ℕ} {X Y : Set (ℝ × (Fin k → M))} {q : X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem inj_of_left_inverse {f g : E → E} (h : f 0 = 0)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (he : ∀ᶠ z in 𝓝 0, g (f z) = z) : Injective (fderiv ℝ f 0) := by
  have hm : g ∘ f =ᶠ[𝓝 0] id := he
  have d := hm.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id, fderiv_comp _ (by rw [h]; exact hg.differentiableAt (by simp))
    (hf.differentiableAt (by simp))] at d
  exact (show LeftInverse (fderiv ℝ g (f 0)) (fderiv ℝ f 0) from
    fun x => DFunLike.congr_fun d x).injective

theorem inverse [FiniteDimensional ℝ E] {f : E → E} (h : f 0 = 0)
    (hf : ContDiffAt ℝ ∞ f 0) (hi : Injective (fderiv ℝ f 0)) :
    ∃ g : E → E, g 0 = 0 ∧ ContDiffAt ℝ ∞ g 0 ∧ ∀ᶠ x in 𝓝 0, f (g x) = x := by
  obtain ⟨L, hL⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).mpr hi
  have hd : HasFDerivAt f (L : E →L[ℝ] E) 0 :=
    hL.symm ▸ (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph _ hd (by simp)
  have he : 0 ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hz : e 0 = 0 := h
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · exact (congrArg e.symm hz.symm).trans (e.left_inv he)
  · have hl := hf.to_localInverse hd (by simp)
    rw [h] at hl
    exact hl
  · have hl := e.eventually_right_inverse' he
    rw [hz] at hl
    exact hl

/-- Make a smooth local change of variables on the parameter space of an
immersed incidence chart. The inverse need only be specified as a germ
(F l.587–601). -/
theorem reparametrize [FiniteDimensional ℝ E] (d : FlagStratumChart X q E)
    {f g : E → E} (h : f 0 = 0) (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (he : ∀ᶠ z in 𝓝 0, g (f z) = z) :
    ∃ D : FlagStratumChart X q E, ∀ z, D.chart z = d.chart (f z) := by
  have hi := inj_of_left_inverse h hf hg he
  obtain ⟨L, hL⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).mpr hi
  have hd : HasFDerivAt f (L : E →L[ℝ] E) 0 :=
    hL.symm ▸ (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph _ hd (by simp)
  have h0 : 0 ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  let P (w : E) := ((d.chart w).val.1, fun i =>
    chartAt FlagSourcePlane (q.val.2 i) ((d.chart w).val.2 i))
  have hs : ContDiffAt ℝ ∞ P (f 0) := by rw [h]; exact d.smooth
  refine ⟨⟨e.trans d.chart, ⟨h0, show f 0 ∈ d.chart.source by rw [h]; exact d.zero_mem⟩,
    (congrArg d.chart h).trans d.centered, hs.comp _ hf, ?_⟩, fun _ => rfl⟩
  change Injective (fderiv ℝ (P ∘ f) 0)
  rw [fderiv_comp _ (hs.differentiableAt (by simp)) (hf.differentiableAt (by simp)), h]
  exact d.immersion.comp hi

/-- A triple track regular in outer time has a chart in elapsed time
(F l.587–601). -/
theorem triple_time (d : FlagStratumChart X q ℝ) (h : deriv d.time 0 ≠ 0) :
    ∃ D : FlagStratumChart X q ℝ, ∀ᶠ z in 𝓝 0, D.time z = q.val.1 + z := by
  let f := fun z => d.time z - q.val.1
  have h0 : f 0 = 0 := by simp only [f, time, d.centered, sub_self]
  have hs : ContDiffAt ℝ ∞ f 0 := d.smooth.fst.sub contDiffAt_const
  have hi : Injective (fderiv ℝ f 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have eqn : deriv f 0 = deriv d.time 0 := deriv_sub_const _
    rw [← eqn] at h
    have hmul := DFunLike.congr_fun (hasDerivAt_iff_hasFDerivAt.mp
      (hs.differentiableAt (by simp)).hasDerivAt).fderiv x
    exact (mul_eq_zero.mp (hmul.symm.trans hx)).resolve_right h
  obtain ⟨g, hg, hs', he⟩ := inverse h0 hs hi
  obtain ⟨D, hD⟩ := d.reparametrize hg hs' hs he
  refine ⟨D, ?_⟩
  filter_upwards [he] with x hx
  exact (congrArg (fun z : X => z.val.1) (hD x)).trans
    ((sub_eq_iff_eq_add'.mp hx) : d.time (g x) = q.val.1 + x)

end ExoticS4.Movie.FlagStratumChart
