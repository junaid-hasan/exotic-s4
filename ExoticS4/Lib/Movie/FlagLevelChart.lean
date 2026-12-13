module

public import ExoticS4.Lib.Movie.FlagSliceCoordinates
public import TauCeti.Analysis.Fredholm.LevelSet.Smooth
public import ExoticS4.Lib.Movie.FlagQuadrupleCharts

/-! # Immersed coordinates on multiple-point strata (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Immersed coordinates on a regular level -/

namespace ExoticS4.Movie.FlagStratumChart

open Set Function Filter
open scoped Manifold ContDiff Topology

open TauCeti

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Parametrize a regular incidence locus by a specified model space of
the expected dimension. The parametrization is an immersion in the original
source coordinates (F l.587–601). -/
theorem exists_level (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X → F} {x : X} (hs : ContDiffAt ℝ ∞ f x)
    (hr : Surjective (fderiv ℝ f x)) (hz : f x = 0)
    (dim : Module.finrank ℝ F + Module.finrank ℝ E = Module.finrank ℝ X) :
    ∃ e : OpenPartialHomeomorph E {z | f z = 0}, 0 ∈ e.source ∧
      (e 0).val = x ∧ ContDiffAt ℝ ∞ (fun v => (e v).val) 0 ∧
      Injective (fderiv ℝ (fun v => (e v).val) 0) := by
  let _ : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let L := fderiv ℝ f x
  have hl : L.range = ⊤ := LinearMap.range_eq_top.mpr hr
  have hd : Module.finrank ℝ E = Module.finrank ℝ L.ker := by
    have h := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [LinearMap.range_eq_top.mpr hr, finrank_top] at h
    exact Nat.add_left_cancel (dim.trans h.symm)
  let t : E ≃L[ℝ] L.ker := ContinuousLinearEquiv.ofFinrankEq hd
  have hc := L.ker_closedComplemented_of_finiteDimensional_range
  have hm : HasStrictFDerivAt f L x := hs.hasStrictFDerivAt_fderiv (by simp)
  let d := levelSetChart hm hl hc hz
  let e := t.toHomeomorph.toOpenPartialHomeomorph.trans d.symm
  have ht : t 0 = 0 := map_zero _
  have h₀ : 0 ∈ d.target := mem_levelSetChart_target hm hl hc hz
  refine ⟨e, ⟨mem_univ _, show t 0 ∈ d.target from ht.symm ▸ h₀⟩, ?_, ?_, ?_⟩
  · change (d.symm (t 0)).val = x
    rw [ht, show d.symm 0 = _ from levelSetChart_symm_zero hm hl hc hz]
  · have h : ContDiffAt ℝ ∞ (fun k => (d.symm k).val) (t 0) :=
      ht.symm ▸ contDiffAt_coe_levelSetChart_symm hm hs hl hc hz
    exact h.comp _ t.contDiff.contDiffAt
  · have h : HasFDerivAt (fun k => (d.symm k).val) L.ker.subtypeL (t 0) :=
      ht.symm ▸ (hasStrictFDerivAt_coe_levelSetChart_symm hm hl hc hz).hasFDerivAt
    have he := (h.comp (f := ⇑t) 0 t.hasFDerivAt).fderiv
    exact he.symm ▸ (show Injective (L.ker.subtypeL.comp (t : E →L[ℝ] L.ker)) from
      Subtype.val_injective.comp t.injective)

end ExoticS4.Movie.FlagStratumChart

/-! ## Change of coordinates on an incidence set -/

namespace ExoticS4.Movie.FlagStratumChart

open Set Function Filter
open scoped Manifold ContDiff Topology

open TauCeti

/-- Restrict a coordinate change to subsets identified in a neighborhood of
the center. Neither subset need be open or globally contained in a chart
(F l.587–601). -/
theorem restrict_germ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} (e : OpenPartialHomeomorph X Y) {x : S} {y : T}
    (hx : x.val ∈ e.source) (he : e x.val = y.val)
    (h : ∀ᶠ u in 𝓝 x.val, u ∈ S ↔ e u ∈ T) :
    ∃ d : OpenPartialHomeomorph S T, x ∈ d.source ∧ d x = y ∧
      ∀ᶠ v in 𝓝 x, (d v).val = e v.val := by
  classical
  let f (v : S) : T := if hv : e v.val ∈ T then ⟨_, hv⟩ else y
  let g (w : T) : S := if hw : e.symm w.val ∈ S then ⟨_, hw⟩ else x
  have hy : y.val ∈ e.target := he ▸ e.map_source hx
  have he' : e.symm y.val = x.val := he ▸ e.left_inv hx
  have hf : ∀ᶠ v in 𝓝 x, (f v).val = e v.val := by
    filter_upwards [continuousAt_subtypeVal.eventually h] with v hv
    simp only [f, dite_eq_left (hv.mp v.property)]
  have hg : ∀ᶠ w in 𝓝 y, (g w).val = e.symm w.val := by
    have ht := (e.symm.continuousAt hy).tendsto
    rw [he'] at ht
    filter_upwards [continuousAt_subtypeVal.eventually (ht.eventually h),
      continuousAt_subtypeVal.eventually (e.eventually_right_inverse hy)] with w hw hw'
    have hh : e.symm w.val ∈ S := hw.mpr (by rw [hw']; exact w.property)
    simp only [g, dite_eq_left hh]
  have hf' : Subtype.val ∘ f =ᶠ[𝓝 x] e ∘ Subtype.val := hf
  have hg' : Subtype.val ∘ g =ᶠ[𝓝 y] e.symm ∘ Subtype.val := hg
  have cf : ∀ᶠ v in 𝓝 x, ContinuousAt f v := by
    filter_upwards [hf'.eventuallyEq_nhds,
      continuousAt_subtypeVal.eventually (e.open_source.eventually_mem hx)] with v hv hv'
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (((e.continuousAt hv').comp continuousAt_subtypeVal).congr hv.symm)
  have cg : ∀ᶠ w in 𝓝 y, ContinuousAt g w := by
    filter_upwards [hg'.eventuallyEq_nhds,
      continuousAt_subtypeVal.eventually (e.open_target.eventually_mem hy)] with w hw hw'
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (((e.symm.continuousAt hw').comp continuousAt_subtypeVal).congr hw.symm)
  have ef : f x = y := Subtype.ext (hf.self_of_nhds.trans he)
  have eg : g y = x := Subtype.ext (hg.self_of_nhds.trans he')
  have tf : Tendsto f (𝓝 x) (𝓝 y) := ef ▸ cf.self_of_nhds.tendsto
  have tg : Tendsto g (𝓝 y) (𝓝 x) := eg ▸ cg.self_of_nhds.tendsto
  have fg : ∀ᶠ v in 𝓝 x, ContinuousAt f v ∧ g (f v) = v := by
    filter_upwards [cf, hf, tf.eventually hg,
      continuousAt_subtypeVal.eventually (e.eventually_left_inverse hx)] with v hv hf hg hi
    exact ⟨hv, Subtype.ext (hg.trans ((congrArg e.symm hf).trans hi))⟩
  have gf : ∀ᶠ w in 𝓝 y, ContinuousAt g w ∧ f (g w) = w := by
    filter_upwards [cg, hg, tg.eventually hf,
      continuousAt_subtypeVal.eventually (e.eventually_right_inverse hy)] with w hw hg hf hi
    exact ⟨hw, Subtype.ext (hf.trans ((congrArg e hg).trans hi))⟩
  obtain ⟨d, hd, heq⟩ := of_local_inverses f g ef fg gf
  exact ⟨d, hd, heq.symm ▸ ef, by rw [heq]; exact hf⟩

end ExoticS4.Movie.FlagStratumChart

/-! ## Coordinates on the distinct multiple-point incidence set -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {k : ℕ} {A : FlagFamily M}

local notation "B" => ℝ × (Fin (k + 1) → FlagSourcePlane)

/-- Use a chart centered at each source, leaving outer time unchanged. -/
def tupleCharts (x : Fin (k + 1) → M) :
    OpenPartialHomeomorph (ℝ × (Fin (k + 1) → M)) B :=
  (OpenPartialHomeomorph.refl ℝ).prod
    (OpenPartialHomeomorph.pi fun i => chartAt FlagSourcePlane (x i))

theorem tupleCharts_center (x : Fin (k + 1) → M) (s : ℝ) :
    (s, x) ∈ (tupleCharts x).source :=
  ⟨trivial, fun _ _ => mem_chart_source _ _⟩

theorem difference_zero_iff (A : FlagFamily M) (x : Fin (k + 1) → M) (z : B) :
    A.multipleDifference x z = 0 ↔ ∀ i j,
      A.projection z.1 (((tupleCharts x).symm z).2 i) =
        A.projection z.1 (((tupleCharts x).symm z).2 j) := by
  constructor
  · intro h
    have he (i : Fin (k + 1)) :
        A.projection z.1 (((tupleCharts x).symm z).2 i) =
          A.projection z.1 (((tupleCharts x).symm z).2 0) := by
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact sub_eq_zero.mp (congrFun h j)
    exact fun i j => (he i).trans (he j).symm
  · exact fun h => funext fun i => sub_eq_zero.mpr (h i.succ 0)

variable (q : A.multiple (k + 1))

theorem difference_center : A.multipleDifference q.val.2 (q.val.1, sourceChartCenter q.val.2) =
    0 := by
  have h := tupleCharts_center q.val.2 q.val.1
  apply (A.difference_zero_iff _ (tupleCharts q.val.2 q.val)).mpr
  rw [(tupleCharts q.val.2).left_inv h]
  exact q.property.2

/-- Distinctness persists near a multiple point in the continuation,
independently of which points stay in the compact core. -/
theorem eventually_distinct : ∀ᶠ v in 𝓝 q.val, Injective v.2 := by
  let _ : T2Space M := (A.embedding 0).t2Space
  have hh : ∀ᶠ v in 𝓝 q.val, ∀ i j, i ≠ j → v.2 i ≠ v.2 j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ he => (he h).elim
    have ht (l : Fin (k + 1)) : Continuous (fun v : ℝ × (Fin (k + 1) → M) => v.2 l) :=
      (continuous_apply l).comp continuous_snd
    exact ((isOpen_ne_fun (ht i) (ht j)).eventually_mem (q.property.1.ne h)).mono
      fun _ hv _ => hv
  exact hh.mono fun _ hv _ _ h => by_contra fun hn => hv _ _ hn h

theorem level_iff :
    ∀ᶠ z in 𝓝 (q.val.1, sourceChartCenter q.val.2), A.multipleDifference q.val.2 z = 0 ↔
      (tupleCharts q.val.2).symm z ∈ A.multiple (k + 1) := by
  let c := tupleCharts q.val.2
  have he : q.val ∈ c.source := tupleCharts_center _ _
  have ht : Tendsto c.symm (𝓝 (c q.val)) (𝓝 q.val) := by
    simpa only [c.left_inv he] using (c.symm.continuousAt (c.map_source he)).tendsto
  filter_upwards [ht.eventually (eventually_distinct q)] with z hz
  rw [difference_zero_iff]
  exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩

end ExoticS4.Movie.FlagFamily

/-! ## Immersed double and triple strata from projection rank -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
  {A : FlagFamily M} {k : ℕ} {q : A.multiple (k + 1)}

/-- Give the actual multiple locus an immersed chart of the expected
dimension. The open neighborhood is in the full incidence set on the
continued source, before restricting to the band (F l.587–601). -/
theorem IsRegularMultiple.exists_stratum (h : A.IsRegularMultiple q)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : 3 * k + Module.finrank ℝ E = 1 + (k + 1) * 2) :
    Nonempty (FlagStratumChart (A.multiple (k + 1)) q E) := by
  let c := tupleCharts q.val.2
  let f := A.multipleDifference q.val.2
  let Z := {z | f z = 0}
  let z : Z := ⟨c q.val, difference_center q⟩
  have hc : q.val ∈ c.source := tupleCharts_center _ _
  have hd : Module.finrank ℝ (Fin k → FlagProjectionSpace) + Module.finrank ℝ E =
      Module.finrank ℝ (ℝ × (Fin (k + 1) → FlagSourcePlane)) := by
    simp only [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod, Module.finrank_self,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
    omega
  obtain ⟨e, he, heq, hs, hi⟩ := FlagStratumChart.exists_level E
    (A.contDiffAt_multipleDifference q.val.1 q.val.2) h (difference_center q) hd
  have he₀ : e 0 = z := Subtype.ext heq
  obtain ⟨b, hb, hbq, hbe⟩ := FlagStratumChart.restrict_germ c.symm (x := z) (y := q)
    (c.map_source hc) (c.left_inv hc) (level_iff q)
  let a := e.trans b
  have ht : Tendsto e (𝓝 0) (𝓝 z) := he₀ ▸ (e.continuousAt he).tendsto
  have hct : Tendsto (Subtype.val ∘ e) (𝓝 0) (𝓝 (c q.val)) :=
    continuousAt_subtypeVal.tendsto.comp ht
  have eq : (fun v => c (a v).val) =ᶠ[𝓝 0] (fun v => (e v).val) := by
    filter_upwards [ht.eventually hbe,
      hct.eventually (c.eventually_right_inverse (c.map_source hc))] with v hv hw
    exact (congrArg c hv).trans hw
  exact ⟨a, ⟨he, show e 0 ∈ b.source from he₀.symm ▸ hb⟩, (congrArg b he₀).trans hbq,
    hs.congr_of_eventuallyEq eq, show Injective (fderiv ℝ (fun v => c (a v).val) 0) from
      (eq.fderiv_eq (𝕜 := ℝ)).symm ▸ hi⟩

/-- A regular double has a two-dimensional stratum (F l.587–601). -/
theorem IsRegularMultiple.double_chart {q : A.multiple 2} (h : A.IsRegularMultiple q) :
    Nonempty (FlagStratumChart (A.multiple 2) q FlagSourcePlane) :=
  h.exists_stratum FlagSourcePlane (by norm_num [FlagSourcePlane, Module.finrank_prod])

/-- A regular triple has a one-dimensional stratum (F l.587–601). -/
theorem IsRegularMultiple.triple_chart {q : A.multiple 3} (h : A.IsRegularMultiple q) :
    Nonempty (FlagStratumChart (A.multiple 3) q ℝ) :=
  h.exists_stratum ℝ (by norm_num)

end ExoticS4.Movie.FlagFamily
