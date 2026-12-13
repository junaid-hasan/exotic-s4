module

public import ExoticS4.Lib.Movie.Completeness.Branches.Separation
public import ExoticS4.Lib.Movie.FlagAdaptedSource

/-! # Charts on the closure of the double locus (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchJet

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "Ambient" => FlagAmbientSpace
variable {k : ℕ}

/-! ## Charts extending across the collision diagonal -/

section

open SpatialJets FlagFamily

theorem chart_closure {X : Type*} [TopologicalSpace X] [T2Space X]
    {Z : Set X} {f : V → X} {g : X → V}
    (hf : ∀ᶠ z in 𝓝 0, ContinuousAt f z ∧ g (f z) = z ∧ (z.2 ≠ 0 → f z ∈ Z))
    (hg : ∀ᶠ x in 𝓝 (f 0), ContinuousAt g x ∧ (x ∈ Z → f (g x) = x)) :
    ∃ e : OpenPartialHomeomorph V (closure Z), 0 ∈ e.source ∧
      ∀ᶠ z in 𝓝 0, (e z).val = f z := by
  classical
  have hc : ∀ᶠ z in 𝓝 0, f z ∈ closure Z := by
    filter_upwards [hf.eventually_nhds] with z hz
    have ht : Tendsto (fun r : ℝ => (z.1, r)) (𝓝 z.2) (𝓝 z) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have h : ∃ᶠ r in 𝓝 z.2, r ≠ 0 :=
      mem_closure_iff_frequently.mp (dense_compl_singleton (0 : ℝ) z.2)
    have hh : ∃ᶠ r in 𝓝 z.2, f (z.1, r) ∈ Z :=
      (h.and_eventually (ht.eventually hz)).mono fun _ h => h.2.2.2 h.1
    exact ((frequently_map.mpr hh).filter_mono
      (hz.self_of_nhds.1.tendsto.comp ht)).mem_closure
  let y : closure Z := ⟨f 0, hc.self_of_nhds⟩
  let F (z : V) : closure Z := if h : f z ∈ closure Z then ⟨_, h⟩ else y
  let G (x : closure Z) := g x.val
  have e : Subtype.val ∘ F =ᶠ[𝓝 0] f := by
    filter_upwards [hc] with z h
    simp only [Function.comp_apply, F, dite_eq_left h]
  have hF : F 0 = y := Subtype.ext e.eq_of_nhds
  have hG : Tendsto G (𝓝 y) (𝓝 0) := by
    have h : Tendsto G (𝓝 y) (𝓝 (g (f 0))) :=
      hg.self_of_nhds.1.tendsto.comp continuousAt_subtypeVal.tendsto
    rwa [hf.self_of_nhds.2.1] at h
  have h₁ : ∀ᶠ z in 𝓝 0, ContinuousAt F z ∧ G (F z) = z := by
    filter_upwards [hf, e.eventuallyEq_nhds] with z hz he
    exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hz.1.congr he.symm),
      (congrArg g he.eq_of_nhds).trans hz.2.1⟩
  have h₂ : ∀ᶠ x in 𝓝 y, ContinuousAt G x ∧ F (G x) = x := by
    filter_upwards [continuousAt_subtypeVal.eventually hg.eventually_nhds,
      hG.eventually hf, hG.eventually e] with x ha hb he
    have cg := ha.self_of_nhds.1
    have hh : ∃ᶠ u in 𝓝 x.val, f (g u) = u :=
      ((mem_closure_iff_frequently.mp x.property).and_eventually ha).mono
        fun _ h => h.2.2 h.1
    exact ⟨cg.comp continuousAt_subtypeVal, Subtype.ext (he.trans
      (tendsto_nhds_unique_of_frequently_eq (hb.1.tendsto.comp cg.tendsto) tendsto_id hh))⟩
  obtain ⟨a, ha, he⟩ := FlagStratumChart.of_local_inverses F G hF h₁ h₂
  exact ⟨a, ha, by rw [he]; exact e⟩

end

/-! ## Midpoint and half-separation coordinates for ordered pairs -/

section

open FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "Locus" => (ℝ × (Fin 2 → V))
local notation "Pair" => (S × V)
variable {n : Cov}

/-- The ordered sources with a given midpoint and half-difference (F l.587–601). -/
def unpack (p : Pair) : Locus := (p.1.1, ![p.1.2 + p.2, p.1.2 - p.2])
/-- The midpoint and half-difference of an ordered pair at a common time (F l.587–601). -/
def pack (q : Locus) : Pair :=
  ((q.1, (2 : ℝ)⁻¹ • (q.2 0 + q.2 1)), (2 : ℝ)⁻¹ • (q.2 0 - q.2 1))

theorem smooth_unpack : ContDiff ℝ ∞ unpack := by
  refine contDiff_fst.fst.prodMk (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_fst.snd.add contDiff_snd
  · exact contDiff_fst.snd.sub contDiff_snd

theorem smooth_pack : ContDiff ℝ ∞ pack := by unfold pack; fun_prop

@[simp] theorem pack_unpack (p : Pair) : pack (unpack p) = p := by
  ext <;> simp [pack, unpack] <;> ring

@[simp] theorem unpack_pack (q : Locus) : unpack (pack q) = q := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> ext <;> simp [pack, unpack] <;> ring

theorem off_diag (p : Pair) : Injective (unpack p).2 ↔ p.2 ≠ 0 := by
  constructor
  · intro h he
    have : (0 : Fin 2) = 1 := h (by change p.1.2 + p.2 = p.1.2 - p.2; rw [he, add_zero, sub_zero])
    exact Fin.zero_ne_one this
  · intro h i j hij
    have n : (unpack p).2 0 ≠ (unpack p).2 1 := by
      intro e
      have hh : (pack (unpack p)).2 = 0 := by simp only [pack, e, sub_self, smul_zero]
      exact h (by rwa [pack_unpack] at hh)
    fin_cases i <;> fin_cases j
    · rfl
    · exact (n hij).elim
    · exact (n hij.symm).elim
    · rfl

@[simp] theorem unpack_zero (s : ℝ) (v : V) :
    unpack ((s, v), 0) = (s, fun _ => v) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [unpack]

end

/-! ## Recovering the actual ordered double locus from secant coordinates -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
local notation "c" => chartAt V (M := M)

open FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "T" => (S × ℝ)
local notation "Pair" => (S × V)
variable {f : S → Q} {x : T} {n : Cov}
local notation "Actual" => (ℝ × (Fin 2 → M))
local notation "tuple" => (fun a : M => tupleCharts (fun _ : Fin 2 => a))
variable {B : FlagFamily M} {s : ℝ} {j p : M}

/-- The repeated source at the specified time (F l.587–601). -/
def diagonal (s : ℝ) (p : M) : Actual := (s, fun _ => p)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem diagonal_mem (s : ℝ) (hm : p ∈ (c j).source) :
    diagonal s p ∈ (tuple j).source := ⟨trivial, fun _ _ => hm⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem positions (s : ℝ) (p j : M) :
    unpack ((s, c j p), 0) = tuple j (diagonal s p) := unpack_zero _ _

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem incident_iff (hm : p ∈ (c j).source) (he : f =ᶠ[𝓝 (s, c j p)] Confluence.position B j) :
    ∀ᶠ a : Pair in 𝓝 ((s, c j p), 0),
      (incident f a ∧ a.2 ≠ 0) ↔ (tuple j).symm (unpack a) ∈ B.multiple 2 := by
  have hc : Tendsto unpack (𝓝 ((s, c j p), 0)) (𝓝 (tuple j (diagonal s p))) :=
    (positions s p j) ▸ (smooth_unpack.continuous.continuousAt (x := ((s, c j p), 0))).tendsto
  have hp : Tendsto (uncurry plus) (𝓝 ((s, c j p), 0)) (𝓝 (s, c j p)) := by
    have h : Continuous (uncurry plus) := by unfold uncurry plus; fun_prop
    simpa [uncurry, plus] using (h.continuousAt (x := ((s, c j p), 0))).tendsto
  have hn : Tendsto (uncurry minus) (𝓝 ((s, c j p), 0)) (𝓝 (s, c j p)) := by
    have h : Continuous (uncurry minus) := by unfold uncurry minus; fun_prop
    simpa [uncurry, minus] using (h.continuousAt (x := ((s, c j p), 0))).tendsto
  filter_upwards [hc.eventually ((tuple j).eventually_right_inverse
    ((tuple j).map_source (diagonal_mem s hm))), hp.eventually he, hn.eventually he]
    with a ha h₁ h₂
  let v := (tuple j).symm (unpack a)
  have hinj : Injective v.2 ↔ a.2 ≠ 0 := by
    rw [← off_diag]
    constructor
    · exact fun h i l e => h (congrArg (c j).symm e)
    · intro h i l e
      apply h
      rw [← ha]
      exact congrArg (c j) e
  have eq : incident f a ↔ B.projection v.1 (v.2 0) = B.projection v.1 (v.2 1) := by
    change f (uncurry plus a) = f (uncurry minus a) ↔ _
    rw [h₁, h₂]
    rfl
  constructor
  · rintro ⟨h, n⟩
    refine ⟨hinj.mpr n, fun i l => ?_⟩
    have hh := eq.mp h
    fin_cases i <;> fin_cases l
    · rfl
    · exact hh
    · exact hh.symm
    · rfl
  · exact fun h => ⟨eq.mpr (h.2 0 1), hinj.mp h.1⟩

end

/-! ## A chart onto the closure of the true double stratum -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
variable {f : S → Q} {b : Bool} {n : Cov}
local notation "tuple" => (fun a : M => tupleCharts (fun _ : Fin 2 => a))
variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem actual_chart (d : Resolution f b ((s, c j p), r))
    (hm : p ∈ (c j).source) (he : f =ᶠ[𝓝 (s, c j p)] Confluence.position B j)
    (hf : ContDiff ℝ ∞ f) (hn : n (secant f (s, c j p) 0 (basis (!b))) ≠ 0) :
    ∃ e : OpenPartialHomeomorph V (closure (B.multiple 2)), 0 ∈ e.source ∧
      (e 0).val = diagonal s p ∧
      ∀ᶠ z in 𝓝 0, tuple j (e z).val = unpack (d.source z) := by
  let _ : T2Space M := (B.embedding 0).t2Space
  let D := diagonal s p
  let a := ((s, c j p), (0 : V))
  let t := tuple j
  let F := t.symm ∘ unpack ∘ d.source
  let G := d.param n ∘ pack ∘ t
  have ht : D ∈ t.source := diagonal_mem s hm
  have ep : unpack a = t D := positions _ _ _
  have h₀ : F 0 = D := by
    simp only [F, Function.comp_apply, d.source_zero]
    exact (congrArg t.symm ep).trans (t.left_inv ht)
  have h₁ : Tendsto (unpack ∘ d.source) (𝓝 0) (𝓝 (t D)) :=
    (show Tendsto unpack (𝓝 a) (𝓝 (t D)) by
      rw [← ep]
      exact smooth_unpack.continuous.continuousAt).comp d.source_tendsto
  have h₂ : Tendsto (pack ∘ t) (𝓝 D) (𝓝 a) := by
    have hh : pack (t D) = a := by rw [← ep, pack_unpack]
    exact hh ▸ smooth_pack.continuous.continuousAt.tendsto.comp (t.continuousAt ht).tendsto
  have h₃ : ∀ᶠ z in 𝓝 0, t (F z) = unpack (d.source z) :=
    h₁.eventually (t.eventually_right_inverse (t.map_source ht))
  have hF : ∀ᶠ z in 𝓝 0, ContinuousAt F z ∧ G (F z) = z ∧ (z.2 ≠ 0 → F z ∈ B.multiple 2) := by
    filter_upwards [d.smooth_source, h₁.eventually (t.open_target.eventually_mem (t.map_source ht)),
      h₃, d.left hf hn, d.source_tendsto.eventually (incident_iff hm he)] with z hs hm he hl hi
    refine ⟨(t.symm.continuousAt hm).comp (smooth_unpack.continuous.continuousAt.comp
      hs.continuousAt), ?_, fun h => hi.mp ⟨hl.2, mt (d.apart z).mp h⟩⟩
    change d.param n (pack (t (F z))) = z
    rw [he, pack_unpack, hl.1]
  have hG : ∀ᶠ y in 𝓝 (F 0), ContinuousAt G y ∧ (y ∈ B.multiple 2 → F (G y) = y) := by
    rw [h₀]
    filter_upwards [t.open_source.eventually_mem ht, h₂.eventually (d.smooth_param hf hn),
      h₂.eventually (d.right hf hn), h₂.eventually (incident_iff hm he)] with y hy hs hr hi
    refine ⟨hs.continuousAt.comp (smooth_pack.continuous.continuousAt.comp (t.continuousAt hy)),
      fun h => ?_⟩
    have ey : t.symm (unpack ((pack ∘ t) y)) = y := by
      rw [Function.comp_apply, unpack_pack, t.left_inv hy]
    obtain ⟨hi', hne⟩ := hi.mpr (show t.symm (unpack ((pack ∘ t) y)) ∈ B.multiple 2 by rwa [ey])
    exact (congrArg (t.symm ∘ unpack) (hr hi' hne)).trans ey
  obtain ⟨e, h0, eq⟩ := chart_closure hF hG
  refine ⟨e, h0, eq.self_of_nhds.trans h₀, ?_⟩
  filter_upwards [eq, h₃] with z h he
  exact (congrArg t h).trans he

end

/-! ## Immersion and smoothness of the signed double coordinates -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}
local notation "c" => chartAt V (M := M)

open FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "T" => (S × ℝ)
variable {f : S → Q} {b : Bool} {x : T} {n : Cov}

open ProjectionRank

local notation "Actual" => (ℝ × (Fin 2 → M))
local notation "tuple" => (fun a : M => tupleCharts (fun _ : Fin 2 => a))
variable {s : ℝ} {j p : M} {r : ℝ}

theorem smooth_change {y : Actual} (hj : y ∈ (tuple j).source) (hp : y ∈ (tuple p).source) :
    ContDiffAt ℝ ∞ ((tuple p) ∘ (tuple j).symm) (tuple j y) :=
  change_smooth (s := y.1) (x := y.2) (j := fun _ => j) (k := fun _ => p)
    (fun i => hj.2 i trivial) (fun i => hp.2 i trivial)

theorem immersion_left {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : X → Y} {v : Y → X} {x : X}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v (u x)) (he : v ∘ u =ᶠ[𝓝 x] id) :
    Injective (fderiv ℝ u x) := by
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hv.differentiableAt (by simp)) (hu.differentiableAt (by simp)),
    fderiv_id] at hh
  intro a b hab
  exact (show Injective ((fderiv ℝ v (u x)).comp (fderiv ℝ u x)) from
    hh.symm ▸ injective_id) (congrArg (fderiv ℝ v (u x)) hab)

theorem signed_smooth (d : Resolution f b ((s, c j p), r)) (hm : p ∈ (c j).source)
    (hf : ContDiff ℝ ∞ f) (hn : n (secant f (s, c j p) 0 (basis (!b))) ≠ 0)
    {u : V → Actual} (hu : ContinuousAt u 0) (hu₀ : u 0 = diagonal s p)
    (he : ∀ᶠ z in 𝓝 0, tuple j (u z) = unpack (d.source z)) :
    (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ ((tuple p) ∘ u) z) ∧
      Injective (fderiv ℝ ((tuple p) ∘ u) 0) := by
  let v := (tuple p) ∘ u
  let w := (tuple j) ∘ u
  have h₁ : u 0 ∈ (tuple j).source := hu₀.symm ▸ diagonal_mem s hm
  have h₂ : u 0 ∈ (tuple p).source := hu₀.symm ▸ diagonal_mem s (mem_chart_source V p)
  have hj := hu.eventually_mem ((tuple j).open_source.mem_nhds h₁)
  have hp := hu.eventually_mem ((tuple p).open_source.mem_nhds h₂)
  have hw : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ w z := by
    have h : w =ᶠ[𝓝 0] unpack ∘ d.source := he
    filter_upwards [h.eventuallyEq_nhds, d.smooth_source] with z hz hs
    exact (smooth_unpack.contDiffAt.comp z hs).congr_of_eventuallyEq hz
  have hv : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ v z := by
    have h : v =ᶠ[𝓝 0] ((tuple p) ∘ (tuple j).symm) ∘ w :=
      hj.mono fun z hz => congrArg (tuple p) ((tuple j).left_inv hz).symm
    filter_upwards [h.eventuallyEq_nhds, hw, hj, hp] with z hz hs h₁ h₂
    exact ((smooth_change h₁ h₂).comp (f := w) z hs).congr_of_eventuallyEq hz
  let g := (tuple j) ∘ (tuple p).symm
  let inv := d.param n ∘ pack ∘ g
  have eg : g ∘ v =ᶠ[𝓝 0] w :=
    hp.mono fun z hz => congrArg (tuple j) ((tuple p).left_inv hz)
  have ep : pack ∘ g ∘ v =ᶠ[𝓝 0] d.source := by
    filter_upwards [eg, he] with z hg he
    exact (congrArg pack (hg.trans he)).trans (pack_unpack _)
  have h₀ : pack (g (v 0)) = ((s, c j p), 0) := ep.eq_of_nhds.trans d.source_zero
  have hs : ContDiffAt ℝ ∞ (d.param n) (pack (g (v 0))) := by
    rw [h₀]
    exact (d.smooth_param hf hn).self_of_nhds
  have hi : ContDiffAt ℝ ∞ inv (v 0) := hs.comp (v 0)
    (smooth_pack.contDiffAt.comp (f := g) (v 0) (smooth_change h₂ h₁))
  refine ⟨hv, immersion_left hv.self_of_nhds hi ?_⟩
  filter_upwards [ep, d.left hf hn] with z he hl
  exact (congrArg (d.param n) he).trans hl.1

end

/-! ## The actual signed chart and the reduced projection at a branch -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "T" => (S × ℝ)
variable {f : S → Q} {b : Bool} {x : T} {n : Cov}
local notation "tuple" => (fun a : M => tupleCharts (fun _ : Fin 2 => a))
variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}

theorem Resolution.swap (d : Resolution f b x) (hf : ContDiff ℝ ∞ f) :
    ∀ᶠ z in 𝓝 0, (d.source (z.1, -z.2)).1 = (d.source z).1 ∧
      (d.source (z.1, -z.2)).2 = -(d.source z).2 := by
  filter_upwards [d.even hf] with z hz
  simp only [source, Function.comp_apply, place, lift, offset, hz, neg_smul, and_self]

/-- Interchange of the two sources in signed coordinates (F l.587–601). -/
def flip (z : V) : V := (z.1, -z.2)

theorem tendsto_flip : Tendsto flip (𝓝 0) (𝓝 0) := by
  unfold flip
  simpa [Prod.mk_zero_zero] using
    ((continuous_fst.prodMk continuous_snd.neg).continuousAt (x := (0 : V))).tendsto

/-- A reduced projection, including the planar coordinates needed in MM8. -/
def Projects (β : FlagBranchChart B s p) (γ : V → Q) : Prop :=
  ContDiff ℝ ∞ γ ∧ ∀ᶠ z in 𝓝 0, γ (z.1, z.2 ^ 2) =
    B.projection (β.signed.time z) ((β.signed.chart z).val.2 0)

theorem realized (d : Resolution f b ((s, c j p), r)) (hm : p ∈ (c j).source)
    (he : f =ᶠ[𝓝 (s, c j p)] Confluence.position B j) (hf : ContDiff ℝ ∞ f)
    (hn : n (secant f (s, c j p) 0 (basis (!b))) ≠ 0) :
    ∃ β : FlagBranchChart B s p, (∃ γ, Projects β γ) ∧
      ∀ᶠ z in 𝓝 0, tuple j (β.signed.chart z).val = unpack (d.source z) := by
  obtain ⟨e, h0, h0e, eq⟩ := actual_chart d hm he hf hn
  let u (z : V) := (e z).val
  have hu : ContinuousAt u 0 := continuousAt_subtypeVal.comp (e.continuousAt h0)
  obtain ⟨hs, hi⟩ := signed_smooth d hm hf hn hu h0e eq
  have hdiag : diagonal s p ∈ closure (B.multiple 2) := h0e ▸ (e 0).property
  let δ : FlagStratumChart (closure (B.multiple 2)) ⟨diagonal s p, hdiag⟩ V :=
    ⟨e, h0, Subtype.ext h0e, hs.self_of_nhds, hi⟩
  obtain ⟨U, hU, ho, hU₀⟩ := mem_nhds_iff.mp hs
  have sm : ContDiffOn ℝ ∞ (fun z => (δ.time z, c p ((δ.chart z).val.2 0))) U := by
    intro z hz
    have h : ContDiffAt ℝ ∞ ((tuple p) ∘ u) z := hU hz
    exact (h.fst.prodMk ((contDiffAt_apply ℝ _ (0 : Fin 2) _).comp z h.snd)).contDiffWithinAt
  have h' : ∀ᶠ z in 𝓝 0, (tuple j).symm (unpack (d.source z)) = u z := by
    have h : u 0 ∈ (tuple j).source := by unfold u; rw [h0e]; exact diagonal_mem s hm
    filter_upwards [eq, hu.eventually_mem ((tuple j).open_source.mem_nhds h)] with z hz hm
    exact (congrArg (tuple j).symm hz.symm).trans ((tuple j).left_inv hm)
  have hb : ∀ᶠ z in 𝓝 0, (δ.chart z).val.2 0 = (δ.chart z).val.2 1 ↔ z.2 = 0 := by
    filter_upwards [eq, h'] with z hz hy
    constructor
    · intro h
      exact (d.apart z).mp (by
        by_contra hn
        have hi := (off_diag (d.source z)).mpr hn
        rw [← hz] at hi
        exact Fin.zero_ne_one (hi (congrArg (c j) h)))
    · intro h
      change (u z).2 0 = (u z).2 1
      rw [← hy]
      have hd : unpack (d.source z) = ((d.source z).1.1, fun _ => (d.source z).1.2) := by
        rw [show d.source z = ((d.source z).1, 0) from Prod.ext rfl ((d.apart z).mpr h)]
        exact unpack_zero _ _
      rw [hd]
      rfl
  have ht : ∀ᶠ z in 𝓝 0, δ.time (flip z) = δ.time z := by
    filter_upwards [tendsto_flip.eventually eq, eq, d.swap hf] with z ha hb hc
    exact (congrArg Prod.fst ha).trans ((congrArg Prod.fst hc.1).trans
      (congrArg Prod.fst hb).symm)
  have hw : ∀ᶠ z in 𝓝 0, ∀ i l : Fin 2, i ≠ l → (u (flip z)).2 i = (u z).2 l := by
    filter_upwards [tendsto_flip.eventually h', h', d.swap hf] with z ha hb hc i l h
    rw [← ha, ← hb]
    apply congrArg (c j).symm
    change (unpack (d.source (z.1, -z.2))).2 i = (unpack (d.source z)).2 l
    fin_cases i <;> fin_cases l <;> first | exact (h rfl).elim | simp [unpack, hc, sub_eq_add_neg]
  obtain ⟨β, hβ, G, hG, _, _, eg⟩ := exists_flagBranchChart_of_signed δ ho hU₀ sm hb ht hw
  refine ⟨β, ⟨fun z => (G z).2, hG.snd, ?_⟩, ?_⟩
  · rw [hβ]
    exact eg
  · rw [hβ]
    exact eq

end

/-! ## Constructing the branch charts on the active source -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "T" => (S × ℝ)
variable {f : S → Q} {b : Bool} {x : T} {n : Cov}
local notation "tuple" => (fun a : M => tupleCharts (fun _ : Fin 2 => a))
variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}

theorem position_extension (B : FlagFamily M) (s : ℝ) (hm : p ∈ (c j).source) :
    ∃ f : S → Q, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 (s, c j p)] Confluence.position B j := by
  obtain ⟨f, hf, _, he⟩ := exists_contDiff_extension_near_compact
    (contDiffOn_family_chart B.smooth j).fst (isOpen_univ.prod (c j).open_target)
    (isCompact_singleton (x := (s, c j p))) (singleton_subset_iff.mpr
      ⟨trivial, (c j).map_source hm⟩)
  exact ⟨f, hf, he _ rfl⟩

theorem secant_eq_slope (hf : ContDiff ℝ ∞ f) (z : S) :
    secant f z 0 = fderiv ℝ (fun w => f (z.1, w)) z.2 :=
  (secant_zero f z).trans (fderiv_slice_right (hf.differentiable (by simp) z)).symm

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem secant_at (he : f =ᶠ[𝓝 (s, c j p)] Confluence.position B j)
    (hf : ContDiff ℝ ∞ f) :
    secant f (s, c j p) 0 = slope B j (s, c j p) := by
  rw [secant_eq_slope hf]
  exact (he.comp_tendsto (show Tendsto (fun w => (s, w)) (𝓝 (c j p)) (𝓝 (s, c j p)) from
    tendsto_const_nhds.prodMk_nhds tendsto_id)).fderiv_eq

theorem diagonal_eq (hm : p ∈ (c j).source) (he : f =ᶠ[𝓝 (s, c j p)] Confluence.position B j)
    (b : Bool) (r : ℝ) :
    (fun z => divided f b (z, 0)) =ᶠ[𝓝 ((s, c j p), r)] boundary B j b := by
  have h : ContinuousAt Prod.fst ((s, c j p), r) := continuousAt_fst
  filter_upwards [h.tendsto.eventually (he.fderiv (𝕜 := ℝ)),
    h.snd.eventually_mem ((c j).open_target.mem_nhds ((c j).map_source hm))] with z hz mem
  have hs : ContDiffAt ℝ ∞ (Confluence.position B j) z.1 :=
    (contDiffOn_family_chart B.smooth j).fst.contDiffAt
      ((isOpen_univ.prod (c j).open_target).mem_nhds ⟨trivial, mem⟩)
  rw [divided_zero, hz]
  exact DFunLike.congr_fun (fderiv_slice_right (hs.differentiableAt (by simp))).symm _

/-- All data in a single actual chart, retaining the signed direction and
the full reduced projection for separate-sheet coincidences. -/
structure Resolved (B : FlagFamily M) (s : ℝ) (p j : M) (b : Bool) (r : ℝ) where
  mem : p ∈ (c j).source
  /-- A smooth representative of the local projection (F l.587–601). -/
  f : S → Q
  smooth : ContDiff ℝ ∞ f
  germ : f =ᶠ[𝓝 (s, c j p)] Confluence.position B j
  zero : boundary B j b ((s, c j p), r) = 0
  rank : BoundaryRank B j b ((s, c j p), r)
  /-- The solution of the divided secant equation (F l.587–601). -/
  graph : Resolution f b ((s, c j p), r)
  /-- An actual signed incidence chart and its reduced flag (F l.587–601). -/
  chart : FlagBranchChart B s p
  /-- The common projection in reduced coordinates (F l.587–601). -/
  γ : V → Q
  projects : Projects chart γ
  formula : ∀ᶠ z in 𝓝 0, tuple j (chart.signed.chart z).val = unpack (graph.source z)

theorem resolved (hm : p ∈ (c j).source) (hz : boundary B j b ((s, c j p), r) = 0)
    (hr : BoundaryRank B j b ((s, c j p), r)) : Nonempty (Resolved B s p j b r) := by
  obtain ⟨f, hf, he⟩ := position_extension B s hm
  have e := diagonal_eq hm he b r
  obtain ⟨d⟩ := resolve hf (e.eq_of_nhds.trans hz) (by rw [e.fderiv_eq]; exact hr.regular)
  have hn : secant f (s, c j p) 0 (basis (!b)) ≠ 0 := by
    rw [secant_at he hf]
    exact other_ne (slope_ne B s hm) hz
  obtain ⟨n, _, hne⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hn)
  obtain ⟨β, ⟨γ, hγ⟩, hb⟩ := realized d hm he hf (n := n) (hne.symm ▸ norm_ne_zero_iff.mpr hn)
  exact ⟨⟨hm, f, hf, he, hz, hr, d, β, γ, hγ, hb⟩⟩

theorem ae_resolved (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 2 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, Active F e cut a fun B s p =>
      B.IsBranch s p → ∀ j ∈ SpatialJets.cover F, p ∈ (c j).source →
        ∃ b r, Nonempty (Resolved B s p j b r) := by
  filter_upwards [ae_boundaryRank F e hb hd] with a ha
  intro hu B s p hp act h j hj hm
  obtain ⟨b, r, hz⟩ := kernel_dir (slope_singular hm h)
  exact ⟨b, r, resolved hm hz (ha hu s p hp act j hj hm b r hz)⟩

end

end ExoticS4.Movie.BranchJet
