module

public import ExoticS4.Lib.Movie.Completeness.Transversality.Confluence
public import ExoticS4.Lib.Movie.EndpointMorseHeight

/-! # Projection and height at ordinary times (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagNormals

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets MixedFlagSites

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)
local notation "c" => chartAt V (M := M)

open FlagFamily

/-! ## Changing coordinates on the actual incidence locus -/

section

variable {B : FlagFamily M} {q : B.multiple (k + 1)} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] (δ : FlagStratumChart (B.multiple (k + 1)) q W)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem rechart [FiniteDimensional ℝ W] {f : W → W} (hf : ContDiffAt ℝ ∞ f 0)
    (hf₀ : f 0 = 0) (hi : Injective (fderiv ℝ f 0)) :
    ∃ d : FlagStratumChart (B.multiple (k + 1)) q W, ∃ g : W → W,
      g 0 = 0 ∧ ContDiffAt ℝ ∞ g 0 ∧
      (∀ᶠ z in 𝓝 0, f (g z) = z) ∧ (∀ z, d.chart z = δ.chart (g z)) := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  obtain ⟨L, hL⟩ := (isInvertible_iff_injective_of_finrank_eq rfl).mpr hi
  have hd : HasFDerivAt f (L : W →L[ℝ] W) 0 :=
    hL ▸ (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph f hd (by simp)
  have hs : (0 : W) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd _
  have ht : (0 : W) ∈ e.target := hf₀ ▸ hf.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have he : e.symm 0 = 0 := by
    calc
      _ = e.symm (e 0) := congrArg e.symm hf₀.symm
      _ = 0 := e.left_inv hs
  have hg : ContDiffAt ℝ ∞ e.symm 0 := by
    have h : ContDiffAt ℝ ∞ e.symm (f 0) := hf.to_localInverse hd (by simp)
    rwa [hf₀] at h
  have inv : f ∘ e.symm =ᶠ[𝓝 0] id := e.eventually_right_inverse ht
  have hinj : Injective (fderiv ℝ e.symm 0) := by
    have h := inv.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (show DifferentiableAt ℝ f (e.symm 0) from
      he.symm ▸ hd.differentiableAt) (hg.differentiableAt (by simp)), fderiv_id] at h
    intro v w hvw
    exact (show Injective ((fderiv ℝ f (e.symm 0)).comp (fderiv ℝ e.symm 0)) from
      h.symm ▸ injective_id) (congrArg (fderiv ℝ f (e.symm 0)) hvw)
  have sm : ContDiffAt ℝ ∞ (chartMap δ) (e.symm 0) := he.symm ▸ δ.smooth
  have inj : Injective (fderiv ℝ (chartMap δ ∘ e.symm) 0) := by
    rw [fderiv_comp _ (sm.differentiableAt (by simp)) (hg.differentiableAt (by simp)), he]
    exact δ.immersion.comp hinj
  let a := e.symm.trans δ.chart
  refine ⟨⟨a, ⟨ht, show e.symm 0 ∈ δ.chart.source from he.symm ▸ δ.zero_mem⟩,
    ?_, sm.comp 0 hg, inj⟩, e.symm, he, hg, inv, fun _ => rfl⟩
  change δ.chart (e.symm 0) = q
  rw [he, δ.centered]

end

/-! ## Elapsed-time charts on the double and triple loci -/

section

open Confluence

variable {B : FlagFamily M} {p : B.multiple 2} {q : B.multiple 3} (D : FlagDoubleTimeChart B p)
local notation "vert" => ((0, 1) : V)

theorem second_coordinate {L : Dual} (hL : L ≠ 0) :
    ∃ R : Dual, Injective (L.prod R) := by
  have e (w : V) : L w = w.1 * L (1, 0) + w.2 * L (0, 1) := by
    have he : w = w.1 • ((1, 0) : V) + w.2 • vert := by simp
    exact (congrArg L he).trans (by rw [map_add, map_smul, map_smul]; rfl)
  by_cases h : L (1, 0) = 0
  · have h' : L vert ≠ 0 := fun hh => hL (ContinuousLinearMap.ext fun w =>
      (e w).trans (by simp [h, hh]))
    refine ⟨fst ℝ ℝ ℝ, (injective_iff_map_eq_zero _).mpr fun v hv => ?_⟩
    have hz : L v = 0 := congrArg Prod.fst hv
    rw [e, h, mul_zero, zero_add] at hz
    exact Prod.ext (congrArg Prod.snd hv) ((mul_eq_zero.mp hz).resolve_right h')
  · refine ⟨snd ℝ ℝ ℝ, (injective_iff_map_eq_zero _).mpr fun v hv => ?_⟩
    have hz : L v = 0 := congrArg Prod.fst hv
    have hv' : v.2 = 0 := congrArg Prod.snd hv
    rw [e, hv', zero_mul, add_zero] at hz
    exact Prod.ext ((mul_eq_zero.mp hz).resolve_right h) hv'

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem normalize_double (d₀ : FlagStratumChart (B.multiple 2) p V)
    (ht : fderiv ℝ d₀.time 0 ≠ 0) : Nonempty (FlagDoubleTimeChart B p) := by
  obtain ⟨R, hR⟩ := second_coordinate ht
  have sm : ContDiffAt ℝ ∞ d₀.time 0 := d₀.smooth.fst
  let f (z : V) := (d₀.time z - p.val.1, R z)
  have hf : ContDiffAt ℝ ∞ f 0 := (sm.sub contDiffAt_const).prodMk R.contDiff.contDiffAt
  have hd : fderiv ℝ f 0 = (fderiv ℝ d₀.time 0).prod R :=
    (((sm.differentiableAt (by simp)).hasFDerivAt.sub_const _).prodMk R.hasFDerivAt).fderiv
  have h₀ : f 0 = 0 := by simp [f, FlagStratumChart.time, d₀.centered]
  obtain ⟨d, g, _, _, hinv, he⟩ := rechart d₀ hf h₀ (hd.symm ▸ hR)
  refine ⟨d, ?_⟩
  filter_upwards [hinv] with z hz
  exact (congrArg (fun a => a.val.1) (he z)).trans
    (sub_eq_iff_eq_add'.mp (show d₀.time (g z) - p.val.1 = z.1 from congrArg Prod.fst hz))

theorem double_chart (hr : B.IsRegularMultipleAtTime p.val.1 p.val.2) :
    Nonempty (FlagDoubleTimeChart B p) := by
  obtain ⟨d⟩ := (hr.isRegularMultiple (q := p)).double_chart
  exact normalize_double d fun ht => singular_pair d ht hr

theorem elapsed_triple (hr : B.IsRegularTripleAtTime q.val.1 q.val.2) :
    ∃ T : FlagStratumChart (B.multiple 3) q ℝ, ∀ᶠ z in 𝓝 0, T.time z = q.val.1 + z := by
  obtain ⟨d⟩ := (hr.isRegularMultiple (q := q)).triple_chart
  have sm : ContDiffAt ℝ ∞ d.time 0 := d.smooth.fst
  let f (z : ℝ) := d.time z - q.val.1
  have hf : ContDiffAt ℝ ∞ f 0 := sm.sub contDiffAt_const
  have hi : Injective (fderiv ℝ f 0) := by
    rw [show fderiv ℝ f 0 = fderiv ℝ d.time 0 from
      ((sm.differentiableAt (by simp)).hasFDerivAt.sub_const _).fderiv,
      ← toSpanSingleton_deriv]
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    exact (mul_eq_zero.mp hz).resolve_right (triple_time_regular hr d)
  have h₀ : f 0 = 0 := by simp [f, FlagStratumChart.time, d.centered]
  obtain ⟨T, g, _, _, hinv, he⟩ := rechart d hf h₀ hi
  refine ⟨T, ?_⟩
  filter_upwards [hinv] with z hz
  exact (congrArg (fun a => a.val.1) (he z)).trans (sub_eq_iff_eq_add'.mp hz)

end

/-! ## Uniqueness of the horizontal pair at a triple -/

section

open Confluence FlagConfiguration

variable {B : FlagFamily M} {p : B.multiple 2} {q : B.multiple 3} (D : FlagDoubleTimeChart B p)

/-- Two different pairs at a triple share a sheet and include every sheet. -/
theorem pair_cover {a b : Fin 2 ↪ Fin 3} (hne : range a ≠ range b) :
    (range a ∩ range b).Nonempty ∧ range a ∪ range b = univ := by
  have ha : (range a).ncard = 2 := by simp [ncard_range_of_injective a.injective]
  have hb : (range b).ncard = 2 := by simp [ncard_range_of_injective b.injective]
  have hu : range a ∪ range b = univ := by
    by_contra hn
    have hc : (range a ∪ range b).ncard < 3 := by simpa using ncard_lt_card hn
    exact hne ((eq_of_subset_of_ncard_le subset_union_left (by omega)).trans
      (eq_of_subset_of_ncard_le subset_union_right (by omega)).symm)
  refine ⟨(ncard_pos (toFinite _)).mp ?_, hu⟩
  have h := ncard_union_add_ncard_inter (range a) (range b)
  rw [hu, ha, hb, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

/-- The horizontal tangent line on a sheet of regular height is unique. -/
theorem same_line {L : DMap} (h : ht.comp L ≠ 0)
    {w v : Q} (hv : v ≠ 0) (hw₀ : w.2.2 = 0) (hv₀ : v.2.2 = 0)
    (hw : w ∈ L.range) (hv' : v ∈ L.range) : ∃ t : ℝ, w = t • v := by
  obtain ⟨R, hR⟩ := second_coordinate h
  obtain ⟨u, rfl⟩ := hw
  obtain ⟨z, rfl⟩ := hv'
  have hz : R z ≠ 0 := by
    intro hs
    exact hv ((congrArg L (hR ((Prod.ext hv₀ hs).trans (map_zero _).symm))).trans (map_zero _))
  refine ⟨R u / R z, ?_⟩
  rw [← map_smul]
  apply congrArg L
  apply hR
  exact Prod.ext (show ht (L u) = ht (L (_ • z)) from by
    rw [map_smul, map_smul, show ht (L z) = 0 from hv₀, smul_zero]
    exact hw₀) (show R u = R (_ • z) from by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz])

/-- The projected tangent planes have no common nonzero horizontal vector (F l.587–601). -/
def NoHorizontal (B : FlagFamily M) (q : B.multiple 3) : Prop :=
  ∀ w : Q, w ≠ 0 → w.2.2 = 0 → ¬∀ i, w ∈ (B.projectedTangent q.val.1 (q.val.2 i)).range

theorem other_stills
    (hi : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i) ∧ ¬B.IsHeightCritical q.val.1 (q.val.2 i))
    (hn : NoHorizontal B q) {a : Fin 2 ↪ Fin 3} {w : Q} (hw : w ≠ 0) (hw₀ : w.2.2 = 0)
    (ha : ∀ i, w ∈ (B.projectedTangent q.val.1 (q.val.2 (a i))).range)
    (b : Fin 2 ↪ Fin 3) (hne : range b ≠ range a) :
    B.IsTransverseStillPair q.val.1 (q.val.2 ∘ b) := by
  refine still_of_no_horizontal (fun i => (hi (b i)).1) fun v hv hv₀ hb => ?_
  obtain ⟨⟨i, ⟨j, hj⟩, ⟨l, hl⟩⟩, cover⟩ := pair_cover (Ne.symm hne)
  obtain ⟨t, he⟩ := same_line (mt (critical_iff _ _ _).mpr (hi i).2) hv hw₀ hv₀
    (hj ▸ ha j) (hl ▸ hb l)
  apply hn w hw hw₀
  intro m
  have hmem : m ∈ range a ∪ range b := cover.symm ▸ mem_univ _
  rcases hmem with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ha j
  · rw [he]
    exact Submodule.smul_mem _ t (hb j)

end

/-! ## Restriction of double coordinates to a selected triple -/

section

open Confluence FlagConfiguration

variable {B : FlagFamily M} {p : B.multiple 2} (D : FlagDoubleTimeChart B p)
variable {u : B.multiple (k + 1)} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {pick : Fin 2 ↪ Fin (k + 1)} (δ : FlagStratumChart (B.multiple (k + 1)) u W)
  (d₀ : FlagDoubleTimeChart B (selected pick u))

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem selected_smooth :
    ∃ r : W → V, r 0 = 0 ∧ ContDiffAt ℝ ∞ r 0 ∧
      ∀ᶠ z in 𝓝 0, d₀.chart.chart (r z) = selected pick (δ.chart z) := by
  let x := selected pick u
  let e := d₀.chart.chart
  have he : e 0 = x := d₀.chart.centered
  have he₀ : e.symm x = 0 :=
    (congrArg e.symm he.symm).trans (e.left_inv d₀.chart.zero_mem)
  have mem : x ∈ e.target := he ▸ e.map_source d₀.chart.zero_mem
  have sc : Continuous (selected (B := B) pick) := by
    unfold selected
    simp only [comp_def]
    fun_prop
  let a (z : W) := selected pick (δ.chart z)
  have ha : Tendsto a (𝓝 0) (𝓝 x) :=
    (sc.tendsto u).comp (show Tendsto δ.chart (𝓝 0) (𝓝 u) from
      by simpa only [δ.centered] using (δ.chart.continuousAt δ.zero_mem).tendsto)
  let r := e.symm ∘ a
  have h₀ : r 0 = 0 := by
    change e.symm (selected pick (δ.chart 0)) = 0
    rw [δ.centered]
    exact he₀
  have h : Tendsto r (𝓝 0) (𝓝 0) := he₀ ▸ (e.symm.continuousAt mem).tendsto.comp ha
  have hret := ha.eventually (e.eventually_right_inverse mem)
  refine ⟨r, h₀, ?_, hret⟩
  let f := chartMap d₀.chart
  obtain ⟨ρ, hρ, inv⟩ := exists_smooth_local_leftInverse
    (show ContDiffAt ℝ ∞ f 0 from d₀.chart.smooth) d₀.chart.immersion
  have heq : f ∘ r =ᶠ[𝓝 0] fun z => (δ.time z, fun i => sources δ z (pick i)) := by
    filter_upwards [show ∀ᶠ z in 𝓝 0, e (r z) = a z from hret] with z hz
    change ((e (r z)).val.1, fun i => c (x.val.2 i) ((e (r z)).val.2 i)) = _
    rw [hz]
    rfl
  have sm : ContDiffAt ℝ ∞ (f ∘ r) 0 :=
    (δ.smooth.fst.prodMk (contDiffAt_pi.mpr fun i =>
      (contDiffAt_apply ℝ _ (pick i) _).comp _ δ.smooth.snd)).congr_of_eventuallyEq heq
  have he' : ContDiffAt ℝ ∞ ρ ((f ∘ r) 0) := by
    simpa only [Function.comp_apply, h₀] using hρ
  exact (he'.comp 0 sm).congr_of_eventuallyEq (inv.comp_tendsto h).symm

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem selected_nodes {r : W → V}
    (h : ∀ᶠ z in 𝓝 0, d₀.chart.chart (r z) = selected pick (δ.chart z)) :
    ∀ᶠ z in 𝓝 0, ∀ i, node d₀.chart i (r z) = node δ (pick i) z := by
  filter_upwards [h] with z hz i
  unfold node FlagStratumChart.time Confluence.sources
  rw [hz]
  rfl

end

/-! ## The derivative along a triple through a double extremum -/

section

open FlagConfiguration

variable {B : FlagFamily M} {p : B.multiple 2} {q : B.multiple 3} (D : FlagDoubleTimeChart B p)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem extremum_selection (h : containsDoubleExtremum q) :
    ∃ f : Fin 2 ↪ Fin 3, regularDouble (selected f q) := by
  obtain ⟨d, hd, hsub, hreg⟩ := h
  choose g hg using fun i => show ∃ j, q.val.2 j = d.val.2 i from hsub ⟨i, rfl⟩
  let f : Fin 2 ↪ Fin 3 := ⟨g, fun i j h => d.property.1
    ((hg i).symm.trans ((congrArg q.val.2 h).trans (hg j)))⟩
  have he : d = selected f q := Subtype.ext (Prod.ext hd (funext fun i => (hg i).symm))
  exact ⟨f, he ▸ hreg⟩

variable {pick : Fin 2 ↪ Fin 3} (d₀ : FlagDoubleTimeChart B (selected pick q))

theorem crosses (ht : B.IsRegularTripleAtTime q.val.1 q.val.2)
    (hp : B.IsRegularMultipleAtTime q.val.1 (q.val.2 ∘ pick))
    (hi : ∀ i, ¬B.IsHeightCritical q.val.1 (q.val.2 (pick i)))
    (hn : ExtremumRank B q pick) (hz : fibre (d₀.chart.height B 0) 0 = 0) :
    ∃ T : FlagStratumChart (B.multiple 3) q ℝ, ∃ r : ℝ → ℝ,
      r 0 = 0 ∧ ContDiffAt ℝ ∞ r 0 ∧
      (∀ᶠ u in 𝓝 0, T.time u = q.val.1 + u ∧
        (d₀.chart.chart (u, r u)).val.2 = (T.chart u).val.2 ∘ pick) ∧
      CrossesDoubleExtremum (d₀.chart.height B 0) r := by
  obtain ⟨T, hT⟩ := elapsed_triple ht
  obtain ⟨g, h₀, hg, he⟩ := selected_smooth T d₀
  have hd := fibre_regular T d₀ ht.isRegularMultiple (by simp) hp hi hn hz hg h₀
    (selected_nodes T d₀ he)
  have h : Tendsto g (𝓝 0) (𝓝 0) := h₀ ▸ hg.continuousAt.tendsto
  have first : ∀ᶠ z in 𝓝 0, (g z).1 = z := by
    filter_upwards [hT, h.eventually d₀.time_eq, he] with z ht₀ ht₁ hz
    have heq : d₀.chart.time (g z) = T.time z := congrArg (fun p => p.val.1) hz
    exact add_left_cancel (ht₁.symm.trans (heq.trans ht₀))
  refine ⟨T, fun z => (g z).2, congrArg Prod.snd h₀, hg.snd, ?_, ?_⟩
  · filter_upwards [hT, first, he] with z ht₀ hfst hz
    exact ⟨ht₀, (congrArg (fun p => (d₀.chart.chart p).val.2)
      (Prod.ext hfst.symm rfl : (z, (g z).2) = g z)).trans (congrArg (fun a => a.val.2) hz)⟩
  · have e : fibre (d₀.chart.height B 0) ∘ g =ᶠ[𝓝 0] fun z =>
        deriv (fun x => d₀.chart.height B 0 (z, x)) (g z).2 := by
      filter_upwards [first] with z h₁
      simp only [Function.comp_apply, fibre, h₁]
    intro hz₀
    apply hd
    rw [← toSpanSingleton_deriv, e.deriv_eq, hz₀]
    simp

end

/-! ## MM6 on active triple strata -/

section

open FlagConfiguration

variable {B : FlagFamily M} {p : B.multiple 2} {q : B.multiple 3} (D : FlagDoubleTimeChart B p)

theorem passage
    (hi : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i) ∧ ¬B.IsHeightCritical q.val.1 (q.val.2 i))
    (hp : ∀ f : Fin 2 ↪ Fin 3, B.IsRegularMultipleAtTime q.val.1 (q.val.2 ∘ f))
    (hn : NoHorizontal B q) (hr : ∀ f : Fin 2 ↪ Fin 3, ExtremumRank B q f)
    (he : containsDoubleExtremum q) : mm6Passage q := by
  obtain ⟨pick, hp₀, D, hD⟩ := extremum_selection he
  have hz : fibre (D.chart.height B 0) 0 = 0 := hD.1
  have ht : B.IsRegularTripleAtTime q.val.1 q.val.2 := by
    apply triple_of_no_common_tangent (fun i => (hi i).1)
    intro w hw ha
    have hh : w.2.2 ≠ 0 := fun h => hn w hw h ha
    exact ((still_iff_fibre_ne D (hp pick)).mp
      (still_of_nonhorizontal (hp pick) w hh fun i => ha (pick i))) hz
  obtain ⟨T, r, h₀, hg, eqn, cross⟩ := crosses D ht (hp pick) (fun i => (hi (pick i)).2)
    (hr pick) hz
  obtain ⟨w, hw, hh, ha⟩ := horizontal_of_fibre D (fun i => (hp₀ i).1) hz
  exact ⟨ht, hi, pick, D, T, r, h₀, hg, eqn, hD, cross, other_stills hi hn hw hh ha⟩

theorem ae_passage (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 8 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e cut a 2 fun _ q =>
      containsDoubleExtremum q → mm6Passage q := by
  filter_upwards [ae_extremumRank F e hb (k := 2) hd, ae_triple_fold F e hb (by omega),
    ae_no_horizontal_direction F e hb (k := 2) (l := 2) (by omega) (Embedding.refl _) le_rfl]
    with a hr hi hn
  intro hu B q hc ha
  obtain ⟨reg, hp, _⟩ := hi hu q hc ha
  exact passage reg hp (hn hu q hc ha) (hr hu q hc ha)

end

end ExoticS4.Movie.FlagNormals

namespace ExoticS4.Movie.FlagNormals

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets CriticalProjection FlagFamily

local notation "U" => (J → V)

/-! ## A regular triple cannot contain a regular double extremum -/

section

open Confluence FlagConfiguration

variable {B : FlagFamily M} {p : B.multiple 2} {q : B.multiple 3} (D : FlagDoubleTimeChart B p)

/-- The configuration of all sheets of a multiple point (F l.587–601). -/
def configuration (u : B.multiple (k + 1)) (hc : ∀ i, u.val.2 i ∈ B.core) :
    FlagConfiguration B where
  parameter := u.val.1
  height := B.height u.val.1 (u.val.2 0)
  sources := (finite_range u.val.2).toFinset
  support_nonempty := ⟨u.val.2 0, (Finite.mem_toFinset _).mpr ⟨0, rfl⟩⟩
  in_core := by
    intro p hp
    obtain ⟨i, rfl⟩ := (Finite.mem_toFinset _).mp hp
    exact hc i
  height_eq := by
    intro p hp
    obtain ⟨i, rfl⟩ := (Finite.mem_toFinset _).mp hp
    exact congrArg (fun w : Q => w.2.2) (u.property.2 i 0)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem configuration_lists (u : B.multiple (k + 1)) (hc : ∀ i, u.val.2 i ∈ B.core) :
    (configuration u hc).lists u.val.2 :=
  ⟨Finite.coe_toFinset _, u.property.1⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem no_extremum (h : RegularFlagSlice B q.val.1) (hc : ∀ i, q.val.2 i ∈ B.core) :
    ¬containsDoubleExtremum q := by
  intro he
  obtain ⟨f, hf⟩ := extremum_selection he
  let x := selected f q
  have h₀ : ∀ i, x.val.2 i ∈ B.core := fun i => hc (f i)
  have ho : (configuration q hc).IsOrdinary := by
    obtain ⟨h₁, h₂⟩ := h.triple q rfl hc
    exact Or.inr (Or.inr ⟨q, rfl, configuration_lists _ _, h₁, h₂⟩)
  have ho' : (configuration x h₀).IsOrdinary :=
    Or.inr (Or.inl ⟨x, rfl, configuration_lists _ _, hf⟩)
  have eq := h.distinct_heights _ _ rfl rfl ho ho'
    (congrArg (fun w : Q => w.2.2) (q.property.2 0 (f 0)))
  have same := (configuration_lists q hc).1.symm.trans
    ((congrArg (fun s : Finset M => (s : Set M)) eq).trans (configuration_lists x h₀).1)
  have dim := congrArg Set.ncard same
  rw [ncard_range_of_injective q.property.1, ncard_range_of_injective x.property.1,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin] at dim
  contradiction

theorem ordinary_triple_stills (h : RegularFlagSlice B q.val.1)
    (hc : ∀ i, q.val.2 i ∈ B.core) (f : Fin 2 ↪ Fin 3) :
    B.IsTransverseStillPair q.val.1 (q.val.2 ∘ f) := by
  let x := selected f q
  have h₀ : ∀ i, x.val.2 i ∈ B.core := fun i => hc (f i)
  obtain ⟨hi, D, hD⟩ := h.double x rfl h₀
  apply (still_iff_fibre_ne D (h.regular_multiple_at_time 1 le_rfl (by decide) x rfl h₀)).mpr
  intro hz
  apply no_extremum h hc
  exact ⟨x, rfl, range_comp_subset_range (f : Fin 2 → Fin 3) q.val.2, hi, D,
    hz, hD.resolve_left fun h => h hz⟩

end

/-! ## Still crossings at triples on the protected bands -/

section

open FlagConfiguration

variable {B : FlagFamily M} {p : B.multiple 2} {q : B.multiple 3} (D : FlagDoubleTimeChart B p)

theorem still_transfer {C : FlagFamily M} {s t : ℝ} {x y : Fin 2 → M}
    (h : C.IsTransverseStillPair t y) (hT : ∀ i v, ∃ u,
      B.tangentMap s (x i) u = C.tangentMap t (y i) v) : B.IsTransverseStillPair s x := by
  apply still_iff.mpr
  intro z
  obtain ⟨v, rfl⟩ := still_iff.mp h z
  choose u hu using fun i => hT i (v i)
  have eq (i) : B.projectedTangent s (x i) (u i) = C.projectedTangent t (y i) (v i) := by
    rw [projectedTangent_apply, hu, projectedTangent_apply]
  refine ⟨u, Prod.ext (funext fun i => ?_) (congrArg ht (eq 0))⟩
  change B.fixedD s x u i = C.fixedD t y v i
  rw [fixedD_apply, fixedD_apply, eq, eq]

theorem frozen_stills (h : B.OrdinaryTangents q.val.1 q.val.2)
    (f : Fin 2 ↪ Fin 3) : B.IsTransverseStillPair q.val.1 (q.val.2 ∘ f) := by
  obtain ⟨m, y, hc, hy, he, hT⟩ := h
  let u : m.surface.stationary.multiple 3 := ⟨(0, y), hy, he⟩
  exact still_transfer (ordinary_triple_stills (q := u) m.generic hc f) fun i => hT (f i)

/-- On an ordinary end the triple may have different source
coordinates, but it cannot contain a double extremum. -/
theorem no_frozen (h : B.OrdinaryTangents q.val.1 q.val.2) : ¬containsDoubleExtremum q := by
  intro he
  obtain ⟨f, _, D, hD⟩ := extremum_selection he
  have hr := frozen_stills h f
  have hp : B.IsRegularMultipleAtTime q.val.1 (q.val.2 ∘ f) := by
    intro v
    obtain ⟨u, hu⟩ := still_iff.mp hr (v, 0)
    exact ⟨u, congrArg Prod.fst hu⟩
  exact (still_iff_fibre_ne D hp).mp hr hD.1

end

/-! ## Restoring fixed-time rank with a time direction -/

section

variable {B : FlagFamily M} {q : B.multiple (k + 1)} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] (δ : FlagStratumChart (B.multiple (k + 1)) q W)

/-- If time is submersive on the coincidence stratum, the incidence
equations are transverse in the spatial variables alone. -/
theorem fixed_of_regular_time (hr : B.IsRegularMultiple q) (ht : fderiv ℝ δ.time 0 ≠ 0) :
    B.IsRegularMultipleAtTime q.val.1 q.val.2 := by
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ δ.time 0 v ≠ 0 := by
    by_contra! h
    exact ht (ContinuousLinearMap.ext h)
  let T := fderiv ℝ (chartMap δ) 0
  let L := fderiv ℝ (B.multipleDifference q.val.2) (center q.val.2 q.val.2 q.val.1)
  have hs : ContDiffAt ℝ ∞ (chartMap δ) 0 := δ.smooth
  have hf : ContDiffAt ℝ ∞ (B.multipleDifference q.val.2) (chartMap δ 0) := by
    rw [chartMap_zero]
    exact B.contDiffAt_multipleDifference _ _
  have hk : L (T v) = 0 := by
    have h := (chartMap_level δ).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hf.differentiableAt (by simp)) (hs.differentiableAt (by simp)),
      chartMap_zero, fderiv_fun_const] at h
    exact DFunLike.congr_fun h v
  have he : (T v).1 ≠ 0 := by
    have h : fderiv ℝ δ.time 0 = (fst ℝ ℝ U).comp T :=
      (hs.differentiableAt (by simp)).hasFDerivAt.fst.fderiv
    exact fun he => hv ((DFunLike.congr_fun h _).trans he)
  intro y
  obtain ⟨z, hz⟩ := hr y
  let a := z.1 / (T v).1
  let w := z - a • T v
  have hw : ((0 : ℝ), w.2) = w := Prod.ext (by
    simp [w, a, div_mul_cancel₀ _ he]) rfl
  refine ⟨w.2, ?_⟩
  rw [B.fderiv_multipleDifference_atTime]
  change L (0, w.2) = y
  rw [hw]
  unfold w
  rw [map_sub, map_smul, hk, smul_zero, sub_zero]
  exact hz

end

/-! ## Recognition of MM3, MM4 and MM5 at singular times -/

section

open Confluence FlagConfiguration

variable {B : FlagFamily M} {p : B.multiple 2} {q : B.multiple 3} (D : FlagDoubleTimeChart B p)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem no_exception {a : FlagConfiguration B} (s : a.parameter ∈ Ioo (0 : ℝ) 1)
    (h : B.IsNonexceptional a.parameter) (kind : ExceptionalKind) :
    ¬ a.IsExceptional kind := fun e => h ⟨a, s, kind, e⟩ rfl

/-- A singularity of fixed-time double rank satisfies one of the two
double confluence tests, so it cannot occur on a nonexceptional slice. -/
theorem fixed_double (hc : ∀ i, p.val.2 i ∈ B.core) (hs : p.val.1 ∈ Ioo (0 : ℝ) 1)
    (hr : B.IsRegularMultiple p) (hn : TimeRank B p)
    (hi : ∀ i, ¬B.IsBranch p.val.1 (p.val.2 i) ∧ ¬B.IsHeightCritical p.val.1 (p.val.2 i))
    (hh : ∀ d : FlagStratumChart (B.multiple 2) p V, fderiv ℝ d.time 0 = 0 →
      ∀ v : V, v ≠ 0 → fderiv ℝ (d.height B 0) 0 v = 0 → flagHessian d.time 0 v ≠ 0)
    (h : B.IsNonexceptional p.val.1) : B.IsRegularMultipleAtTime p.val.1 p.val.2 := by
  obtain ⟨d⟩ := hr.double_chart
  by_cases ht : fderiv ℝ d.time 0 = 0
  · have ms := double_time_morse d hr hn ht
    have hd := double_height_ne d hi ht
    rcases EndpointMorseHeight.signature ms with hpos | hneg
    · exact (no_exception (a := configuration p hc) hs h .doubleConfluenceElliptic
        ⟨p, rfl, configuration_lists _ _, hr, hi, d, ht, hd, hpos, hh d ht⟩).elim
    · exact (no_exception (a := configuration p hc) hs h .doubleConfluenceHyperbolic
        ⟨p, rfl, configuration_lists _ _, hr, hi, d, ht, hd, hneg, hh d ht⟩).elim
  · exact fixed_of_regular_time d hr ht

/-- A singularity of triple rank is a Morse confluence with nonzero
height velocity and three still crossings. -/
theorem fixed_triple (hc : ∀ i, q.val.2 i ∈ B.core) (hs : q.val.1 ∈ Ioo (0 : ℝ) 1)
    (hr : B.IsRegularMultiple q) (hn : TimeRank B q)
    (hi : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i))
    (hp : ∀ f : Fin 2 ↪ Fin 3, B.IsRegularMultipleAtTime q.val.1 (q.val.2 ∘ f))
    (hor : NoHorizontal B q)
    (hh : ∀ T : FlagStratumChart (B.multiple 3) q ℝ, deriv T.time 0 = 0 →
      ∀ f : Fin 2 ↪ Fin 3, B.IsTransverseStillPair q.val.1 (q.val.2 ∘ f))
    (h : B.IsNonexceptional q.val.1) : B.IsRegularTripleAtTime q.val.1 q.val.2 := by
  obtain ⟨T⟩ := hr.triple_chart
  by_cases ht : deriv T.time 0 = 0
  · exact (no_exception (a := configuration q hc) hs h .tripleConfluence
      ⟨q, rfl, configuration_lists _ _, hr, hh T ht, T, ht, triple_time_morse T hr hn ht hp,
        triple_height_ne T hi hor ht⟩).elim
  · exact fixed_of_regular_time T hr (fun h => ht (DFunLike.congr_fun h 1))

end

end ExoticS4.Movie.FlagNormals

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M}

open MeasureTheory SpatialJets

local notation "V" => FlagAmbientSpace
variable {Φ : Diffeotopy 𝓘(ℝ, V) ∞ V} {h : m.surface.RealizesIsotopyRelEnds n.surface Φ}
  (w : (ofIsotopy Φ h).Window)

/-! ## MM6 for relative perturbations of smooth diagram motions -/

section

open FlagConfiguration FlagNormals

/-- MM6 passage at every triple containing a regular R2. Protected
triples have the still crossings of the original movies. -/
theorem Window.ae_mm6 {ι : Type*} [Fintype ι] {d : ℕ} (hd : 8 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        let B := ((ofIsotopy Φ h).perturb hu).family
        ∀ q : B.multiple 3, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ B.core) →
          containsDoubleExtremum q → mm6Passage q := by
  let F := (ofIsotopy Φ h).family
  filter_upwards [FlagNormals.ae_passage F e hb hd] with a h₁
  intro hu hf B q hq hc he
  have ha := (w.active_or_ordinaryTangents hu hf q hq hc).resolve_right
    fun h => no_frozen (q := q) h he
  exact h₁ hu q hc (fun i => show _ ∈ support (b ∘ e) from hs.symm ▸ ha i) he

end

/-! ## Restoring fixed-time transversality off the exceptional set -/

section

open FlagFamily FlagNormals MixedFlagSites

theorem Window.time_interior {s : ℝ} {p : V} (ha : (s, p) ∈ w.region) :
    s ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_trans (by norm_num) ha.1.1.1, lt_trans ha.1.1.2 (by norm_num)⟩

theorem Window.ae_fixed_double {ι : Type*} [Fintype ι] {d : ℕ} (hd : 5 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        let B := ((ofIsotopy Φ h).perturb hu).family
        ∀ p : B.multiple 2, p.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, p.val.2 i ∈ B.core) →
          B.IsNonexceptional p.val.1 → B.IsRegularMultipleAtTime p.val.1 p.val.2 := by
  let F := (ofIsotopy Φ h).family
  filter_upwards [w.ae_multipleRank (d := d) (by omega) e hb hs,
    w.ae_confluence hd e hb hs, Confluence.ae_pair F e hb hd, ae_timeRank F e hb (k := 1) hd]
    with a hm hc hp ht
  intro hu hf B p hq core ho
  by_contra hn
  have ha := (w.active_or_fixedRank hu hf (k := 1) le_rfl p hq core).resolve_right hn
  have act (i) : b (e (p.val.1, F.embed p.val.1 (p.val.2 i))) ≠ 0 :=
    show _ ∈ support (b ∘ e) from hs.symm ▸ ha i
  exact hn (fixed_double core (w.time_interior (ha 0))
    (hm hu hf 1 le_rfl (by decide) p hq core) (ht hu p core act)
    (hp hu p core act hn).1 (hc hu hf p hq core) ho)

theorem Window.ae_fixed_triple {ι : Type*} [Fintype ι] {d : ℕ} (hd : 8 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        let B := ((ofIsotopy Φ h).perturb hu).family
        ∀ q : B.multiple 3, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ B.core) →
          B.IsNonexceptional q.val.1 → B.IsRegularTripleAtTime q.val.1 q.val.2 := by
  let F := (ofIsotopy Φ h).family
  filter_upwards [w.ae_multipleRank (d := d) (by omega) e hb hs, ae_timeRank F e hb (k := 2) hd,
    ae_triple_fold F e hb (by omega), ae_no_horizontal_direction F e hb (k := 2)
      (l := 2) (by omega) (Embedding.refl _) le_rfl] with a hm ht hp hh
  intro hu hf B q hq core ho
  by_contra hn
  have ha := (w.active_or_fixedRank hu hf (k := 2) (by decide) q hq core).resolve_right hn
  have act (i) : b (e (q.val.1, F.embed q.val.1 (q.val.2 i))) ≠ 0 :=
    show _ ∈ support (b ∘ e) from hs.symm ▸ ha i
  obtain ⟨hi, hpair, hfold⟩ := hp hu q core act
  exact hn (fixed_triple core (w.time_interior (ha 0))
    (hm hu hf 2 (by decide) (by decide) q hq core) (ht hu q core act)
    (fun i => (hi i).1) hpair (hh hu q core act) hfold ho)

end

/-! ## Projection tests on every nonexceptional slice -/

section

open FlagFamily FlagNormals MixedFlagSites FlagConfiguration

/-- The fixed-time projection tests for an ordinary slice, including
the exclusion of a shared height between a triple and its own R2. -/
structure ProjectionSlice (B : FlagFamily M) (s : ℝ) : Prop where
  fixed_rank : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ q : B.multiple (k + 1),
    q.val.1 = s → (∀ i, q.val.2 i ∈ B.core) → B.IsRegularMultipleAtTime s q.val.2
  no_quadruple : ∀ q : B.multiple 4, q.val.1 = s → ¬∀ i, q.val.2 i ∈ B.core
  triple : ∀ q : B.multiple 3, q.val.1 = s → (∀ i, q.val.2 i ∈ B.core) →
    (∀ i, ¬B.IsBranch s (q.val.2 i) ∧ ¬B.IsHeightCritical s (q.val.2 i)) ∧
      ∃ d : FlagStratumChart (B.multiple 3) q ℝ, deriv d.time 0 ≠ 0
  no_extremum : ∀ q : B.multiple 3, q.val.1 = s → (∀ i, q.val.2 i ∈ B.core) →
    ¬containsDoubleExtremum q

theorem frozen_sources {B : FlagFamily M} {s : ℝ} {x : Fin 3 → M} (h : B.OrdinaryTangents s x)
    (i : Fin 3) : ¬B.IsBranch s (x i) ∧ ¬B.IsHeightCritical s (x i) := by
  obtain ⟨m, y, hy, hj, eq, ht⟩ := h
  have h₀ := (m.generic.triple ⟨(0, y), hj, eq⟩ rfl hy).1 i
  have h₁ := tangent_transfer (A := B) (B := m.surface.stationary) (s := s) (t := 0) (ht i)
  exact ⟨mt h₁.2 h₀.1, mt h₁.1 h₀.2⟩

theorem Window.ae_projectionSlice {ι : Type*} [Fintype ι] {d : ℕ} (hd : 8 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        let B := ((ofIsotopy Φ h).perturb hu).family
        ∀ s ∈ Icc (0 : ℝ) 1, B.IsNonexceptional s → ProjectionSlice B s := by
  let F := (ofIsotopy Φ h).family
  filter_upwards [w.ae_fixed_double (d := d) (by omega) e hb hs, w.ae_fixed_triple hd e hb hs,
    w.ae_mm6 hd e hb hs, w.ae_multipleRank (d := d) (by omega) e hb hs,
    ae_regular_sources F e hb (k := 2) (d := d) (by omega) le_rfl] with a h₂ h₃ h₆ hm hi
  intro hu hf B s hq ho
  constructor
  · intro k hk hk' q he hc
    subst s
    interval_cases k
    · exact h₂ hu hf q hq hc ho
    · exact h₃ hu hf q hq hc ho
  · intro q he hc
    subst s
    rcases w.active_or_ordinaryTangents hu hf (k := 3) q hq hc with ha | hr
    · exact no_exception (a := configuration q hc) (w.time_interior (ha 0)) ho .quadruple
        ⟨q, rfl, configuration_lists _ _, hm hu hf 3 (by decide) (by decide) q hq hc⟩
    · obtain ⟨m, y, hy, hj, eq, _⟩ := hr
      exact m.generic.no_quadruple ⟨(0, y), hj, eq⟩ rfl hy
  · intro q he hc
    subst s
    have ht := h₃ hu hf q hq hc ho
    obtain ⟨T⟩ := (ht.isRegularMultiple (q := q)).triple_chart
    refine ⟨?_, T, triple_time_regular ht T⟩
    rcases w.active_or_ordinaryTangents hu hf q hq hc with ha | hr
    · exact hi hu q hc fun i => show _ ∈ support (b ∘ e) from hs.symm ▸ ha i
    · exact frozen_sources hr
  · intro q he hc ext
    subst s
    have ha := (w.active_or_ordinaryTangents hu hf q hq hc).resolve_right
      fun h => no_frozen (q := q) h ext
    exact no_exception (a := configuration q hc) (w.time_interior (ha 0)) ho
      .tripleAtDoubleExtremum ⟨q, rfl, configuration_lists _ _, h₆ hu hf q hq hc ext⟩

end

/-! ## Simultaneous confluence and passage tests -/

section

open FlagConfiguration

/-- The projection and mixed Morse tests on a single perturbed
family, together with fixed-time rank away from the exceptional set. -/
structure RegularProjection (B : FlagFamily M) : Prop where
  multiples : B.TransverseMultiples
  critical : B.RegularCriticalPassages
  mm6_passage : ∀ q : B.multiple 3, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ B.core) →
    containsDoubleExtremum q → mm6Passage q
  confluence_height_tangent : ∀ q : B.multiple 2, q.val.1 ∈ Icc (0 : ℝ) 1 →
    (∀ i, q.val.2 i ∈ B.core) →
    ∀ d : FlagStratumChart (B.multiple 2) q FlagSourcePlane, fderiv ℝ d.time 0 = 0 →
    ∀ v : FlagSourcePlane, v ≠ 0 → fderiv ℝ (d.height B 0) 0 v = 0 →
      flagHessian d.time 0 v ≠ 0
  slice : ∀ s ∈ Icc (0 : ℝ) 1, B.IsNonexceptional s → ProjectionSlice B s

theorem Window.ae_regularProjection {ι : Type*} [Fintype ι] {d : ℕ} (hd : 8 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        let B := ((ofIsotopy Φ h).perturb hu).family
        RegularProjection B := by
  filter_upwards [w.ae_transverseMultiples (d := d) (by omega) e hb hs,
    w.ae_criticalPassages (d := d) (by omega) e hb hs, w.ae_mm6 hd e hb hs,
    w.ae_confluence (d := d) (by omega) e hb hs, w.ae_projectionSlice hd e hb hs]
    with a hr hc he hf ho
  exact fun hu flat => ⟨hr hu flat, hc hu flat, he hu flat, hf hu flat, ho hu flat⟩

end

end ExoticS4.Movie.SmoothDiagramMovie.Motion
