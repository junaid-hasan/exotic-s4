module

/-
Closed-ray Hausdorff certificates and multi-bar smooth 4-manifold attachments for bars 12 and 45.
-/
public import ExoticS4.Paper.Manifold.SeamBarCollars
public import ExoticS4.Paper.Manifold.SeamSeven
public import ExoticS4.Paper.Manifold.BarVanKampen

/-!
# Hausdorff and smooth multi-bar attachments into `OSpace`

Paper X l.636–656 and l.692–709 attach handle bars successively along disjoint seam pairs in
`OSpace` to form `W = O ∪ bars`.

1. **Closed-ray condition (`CollaredGenusTwoEnd.IsClosedRays`)**:
   In `KnotBarPiece.lean`, `CollaredGenusTwoEnd.core_disjoint_tail` (`Disjoint core {1 < s}`)
   alone does not prevent `s → +∞` from accumulating on `core` (e.g. embedding `ℝ ≃ (-π, π)`
   into a compact `Σ × S¹` with `core = Σ × ([-3π/4, π/4] ∪ {π})`). Requiring
   `IsClosedRays : ∀ R ≥ 0, IsClosed (collar '' {R ≤ s})` (which holds automatically on every
   genuine open end collar) discharges the bar-side limit check.
2. **Closed truncated seam collars (`SeamPair.HasClosedTruncations`)**:
   Together with `IsClosedRays`, closedness of every truncated seam ray `{s ≤ R}` in the receiving
   manifold implies `IsClosed (OpenGlue.graph _)` (`t2Space_of_closedTruncations`) without needing
   local compactness of abstract spaces.
3. **Concrete verification in `OSpace` and multi-bar lifting**:
   We prove `HasClosedTruncations` for `barTwelveSeamPair` and `barFortyFiveSeamPair` directly on
   `OSpace` (via `isClosed_stationary_subset_in_OSpace`), prove that disjoint `SeamPair`s lift
   across `OpenGlue.inl` preserving `HasClosedTruncations` and `C^∞` smoothness in `𝓡 4`, and
   obtain `T2Space`, `IsManifold (𝓡 4) ∞`, and `PathConnectedSpace` for attaching bar `12`, bar
   `45`, and both handle bars sequentially to `OSpace`.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment

attribute [local instance] Classical.propDecidable

/-! ### Closed-ray Hausdorff criterion for handle-bar attachments -/

/-- Every ray `{R ≤ s}` (`R ≥ 0`) along the open genus-two collar is closed in `H`. -/
def CollaredGenusTwoEnd.IsClosedRays (E : CollaredGenusTwoEnd) : Prop :=
  ∀ R : ℝ, 0 ≤ R → IsClosed (E.collar '' {q | R ≤ q.2})

/-- Every truncated ray `{s ≤ R}` on either seam component is closed in the receiving manifold. -/
def BarAttachment.SeamPair.HasClosedTruncations {M : Type} [TopologicalSpace M]
    (S : SeamPair M) : Prop :=
  (∀ R : ℝ, IsClosed ((fun p : Domain ↦ S.chart (.inl p)) '' {p | p.2.2 ≤ R})) ∧
  (∀ R : ℝ, IsClosed ((fun p : Domain ↦ S.chart (.inr p)) '' {p | p.2.2 ≤ R}))

theorem collar_snd_eq (H : KnotBarPiece) (i : Fin 2) (ai bi : ℤ) (p : Domain) :
    (collar H i ai bi p).2 =
      H.space.collar ((H.space.boundary.pantsChart i).symm p.2.1, p.2.2) := rfl

/-- Joint collar range closedness on one pants component from truncated seam closedness
and `IsClosedRays`. -/
theorem isClosed_range_collar_joint {M : Type} [TopologicalSpace M]
    {c : Domain → M} (hc : IsOpenEmbedding c)
    (hc_trunc : ∀ R : ℝ, IsClosed (c '' {p : Domain | p.2.2 ≤ R}))
    (H : KnotBarPiece) (hH : H.space.IsClosedRays) (i : Fin 2) (ai bi : ℤ) :
    IsClosed (range fun p : Domain ↦ (c p, collar H i ai bi p)) := by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨x₀, y₀⟩ hcl
  let R : ℝ := if y₀.2 ∈ H.space.collar.target then
    max 0 ((H.space.collar.symm y₀.2).2 + 1) else 0
  have hR0 : 0 ≤ R := by
    dsimp only [R]
    split_ifs
    · exact le_max_left 0 _
    · exact le_rfl
  let KR : Set H.space.carrier := H.space.collar '' {q | R ≤ q.2}
  have hKR_closed : IsClosed KR := hH R hR0
  have hy_notMem : y₀.2 ∉ KR := by
    rintro ⟨⟨b, s⟩, hsR, hcol⟩
    have hsR' : R ≤ s := hsR
    have ht : y₀.2 ∈ H.space.collar.target :=
      hcol ▸ H.space.collar.map_source (H.space.collar_source.symm ▸ mem_univ (b, s))
    have hR_eq : R = max 0 ((H.space.collar.symm y₀.2).2 + 1) := by
      simp only [R, ht, ↓reduceIte]
    have hsymm : H.space.collar.symm y₀.2 = (b, s) := by
      rw [← hcol]
      exact H.space.collar.left_inv (H.space.collar_source.symm ▸ mem_univ (b, s))
    rw [hsymm] at hR_eq
    linarith [le_max_right 0 (s + 1)]
  let V : Set H.Bar := (univ : Set Circle) ×ˢ KRᶜ
  have hV_open : IsOpen V := isOpen_univ.prod hKR_closed.isOpen_compl
  have hyV : y₀ ∈ V := ⟨trivial, hy_notMem⟩
  have hx_trunc : x₀ ∈ c '' {p : Domain | p.2.2 ≤ R} := by
    by_contra hx_not
    have hU_open : IsOpen (c '' {p : Domain | p.2.2 ≤ R})ᶜ := (hc_trunc R).isOpen_compl
    obtain ⟨_, ⟨⟨hxU, hyV'⟩, ⟨p, hp_eq⟩⟩⟩ :=
      mem_closure_iff.mp hcl ((c '' {p : Domain | p.2.2 ≤ R})ᶜ ×ˢ V)
        (hU_open.prod hV_open) ⟨hx_not, hyV⟩
    have hcp : c p = _ := congrArg Prod.fst hp_eq
    have hbp : collar H i ai bi p = _ := congrArg Prod.snd hp_eq
    have hp_le : p.2.2 ≤ R := by
      by_contra hgt
      have hgt' : R < p.2.2 := not_le.mp hgt
      apply (hbp ▸ hyV').2
      rw [collar_snd_eq]
      exact ⟨((H.space.boundary.pantsChart i).symm p.2.1, p.2.2), hgt'.le, rfl⟩
    exact (hcp ▸ hxU) ⟨p, hp_le, rfl⟩
  obtain ⟨p₀, _, rfl⟩ := hx_trunc
  suffices hy_eq : y₀ = collar H i ai bi p₀ by
    exact ⟨p₀, Prod.ext rfl hy_eq.symm⟩
  by_contra hne
  let e := hc.toOpenPartialHomeomorph c
  have he_left : ∀ p : Domain, e.symm (c p) = p := fun p ↦ e.left_inv (mem_univ p)
  have hg_cont : ContinuousOn (fun x : M ↦ collar H i ai bi (e.symm x)) e.target :=
    (collar_smooth H i ai bi).continuous.comp_continuousOn e.continuousOn_invFun
  have hx₀_mem : c p₀ ∈ e.target := ⟨p₀, mem_univ p₀, rfl⟩
  have hg_at : ContinuousAt (fun x : M ↦ collar H i ai bi (e.symm x)) (c p₀) :=
    hg_cont.continuousAt (e.open_target.mem_nhds hx₀_mem)
  obtain ⟨W₁, W₂, hW₁, hW₂, hyW₁, hpW₂, hW_disj⟩ := t2_separation hne
  have hg_p₀ : collar H i ai bi (e.symm (c p₀)) ∈ W₂ := by
    rwa [he_left p₀]
  obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ :=
    mem_nhds_iff.mp (hg_at.preimage_mem_nhds (hW₂.mem_nhds hg_p₀))
  obtain ⟨_, ⟨⟨hxU', hyW₁'⟩, ⟨p, hp_eq⟩⟩⟩ :=
    mem_closure_iff.mp hcl (U₀ ×ˢ W₁) (hU₀_open.prod hW₁) ⟨hxU₀, hyW₁⟩
  have hcp : c p ∈ U₀ := by
    have h1 : c p = _ := congrArg Prod.fst hp_eq
    rwa [h1]
  have hbp₁ : collar H i ai bi p ∈ W₁ := by
    have h2 : collar H i ai bi p = _ := congrArg Prod.snd hp_eq
    rwa [h2]
  have hbp₂ : collar H i ai bi p ∈ W₂ := by
    have h := hU₀_sub hcp
    simpa only [mem_preimage, he_left p] using h
  exact Set.disjoint_left.mp hW_disj hbp₁ hbp₂

/-- **General Hausdorff theorem for `BarAttachment.Space`** from `HasClosedTruncations` and
`IsClosedRays`. -/
theorem t2Space_of_closedTruncations {M : Type} [TopologicalSpace M] [T2Space M]
    (S : SeamPair M) (hS : S.HasClosedTruncations)
    (H : KnotBarPiece) (hH : H.space.IsClosedRays) (a b : Fin 2 → ℤ) :
    T2Space (Space S H a b) := by
  have hc₀ : IsOpenEmbedding (fun p : Domain ↦ S.chart (.inl p)) :=
    S.isOpenEmbedding.comp IsOpenEmbedding.inl
  have hc₁ : IsOpenEmbedding (fun p : Domain ↦ S.chart (.inr p)) :=
    S.isOpenEmbedding.comp IsOpenEmbedding.inr
  have h0 := isClosed_range_collar_joint hc₀ hS.1 H hH 0 (a 0) (b 0)
  have h1 := isClosed_range_collar_joint hc₁ hS.2 H hH 1 (a 1) (b 1)
  exact OpenGlue.t2Space ((BarAttachment.graph_eq_union S H a b).symm ▸ h0.union h1)

/-! ### Closedness of stationary coordinate subsets in `OSpace` -/

/-- A subset `K` of a stationary `OSpace` chart target whose image avoids `fillBlock` and whose
trace on `blockA` and `blockB` is closed maps to a closed subset of `OSpace`. -/
theorem isClosed_stationary_subset_in_OSpace
    (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hfix : ∀ w f, (f, w) ∈ U → pw (-1) w f = f)
    (K : Set (ℂ × ℂ))
    (hK_sub : K ⊆ (stationaryRegionOSpaceChart U hfix).target)
    (hK_fill : ∀ r : fillBlock, (r : ℂ × ℂ).1 ≠ 0 → fillInv r ∉ K)
    (hK_A : IsClosed {x : blockA | (x : ℂ × ℂ) ∈ K})
    (hK_B : IsClosed {y : blockB | (y : ℂ × ℂ) ∈ K}) :
    IsClosed ((stationaryRegionOSpaceChart U hfix).symm '' K) := by
  let S : Set OSpace := (stationaryRegionOSpaceChart U hfix).symm '' K
  refine (OpenGlue.isQuotientMap_mk (e := fillGlue)).isClosed_preimage.mp
    (isClosed_sum_iff.mpr ?_)
  have hinr : (Sum.inr ⁻¹' (OpenGlue.mk fillGlue ⁻¹' S) : Set fillBlock) = ∅ := by
    ext r
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    rintro ⟨q, hqK, heq⟩
    have heq' : OpenGlue.inl fillGlue ((stationaryRegionChart U hfix).symm q) =
        OpenGlue.inr fillGlue r := heq
    obtain ⟨hs, hfg⟩ := OpenGlue.inl_eq_inr_iff.mp heq'
    have hα : (r : ℂ × ℂ).1 ≠ 0 := (fillGlue_target_iff r).mp (hfg ▸ fillGlue.map_source hs)
    have hsymm : fillGlue.symm r = (stationaryRegionChart U hfix).symm q := by
      rw [← hfg, fillGlue.left_inv hs]
    have h7_eq : (stationaryRegionOSpaceChart seamSevenRegion seamSevenRegion_fixed).symm
        (fillInv r) = (stationaryRegionOSpaceChart U hfix).symm q :=
      congrArg (OpenGlue.inl fillGlue) ((fillGlue_symm_eq_seamSeven r hα).symm.trans hsymm)
    have hr_tgt : fillInv r ∈
        (stationaryRegionOSpaceChart seamSevenRegion seamSevenRegion_fixed).target := by
      rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target]
      exact ⟨fillInv_notMem_punctures r hα, fillInv_mem_seamSevenRegion r hα,
        baseEndAnnulus_one_avoids (fillInv_mem_C r hα)⟩
    have hrq := stationaryRegionOSpaceChart_symm_inj _ _ _ _ hr_tgt (hK_sub hqK) h7_eq
    exact hK_fill r hα (hrq ▸ hqK)
  refine ⟨?_, hinr ▸ isClosed_empty⟩
  let T : Set BundleSpace := (stationaryRegionChart U hfix).symm '' K
  have hinl : (Sum.inl ⁻¹' (OpenGlue.mk fillGlue ⁻¹' S) : Set BundleSpace) = T := by
    ext b
    simp only [mem_preimage, S, T, mem_image]
    constructor
    · rintro ⟨q, hqK, heq⟩
      exact ⟨q, hqK, OpenGlue.inl_injective heq⟩
    · rintro ⟨q, hqK, rfl⟩
      exact ⟨q, hqK, rfl⟩
  rw [hinl]
  refine (OpenGlue.isQuotientMap_mk (e := bundleGlue)).isClosed_preimage.mp
    (isClosed_sum_iff.mpr ?_)
  have hTA : (Sum.inl ⁻¹' (OpenGlue.mk bundleGlue ⁻¹' T) : Set blockA) =
      {x : blockA | (x : ℂ × ℂ) ∈ K} := by
    ext x
    simp only [mem_preimage, T, mem_ofPred_eq]
    constructor
    · rintro ⟨q, hqK, heq⟩
      have hq := hK_sub hqK
      rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at hq
      rcases (Set.ext_iff.mp baseA_union_baseB q.2).mpr hq.2.2 with hb | hb
      · rw [stationaryRegionChart_symm_of_mem_baseA U hfix q hq.1 hb hq.2.1] at heq
        have hxq : (⟨q, hq.1, hb⟩ : blockA) = x := OpenGlue.inl_injective heq
        exact (congrArg Subtype.val hxq) ▸ hqK
      · rw [stationaryRegionChart_symm_of_mem_baseB U hfix q hq.1 hb hq.2.1] at heq
        obtain ⟨hxs, hbg⟩ := OpenGlue.inr_eq_inl_iff.mp heq
        have hbval : (pw (-1) (x : ℂ × ℂ).2 (x : ℂ × ℂ).1, (x : ℂ × ℂ).2) = q :=
          (bundleGlue_apply hxs).symm.trans (congrArg Subtype.val hbg)
        have hw : (x : ℂ × ℂ).2 = q.2 := by simpa using congrArg Prod.snd hbval
        have hf : pw (-1) q.2 (x : ℂ × ℂ).1 = q.1 := by
          simpa only [hw] using congrArg Prod.fst hbval
        have hf_eq : (x : ℂ × ℂ).1 = q.1 := by
          have h1 := congrArg (pw 1 q.2) hf
          have h2 : pw 1 q.2 (pw (-1) q.2 (x : ℂ × ℂ).1) = (x : ℂ × ℂ).1 := by
            simpa using pw_neg_pw (-1) q.2 (x : ℂ × ℂ).1
          have h3 : pw 1 q.2 q.1 = q.1 := by
            have h4 := congrArg (pw 1 q.2) (hfix q.2 q.1 hq.2.1)
            have h5 : pw 1 q.2 (pw (-1) q.2 q.1) = q.1 := by
              simpa using pw_neg_pw (-1) q.2 q.1
            exact h4.symm.trans h5
          exact h2.symm.trans (h1.trans h3)
        have hxq : (x : ℂ × ℂ) = q := Prod.ext hf_eq hw
        exact hxq ▸ hqK
    · intro hxK
      have hq := hK_sub hxK
      rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at hq
      exact ⟨(x : ℂ × ℂ), hxK,
        stationaryRegionChart_symm_of_mem_baseA U hfix x x.property.1 x.property.2 hq.2.1⟩
  have hTB : (Sum.inr ⁻¹' (OpenGlue.mk bundleGlue ⁻¹' T) : Set blockB) =
      {y : blockB | (y : ℂ × ℂ) ∈ K} := by
    ext y
    simp only [mem_preimage, T, mem_ofPred_eq]
    constructor
    · rintro ⟨q, hqK, heq⟩
      have hq := hK_sub hqK
      rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at hq
      rcases (Set.ext_iff.mp baseA_union_baseB q.2).mpr hq.2.2 with hb | hb
      · rw [stationaryRegionChart_symm_of_mem_baseA U hfix q hq.1 hb hq.2.1] at heq
        obtain ⟨hqs, hbg⟩ := OpenGlue.inl_eq_inr_iff.mp heq
        have hbval : (pw (-1) q.2 q.1, q.2) = (y : ℂ × ℂ) :=
          (bundleGlue_apply hqs).symm.trans (congrArg Subtype.val hbg)
        rw [hfix q.2 q.1 hq.2.1] at hbval
        exact hbval ▸ hqK
      · rw [stationaryRegionChart_symm_of_mem_baseB U hfix q hq.1 hb hq.2.1] at heq
        have hyq : (⟨q, hq.1, hb⟩ : blockB) = y := OpenGlue.inr_injective heq
        exact (congrArg Subtype.val hyq) ▸ hqK
    · intro hyK
      have hq := hK_sub hyK
      rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at hq
      exact ⟨(y : ℂ × ℂ), hyK,
        stationaryRegionChart_symm_of_mem_baseB U hfix y y.property.1 y.property.2 hq.2.1⟩
  exact ⟨hTA ▸ hK_A, hTB ▸ hK_B⟩

/-! ### Closed truncations for all four stationary seam collars in `OSpace` -/

/-- Continuous extension of `pantsTaper ∘ outerFiberInv` by `0` on `{‖f‖ ≤ 2}`. -/
noncomputable def extOuterTaper (f : ℂ) : ℝ :=
  if 2 < ‖f‖ then pantsTaper (outerFiberInv f) else 0

theorem extOuterTaper_nonneg (f : ℂ) : 0 ≤ extOuterTaper f := by
  dsimp only [extOuterTaper]
  split_ifs
  · exact pantsTaper_nonneg _
  · exact le_rfl

theorem extOuterTaper_le_sq (f : ℂ) : extOuterTaper f ≤ (‖f‖ - 2) ^ 2 := by
  dsimp only [extOuterTaper]
  split_ifs with hf
  · simpa only [norm_outerFiberInv hf] using pantsTaper_le_norm_sq (outerFiberInv f)
  · exact sq_nonneg _

theorem continuous_extOuterTaper : Continuous extOuterTaper := by
  rw [continuous_iff_continuousAt]
  intro f₀
  have hopen_gt : IsOpen {f : ℂ | (2 : ℝ) < ‖f‖} :=
    isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (2 : ℝ)) continuous_norm
  have hopen_lt : IsOpen {f : ℂ | ‖f‖ < (2 : ℝ)} :=
    isOpen_lt continuous_norm (continuous_const : Continuous fun _ : ℂ ↦ (2 : ℝ))
  rcases lt_trichotomy 2 ‖f₀‖ with hgt | heq | hlt
  · have hinv : ContinuousAt outerFiberInv f₀ :=
      contDiffOn_outerFiberInv.continuousOn.continuousAt (hopen_gt.mem_nhds hgt)
    exact (contDiff_pantsTaper.continuous.continuousAt.comp hinv).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen_gt.mem_nhds hgt) fun f hf ↦ by
        have hf' : 2 < ‖f‖ := hf
        simp [extOuterTaper, hf'])
  · have hf₀_val : extOuterTaper f₀ = 0 := by simp [extOuterTaper, ← heq]
    rw [ContinuousAt, hf₀_val]
    have hupper : Filter.Tendsto (fun f : ℂ ↦ (‖f‖ - 2) ^ 2) (𝓝 f₀) (𝓝 0) := by
      have hc : Continuous (fun f : ℂ ↦ (‖f‖ - (2 : ℝ)) ^ 2) :=
        (continuous_norm.sub (continuous_const : Continuous fun _ : ℂ ↦ (2 : ℝ))).pow 2
      have h0 : (‖f₀‖ - (2 : ℝ)) ^ 2 = 0 := by rw [← heq]; ring
      simpa only [h0] using hc.tendsto f₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      extOuterTaper_nonneg extOuterTaper_le_sq
  · exact (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (0 : ℝ)) f₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen_lt.mem_nhds hlt) fun f hf ↦ by
        have hf' : ¬ 2 < ‖f‖ := not_lt.mpr (le_of_lt hf)
        change extOuterTaper f = 0
        simp [extOuterTaper, hf'])

theorem block_punctures_pants {B : TopologicalSpace.Opens (ℂ × ℂ)}
    (hB : ∀ x : B, (x : ℂ × ℂ).1 ∉ punctures ∧ (x : ℂ × ℂ).2 ∈ PantsShear.pants) (x : B) :
    (x : ℂ × ℂ).1 ∉ punctures ∧ (x : ℂ × ℂ).2 ∈ PantsShear.pants ∧
    0 < ‖(x : ℂ × ℂ).1 - 3‖ ∧ 0 < ‖(x : ℂ × ℂ).2‖ ∧ 0 < ‖(x : ℂ × ℂ).2 - 1‖ := by
  obtain ⟨hp, hz⟩ := hB x
  have h3 : (x : ℂ × ℂ).1 ≠ 3 := fun h ↦ hp (.inr (.inr h))
  exact ⟨hp, hz, norm_pos_iff.mpr (sub_ne_zero.mpr h3), norm_pos_iff.mpr hz.1,
    norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)⟩

theorem blockA_props (x : blockA) :
    (x : ℂ × ℂ).1 ∉ punctures ∧ (x : ℂ × ℂ).2 ∈ PantsShear.pants :=
  ⟨x.property.1, (Set.ext_iff.mp baseA_union_baseB (x : ℂ × ℂ).2).mp (.inl x.property.2)⟩

theorem blockB_props (y : blockB) :
    (y : ℂ × ℂ).1 ∉ punctures ∧ (y : ℂ × ℂ).2 ∈ PantsShear.pants :=
  ⟨y.property.1, (Set.ext_iff.mp baseA_union_baseB (y : ℂ × ℂ).2).mp (.inr y.property.2)⟩

/-- Truncated coordinate set for seam `1`. -/
def seamOneTrunc (R : ℝ) : Set (ℂ × ℂ) :=
  {q | q.2 ∈ PantsShear.pants ∧ 0 < ‖q.1 - 3‖ ∧
    ‖q.1 - 3‖ ≤ (1 / 16 : ℝ) * unitSigmoid R * pantsTaper q.2}

theorem seamOneCoord_image_trunc (R : ℝ) :
    seamOneCoord '' {p : Domain | p.2.2 ≤ R} = seamOneTrunc R := by
  ext q
  simp only [mem_image, mem_ofPred_eq, seamOneTrunc]
  constructor
  · rintro ⟨p, hpR, rfl⟩
    have hr0 := fiberSeamRadius_pos p.2.1.property p.2.2
    have hnorm : ‖(seamOneCoord p).1 - 3‖ = fiberSeamRadius p.2.1 p.2.2 := by
      simp [seamOneCoord, Real.norm_of_nonneg hr0.le]
    have hmono : unitSigmoid p.2.2 ≤ unitSigmoid R := unitSigmoid_strictMono.monotone hpR
    refine ⟨p.2.1.property, hnorm ▸ hr0, ?_⟩
    rw [hnorm]
    dsimp only [seamOneCoord, fiberSeamRadius]
    nlinarith [pantsTaper_nonneg p.2.1]
  · rintro ⟨hq2, h0, hle⟩
    have htp0 := pantsTaper_pos hq2
    set t := 16 * ‖q.1 - 3‖ / pantsTaper q.2
    have ht0 : 0 < t := div_pos (by linarith) htp0
    have htR : t ≤ unitSigmoid R := by
      dsimp only [t]
      rw [div_le_iff₀ htp0]
      linarith
    have ht1 : t < 1 := lt_of_le_of_lt htR (unitSigmoid_lt_one R)
    let p : Domain := (PantsShear.circlePhase (q.1 - 3) (norm_pos_iff.mp h0),
      (⟨q.2, hq2⟩, unitLogit t))
    have hpR : p.2.2 ≤ R :=
      unitSigmoid_strictMono.le_iff_le.mp (by dsimp [p]; rwa [unitSigmoid_unitLogit ht0 ht1])
    refine ⟨p, hpR, ?_⟩
    have hrad : fiberSeamRadius q.2 (unitLogit t) = ‖q.1 - 3‖ := by
      dsimp only [fiberSeamRadius]
      rw [unitSigmoid_unitLogit ht0 ht1]
      dsimp only [t]
      field_simp [htp0.ne']
    ext
    · change 3 + (fiberSeamRadius q.2 (unitLogit t) : ℂ) * PantsShear.phase (q.1 - 3) = q.1
      rw [hrad, PantsShear.phase, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h0.ne')]
      ring
    · rfl

theorem seamOneCollar_closed_trunc (R : ℝ) :
    IsClosed (seamOneCollar '' {p : Domain | p.2.2 ≤ R}) := by
  have himg : seamOneCollar '' {p : Domain | p.2.2 ≤ R} =
      (stationaryRegionOSpaceChart (stationaryFiberRegion seamOneFiber)
        (fun w f h ↦ seamOneFiber_fixed w f h)).symm '' seamOneTrunc R := by
    rw [← seamOneCoord_image_trunc R, ← Set.image_comp]
    refine Set.image_congr fun p _ ↦ ?_
    exact seamOneChart_symm_eq_region (seamOneCoord p) (seamOneCoord_mem p)
  rw [himg]
  have hsub_one : seamOneTrunc R ⊆ seamOneImage := fun q ⟨hq2, h0, hle⟩ ↦
    ⟨hq2, h0, lt_of_le_of_lt hle (by nlinarith [unitSigmoid_lt_one R, pantsTaper_pos hq2])⟩
  refine isClosed_stationary_subset_in_OSpace _ _ (seamOneTrunc R)
    (fun q hq ↦ mem_region_target_one (hsub_one hq)) ?_ ?_ ?_
  · intro r hα hmem
    have h1 := (fillInv_near_q r hα).1
    have h3 : ‖(fillInv r).1 - 3‖ < 1 / 16 :=
      lt_trans (hsub_one hmem).2.2 (by nlinarith [pantsTaper_lt_one (fillInv r).2])
    have htri : (2 : ℝ) ≤ ‖(fillInv r).1 - 1‖ + ‖(fillInv r).1 - 3‖ := by
      calc (2 : ℝ) = ‖((fillInv r).1 - 1) - ((fillInv r).1 - 3)‖ := by
            have heq : ((fillInv r).1 - 1) - ((fillInv r).1 - 3) = 2 := by ring
            rw [heq]; norm_num
        _ ≤ ‖(fillInv r).1 - 1‖ + ‖(fillInv r).1 - 3‖ := norm_sub_le _ _
    linarith
  · have heq : {x : blockA | (x : ℂ × ℂ) ∈ seamOneTrunc R} =
        {x : blockA | ‖(x : ℂ × ℂ).1 - 3‖ ≤
          (1 / 16 : ℝ) * unitSigmoid R * pantsTaper (x : ℂ × ℂ).2} := by
      ext x
      have hx := block_punctures_pants blockA_props x
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx.2.1, hx.2.2.1, h⟩⟩
    rw [heq]
    exact isClosed_le
      (continuous_norm.comp ((continuous_fst.comp continuous_subtypeVal).sub continuous_const))
      (continuous_const.mul (contDiff_pantsTaper.continuous.comp
        (continuous_snd.comp continuous_subtypeVal)))
  · have heq : {y : blockB | (y : ℂ × ℂ) ∈ seamOneTrunc R} =
        {y : blockB | ‖(y : ℂ × ℂ).1 - 3‖ ≤
          (1 / 16 : ℝ) * unitSigmoid R * pantsTaper (y : ℂ × ℂ).2} := by
      ext y
      have hy := block_punctures_pants blockB_props y
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hy.2.1, hy.2.2.1, h⟩⟩
    rw [heq]
    exact isClosed_le
      (continuous_norm.comp ((continuous_fst.comp continuous_subtypeVal).sub continuous_const))
      (continuous_const.mul (contDiff_pantsTaper.continuous.comp
        (continuous_snd.comp continuous_subtypeVal)))

/-- Truncated coordinate set for seam `2`. -/
def seamTwoTrunc (R : ℝ) : Set (ℂ × ℂ) :=
  {q | q.2 ∈ PantsShear.pants ∧ 16 / unitSigmoid R ≤ pantsTaper q.2 * ‖q.1‖}

theorem seamTwoTrunc_subset (R : ℝ) : seamTwoTrunc R ⊆ seamTwoImage := by
  intro q ⟨hq2, hle⟩
  refine ⟨hq2, lt_of_lt_of_le ?_ hle⟩
  rw [lt_div_iff₀ (unitSigmoid_pos R)]
  nlinarith [unitSigmoid_lt_one R]

theorem seamTwoCollar_closed_trunc (R : ℝ) :
    IsClosed (seamTwoCollar '' {p : Domain | p.2.2 ≤ R}) := by
  have himg_coord : seamTwoCoord '' {p : Domain | p.2.2 ≤ R} = seamTwoTrunc R := by
    have h1 := congrArg (seamOneToTwo '' ·) (seamOneCoord_image_trunc R)
    rw [← Set.image_comp] at h1
    have hcomp : seamOneToTwo ∘ seamOneCoord = seamTwoCoord :=
      funext fun p ↦ (seamTwoCoord_eq_comp p).symm
    rw [hcomp] at h1
    rw [h1]
    ext q
    simp only [mem_image, seamOneTrunc, seamTwoTrunc, mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx2, hx0, hxle⟩, rfl⟩
      dsimp only [seamOneToTwo]
      rw [norm_inv]
      refine ⟨hx2, ?_⟩
      rw [div_le_iff₀ (unitSigmoid_pos R)]
      have hmul := mul_le_mul_of_nonneg_right hxle (inv_nonneg.mpr hx0.le)
      rw [mul_inv_cancel₀ hx0.ne'] at hmul
      nlinarith
    · rintro ⟨hq2, hle⟩
      have hn16 : 16 < ‖q.1‖ := seamTwoImage_norm_gt (seamTwoTrunc_subset R ⟨hq2, hle⟩)
      have hn0 : 0 < ‖q.1‖ := lt_trans (by norm_num) hn16
      have hq1_ne : q.1 ≠ 0 := norm_pos_iff.mp hn0
      refine ⟨seamTwoToOne q, ⟨hq2, ?_, ?_⟩, by dsimp [seamOneToTwo, seamTwoToOne]; simp⟩
      · simpa [seamTwoToOne] using hq1_ne
      · dsimp only [seamTwoToOne]
        rw [add_sub_cancel_left, norm_inv, inv_le_iff_one_le_mul₀ hn0]
        rw [div_le_iff₀ (unitSigmoid_pos R)] at hle
        nlinarith
  have himg : seamTwoCollar '' {p : Domain | p.2.2 ≤ R} =
      (stationaryRegionOSpaceChart (stationaryFiberRegion seamTwoFiber)
        (fun w f h ↦ seamTwoFiber_fixed w f h)).symm '' seamTwoTrunc R := by
    rw [← himg_coord, ← Set.image_comp]
    refine Set.image_congr fun p _ ↦ ?_
    change seamTwoChart.symm (seamTwoParam p) = _
    rw [seamTwoParam_apply]
    exact seamTwoChart_symm_eq_region (seamTwoCoord p) (seamTwoCoord_mem p)
  rw [himg]
  refine isClosed_stationary_subset_in_OSpace _ _ (seamTwoTrunc R)
    (fun q hq ↦ mem_region_target_two (seamTwoTrunc_subset R hq)) ?_ ?_ ?_
  · intro r hα hmem
    have h1 := (fillInv_near_q r hα).1
    have hn16 : 16 < ‖(fillInv r).1‖ := seamTwoImage_norm_gt (seamTwoTrunc_subset R hmem)
    have htri : ‖(fillInv r).1‖ ≤ ‖(fillInv r).1 - 1‖ + 1 := by
      calc ‖(fillInv r).1‖ = ‖((fillInv r).1 - 1) + 1‖ := congrArg norm (by ring)
        _ ≤ ‖(fillInv r).1 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖(fillInv r).1 - 1‖ + 1 := by norm_num
    linarith
  · have heq : {x : blockA | (x : ℂ × ℂ) ∈ seamTwoTrunc R} =
        {x : blockA | 16 / unitSigmoid R ≤
          pantsTaper (x : ℂ × ℂ).2 * ‖(x : ℂ × ℂ).1‖} := by
      ext x; simp [seamTwoTrunc, (blockA_props x).2]
    rw [heq]
    exact isClosed_le continuous_const
      ((contDiff_pantsTaper.continuous.comp (continuous_snd.comp continuous_subtypeVal)).mul
        (continuous_norm.comp (continuous_fst.comp continuous_subtypeVal)))
  · have heq : {y : blockB | (y : ℂ × ℂ) ∈ seamTwoTrunc R} =
        {y : blockB | 16 / unitSigmoid R ≤
          pantsTaper (y : ℂ × ℂ).2 * ‖(y : ℂ × ℂ).1‖} := by
      ext y; simp [seamTwoTrunc, (blockB_props y).2]
    rw [heq]
    exact isClosed_le continuous_const
      ((contDiff_pantsTaper.continuous.comp (continuous_snd.comp continuous_subtypeVal)).mul
        (continuous_norm.comp (continuous_fst.comp continuous_subtypeVal)))

/-- Truncated coordinate set for seam `4`. -/
def seamFourTrunc (R : ℝ) : Set (ℂ × ℂ) :=
  {q | q.1 ∉ punctures ∧ 2 < ‖q.1‖ ∧ 0 < ‖q.2‖ ∧
    ‖q.2‖ ≤ (1 / 64 : ℝ) * unitSigmoid R * pantsTaper (outerFiberInv q.1)}

theorem seamFourTrunc_subset (R : ℝ) : seamFourTrunc R ⊆ seamFourImage := by
  intro q ⟨hp, hgt, hw0, hle⟩
  refine ⟨hp, hgt, hw0, lt_of_le_of_lt hle ?_⟩
  have htp := pantsTaper_pos (outerFiberInv_mem hp hgt)
  nlinarith [unitSigmoid_lt_one R]

theorem seamFourCoord_image_trunc (R : ℝ) :
    seamFourCoord '' {p : Domain | p.2.2 ≤ R} = seamFourTrunc R := by
  have h1 := congrArg (seamOneToFour '' ·) (seamOneCoord_image_trunc R)
  rw [← Set.image_comp] at h1
  have hcomp : seamOneToFour ∘ seamOneCoord = seamFourCoord :=
    funext fun p ↦ (seamFourCoord_eq_comp p).symm
  rw [hcomp] at h1
  rw [h1]
  ext q
  simp only [mem_image, seamOneTrunc, seamFourTrunc, mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx2, hx0, hxle⟩, rfl⟩
    obtain ⟨hp, hgt⟩ := outerFiberMap_mem hx2
    have hnorm : ‖((1 / 4 : ℝ) : ℂ) * (x.1 - 3)‖ = (1 / 4 : ℝ) * ‖x.1 - 3‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    refine ⟨hp, hgt, ?_, ?_⟩
    · dsimp only [seamOneToFour]; rw [hnorm]; linarith
    · dsimp only [seamOneToFour]
      rw [hnorm, outerFiberInv_map hx2.1]
      linarith
  · rintro ⟨hp, hgt, hw0, hle⟩
    have hnorm : ‖(3 + (4 : ℂ) * q.2) - 3‖ = 4 * ‖q.2‖ := by
      rw [add_sub_cancel_left, norm_mul]; norm_num
    refine ⟨seamFourToOne q, ⟨outerFiberInv_mem hp hgt, ?_, ?_⟩,
      Prod.ext (outerFiberMap_inv hgt) (by dsimp [seamOneToFour, seamFourToOne]; push_cast; ring)⟩
    · dsimp only [seamFourToOne]; rw [hnorm]; linarith
    · dsimp only [seamFourToOne]; rw [hnorm]; linarith

theorem seamFourCollar_closed_trunc (R : ℝ) :
    IsClosed (seamFourCollar '' {p : Domain | p.2.2 ≤ R}) := by
  have himg : seamFourCollar '' {p : Domain | p.2.2 ≤ R} =
      seamFourChart.symm '' seamFourTrunc R := by
    rw [← seamFourCoord_image_trunc R, ← Set.image_comp]
    exact Set.image_congr fun p _ ↦ congrArg seamFourChart.symm (seamFourParam_apply p)
  rw [himg]
  refine isClosed_stationary_subset_in_OSpace _ _ (seamFourTrunc R)
    (fun q hq ↦ seamFourImage_subset_target (seamFourTrunc_subset R hq)) ?_ ?_ ?_
  · intro r hα hmem
    have hC := fillInv_mem_C r hα
    have ht := seamFourImage_subset_target (seamFourTrunc_subset R hmem)
    rw [seamFourChart_target] at ht
    linarith [baseEndAnnulus_zero_re ht.2, baseEndAnnulus_one_re hC]
  · have heq : {x : blockA | (x : ℂ × ℂ) ∈ seamFourTrunc R} =
        {x : blockA | ‖(x : ℂ × ℂ).2‖ ≤
          (1 / 64 : ℝ) * unitSigmoid R * extOuterTaper (x : ℂ × ℂ).1} := by
      ext x
      have hx := block_punctures_pants blockA_props x
      simp only [seamFourTrunc, mem_ofPred_eq, extOuterTaper]
      split_ifs with hgt
      · exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hx.1, hgt, hx.2.2.2.1, h⟩⟩
      · exact ⟨fun h ↦ (hgt h.2.1).elim, fun h ↦ (by linarith [hx.2.2.2.1] : False).elim⟩
    rw [heq]
    exact isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_subtypeVal))
      (continuous_const.mul (continuous_extOuterTaper.comp
        (continuous_fst.comp continuous_subtypeVal)))
  · have heq : {y : blockB | (y : ℂ × ℂ) ∈ seamFourTrunc R} =
        {y : blockB | ‖(y : ℂ × ℂ).2‖ ≤
          (1 / 64 : ℝ) * unitSigmoid R * extOuterTaper (y : ℂ × ℂ).1} := by
      ext y
      have hy := block_punctures_pants blockB_props y
      simp only [seamFourTrunc, mem_ofPred_eq, extOuterTaper]
      split_ifs with hgt
      · exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hy.1, hgt, hy.2.2.2.1, h⟩⟩
      · exact ⟨fun h ↦ (hgt h.2.1).elim, fun h ↦ (by linarith [hy.2.2.2.1] : False).elim⟩
    rw [heq]
    exact isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_subtypeVal))
      (continuous_const.mul (continuous_extOuterTaper.comp
        (continuous_fst.comp continuous_subtypeVal)))

/-- Truncated coordinate set for seam `5`. -/
def seamFiveTrunc (R : ℝ) : Set (ℂ × ℂ) :=
  {q | q.1 ∉ punctures ∧ 2 < ‖q.1 - 2‖ ∧ 0 < ‖q.2 - 1‖ ∧
    ‖q.2 - 1‖ ≤ (1 / 64 : ℝ) * unitSigmoid R * pantsTaper (seamFiveFiberInv q.1)}

theorem seamFiveTrunc_subset (R : ℝ) : seamFiveTrunc R ⊆ seamFiveImage := by
  intro q ⟨hp, hgt, hw0, hle⟩
  refine ⟨hp, hgt, hw0, lt_of_le_of_lt hle ?_⟩
  have htp := pantsTaper_pos (seamFiveFiberInv_mem hp hgt)
  nlinarith [unitSigmoid_lt_one R]

theorem seamFiveCollar_closed_trunc (R : ℝ) :
    IsClosed (seamFiveCollar '' {p : Domain | p.2.2 ≤ R}) := by
  have himg_coord : seamFiveCoord '' {p : Domain | p.2.2 ≤ R} = seamFiveTrunc R := by
    have h1 := congrArg (seamFourToFive '' ·) (seamFourCoord_image_trunc R)
    rw [← Set.image_comp] at h1
    have hcomp : seamFourToFive ∘ seamFourCoord = seamFiveCoord := funext fun _ ↦ rfl
    rw [hcomp] at h1
    rw [h1]
    ext q
    simp only [mem_image, seamFourTrunc, seamFiveTrunc, mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hxp, hxgt, hxw0, hxle⟩, rfl⟩
      dsimp only [seamFourToFive]
      have hp' : (2 - x.1) ∉ punctures := by
        simp only [punctures, mem_insert_iff, mem_singleton_iff] at hxp ⊢
        rintro (h | h | h)
        · exact hxp (.inr (.inr (by linear_combination -h)))
        · exact hxp (.inr (.inl (by linear_combination -h)))
        · exact hxp (.inl (by linear_combination -h))
      refine ⟨hp', by simpa only [sub_sub_cancel_left, norm_neg] using hxgt,
        by simpa only [add_sub_cancel_left] using hxw0, ?_⟩
      simpa only [add_sub_cancel_left, seamFiveFiberInv, sub_sub_cancel] using hxle
    · rintro ⟨hp, hgt, hw0, hle⟩
      have hp' : (2 - q.1) ∉ punctures := by
        simp only [punctures, mem_insert_iff, mem_singleton_iff] at hp ⊢
        rintro (h | h | h)
        · exact hp (.inr (.inr (by linear_combination -h)))
        · exact hp (.inr (.inl (by linear_combination -h)))
        · exact hp (.inl (by linear_combination -h))
      refine ⟨seamFiveToFour q, ⟨hp', by simpa [seamFiveToFour, norm_sub_rev] using hgt,
        hw0, hle⟩, Prod.ext (by dsimp [seamFourToFive, seamFiveToFour]; ring)
        (by dsimp [seamFourToFive, seamFiveToFour]; ring)⟩
  have himg : seamFiveCollar '' {p : Domain | p.2.2 ≤ R} =
      seamFiveChart.symm '' seamFiveTrunc R := by
    rw [← himg_coord, ← Set.image_comp]
    exact Set.image_congr fun p _ ↦ congrArg seamFiveChart.symm (seamFiveParam_apply p)
  rw [himg]
  refine isClosed_stationary_subset_in_OSpace _ _ (seamFiveTrunc R)
    (fun q hq ↦ seamFiveImage_subset_target (seamFiveTrunc_subset R hq)) ?_ ?_ ?_
  · intro r hα hmem
    have hlt : ‖(fillInv r).1 - 2‖ < 3 / 2 := near_q_inner (fillInv_near_q r hα).1
    linarith [hmem.2.1]
  · have heq : {x : blockA | (x : ℂ × ℂ) ∈ seamFiveTrunc R} =
        {x : blockA | ‖(x : ℂ × ℂ).2 - 1‖ ≤
          (1 / 64 : ℝ) * unitSigmoid R * extOuterTaper (2 - (x : ℂ × ℂ).1)} := by
      ext x
      have hx := block_punctures_pants blockA_props x
      simp only [seamFiveTrunc, mem_ofPred_eq, extOuterTaper, seamFiveFiberInv,
        norm_sub_rev (2 : ℂ) (x : ℂ × ℂ).1]
      split_ifs with hgt
      · exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hx.1, hgt, hx.2.2.2.2, h⟩⟩
      · exact ⟨fun h ↦ (hgt h.2.1).elim, fun h ↦ (by linarith [hx.2.2.2.2] : False).elim⟩
    rw [heq]
    exact isClosed_le
      (continuous_norm.comp ((continuous_snd.comp continuous_subtypeVal).sub continuous_const))
      (continuous_const.mul (continuous_extOuterTaper.comp
        (continuous_const.sub (continuous_fst.comp continuous_subtypeVal))))
  · have heq : {y : blockB | (y : ℂ × ℂ) ∈ seamFiveTrunc R} =
        {y : blockB | ‖(y : ℂ × ℂ).2 - 1‖ ≤
          (1 / 64 : ℝ) * unitSigmoid R * extOuterTaper (2 - (y : ℂ × ℂ).1)} := by
      ext y
      have hy := block_punctures_pants blockB_props y
      simp only [seamFiveTrunc, mem_ofPred_eq, extOuterTaper, seamFiveFiberInv,
        norm_sub_rev (2 : ℂ) (y : ℂ × ℂ).1]
      split_ifs with hgt
      · exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hy.1, hgt, hy.2.2.2.2, h⟩⟩
      · exact ⟨fun h ↦ (hgt h.2.1).elim, fun h ↦ (by linarith [hy.2.2.2.2] : False).elim⟩
    rw [heq]
    exact isClosed_le
      (continuous_norm.comp ((continuous_snd.comp continuous_subtypeVal).sub continuous_const))
      (continuous_const.mul (continuous_extOuterTaper.comp
        (continuous_const.sub (continuous_fst.comp continuous_subtypeVal))))

theorem barTwelveSeamPair_hasClosedTruncations :
    barTwelveSeamPair.HasClosedTruncations :=
  ⟨seamOneCollar_closed_trunc, seamTwoCollar_closed_trunc⟩

theorem barFortyFiveSeamPair_hasClosedTruncations :
    barFortyFiveSeamPair.HasClosedTruncations :=
  ⟨fun R ↦ by
    change IsClosed (barFortyFiveFirstCollar '' {p : Domain | p.2.2 ≤ R})
    have h : barFortyFiveFirstCollar '' {p : Domain | p.2.2 ≤ R} =
        seamFourCollar '' {p : Domain | p.2.2 ≤ R} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨barFortyFiveReverse p, hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨barFortyFiveReverse p, hp,
          congrArg seamFourCollar (barFortyFiveReverse_involutive p)⟩
    rw [h]
    exact seamFourCollar_closed_trunc R, seamFiveCollar_closed_trunc⟩

/-! ### Lifting disjoint `SeamPair`s across handle-bar attachments -/

namespace BarAttachment.SeamPair

/-- Core inclusion `M → Space S₁ H₁ a₁ b₁` as an `OpenPartialHomeomorph` with full source. -/
noncomputable def coreInclHomeo {M : Type} [TopologicalSpace M]
    (S₁ : SeamPair M) (H₁ : KnotBarPiece) (a₁ b₁ : Fin 2 → ℤ) :
    OpenPartialHomeomorph M (Space S₁ H₁ a₁ b₁) :=
  letI : Nonempty M := ⟨S₁.chart (.inl markingParameter)⟩
  (isOpenEmbedding_core S₁ H₁ a₁ b₁).toOpenPartialHomeomorph
    (OpenGlue.inl (attachment S₁ H₁ a₁ b₁))

/-- Lift a seam pair `S` into `Space S₁ H₁ a₁ b₁` through the core inclusion `OpenGlue.inl`. -/
noncomputable def liftToAttachment {M : Type} [TopologicalSpace M]
    (S S₁ : SeamPair M) (H₁ : KnotBarPiece) (a₁ b₁ : Fin 2 → ℤ) :
    SeamPair (Space S₁ H₁ a₁ b₁) where
  chart := S.chart.trans (coreInclHomeo S₁ H₁ a₁ b₁)
  source := by
    rw [OpenPartialHomeomorph.trans_source, S.source]
    exact eq_univ_of_forall fun _ ↦ ⟨trivial, trivial⟩

theorem liftToAttachment_hasClosedTruncations {M : Type} [TopologicalSpace M]
    (S S₁ : SeamPair M) (hdisj : Disjoint (range S₁.chart) (range S.chart))
    (hS : S.HasClosedTruncations)
    (H₁ : KnotBarPiece) (a₁ b₁ : Fin 2 → ℤ) :
    (S.liftToAttachment S₁ H₁ a₁ b₁).HasClosedTruncations := by
  let e₁ := attachment S₁ H₁ a₁ b₁
  have haux : ∀ (i : Domain → Parameters),
      (∀ R : ℝ, IsClosed ((S.chart ∘ i) '' {p : Domain | p.2.2 ≤ R})) →
      ∀ R : ℝ, IsClosed
        ((fun p : Domain ↦ (S.liftToAttachment S₁ H₁ a₁ b₁).chart (i p)) ''
          {p : Domain | p.2.2 ≤ R}) := by
    intro i hi R
    change IsClosed ((OpenGlue.inl e₁ ∘ (S.chart ∘ i)) '' {p : Domain | p.2.2 ≤ R})
    rw [Set.image_comp]
    let K := (S.chart ∘ i) '' {p : Domain | p.2.2 ≤ R}
    refine (OpenGlue.isQuotientMap_mk (e := e₁)).isClosed_preimage.mp (isClosed_sum_iff.mpr ?_)
    have hl : (Sum.inl ⁻¹' (OpenGlue.mk e₁ ⁻¹' (OpenGlue.inl e₁ '' K))) = K :=
      Set.preimage_image_eq K OpenGlue.inl_injective
    have hr : (Sum.inr ⁻¹' (OpenGlue.mk e₁ ⁻¹' (OpenGlue.inl e₁ '' K))) = ∅ := by
      ext y
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨x, ⟨p, _, rfl⟩, heq⟩
      obtain ⟨hxs, _⟩ := OpenGlue.inl_eq_inr_iff.mp heq
      rw [attachment_source, S₁.target_eq_range] at hxs
      exact Set.disjoint_left.mp hdisj hxs ⟨i p, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hl]; exact hi R
    · rw [hr]; exact isClosed_empty
  exact ⟨haux Sum.inl hS.1, haux Sum.inr hS.2⟩

theorem liftToAttachment_smooth {M : Type} [TopologicalSpace M]
    [ChartedSpace BarFourModel.Four M] [IsManifold (𝓡 4) ∞ M]
    (S S₁ : SeamPair M) (H₁ : KnotBarPiece) (a₁ b₁ : Fin 2 → ℤ)
    (hS₁ : ContMDiff model (𝓡 4) ∞ S₁.chart)
    (hS₁' : ContMDiffOn (𝓡 4) model ∞ S₁.chart.symm S₁.chart.target)
    (hS : ContMDiff model (𝓡 4) ∞ S.chart) :
    letI := BarFourModel.chartedSpace S₁ H₁ a₁ b₁
    ContMDiff model (𝓡 4) ∞ (S.liftToAttachment S₁ H₁ a₁ b₁).chart := by
  let _ := BarFourModel.barChartedSpace H₁
  let _ := BarFourModel.chartedSpace S₁ H₁ a₁ b₁
  let _ : ChartedSpace BarFourModel.Four (OpenGlue (attachment S₁ H₁ a₁ b₁)) :=
    OpenGlue.chartedSpace (H := BarFourModel.Four) (attachment S₁ H₁ a₁ b₁)
  exact (BarFourModel.isLocalDiffeomorph_core S₁ H₁ a₁ b₁ hS₁ hS₁').contMDiff.comp hS

theorem liftToAttachment_symm_smooth {M : Type} [TopologicalSpace M]
    [ChartedSpace BarFourModel.Four M] [IsManifold (𝓡 4) ∞ M]
    (S S₁ : SeamPair M) (H₁ : KnotBarPiece) (a₁ b₁ : Fin 2 → ℤ)
    (hS₁ : ContMDiff model (𝓡 4) ∞ S₁.chart)
    (hS₁' : ContMDiffOn (𝓡 4) model ∞ S₁.chart.symm S₁.chart.target)
    (hS' : ContMDiffOn (𝓡 4) model ∞ S.chart.symm S.chart.target) :
    letI := BarFourModel.chartedSpace S₁ H₁ a₁ b₁
    ContMDiffOn (𝓡 4) model ∞ (S.liftToAttachment S₁ H₁ a₁ b₁).chart.symm
      (S.liftToAttachment S₁ H₁ a₁ b₁).chart.target := by
  let _ := BarFourModel.barChartedSpace H₁
  let _ := BarFourModel.chartedSpace S₁ H₁ a₁ b₁
  let _ : ChartedSpace BarFourModel.Four (OpenGlue (attachment S₁ H₁ a₁ b₁)) :=
    OpenGlue.chartedSpace (H := BarFourModel.Four) (attachment S₁ H₁ a₁ b₁)
  have hinl_symm : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (coreInclHomeo S₁ H₁ a₁ b₁).symm
      (coreInclHomeo S₁ H₁ a₁ b₁).target := by
    rintro _ ⟨x, -, rfl⟩
    refine (OpenGlue.contMDiffAt_of_comp_isLocalDiffeomorphAt
      (BarFourModel.isLocalDiffeomorph_core S₁ H₁ a₁ b₁ hS₁ hS₁' x) ?_).contMDiffWithinAt
    exact contMDiffAt_id.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (coreInclHomeo S₁ H₁ a₁ b₁).left_inv (mem_univ y))
  exact hS'.comp (hinl_symm.mono inter_subset_left) fun _ hx ↦ hx.2

end BarAttachment.SeamPair

/-! ### Concrete smooth Hausdorff attachments for bars `12`, `45`, and both bars -/

/-- `OSpace` with handle bar `12` attached along `barTwelveSeamPair`. -/
abbrev BarTwelveSpace (H₁₂ : KnotBarPiece) (a₁₂ b₁₂ : Fin 2 → ℤ) :=
  AttachToO barTwelveSeamPair H₁₂ a₁₂ b₁₂

/-- `OSpace` with handle bar `45` attached along `barFortyFiveSeamPair`. -/
abbrev BarFortyFiveSpace (H₄₅ : KnotBarPiece) (a₄₅ b₄₅ : Fin 2 → ℤ) :=
  AttachToO barFortyFiveSeamPair H₄₅ a₄₅ b₄₅

/-- `OSpace` with both handle bars `12` and `45` attached sequentially along their disjoint
stationary collars. -/
abbrev TwoHandleBarsSpace (H₁₂ H₄₅ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ : Fin 2 → ℤ) :=
  Space (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂) H₄₅ a₄₅ b₄₅

theorem barTwelveSpace_t2Space (H₁₂ : KnotBarPiece) (hH₁₂ : H₁₂.space.IsClosedRays)
    (a₁₂ b₁₂ : Fin 2 → ℤ) :
    T2Space (BarTwelveSpace H₁₂ a₁₂ b₁₂) :=
  t2Space_of_closedTruncations barTwelveSeamPair barTwelveSeamPair_hasClosedTruncations
    H₁₂ hH₁₂ a₁₂ b₁₂

theorem barFortyFiveSpace_t2Space (H₄₅ : KnotBarPiece) (hH₄₅ : H₄₅.space.IsClosedRays)
    (a₄₅ b₄₅ : Fin 2 → ℤ) :
    T2Space (BarFortyFiveSpace H₄₅ a₄₅ b₄₅) :=
  t2Space_of_closedTruncations barFortyFiveSeamPair barFortyFiveSeamPair_hasClosedTruncations
    H₄₅ hH₄₅ a₄₅ b₄₅

theorem barTwelveSpace_isManifold (H₁₂ : KnotBarPiece) (a₁₂ b₁₂ : Fin 2 → ℤ) :
    letI := BarFourModel.oChartedSpace barTwelveSeamPair H₁₂ a₁₂ b₁₂
    IsManifold (𝓡 4) ∞ (BarTwelveSpace H₁₂ a₁₂ b₁₂) :=
  BarFourModel.oIsManifold barTwelveSeamPair H₁₂ a₁₂ b₁₂
    barTwelveSeamPair_smooth barTwelveSeamPair_symm_smooth

theorem barFortyFiveSpace_isManifold (H₄₅ : KnotBarPiece) (a₄₅ b₄₅ : Fin 2 → ℤ) :
    letI := BarFourModel.oChartedSpace barFortyFiveSeamPair H₄₅ a₄₅ b₄₅
    IsManifold (𝓡 4) ∞ (BarFortyFiveSpace H₄₅ a₄₅ b₄₅) :=
  BarFourModel.oIsManifold barFortyFiveSeamPair H₄₅ a₄₅ b₄₅
    barFortyFiveSeamPair_smooth barFortyFiveSeamPair_symm_smooth

/-- Standard `𝓡 4` charted-space structure on `TwoHandleBarsSpace`. -/
@[instance_reducible]
noncomputable def twoHandleBarsChartedSpace (H₁₂ H₄₅ : KnotBarPiece)
    (a₁₂ b₁₂ a₄₅ b₄₅ : Fin 2 → ℤ) :
    ChartedSpace BarFourModel.Four (TwoHandleBarsSpace H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅) :=
  letI := BarFourModel.oChartedSpace barTwelveSeamPair H₁₂ a₁₂ b₁₂
  BarFourModel.chartedSpace
    (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂) H₄₅ a₄₅ b₄₅

theorem twoHandleBarsSpace_t2Space (H₁₂ H₄₅ : KnotBarPiece)
    (hH₁₂ : H₁₂.space.IsClosedRays) (hH₄₅ : H₄₅.space.IsClosedRays)
    (a₁₂ b₁₂ a₄₅ b₄₅ : Fin 2 → ℤ) :
    T2Space (TwoHandleBarsSpace H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅) := by
  have := barTwelveSpace_t2Space H₁₂ hH₁₂ a₁₂ b₁₂
  exact t2Space_of_closedTruncations _
    (barFortyFiveSeamPair.liftToAttachment_hasClosedTruncations barTwelveSeamPair
      disjoint_barTwelve_barFortyFive barFortyFiveSeamPair_hasClosedTruncations H₁₂ a₁₂ b₁₂)
    H₄₅ hH₄₅ a₄₅ b₄₅

theorem twoHandleBarsSpace_isManifold (H₁₂ H₄₅ : KnotBarPiece)
    (a₁₂ b₁₂ a₄₅ b₄₅ : Fin 2 → ℤ) :
    letI := twoHandleBarsChartedSpace H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅
    IsManifold (𝓡 4) ∞ (TwoHandleBarsSpace H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅) := by
  let _ := BarFourModel.coreChartedSpace
  have := BarFourModel.coreIsManifold
  let _ := BarFourModel.oChartedSpace barTwelveSeamPair H₁₂ a₁₂ b₁₂
  have := barTwelveSpace_isManifold H₁₂ a₁₂ b₁₂
  exact BarFourModel.isManifold _ H₄₅ a₄₅ b₄₅
    (barFortyFiveSeamPair.liftToAttachment_smooth barTwelveSeamPair H₁₂ a₁₂ b₁₂
      (BarFourModel.core_seam_smooth _ barTwelveSeamPair_smooth)
      (BarFourModel.core_seam_symm_smooth _ barTwelveSeamPair_symm_smooth)
      (BarFourModel.core_seam_smooth _ barFortyFiveSeamPair_smooth))
    (barFortyFiveSeamPair.liftToAttachment_symm_smooth barTwelveSeamPair H₁₂ a₁₂ b₁₂
      (BarFourModel.core_seam_smooth _ barTwelveSeamPair_smooth)
      (BarFourModel.core_seam_symm_smooth _ barTwelveSeamPair_symm_smooth)
      (BarFourModel.core_seam_symm_smooth _ barFortyFiveSeamPair_symm_smooth))

theorem twoHandleBarsSpace_pathConnected (hO : PathConnectedSpace OSpace)
    (H₁₂ H₄₅ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ : Fin 2 → ℤ) :
    PathConnectedSpace (TwoHandleBarsSpace H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅) := by
  have := hO
  have : PathConnectedSpace (BarTwelveSpace H₁₂ a₁₂ b₁₂) :=
    BarAttachment.pathConnectedSpace barTwelveSeamPair H₁₂ a₁₂ b₁₂
  exact BarAttachment.pathConnectedSpace _ H₄₅ a₄₅ b₄₅

end ExoticS4.KnotBar
