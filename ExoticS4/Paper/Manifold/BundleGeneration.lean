module

/-
Marked generation in the bundle and after the corner filling, X l.744–745.
-/
public import ExoticS4.Paper.Manifold.FiberGeneration
public import ExoticS4.Paper.Manifold.OSpaceGeneration
public import ExoticS4.Paper.Manifold.OSpaceBundleRel
public import ExoticS4.Topology.Pi1
public import TauCeti.AlgebraicTopology.FundamentalGroup.CoverGeneration

/-!
# Marked generation in `OSpace`

The two components of the second slit chart meet the first chart in two components each.
The two comparisons across their lower overlaps are the base loops of X l.733–745.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology CategoryTheory
open scoped unitInterval

namespace ExoticS4.KnotBar

noncomputable section

/-! ## Generation from a cover with chosen basings -/

private noncomputable def rebasedArrow {C : Type*} [Groupoid C] {x a b : C}
    (p : x ⟶ a) (f : a ⟶ b) (q : x ⟶ b) : End x := End.of (p ≫ f ≫ Groupoid.inv q)

private theorem rebasedArrow_id_basing {C : Type*} [Groupoid C] {x : C} (f : x ⟶ x) :
    rebasedArrow (𝟙 x) f (𝟙 x) = End.of f := by
  apply End.ext
  simp [rebasedArrow]

private theorem rebasedArrow_comp {C : Type*} [Groupoid C] {x a b c : C}
    (p : x ⟶ a) (f : a ⟶ b) (q : x ⟶ b) (g : b ⟶ c) (r : x ⟶ c) :
    rebasedArrow p (f ≫ g) r = rebasedArrow q g r * rebasedArrow p f q := by
  apply End.ext
  change p ≫ (f ≫ g) ≫ Groupoid.inv r = (p ≫ f ≫ Groupoid.inv q) ≫ (q ≫ g ≫ Groupoid.inv r)
  simp

private theorem rebasedArrow_inv {C : Type*} [Groupoid C] {x a b : C}
    (p : x ⟶ a) (f : a ⟶ b) (q : x ⟶ b) :
    rebasedArrow q (Groupoid.inv f) p = (rebasedArrow p f q)⁻¹ := by
  apply End.ext
  change q ≫ Groupoid.inv f ≫ Groupoid.inv p = Groupoid.inv (p ≫ f ≫ Groupoid.inv q)
  simp

private theorem rebasedArrow_approach {C : Type*} [Groupoid C] {x w y z : C}
    (p : x ⟶ w) (α : w ⟶ y) (δ : y ⟶ z) (β : w ⟶ z) :
    rebasedArrow (p ≫ α) δ (p ≫ β) = rebasedArrow p ((α ≫ δ) ≫ Groupoid.inv β) p := by
  apply End.ext
  simp [rebasedArrow, Category.assoc]

/-- A subgroup contains every loop class if it contains the rebased paths in every open chart
and the classes comparing their basing paths on chart overlaps. This is the generation part of
van Kampen with disconnected overlaps, adapted to the slit charts of X l.744–745. -/
private theorem subgroup_eq_top_of_rebased_cover {X : Type*} [TopologicalSpace X] {ι : Type*}
    {x : X} (U : ι → Set X) (H : Subgroup (FundamentalGroup X x))
    (hU : ∀ z, ∃ i, U i ∈ 𝓝 z)
    (τ : ∀ i z, z ∈ U i → (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk z))
    (hbase : ∀ i (hx : x ∈ U i), End.of (τ i x hx) ∈ H)
    (hpath : ∀ i {a b : X} (ha : a ∈ U i) (hb : b ∈ U i) (γ : Path a b),
      (∀ t, γ t ∈ U i) → rebasedArrow (τ i a ha) (Path.Homotopic.Quotient.mk γ) (τ i b hb) ∈ H)
    (hoverlap : ∀ i j z (hi : z ∈ U i) (hj : z ∈ U j),
      rebasedArrow (τ i z hi) (𝟙 _) (τ j z hj) ∈ H) : H = ⊤ := by
  choose idx hidx using hU
  let T (c : FundamentalGroupoid X) : FundamentalGroupoid.mk x ⟶ c :=
    τ (idx c.as) c.as (mem_of_mem_nhds (hidx c.as))
  refine eq_top_iff.2 fun γ _ ↦ ?_
  have hm := TauCeti.FundamentalGroupoid.hom_induction (fun z ↦ ⟨idx z, hidx z⟩)
    (motive := fun c d f ↦ rebasedArrow (T c) f (T d) ∈ H)
    (fun c d f hf ↦ (rebasedArrow_inv (T c) f (T d)).symm ▸ H.inv_mem hf)
    (fun c d e f g hf hg ↦ (rebasedArrow_comp (T c) f (T d) g (T e)).symm ▸ H.mul_mem hg hf)
    (fun i a b δ hδ ↦ by
      have ha : a ∈ U i := δ.source ▸ hδ 0
      have hb : b ∈ U i := δ.target ▸ hδ 1
      have hl := hoverlap (idx a) i a (mem_of_mem_nhds (hidx a)) ha
      have hr := hoverlap i (idx b) b hb (mem_of_mem_nhds (hidx b))
      have hmid := hpath i ha hb δ hδ
      have h := H.mul_mem hr (H.mul_mem hmid hl)
      rw [← rebasedArrow_comp, ← rebasedArrow_comp, Category.id_comp, Category.comp_id] at h
      exact h)
    γ.asHom
  have hT : (End.of (T (FundamentalGroupoid.mk x)) : FundamentalGroup X x) ∈ H := hbase _ _
  have h := H.mul_mem hT (H.mul_mem hm (H.inv_mem hT))
  convert h using 1
  apply End.ext
  have hinv : (End.of (T (FundamentalGroupoid.mk x)) : FundamentalGroup X x)⁻¹ =
      End.of (Groupoid.inv (T (FundamentalGroupoid.mk x))) :=
    FundamentalGroup.inv_def
  rw [hinv]
  change γ.asHom = (Groupoid.inv (T _) ≫ (T _ ≫ γ.asHom ≫ Groupoid.inv (T _))) ≫ T _
  simp [Category.assoc]

/-! ## The three product charts -/

private inductive BundleChart
  | a | left | right
  deriving DecidableEq

private def BundleChart.base : BundleChart → Set ℂ
  | .a => baseA
  | .left => leftBaseB
  | .right => nodeBaseB

private theorem leftBaseB_subset : leftBaseB ⊆ baseB := fun _ hw ↦
  baseB_eq_union ▸ Or.inl hw

private def BundleChart.product (i : BundleChart) := ↥(puncturesᶜ : Set ℂ) × ↥i.base

private instance (i : BundleChart) : TopologicalSpace i.product :=
  inferInstanceAs (TopologicalSpace (↥(puncturesᶜ : Set ℂ) × ↥i.base))

private def BundleChart.chart : (i : BundleChart) → C(i.product, BundleSpace)
  | .a => ⟨fun p ↦ ptA (p.1, p.2),
      continuousOn_ptA.comp_continuous (by fun_prop) fun p ↦ ⟨p.1.property, p.2.property⟩⟩
  | .left => ⟨fun p ↦ ptB (p.1, p.2),
      continuousOn_ptB.comp_continuous (by fun_prop) fun p ↦
        ⟨p.1.property, leftBaseB_subset p.2.property⟩⟩
  | .right => ⟨fun p ↦ ptB (p.1, p.2),
      continuousOn_ptB.comp_continuous (by fun_prop) fun p ↦
        ⟨p.1.property, nodeBaseB_subset p.2.property⟩⟩

private def BundleChart.image (i : BundleChart) : Set BundleSpace := range i.chart

private theorem bundle_proj_inl (p : blockA) :
    BundleSpace.proj (OpenGlue.inl bundleGlue p) = (p.val : ℂ × ℂ).2 := rfl

private theorem bundle_proj_inr (p : blockB) :
    BundleSpace.proj (OpenGlue.inr bundleGlue p) = (p.val : ℂ × ℂ).2 := rfl

private theorem bundle_proj_ptA {f w : ℂ} (hf : f ∉ punctures) (hw : w ∈ baseA) :
    BundleSpace.proj (ptA (f, w)) = w := by rw [ptA_of_mem ⟨hf, hw⟩, bundle_proj_inl]

private theorem bundle_proj_ptB {f w : ℂ} (hf : f ∉ punctures) (hw : w ∈ baseB) :
    BundleSpace.proj (ptB (f, w)) = w := by rw [ptB_of_mem ⟨hf, hw⟩, bundle_proj_inr]

private theorem inl_mem_right {p : blockA} (hp : p.val.2 ∈ baseB) :
    OpenGlue.inl bundleGlue p ∈ range (OpenGlue.inr bundleGlue) := by
  rw [← mem_preimage, OpenGlue.inl_preimage_range_inr]
  exact ⟨p.property.1, mem_baseA_and_baseB.1 ⟨p.property.2, hp⟩⟩

private theorem inr_mem_left {p : blockB} (hp : p.val.2 ∈ baseA) :
    OpenGlue.inr bundleGlue p ∈ range (OpenGlue.inl bundleGlue) := by
  rw [← mem_preimage, OpenGlue.inr_preimage_range_inl]
  exact ⟨p.property.1, mem_baseA_and_baseB.1 ⟨hp, p.property.2⟩⟩

private theorem BundleChart.proj_chart (i : BundleChart) (p : i.product) :
    BundleSpace.proj (i.chart p) = p.2 := by
  cases i
  · exact bundle_proj_ptA p.1.property p.2.property
  · exact bundle_proj_ptB p.1.property (leftBaseB_subset p.2.property)
  · exact bundle_proj_ptB p.1.property (nodeBaseB_subset p.2.property)

private theorem chart_image_a_iff (p : BundleSpace) :
    p ∈ BundleChart.a.image ↔ BundleSpace.proj p ∈ baseA := by
  constructor
  · rintro ⟨q, rfl⟩
    exact (BundleChart.a.proj_chart q) ▸ q.2.property
  · intro hp
    obtain ⟨q | q, rfl⟩ := OpenGlue.mk_surjective p
    · exact ⟨(⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩), ptA_of_mem q.property⟩
    · obtain ⟨r, hr⟩ := inr_mem_left hp
      exact ⟨(⟨r.val.1, r.property.1⟩, ⟨r.val.2, r.property.2⟩), (ptA_of_mem r.property).trans hr⟩

private theorem bChart_image_iff (V : Set ℂ) (hV : V ⊆ baseB) (p : BundleSpace) :
    (∃ q : ↥(puncturesᶜ : Set ℂ) × ↥V, ptB (q.1, q.2) = p) ↔
      BundleSpace.proj p ∈ V := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [bundle_proj_ptB q.1.property (hV q.2.property)]
    exact q.2.property
  · intro hp
    obtain ⟨q | q, rfl⟩ := OpenGlue.mk_surjective p
    · change BundleSpace.proj (OpenGlue.inl bundleGlue q) ∈ V at hp
      obtain ⟨r, hr⟩ := inl_mem_right (hV hp)
      have hr' : r.val.2 ∈ V := by simpa only [← bundle_proj_inr r, hr] using hp
      exact ⟨(⟨r.val.1, r.property.1⟩, ⟨r.val.2, hr'⟩), (ptB_of_mem r.property).trans hr⟩
    · exact ⟨(⟨q.val.1, q.property.1⟩, ⟨q.val.2, hp⟩), ptB_of_mem q.property⟩

private theorem BundleChart.image_eq (i : BundleChart) : i.image = BundleSpace.proj ⁻¹' i.base :=
  Set.ext fun p ↦ match i with
    | .a => chart_image_a_iff p
    | .left => bChart_image_iff _ leftBaseB_subset p
    | .right => bChart_image_iff _ nodeBaseB_subset p

private theorem BundleChart.isOpen_base (i : BundleChart) : IsOpen i.base := by
  cases i
  · exact isOpen_baseA
  · exact (isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_ne_fun Complex.continuous_im continuous_const).union
        (isOpen_lt Complex.continuous_re continuous_const))
  · change IsOpen ({w : ℂ | 1 / 2 < w.re ∧ (w.im ≠ 0 ∨ 1 < w.re)} : Set ℂ)
    exact (isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) Complex.continuous_re).inter
      ((isOpen_ne_fun Complex.continuous_im (continuous_const (y := (0 : ℝ)))).union
        (isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re))

private theorem bundle_near_chart (p : BundleSpace) : ∃ i : BundleChart, i.image ∈ 𝓝 p := by
  have h : BundleSpace.proj p ∈ baseA ∪ baseB := by
    rw [baseA_union_baseB, ← BundleSpace.range_proj]
    exact mem_range_self p
  have hnear (i : BundleChart) (hi : BundleSpace.proj p ∈ i.base) : i.image ∈ 𝓝 p := by
    rw [i.image_eq]
    exact (i.isOpen_base.preimage BundleSpace.continuous_proj).mem_nhds hi
  rw [baseB_eq_union] at h
  obtain h | h | h := h
  · exact ⟨.a, hnear .a h⟩
  · exact ⟨.left, hnear .left h⟩
  · exact ⟨.right, hnear .right h⟩

private theorem BundleChart.base_simplyConnected (i : BundleChart) :
    SimplyConnectedSpace ↥i.base := by
  cases i
  · change SimplyConnectedSpace ↥baseA
    have := starConvex_baseA.contractibleSpace ⟨wUL, wUL_mem⟩
    infer_instance
  · change SimplyConnectedSpace ↥leftBaseB
    have := starConvex_leftBaseB.contractibleSpace isPathConnected_leftBaseB.nonempty
    infer_instance
  · change SimplyConnectedSpace ↥nodeBaseB
    have := starConvex_nodeBaseB.contractibleSpace isPathConnected_nodeBaseB.nonempty
    infer_instance

private instance (i : BundleChart) : PathConnectedSpace i.product := by
  change PathConnectedSpace (↥(puncturesᶜ : Set ℂ) × ↥i.base)
  have := i.base_simplyConnected
  have := isPathConnected_iff_pathConnectedSpace.mp isPathConnected_punctures_compl
  infer_instance

private theorem bChart_embedding (V : Set ℂ) (hV : V ⊆ baseB) :
    IsEmbedding (fun p : ↥(puncturesᶜ : Set ℂ) × ↥V ↦ ptB (p.1, p.2)) := by
  let j (p : ↥(puncturesᶜ : Set ℂ) × ↥V) : blockB :=
    ⟨((p.1 : ℂ), (p.2 : ℂ)), p.1.property, hV p.2.property⟩
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
  have hpt : (fun p : ↥(puncturesᶜ : Set ℂ) × ↥V ↦ ptB (p.1, p.2)) =
      OpenGlue.inr bundleGlue ∘ j :=
    funext fun p ↦ ptB_of_mem (j p).property
  rw [hpt]
  exact (OpenGlue.isOpenEmbedding_inr (e := bundleGlue)).isEmbedding.comp hj

private theorem BundleChart.chart_embedding (i : BundleChart) : IsEmbedding i.chart := by
  cases i
  · let j (p : BundleChart.a.product) : blockA := ⟨((p.1 : ℂ), (p.2 : ℂ)),
      p.1.property, p.2.property⟩
    have hj : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
    have hpt : ⇑BundleChart.a.chart = OpenGlue.inl bundleGlue ∘ j :=
      funext fun p ↦ ptA_of_mem (j p).property
    rw [hpt]
    exact (OpenGlue.isOpenEmbedding_inl (e := bundleGlue)).isEmbedding.comp hj
  · exact bChart_embedding _ leftBaseB_subset
  · exact bChart_embedding _ nodeBaseB_subset

private def BundleChart.homeomorph (i : BundleChart) : i.product ≃ₜ i.image :=
  i.chart_embedding.toHomeomorph

private abbrev constantFiber (w : ℂ) := ptA (fiberBase, w)

private def leftCross : Path bundleBase (constantFiber wLL) :=
  basB fiberBase_notMem (Path.segment wUL wLL) segB₁_mem
    (by norm_num [wUL]) (by norm_num [wLL]) (pw_fiberBase _ _) (pw_fiberBase _ _)

private def leftReturn : Path (constantFiber wLL) bundleBase :=
  (basA fiberBase_notMem (Path.segment wLL wMid) segB₂_mem).trans
    (basA fiberBase_notMem (Path.segment wMid wUL) segB₃_mem)

private def toLowerRight : Path bundleBase (constantFiber wLR) :=
  basA fiberBase_notMem (Path.segment wUL wLR) segC₁_mem

private def rightCross : Path (constantFiber wLR) (constantFiber wUR) :=
  basB fiberBase_notMem (Path.segment wLR wUR) segC₂_mem
    (by norm_num [wLR]) (by norm_num [wUR]) (pw_fiberBase _ _) (pw_fiberBase _ _)

private def rightReturn : Path (constantFiber wUR) bundleBase :=
  basA fiberBase_notMem (Path.segment wUR wUL) segC₃_mem

private theorem leftCross_trans_leftReturn : (leftCross.trans leftReturn).Homotopic loopB :=
  (Path.Homotopic.trans_assoc _ _ _).symm

private theorem bundle_proj_basA {f w w' : ℂ} (hf : f ∉ punctures) (β : Path w w')
    (hβ : ∀ t, β t ∈ baseA) (t : I) : BundleSpace.proj (basA hf β hβ t) = β t :=
  bundle_proj_ptA hf (hβ t)

private theorem bundle_proj_basB {f w w' : ℂ} (hf : f ∉ punctures) (β : Path w w')
    (hβ : ∀ t, β t ∈ baseB) (hw : w.re ≠ 1 / 2 ∧ w.im ≠ 0)
    (hw' : w'.re ≠ 1 / 2 ∧ w'.im ≠ 0) (h : pw (-1) w f = f) (h' : pw (-1) w' f = f)
    (t : I) : BundleSpace.proj (basB hf β hβ hw hw' h h' t) = β t :=
  bundle_proj_ptB hf (hβ t)

private theorem basA_mem_image {f w w' : ℂ} (hf : f ∉ punctures) (β : Path w w')
    (hβ : ∀ t, β t ∈ baseA) (t : I) : basA hf β hβ t ∈ BundleChart.a.image := by
  rw [BundleChart.image_eq, mem_preimage, bundle_proj_basA]
  exact hβ t

private theorem leftReturn_in_chart : range leftReturn ⊆ BundleChart.a.image := by
  erw [leftReturn, Path.trans_range]
  exact union_subset (range_subset_iff.2 (basA_mem_image _ _ _))
    (range_subset_iff.2 (basA_mem_image _ _ _))

private theorem toLowerRight_in_chart : range toLowerRight ⊆ BundleChart.a.image :=
  range_subset_iff.2 (basA_mem_image _ _ _)

private theorem rightReturn_in_chart : range rightReturn ⊆ BundleChart.a.image :=
  range_subset_iff.2 (basA_mem_image _ _ _)

private theorem leftCross_in_chart : range leftCross ⊆ BundleChart.left.image := by
  rw [range_subset_iff]
  intro t
  erw [BundleChart.image_eq, mem_preimage, leftCross, bundle_proj_basB]
  refine ⟨?_, ?_⟩
  · rw [segment_re]
    norm_num [wUL, wLL]
  · have h := segB₁_mem t
    rcases h.2 with h | h | h
    · exact .inl h
    · exact .inr h
    · rw [segment_re] at h
      norm_num [wUL, wLL] at h

private theorem rightCross_in_chart : range rightCross ⊆ BundleChart.right.image := by
  rw [range_subset_iff]
  intro t
  rw [BundleChart.image_eq, mem_preimage, rightCross, bundle_proj_basB]
  refine ⟨?_, ?_⟩
  · rw [segment_re]
    norm_num [wLR, wUR]
  · exact .inr (by rw [segment_re]; norm_num [wLR, wUR])

private def BundleChart.markW : BundleChart → ℂ
  | .a | .left => wUL
  | .right => wUR

private theorem BundleChart.markW_mem (i : BundleChart) : i.markW ∈ i.base := by
  cases i
  · exact wUL_mem
  · exact ⟨by norm_num [BundleChart.markW, wUL], .inl (by norm_num [BundleChart.markW, wUL])⟩
  · exact ⟨by norm_num [BundleChart.markW, wUR], .inl (by norm_num [BundleChart.markW, wUR])⟩

private def BundleChart.anchor (i : BundleChart) : i.product :=
  (puncturedFiberBase, ⟨i.markW, i.markW_mem⟩)

private abbrev BundleChart.mark (i : BundleChart) : BundleSpace := i.chart i.anchor

private theorem BundleChart.chart_fiber_eq_ptA (i : BundleChart) (f : ↥(puncturesᶜ : Set ℂ)) :
    i.chart (f, ⟨i.markW, i.markW_mem⟩) = ptA ((f : ℂ), i.markW) := by
  cases i
  · rfl
  · exact (ptA_eq_ptB_of_fixed f.property (by norm_num [BundleChart.markW, wUL])
      (pw_of_im_pos _ (by norm_num [BundleChart.markW, wUL]) _)).symm
  · exact (ptA_eq_ptB_of_fixed f.property (by norm_num [BundleChart.markW, wUR])
      (pw_of_im_pos _ (by norm_num [BundleChart.markW, wUR]) _)).symm

private def BundleChart.approachA (i : BundleChart) : Path bundleBase (constantFiber i.markW) :=
  match i with
  | .a | .left => Path.refl bundleBase
  | .right => rightReturn.symm

private def BundleChart.approach (i : BundleChart) : Path bundleBase i.mark :=
  (i.approachA).cast rfl (i.chart_fiber_eq_ptA puncturedFiberBase)

private def bundleFiberAt (w : ℂ) (hw : w ∈ baseA) : C(↥(puncturesᶜ : Set ℂ), BundleSpace) :=
  ⟨fun f ↦ ptA (f, w), continuousOn_ptA.comp_continuous (by fun_prop) (fun f ↦ ⟨f.property, hw⟩)⟩

private abbrev baseFiberMap := FundamentalGroup.map (bundleFiberAt wUL wUL_mem) puncturedFiberBase

private def bundleSubgroup : Subgroup (FundamentalGroup BundleSpace bundleBase) :=
  baseFiberMap.range ⊔ Subgroup.closure {FundamentalGroup.fromPath (.mk loopB),
    FundamentalGroup.fromPath (.mk loopC)}

private theorem fiberClass_mem_bundleSubgroup (γ : Path puncturedFiberBase puncturedFiberBase) :
    FundamentalGroup.fromPath (.mk (γ.map (bundleFiberAt wUL wUL_mem).continuous)) ∈
      bundleSubgroup :=
  (show baseFiberMap.range ≤ bundleSubgroup from le_sup_left)
    ⟨FundamentalGroup.fromPath (.mk γ), TauCeti.FundamentalGroup.map_fromPath _ _ _⟩

private theorem rebase_symm_of_square {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (a : Path x x) (b : Path y y) (h : (a.trans p).Homotopic (p.trans b)) :
    rebasedArrow (Path.Homotopic.Quotient.mk p.symm) (Path.Homotopic.Quotient.mk a)
      (Path.Homotopic.Quotient.mk p.symm) = FundamentalGroup.fromPath (.mk b) := by
  let P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := .mk p
  let A : End (FundamentalGroupoid.mk x) := End.of (.mk a)
  let B : End (FundamentalGroupoid.mk y) := End.of (.mk b)
  have hq : A.asHom ≫ P = P ≫ B.asHom := Path.Homotopic.Quotient.eq.2 h
  apply End.ext
  change Groupoid.inv P ≫ A.asHom ≫ Groupoid.inv (Groupoid.inv P) = B.asHom
  calc
    _ = Groupoid.inv P ≫ (A.asHom ≫ P) := by simp
    _ = _ := by rw [hq]; simp

private theorem rebasedArrow_cast_target {X : Type*} [TopologicalSpace X] {x y z : X}
    (h : z = y) (p : Path x y) (γ : Path y y) :
    rebasedArrow (C := FundamentalGroupoid X) (x := FundamentalGroupoid.mk x)
      (a := FundamentalGroupoid.mk z) (b := FundamentalGroupoid.mk z)
      (Path.Homotopic.Quotient.mk (p.cast rfl h))
      (Path.Homotopic.Quotient.mk (γ.cast h h)) (Path.Homotopic.Quotient.mk (p.cast rfl h)) =
    rebasedArrow (C := FundamentalGroupoid X) (x := FundamentalGroupoid.mk x)
      (a := FundamentalGroupoid.mk y) (b := FundamentalGroupoid.mk y)
      (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk γ)
      (Path.Homotopic.Quotient.mk p) := by
  subst z
  rfl

private theorem BundleChart.markW_baseA (i : BundleChart) : i.markW ∈ baseA := by
  cases i
  · exact wUL_mem
  · exact wUL_mem
  · exact .inl (by norm_num [BundleChart.markW, wUR])

private theorem BundleChart.chartLoop_mem (i : BundleChart) (γ : Path i.anchor i.anchor) :
    rebasedArrow (Path.Homotopic.Quotient.mk i.approach)
      (Path.Homotopic.Quotient.mk (γ.map i.chart.continuous))
      (Path.Homotopic.Quotient.mk i.approach) ∈ bundleSubgroup := by
  let ψ : Path puncturedFiberBase puncturedFiberBase := γ.map continuous_fst
  let β : Path i.anchor.2 i.anchor.2 := γ.map continuous_snd
  have := i.base_simplyConnected
  have hγ : (γ.map i.chart.continuous).Homotopic
      ((ψ.prod (Path.refl i.anchor.2)).map i.chart.continuous) :=
    (homotopic_prod (Path.Homotopic.refl ψ)
      (SimplyConnectedSpace.paths_homotopic β (Path.refl i.anchor.2))).map i.chart
  let h := i.chart_fiber_eq_ptA puncturedFiberBase
  have hfib : ((ψ.prod (Path.refl i.anchor.2)).map i.chart.continuous) =
      (ψ.map (bundleFiberAt i.markW i.markW_baseA).continuous).cast h h :=
    Path.ext (funext fun t ↦ i.chart_fiber_eq_ptA (ψ t))
  erw [Path.Homotopic.Quotient.eq.2 hγ, hfib, BundleChart.approach, rebasedArrow_cast_target]
  cases i
  · change rebasedArrow (𝟙 _) _ (𝟙 _) ∈ bundleSubgroup
    erw [rebasedArrow_id_basing]
    exact fiberClass_mem_bundleSubgroup ψ
  · change rebasedArrow (𝟙 _) _ (𝟙 _) ∈ bundleSubgroup
    erw [rebasedArrow_id_basing]
    exact fiberClass_mem_bundleSubgroup ψ
  · have hψ : ∀ t, (ψ.map continuous_subtypeVal) t ∉ punctures := fun t ↦ (ψ t).property
    have hsquare := square_A (ψ.map continuous_subtypeVal) hψ fiberBase_notMem fiberBase_notMem
      (Path.segment wUR wUL) segC₃_mem
    have heq := rebase_symm_of_square rightReturn
      (ψ.map (bundleFiberAt wUR (BundleChart.markW_baseA .right)).continuous)
      (ψ.map (bundleFiberAt wUL wUL_mem).continuous) hsquare
    exact heq.symm ▸ fiberClass_mem_bundleSubgroup ψ

private abbrev pathArrow {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := .mk p

private def BundleChart.pull (i : BundleChart) {p q : i.product}
    (γ : Path (i.chart p) (i.chart q)) (hγ : ∀ t, γ t ∈ i.image) : Path p q :=
  ((γ.codRestrict (x := i.homeomorph p) (y := i.homeomorph q) hγ).map
    i.homeomorph.symm.continuous).cast
      (i.homeomorph.symm_apply_apply p).symm (i.homeomorph.symm_apply_apply q).symm

private theorem BundleChart.map_pull (i : BundleChart) {p q : i.product}
    (γ : Path (i.chart p) (i.chart q)) (hγ : ∀ t, γ t ∈ i.image) :
    (i.pull γ hγ).map i.chart.continuous = γ :=
  Path.ext (funext fun t ↦ (congrArg Subtype.val
    (i.homeomorph.apply_symm_apply
      ((γ.codRestrict (x := i.homeomorph p) (y := i.homeomorph q) hγ) t))).trans
        (Path.codRestrict_coe (x := i.homeomorph p) (y := i.homeomorph q) γ hγ t))

private theorem BundleChart.path_mem (i : BundleChart) {y z : BundleSpace}
    (α : Path i.mark y) (δ : Path y z) (β : Path i.mark z)
    (hα : ∀ t, α t ∈ i.image) (hδ : ∀ t, δ t ∈ i.image) (hβ : ∀ t, β t ∈ i.image) :
    rebasedArrow (pathArrow (i.approach.trans α)) (pathArrow δ) (pathArrow (i.approach.trans β)) ∈
      bundleSubgroup := by
  obtain ⟨y', rfl⟩ := hα 1 |> (α.target ▸ ·)
  obtain ⟨z', rfl⟩ := hβ 1 |> (β.target ▸ ·)
  let γ := ((i.pull α hα).trans (i.pull δ hδ)).trans (i.pull β hβ).symm
  have hγ : γ.map i.chart.continuous = (α.trans δ).trans β.symm := by
    simp only [γ, Path.map_trans, ← Path.map_symm, BundleChart.map_pull]
  have hm := i.chartLoop_mem γ
  rw [hγ] at hm
  have heq := rebasedArrow_approach (pathArrow i.approach) (pathArrow α) (pathArrow δ) (pathArrow β)
  exact heq.symm ▸ hm

private theorem BundleChart.joinedIn_image (i : BundleChart) {y z : BundleSpace}
    (hy : y ∈ i.image) (hz : z ∈ i.image) : JoinedIn i.image y z :=
  (isPathConnected_range i.chart.continuous).joinedIn _ hy _ hz

private def BundleChart.tail (i : BundleChart) (y : BundleSpace) (hy : y ∈ i.image) :
    Path i.mark y := (i.joinedIn_image (mem_range_self i.anchor) hy).somePath

private theorem BundleChart.tail_mem (i : BundleChart) (y : BundleSpace) (hy : y ∈ i.image) :
    ∀ t, i.tail y hy t ∈ i.image := (i.joinedIn_image (mem_range_self i.anchor) hy).somePath_mem

private def BundleChart.basing (i : BundleChart) (y : BundleSpace) (hy : y ∈ i.image) :
    Path bundleBase y := i.approach.trans (i.tail y hy)

private theorem BundleChart.basing_at_base_mem (i : BundleChart) (hi : bundleBase ∈ i.image) :
    End.of (pathArrow (i.basing bundleBase hi)) ∈ bundleSubgroup := by
  have hprev : ∀ t, i.approach.symm t ∈ i.image := by
    cases i
    · intro t
      exact hi
    · intro t
      exact hi
    · rw [BundleChart.image_eq, mem_preimage] at hi
      change BundleSpace.proj (ptA (fiberBase, wUL)) ∈ nodeBaseB at hi
      rw [bundle_proj_ptA fiberBase_notMem wUL_mem] at hi
      have hl := hi.1
      norm_num [wUL] at hl
  have h := i.path_mem (i.tail bundleBase hi) (Path.refl bundleBase) i.approach.symm
    (i.tail_mem _ _) (fun _ ↦ hi) hprev
  have hcancel : pathArrow (i.approach.trans i.approach.symm) = 𝟙 _ := by
    change pathArrow i.approach ≫ Groupoid.inv (pathArrow i.approach) = 𝟙 _
    simp
  rw [hcancel] at h
  simpa [BundleChart.basing, pathArrow, rebasedArrow, FundamentalGroupoid.comp_eq] using h

private theorem pathConnected_proj_preimage {V : Set ℂ} (hV : IsPathConnected V)
    (hVA : V ⊆ baseA) : IsPathConnected (BundleSpace.proj ⁻¹' V) := by
  let F : C(↥(puncturesᶜ : Set ℂ) × ↥V, BundleSpace) := BundleChart.a.chart.comp
    ((ContinuousMap.id _).prodMap (ContinuousMap.inclusion hVA))
  have hr : range F = BundleSpace.proj ⁻¹' V := by
    ext y
    constructor
    · rintro ⟨⟨f, w⟩, rfl⟩
      change BundleSpace.proj (ptA (f, w)) ∈ V
      rw [bundle_proj_ptA f.property (hVA w.property)]
      exact w.property
    · intro hy
      obtain ⟨⟨f, w⟩, rfl⟩ := (chart_image_a_iff y).2 (hVA hy)
      change BundleSpace.proj (ptA (f, w)) ∈ V at hy
      rw [bundle_proj_ptA f.property w.property] at hy
      exact ⟨(f, ⟨w.val, hy⟩), rfl⟩
  have := isPathConnected_iff_pathConnectedSpace.mp isPathConnected_punctures_compl
  have := isPathConnected_iff_pathConnectedSpace.mp hV
  exact hr ▸ isPathConnected_range F.continuous

/-! ## Comparing basings on the four overlaps -/

private def sideChart (right : Bool) : BundleChart := if right then .right else .left

private def overlapQuadrant (right upper : Bool) : Set ℂ :=
  Complex.re ⁻¹' (if right then Ioi (1 / 2 : ℝ) else Iio (1 / 2 : ℝ)) ∩
    Complex.im ⁻¹' (if upper then Ioi (0 : ℝ) else Iio (0 : ℝ))

private def overlapW (right upper : Bool) : ℂ :=
  if right then (if upper then wUR else wLR) else (if upper then wUL else wLL)

private theorem convex_overlapQuadrant (right upper : Bool) :
    Convex ℝ (overlapQuadrant right upper) := by
  have hr : Convex ℝ (if right then Ioi (1 / 2 : ℝ) else Iio (1 / 2)) := by
    cases right <;> first | exact convex_Iio _ | exact convex_Ioi _
  have hu : Convex ℝ (if upper then Ioi (0 : ℝ) else Iio 0) := by
    cases upper <;> first | exact convex_Iio _ | exact convex_Ioi _
  exact (hr.linear_preimage Complex.reLm).inter (hu.linear_preimage Complex.imLm)

private theorem overlapW_mem (right upper : Bool) :
    overlapW right upper ∈ overlapQuadrant right upper := by
  cases right <;> cases upper <;> norm_num [overlapQuadrant, overlapW, wUL, wUR, wLL, wLR]

private theorem overlapQuadrant_subset_baseA (right upper : Bool) :
    overlapQuadrant right upper ⊆ baseA := by
  intro w hw
  left
  cases upper
  · exact ne_of_lt hw.2
  · exact ne_of_gt hw.2

private theorem overlapQuadrant_subset_side (right upper : Bool) :
    overlapQuadrant right upper ⊆ (sideChart right).base := by
  intro w hw
  have hA : w.im ≠ 0 := by
    cases upper
    · exact ne_of_lt hw.2
    · exact ne_of_gt hw.2
  cases right
  · exact ⟨hw.1, .inl hA⟩
  · exact ⟨hw.1, .inl hA⟩

private theorem exists_overlapQuadrant (right : Bool) {w : ℂ} (ha : w ∈ baseA)
    (hb : w ∈ (sideChart right).base) : ∃ upper, w ∈ overlapQuadrant right upper := by
  have hb' : w ∈ baseB := by
    cases right
    · exact leftBaseB_subset hb
    · exact nodeBaseB_subset hb
  have him := (mem_baseA_and_baseB.1 ⟨ha, hb'⟩).2
  rcases him.lt_or_gt with hl | hg
  · exact ⟨false, by cases right <;> exact ⟨hb.1, hl⟩⟩
  · exact ⟨true, by cases right <;> exact ⟨hb.1, hg⟩⟩

private def overlapPoint (right upper : Bool) : BundleSpace := constantFiber (overlapW right upper)

private def overlapAPath : ∀ (right upper : Bool),
    Path BundleChart.a.mark (overlapPoint right upper)
  | false, false => leftReturn.symm
  | false, true => Path.refl bundleBase
  | true, false => toLowerRight
  | true, true => rightReturn.symm

private def overlapSidePathA : ∀ (right upper : Bool),
    Path (constantFiber (sideChart right).markW) (overlapPoint right upper)
  | false, false => leftCross
  | false, true => Path.refl bundleBase
  | true, false => rightCross.symm
  | true, true => Path.refl (constantFiber wUR)

private def overlapSidePath (right upper : Bool) :
    Path (sideChart right).mark (overlapPoint right upper) :=
  (overlapSidePathA right upper).cast ((sideChart right).chart_fiber_eq_ptA puncturedFiberBase) rfl

private theorem overlapAPath_in_chart (right upper : Bool) :
    range (overlapAPath right upper) ⊆ BundleChart.a.image := by
  cases right <;> cases upper
  · change range leftReturn.symm ⊆ _
    erw [Path.symm_range]
    exact leftReturn_in_chart
  · intro y hy
    obtain ⟨t, rfl⟩ := hy
    exact mem_range_self BundleChart.a.anchor
  · exact toLowerRight_in_chart
  · change range rightReturn.symm ⊆ _
    erw [Path.symm_range]
    exact rightReturn_in_chart

private theorem overlapSidePath_in_chart (right upper : Bool) :
    range (overlapSidePath right upper) ⊆ (sideChart right).image := by
  erw [overlapSidePath, Path.cast_coe]
  cases right <;> cases upper
  · exact leftCross_in_chart
  · intro y hy
    obtain ⟨t, rfl⟩ := hy
    change bundleBase ∈ BundleChart.left.image
    have heq : BundleChart.left.mark = bundleBase :=
      BundleChart.left.chart_fiber_eq_ptA puncturedFiberBase
    rw [← heq]
    exact mem_range_self BundleChart.left.anchor
  · change range rightCross.symm ⊆ _
    erw [Path.symm_range]
    exact rightCross_in_chart
  · intro y hy
    obtain ⟨t, rfl⟩ := hy
    change constantFiber wUR ∈ BundleChart.right.image
    have heq : BundleChart.right.mark = constantFiber wUR :=
      BundleChart.right.chart_fiber_eq_ptA puncturedFiberBase
    rw [← heq]
    exact mem_range_self BundleChart.right.anchor

private theorem trans_cast_middle {X : Type*} [TopologicalSpace X] {w x y z : X}
    (α : Path w x) (β : Path x z) (h : y = x) :
    (α.cast rfl h).trans (β.cast h rfl) = α.trans β := by
  subst y
  rfl

private theorem overlapPoint_comparison (right upper : Bool) :
    rebasedArrow (pathArrow (BundleChart.a.approach.trans (overlapAPath right upper))) (𝟙 _)
      (pathArrow ((sideChart right).approach.trans (overlapSidePath right upper))) ∈
        bundleSubgroup := by
  have htrans : ((sideChart right).approach.trans (overlapSidePath right upper)) =
      (sideChart right).approachA.trans (overlapSidePathA right upper) :=
    trans_cast_middle _ _ ((sideChart right).chart_fiber_eq_ptA puncturedFiberBase)
  rw [htrans]
  have hB : FundamentalGroup.fromPath (.mk loopB) ∈ bundleSubgroup :=
    (show Subgroup.closure _ ≤ bundleSubgroup from le_sup_right)
      (Subgroup.subset_closure (by simp))
  have hC : FundamentalGroup.fromPath (.mk loopC) ∈ bundleSubgroup :=
    (show Subgroup.closure _ ≤ bundleSubgroup from le_sup_right)
      (Subgroup.subset_closure (by simp))
  cases right <;> cases upper
  · have heq : rebasedArrow (pathArrow (BundleChart.a.approach.trans (overlapAPath false false)))
        (𝟙 _) (pathArrow ((sideChart false).approachA.trans (overlapSidePathA false false))) =
        (FundamentalGroup.fromPath (.mk loopB))⁻¹ := by
      apply End.ext
      have hB' : pathArrow leftCross ≫ pathArrow leftReturn = pathArrow loopB :=
        Path.Homotopic.Quotient.eq.2 leftCross_trans_leftReturn
      change (𝟙 _ ≫ Groupoid.inv (pathArrow leftReturn)) ≫ 𝟙 _ ≫
        Groupoid.inv (𝟙 _ ≫ pathArrow leftCross) = Groupoid.inv (pathArrow loopB)
      rw [← hB']
      simp
    exact heq.symm ▸ bundleSubgroup.inv_mem hB
  · have heq : rebasedArrow (pathArrow (BundleChart.a.approach.trans (overlapAPath false true)))
        (𝟙 _) (pathArrow ((sideChart false).approachA.trans (overlapSidePathA false true))) =
        1 := by
      apply End.ext
      change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ Groupoid.inv (𝟙 _ ≫ 𝟙 _) =
        𝟙 (FundamentalGroupoid.mk bundleBase)
      simp
    exact heq.symm ▸ bundleSubgroup.one_mem
  · have heq : rebasedArrow (pathArrow (BundleChart.a.approach.trans (overlapAPath true false)))
        (𝟙 _) (pathArrow ((sideChart true).approachA.trans (overlapSidePathA true false))) =
        FundamentalGroup.fromPath (.mk loopC) := by
      apply End.ext
      change (𝟙 _ ≫ pathArrow toLowerRight) ≫ 𝟙 _ ≫
        Groupoid.inv (Groupoid.inv (pathArrow rightReturn) ≫ Groupoid.inv (pathArrow rightCross)) =
        (pathArrow toLowerRight ≫ pathArrow rightCross) ≫ pathArrow rightReturn
      simp
    exact heq.symm ▸ hC
  · have heq : rebasedArrow (pathArrow (BundleChart.a.approach.trans (overlapAPath true true)))
        (𝟙 _) (pathArrow ((sideChart true).approachA.trans (overlapSidePathA true true))) = 1 := by
      apply End.ext
      change (𝟙 _ ≫ Groupoid.inv (pathArrow rightReturn)) ≫ 𝟙 _ ≫
        Groupoid.inv (Groupoid.inv (pathArrow rightReturn) ≫ 𝟙 _) = 𝟙 _
      simp
    exact heq.symm ▸ bundleSubgroup.one_mem

private theorem rebasedArrow_comparison_followed {C : Type*} [Groupoid C] {x y z : C}
    (p q : x ⟶ y) (r : y ⟶ z) :
    rebasedArrow (p ≫ r) (𝟙 z) (q ≫ r) = rebasedArrow p (𝟙 y) q := by
  apply End.ext
  simp [rebasedArrow]

private theorem side_comparison (right : Bool) (y : BundleSpace) (ha : y ∈ BundleChart.a.image)
    (hb : y ∈ (sideChart right).image) :
    rebasedArrow (pathArrow (BundleChart.a.basing y ha)) (𝟙 _)
      (pathArrow ((sideChart right).basing y hb)) ∈ bundleSubgroup := by
  obtain ⟨upper, hQ⟩ := exists_overlapQuadrant right ((chart_image_a_iff y).1 ha)
    (by rwa [(sideChart right).image_eq] at hb)
  let Q := overlapQuadrant right upper
  have hpc : IsPathConnected (BundleSpace.proj ⁻¹' Q) := pathConnected_proj_preimage
    ((convex_overlapQuadrant right upper).isPathConnected ⟨_, overlapW_mem right upper⟩)
    (overlapQuadrant_subset_baseA right upper)
  have hstart : overlapPoint right upper ∈ BundleSpace.proj ⁻¹' Q := by
    change BundleSpace.proj (ptA (fiberBase, overlapW right upper)) ∈ Q
    rw [bundle_proj_ptA fiberBase_notMem (overlapQuadrant_subset_baseA _ _ (overlapW_mem _ _))]
    exact overlapW_mem right upper
  have hjoin := hpc.joinedIn (overlapPoint right upper) hstart y hQ
  let ρ : Path (overlapPoint right upper) y := hjoin.somePath
  let α := (overlapAPath right upper).trans ρ
  let β := (overlapSidePath right upper).trans ρ
  have hα : ∀ t, α t ∈ BundleChart.a.image := by
    apply range_subset_iff.1
    dsimp only [α]
    rw [Path.trans_range]
    refine union_subset (overlapAPath_in_chart right upper) ?_
    rintro z ⟨t, ht⟩
    rw [← ht]
    exact (chart_image_a_iff _).2 (overlapQuadrant_subset_baseA _ _ (hjoin.somePath_mem t))
  have hβ : ∀ t, β t ∈ (sideChart right).image := by
    apply range_subset_iff.1
    dsimp only [β]
    rw [Path.trans_range]
    refine union_subset (overlapSidePath_in_chart right upper) ?_
    rintro z ⟨t, ht⟩
    rw [← ht, BundleChart.image_eq]
    exact overlapQuadrant_subset_side _ _ (hjoin.somePath_mem t)
  have hleft := BundleChart.a.path_mem (BundleChart.a.tail y ha) (Path.refl y) α
    (BundleChart.a.tail_mem y ha) (fun _ ↦ ha) hα
  have hright := (sideChart right).path_mem β (Path.refl y) ((sideChart right).tail y hb)
    hβ (fun _ ↦ hb) ((sideChart right).tail_mem y hb)
  have hmid : rebasedArrow (pathArrow (BundleChart.a.approach.trans α)) (𝟙 _)
      (pathArrow ((sideChart right).approach.trans β)) ∈ bundleSubgroup := by
    have heq := rebasedArrow_comparison_followed
      (pathArrow (BundleChart.a.approach.trans (overlapAPath right upper)))
      (pathArrow ((sideChart right).approach.trans (overlapSidePath right upper))) (pathArrow ρ)
    change rebasedArrow
      (pathArrow BundleChart.a.approach ≫ (pathArrow (overlapAPath right upper) ≫ pathArrow ρ))
      (𝟙 _) (pathArrow (sideChart right).approach ≫
        (pathArrow (overlapSidePath right upper) ≫ pathArrow ρ)) ∈ _
    erw [← Category.assoc, ← Category.assoc, heq]
    exact overlapPoint_comparison right upper
  have h := bundleSubgroup.mul_mem hright (bundleSubgroup.mul_mem hmid hleft)
  change rebasedArrow _ (𝟙 (FundamentalGroupoid.mk y)) _ *
    (rebasedArrow _ (𝟙 (FundamentalGroupoid.mk y)) _ *
      rebasedArrow _ (𝟙 (FundamentalGroupoid.mk y)) _) ∈ bundleSubgroup at h
  rw [← rebasedArrow_comp, ← rebasedArrow_comp, Category.id_comp, Category.comp_id] at h
  exact h

private theorem BundleChart.compare_basings (i j : BundleChart) (y : BundleSpace)
    (hi : y ∈ i.image) (hj : y ∈ j.image) :
    rebasedArrow (pathArrow (i.basing y hi)) (𝟙 _) (pathArrow (j.basing y hj)) ∈
      bundleSubgroup := by
  have hs (k : BundleChart) (hk : y ∈ k.image) :
      rebasedArrow (pathArrow (k.basing y hk)) (𝟙 _) (pathArrow (k.basing y hk)) = 1 :=
    End.ext (by simp [rebasedArrow])
  have hflip (i j : BundleChart) (hi : y ∈ i.image) (hj : y ∈ j.image)
      (h : rebasedArrow (pathArrow (i.basing y hi)) (𝟙 _) (pathArrow (j.basing y hj)) ∈
        bundleSubgroup) :
      rebasedArrow (pathArrow (j.basing y hj)) (𝟙 _) (pathArrow (i.basing y hi)) ∈
        bundleSubgroup := by
    have h' := rebasedArrow_inv (pathArrow (i.basing y hi)) (𝟙 _) (pathArrow (j.basing y hj))
    rw [show Groupoid.inv (𝟙 (FundamentalGroupoid.mk y)) = 𝟙 _ by simp] at h'
    exact h'.symm ▸ bundleSubgroup.inv_mem h
  have hd (hl : y ∈ BundleChart.left.image) (hr : y ∈ BundleChart.right.image) : False := by
    rw [BundleChart.image_eq, mem_preimage] at hl hr
    exact not_lt_of_ge hr.1.le hl.1
  cases i <;> cases j
  · exact (hs _ _).symm ▸ bundleSubgroup.one_mem
  · exact side_comparison false y hi hj
  · exact side_comparison true y hi hj
  · exact hflip _ _ _ _ (side_comparison false y hj hi)
  · exact (hs _ _).symm ▸ bundleSubgroup.one_mem
  · exact (hd hi hj).elim
  · exact hflip _ _ _ _ (side_comparison true y hj hi)
  · exact (hd hj hi).elim
  · exact (hs _ _).symm ▸ bundleSubgroup.one_mem

private theorem bundleSubgroup_eq_top : bundleSubgroup = ⊤ :=
  subgroup_eq_top_of_rebased_cover BundleChart.image bundleSubgroup bundle_near_chart
    (fun i z hz ↦ pathArrow (i.basing z hz)) BundleChart.basing_at_base_mem
    (fun i y z hy hz δ hδ ↦ i.path_mem (i.tail y hy) δ (i.tail z hz)
      (i.tail_mem y hy) hδ (i.tail_mem z hz)) BundleChart.compare_basings

/-! ## Marked generators of the bundle and its filling -/

private theorem fiberMeridian_map_bundle (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    (fiberMeridian c hc).map (bundleFiberAt wUL wUL_mem).continuous = bundleMeridian c hc :=
  Path.ext (funext fun t ↦ congrArg (fun f : ℂ ↦ ptA (f, wUL))
    (congrArg (fun γ : Path fiberBase fiberBase ↦ γ t) (fiberMeridian_map c hc)))

/-- The explicit three fiber meridians and two base loops generate `π₁(BundleSpace)`
(X l.733–745). -/
theorem bundleMarked_generate : Subgroup.closure {
      FundamentalGroup.fromPath (.mk bundleP), FundamentalGroup.fromPath (.mk bundleQ),
      FundamentalGroup.fromPath (.mk bundleY), FundamentalGroup.fromPath (.mk loopB),
      FundamentalGroup.fromPath (.mk loopC)} = ⊤ := by
  let K : Subgroup (FundamentalGroup BundleSpace bundleBase) := Subgroup.closure {
    FundamentalGroup.fromPath (.mk bundleP), FundamentalGroup.fromPath (.mk bundleQ),
    FundamentalGroup.fromPath (.mk bundleY), FundamentalGroup.fromPath (.mk loopB),
    FundamentalGroup.fromPath (.mk loopC)}
  have hK c hc : baseFiberMap (FundamentalGroup.fromPath (.mk (fiberMeridian c hc))) ∈ K := by
    rw [TauCeti.FundamentalGroup.map_fromPath, fiberMeridian_map_bundle]
    refine Subgroup.subset_closure ?_
    rcases hc with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  change K = ⊤
  rw [← top_le_iff, ← bundleSubgroup_eq_top]
  refine sup_le ?_ ((Subgroup.closure_le K).2 (by
    intro g hg
    apply Subgroup.subset_closure
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
    tauto))
  have hfiber : (⊤ : Subgroup (FundamentalGroup _ puncturedFiberBase)) ≤ K.comap baseFiberMap := by
    rw [← fiberMeridians_generate]
    refine (Subgroup.closure_le (K.comap baseFiberMap)).2 ?_
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact hK (-1) (.inl rfl)
    · exact hK 1 (.inr (.inl rfl))
    · exact hK 3 (.inr (.inr rfl))
  rintro _ ⟨g, rfl⟩
  exact hfiber (Subgroup.mem_top g)

private def bundleToO : FundamentalGroup BundleSpace bundleBase →* PathGroup OSpace oBase :=
  pathGroupEquiv.symm.toMonoidHom.comp (FundamentalGroup.map bundleInclusion bundleBase)

private theorem bundleToO_surjective : Function.Surjective bundleToO :=
  pathGroupEquiv.symm.surjective.comp (bundleInclusion_fundamentalGroup_surjective bundleBase)

private theorem bundleToO_fromPath (γ : Path bundleBase bundleBase) :
    bundleToO (FundamentalGroup.fromPath (.mk γ)) =
      (pathClass (γ.map bundleInclusion.continuous))⁻¹ := by
  change pathGroupEquiv.symm (FundamentalGroup.map bundleInclusion bundleBase
    (FundamentalGroup.fromPath (.mk γ))) = _
  rw [TauCeti.FundamentalGroup.map_fromPath]
  rfl

private theorem ospace_subgroup_eq_top_of_marks (K : Subgroup (PathGroup OSpace oBase))
    (hp : pathClass oLoopP ∈ K) (hq : pathClass oLoopQ ∈ K) (hy : pathClass oLoopY ∈ K)
    (hb : pathClass oLoopB ∈ K) (hc : pathClass oLoopX5 ∈ K) : K = ⊤ := by
  have lift_mem (γ : Path bundleBase bundleBase)
      (hγ : pathClass (γ.map bundleInclusion.continuous) ∈ K) :
      FundamentalGroup.fromPath (.mk γ) ∈ K.comap bundleToO := by
    change bundleToO (FundamentalGroup.fromPath (.mk γ)) ∈ K
    rw [bundleToO_fromPath]
    exact K.inv_mem hγ
  have hmarks : (⊤ : Subgroup (FundamentalGroup BundleSpace bundleBase)) ≤ K.comap bundleToO := by
    rw [← bundleMarked_generate]
    refine (Subgroup.closure_le (K.comap bundleToO)).2 ?_
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact lift_mem bundleP hp
    · exact lift_mem bundleQ hq
    · exact lift_mem bundleY hy
    · exact lift_mem loopB hb
    · exact lift_mem loopC hc
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨k, rfl⟩ := bundleToO_surjective g
  exact hmarks (Subgroup.mem_top k)

/-- The canonical map from the five-generator presentation onto `π₁ O` is surjective
(X l.744–745). -/
theorem ospaceBundleHom_surjective : Function.Surjective ospaceBundleHom := by
  have hgen (g : Pi1.OGen) : ospaceBundleHom (PresentedGroup.of g) =
      Pi1.OGen.assign (pathClass oLoopP) (pathClass oLoopQ) (pathClass oLoopY)
        (pathClass oLoopB) (pathClass oLoopX5) g :=
    PresentedGroup.toGroup.of ((Pi1.bundleRel_iff _ _ _ _ _).1 ospace_bundleRel)
  apply MonoidHom.range_eq_top.mp
  apply ospace_subgroup_eq_top_of_marks
  · exact ⟨PresentedGroup.of .p, hgen .p⟩
  · exact ⟨PresentedGroup.of .q, hgen .q⟩
  · exact ⟨PresentedGroup.of .y, hgen .y⟩
  · exact ⟨PresentedGroup.of .b, hgen .b⟩
  · exact ⟨PresentedGroup.of .x₅, hgen .x₅⟩

/-- The corner relation eliminates `x₅` from the generators of `π₁ O` (X l.744–745). -/
theorem ospace_imageP_eq_top : Pi1.imageP (pathClass oLoopP) (pathClass oLoopQ)
    (pathClass oLoopY) (pathClass oLoopB) = ⊤ :=
  ospace_subgroup_eq_top_of_marks _
    (Subgroup.subset_closure (Or.inl rfl)) (Subgroup.subset_closure (Or.inr (Or.inl rfl)))
    (Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl))))
    (Subgroup.subset_closure (Or.inr (Or.inr (Or.inr rfl)))) ospace_bundleRel.x₅_mem_imageP

/-- The actual image of `π₁ O` is generated by the four marked classes in any target
(X l.744–745), in particular after inclusion into an exterior. -/
theorem ospace_imageP_map_eq_range {G : Type*} [Group G] (φ : PathGroup OSpace oBase →* G) :
    Pi1.imageP (φ (pathClass oLoopP)) (φ (pathClass oLoopQ)) (φ (pathClass oLoopY))
      (φ (pathClass oLoopB)) = φ.range := by
  calc
    _ = (Pi1.imageP (pathClass oLoopP) (pathClass oLoopQ) (pathClass oLoopY)
      (pathClass oLoopB)).map φ := by simp [Pi1.imageP, MonoidHom.map_closure]
    _ = _ := by rw [ospace_imageP_eq_top, Subgroup.map_top]

/-- Once the marked bar transports hold in a target group, the entire image of the geometric
core is trivial (X l.825–839). The transport hypotheses concern only the five marked loops. -/
theorem ospace_hom_eq_one_of_barTransport {G : Type*} [Group G]
    (φ : PathGroup OSpace oBase →* G)
    (h : Pi1.BarTransport (φ (pathClass oLoopP)) (φ (pathClass oLoopQ)) (φ (pathClass oLoopY))
      (φ (pathClass oLoopB)) (φ (pathClass oLoopX5))) (g : PathGroup OSpace oBase) : φ g = 1 := by
  obtain ⟨hp, hq, hy, hb, hc⟩ := (bundleRel_map φ ospace_bundleRel).trivial_of_barTransport h
  have hker := ospace_subgroup_eq_top_of_marks φ.ker hp hq hy hb hc
  change g ∈ φ.ker
  rw [hker]
  exact Subgroup.mem_top g

end

end ExoticS4.KnotBar
