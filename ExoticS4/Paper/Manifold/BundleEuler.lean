module

public import ExoticS4.Paper.Manifold.BarEuler
public import ExoticS4.Paper.Manifold.OSpaceVanKampen

/-!
# Euler characteristic of the starting monodromic bundle

The two product slit charts have one and two base components. Their
intersection has four base components. Each of these seven pieces has
Euler characteristic equal to that of the three-punctured planar fiber
(X l.467–475, 713–715).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular

namespace ExoticS4.KnotBar

private abbrev Fiber := ↥(puncturesᶜ : Set ℂ)

private theorem euler_compl_union {S T : Set ℂ} (hS : IsClosed S) (hT : IsClosed T)
    (hd : Disjoint S T) {a b : ℤ}
    (ha : HasEulerCharacteristic ℚ ↥Sᶜ a) (hb : HasEulerCharacteristic ℚ ↥Tᶜ b) :
    HasEulerCharacteristic ℚ ↥(S ∪ T)ᶜ (a + b - 1) := by
  have hc : interior Sᶜ ∪ interior Tᶜ = univ := by
    rw [hS.isOpen_compl.interior_eq, hT.isOpen_compl.interior_eq, ← compl_inter,
      disjoint_iff_inter_eq_empty.mp hd, compl_empty]
  rw [compl_union]
  exact HasEulerCharacteristic.intersection_of_cover hc.ge ha hb
    HasEulerCharacteristic.contractible

/-- The actual fiber is a plane with three punctures, so its rational singular
Euler characteristic is `−2` (X l.467–468, 713–715). -/
theorem euler_bundleFiber : HasEulerCharacteristic ℚ Fiber (-2) := by
  have hp (z : ℂ) : HasEulerCharacteristic ℚ ↥({z} : Set ℂ)ᶜ 0 :=
    StandardMarking.euler_puncturedPlane z
  have h₂ : HasEulerCharacteristic ℚ ↥(({1} : Set ℂ) ∪ {3})ᶜ (-1) := by
    have hd : Disjoint ({1} : Set ℂ) {3} := by simp
    simpa using euler_compl_union isClosed_singleton isClosed_singleton hd (hp 1) (hp 3)
  have hd : Disjoint ({-1} : Set ℂ) ({1} ∪ {3}) := by
    rw [Set.disjoint_left]
    norm_num
  have he := euler_compl_union isClosed_singleton (isClosed_singleton.union isClosed_singleton)
    hd (hp (-1)) h₂
  have hset : ({-1} : Set ℂ) ∪ ({1} ∪ {3}) = punctures := by
    ext z
    simp only [punctures, mem_union, mem_singleton_iff, mem_insert_iff]
  exact HasEulerCharacteristic.homeomorph (Homeomorph.setCongr (congrArg Set.compl hset)) he

private theorem euler_prodRight {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] {n : ℤ} (h : HasEulerCharacteristic ℚ X n) :
    HasEulerCharacteristic ℚ (X × Y) n :=
  HasEulerCharacteristic.homeomorph (Homeomorph.prodComm Y X) (euler_contractibleFactor h)

private theorem euler_prodUnion {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {S T : Set Z} (hs : IsOpen S) (ht : IsOpen T) (hd : Disjoint S T)
    {m n : ℤ} (hS : HasEulerCharacteristic ℚ (X × S) m)
    (hT : HasEulerCharacteristic ℚ (X × T) n) :
    HasEulerCharacteristic ℚ (X × ↥(S ∪ T)) (m + n) := by
  let f : X × ↥(S ∪ T) → Z := fun x ↦ x.2
  let U := f ⁻¹' S
  let V := f ⁻¹' T
  have hf : Continuous f := continuous_subtypeVal.comp continuous_snd
  have hu : U ∪ V = univ := eq_univ_of_forall fun p ↦ p.2.property
  have he (A : Set Z) (hA : A ⊆ S ∪ T) : ↥(f ⁻¹' A) ≃ₜ X × A := by
    have hset : f ⁻¹' A = univ ×ˢ (Subtype.val ⁻¹' A) := by
      ext p
      simp [f]
    let j := IsEmbedding.subtypeVal (p := fun z : Z ↦ z ∈ S ∪ T)
    have hr : A ⊆ range (Subtype.val : ↥(S ∪ T) → Z) := Subtype.range_coe.symm ▸ hA
    exact (Homeomorph.setCongr hset).trans ((Homeomorph.Set.prod univ
      (Subtype.val ⁻¹' A)).trans ((Homeomorph.Set.univ X).prodCongr
        (j.homeomorphOfSubsetRange hr)))
  exact euler_disjointCover (hs.preimage hf) (ht.preimage hf) hu
    (hd.preimage f) (HasEulerCharacteristic.homeomorph (he S subset_union_left).symm hS)
    (HasEulerCharacteristic.homeomorph (he T subset_union_right).symm hT)

private theorem euler_blockA : HasEulerCharacteristic ℚ blockA (-2) := by
  let : ContractibleSpace baseA :=
    starConvex_baseA.contractibleSpace ⟨1 / 2, .inr ⟨by norm_num, by norm_num⟩⟩
  exact HasEulerCharacteristic.homeomorph (Homeomorph.Set.prod puncturesᶜ baseA).symm
    (euler_prodRight euler_bundleFiber)

private theorem euler_blockB : HasEulerCharacteristic ℚ blockB (-4) := by
  let : ContractibleSpace leftBaseB :=
    starConvex_leftBaseB.contractibleSpace isPathConnected_leftBaseB.nonempty
  let : ContractibleSpace nodeBaseB :=
    starConvex_nodeBaseB.contractibleSpace isPathConnected_nodeBaseB.nonempty
  have hL : IsOpen leftBaseB :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_ne_fun Complex.continuous_im continuous_const).union
        (isOpen_lt Complex.continuous_re continuous_const))
  have hR : IsOpen nodeBaseB :=
    (isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) Complex.continuous_re).inter
      ((isOpen_ne_fun Complex.continuous_im (continuous_const (y := (0 : ℝ)))).union
        (isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re))
  have hd : Disjoint leftBaseB nodeBaseB :=
    Set.disjoint_left.mpr fun _ hl hr ↦ lt_asymm hl.1 hr.1
  have he := euler_prodUnion (X := Fiber) hL hR hd
    (euler_prodRight euler_bundleFiber) (euler_prodRight euler_bundleFiber)
  rw [← baseB_eq_union] at he
  exact HasEulerCharacteristic.homeomorph (Homeomorph.Set.prod puncturesᶜ baseB).symm he

private abbrev axisCut (r : ℝ) := ↥(({r} : Set ℝ)ᶜ)

private theorem euler_axisCutProd {X : Type} [TopologicalSpace X] {n : ℤ}
    (h : HasEulerCharacteristic ℚ X n) (r : ℝ) :
    HasEulerCharacteristic ℚ (X × axisCut r) (n + n) := by
  let : ContractibleSpace (Iio r) :=
    (convex_Iio r).contractibleSpace ⟨r - 1, by simp⟩
  let : ContractibleSpace (Ioi r) :=
    (convex_Ioi r).contractibleSpace ⟨r + 1, by simp⟩
  have hcut : Iio r ∪ Ioi r = ({r} : Set ℝ)ᶜ := by
    ext x
    change (x < r ∨ r < x) ↔ x ≠ r
    exact ne_iff_lt_or_gt.symm
  have hd : Disjoint (Iio r) (Ioi r) :=
    Set.disjoint_left.mpr fun x h₁ h₂ ↦ lt_asymm (show x < r from h₁) (show r < x from h₂)
  have he := euler_prodUnion isOpen_Iio isOpen_Ioi hd (euler_prodRight h) (euler_prodRight h)
  exact HasEulerCharacteristic.homeomorph
    ((Homeomorph.refl X).prodCongr (Homeomorph.setCongr hcut)) he

private def overlapRealCoords : overlapSet ≃ₜ ((Fiber × axisCut (1 / 2)) × axisCut 0) :=
  (Homeomorph.Set.prod puncturesᶜ {w : ℂ | w.re ≠ 1 / 2 ∧ w.im ≠ 0}).trans
    (((Homeomorph.refl Fiber).prodCongr
      ((Complex.equivRealProdCLM.toHomeomorph.subtype
        (p := fun w ↦ w.re ≠ 1 / 2 ∧ w.im ≠ 0)
        (q := fun z ↦ z ∈ ({1 / 2} : Set ℝ)ᶜ ×ˢ ({0} : Set ℝ)ᶜ)
        (fun _ ↦ Iff.rfl)).trans (Homeomorph.Set.prod _ _))).trans
      (Homeomorph.prodAssoc _ _ _).symm)

private theorem euler_overlapSet : HasEulerCharacteristic ℚ overlapSet (-8) :=
  HasEulerCharacteristic.homeomorph overlapRealCoords.symm
    (euler_axisCutProd (euler_axisCutProd euler_bundleFiber (1 / 2)) 0)

private def overlapCoordinates : ↥overlapSet ≃ₜ
    ↥(OpenGlue.leftImage bundleGlue ∩ OpenGlue.rightImage bundleGlue) := by
  let j := IsEmbedding.subtypeVal (p := fun x : ℂ × ℂ ↦ x ∈ blockA)
  have hsub : overlapSet ⊆ range (Subtype.val : blockA → ℂ × ℂ) := by
    rw [Subtype.range_coe]
    exact bundleTransition_source_subset
  let e := (j.homeomorphOfSubsetRange hsub).symm
  have h := (OpenGlue.isOpenEmbedding_inl (e := bundleGlue)).isEmbedding.homeomorphImage
    bundleGlue.source
  exact e.trans (h.trans (Homeomorph.setCongr OpenGlue.range_inl_inter_range_inr.symm))

/-- Mayer–Vietoris on the two actual slit charts gives the starting bundle's
Euler characteristic `(-2) + (-4) - (-8) = 2` (X l.713–715). -/
theorem euler_bundleSpace : HasEulerCharacteristic ℚ BundleSpace 2 := by
  change HasEulerCharacteristic ℚ (OpenGlue bundleGlue) 2
  simpa using euler_openGlue bundleGlue overlapCoordinates euler_blockA euler_blockB
    euler_overlapSet

private abbrev annulus (a b : ℝ) := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}

private def annulusPolar {a b : ℝ} (ha : 0 ≤ a) :
    ↥(annulus a b) ≃ₜ Circle × Ioo a b where
  toFun z := (PantsShear.circlePhase z (norm_pos_iff.mp (ha.trans_lt z.property.1)),
    ⟨‖(z : ℂ)‖, z.property⟩)
  invFun q :=
    ⟨((q.2 : ℝ) : ℂ) * (q.1 : ℂ), by
      change a < ‖((q.2 : ℝ) : ℂ) * (q.1 : ℂ)‖ ∧
        ‖((q.2 : ℝ) : ℂ) * (q.1 : ℂ)‖ < b
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (ha.trans_lt q.2.property.1)]
      exact q.2.property⟩
  left_inv z := Subtype.ext (by
    have hn : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast (ha.trans_lt z.property.1).ne'
    change (‖(z : ℂ)‖ : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = z
    field_simp)
  right_inv q := by
    have hr := ha.trans_lt q.2.property.1
    apply Prod.ext
    · exact Circle.ext (PantsShear.phase_pos_mul hr q.1)
    · apply Subtype.ext
      simp [abs_of_pos hr]
  continuous_toFun :=
    ((PantsShear.contDiffOn_phase.continuousOn.comp_continuous continuous_subtypeVal
      (fun z : ↥(annulus a b) ↦ norm_pos_iff.mp (ha.trans_lt z.property.1))).subtype_mk _).prodMk
      ((continuous_norm.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := by fun_prop

/-- A circular annulus factor gives Euler characteristic zero (X l.712–715). -/
theorem euler_prodAnnulus {X : Type} [TopologicalSpace X] {n : ℤ}
    (h : HasEulerCharacteristic ℚ X n) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    HasEulerCharacteristic ℚ (X × {z : ℂ // a < ‖z‖ ∧ ‖z‖ < b}) 0 := by
  let : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.mpr hab)
  let e : X × ↥(annulus a b) ≃ₜ Circle × (X × Ioo a b) :=
    ((Homeomorph.refl X).prodCongr (annulusPolar ha)).trans
      ((Homeomorph.prodAssoc X Circle (Ioo a b)).symm.trans
        (((Homeomorph.prodComm X Circle).prodCongr (Homeomorph.refl (Ioo a b))).trans
          (Homeomorph.prodAssoc Circle X (Ioo a b))))
  exact HasEulerCharacteristic.homeomorph e.symm (euler_circleProd (euler_prodRight h))

private theorem euler_fillBlock : HasEulerCharacteristic ℚ fillBlock 0 := by
  let : ContractibleSpace (Metric.ball (0 : ℂ) (1 / 4)) :=
    (convex_ball _ _).contractibleSpace ⟨0, by norm_num⟩
  have heq : fillSet = Metric.ball (0 : ℂ) (1 / 4) ×ˢ annulus (1 / 2) 2 := by
    ext q
    simp [fillSet, annulus, Metric.mem_ball, dist_zero_right]
  let e : fillBlock ≃ₜ (Metric.ball (0 : ℂ) (1 / 4) × FillAnnulus) :=
    (Homeomorph.setCongr heq).trans (Homeomorph.Set.prod _ _)
  exact HasEulerCharacteristic.homeomorph e.symm
    (euler_prodAnnulus HasEulerCharacteristic.contractible (by norm_num) (by norm_num))

private def fillOverlapCoords : (↥(annulus 0 (1 / 4)) × FillAnnulus) ≃ₜ
    ↥(OpenGlue.leftImage fillGlue ∩ OpenGlue.rightImage fillGlue) := by
  let j := IsEmbedding.subtypeVal (p := fun x : ℂ × ℂ ↦ x ∈ fillBlock)
  have hset : fillGlue.target =
      Subtype.val ⁻¹' (annulus 0 (1 / 4) ×ˢ annulus (1 / 2) 2) := by
    rw [fillGlue_target_eq]
    ext q
    change q.val.1 ≠ 0 ↔ (0 < ‖q.val.1‖ ∧ ‖q.val.1‖ < 1 / 4) ∧
      (1 / 2 < ‖q.val.2‖ ∧ ‖q.val.2‖ < 2)
    exact ⟨fun h ↦ ⟨⟨norm_pos_iff.mpr h, q.property.1⟩, q.property.2⟩,
      fun h ↦ norm_pos_iff.mp h.1.1⟩
  have hsub : annulus 0 (1 / 4) ×ˢ annulus (1 / 2) 2 ⊆
      range (Subtype.val : fillBlock → ℂ × ℂ) := by
    rw [Subtype.range_coe]
    exact fun _ h ↦ ⟨h.1.2, h.2⟩
  exact (Homeomorph.Set.prod _ _).symm.trans
    ((j.homeomorphOfSubsetRange hsub).symm.trans
      ((Homeomorph.setCongr hset.symm).trans
        (fillGlue.toHomeomorphSourceTarget.symm.trans
          (((OpenGlue.isOpenEmbedding_inl (e := fillGlue)).isEmbedding.homeomorphImage
            fillGlue.source).trans (Homeomorph.setCongr OpenGlue.range_inl_inter_range_inr.symm)))))

/-- Filling the corner preserves the starting bundle's Euler characteristic.
Both the solid torus times an interval and the attaching region have a circle
factor (X l.513–518, 712–715). -/
theorem euler_oSpace : HasEulerCharacteristic ℚ OSpace 2 := by
  let : ContractibleSpace (Ioo (0 : ℝ) (1 / 4)) :=
    (convex_Ioo 0 (1 / 4)).contractibleSpace (nonempty_Ioo.mpr (by norm_num))
  have hDisc : HasEulerCharacteristic ℚ ↥(annulus 0 (1 / 4)) 0 :=
    HasEulerCharacteristic.homeomorph (annulusPolar le_rfl).symm
      (euler_circleProd HasEulerCharacteristic.contractible)
  have hI := euler_prodAnnulus hDisc (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
  change HasEulerCharacteristic ℚ (OpenGlue fillGlue) 2
  simpa using euler_openGlue fillGlue fillOverlapCoords euler_bundleSpace euler_fillBlock hI

end ExoticS4.KnotBar
