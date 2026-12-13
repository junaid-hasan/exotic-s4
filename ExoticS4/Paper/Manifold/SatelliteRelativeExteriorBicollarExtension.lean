import ExoticS4.Paper.Manifold.GenusTwoSurface
import TauCeti.Analysis.Complex.Conformal.Jordan.Annulus
import TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv
import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Circle.Degree

/-!
# Relative extension of the exterior bicollar

Given an open bicollar fixing the zero section, preserving both signs of
the real coordinate, and with image in the prescribed open band, construct
a relative extension. Exponential polar coordinates identify the positive
complementary region with a planar annulus. The two boundary parametrizations
have the same angular degree, so both can be prescribed.

These are supporting extension results for Paper X, §2.2, lines 652–656
and §2.4, lines 864–883. A particular collar comparison satisfying the
hypotheses must be supplied separately. The bicollar extension is topological;
the separate smooth extension theorem takes a supplied cylinder diffeomorphism.
-/

open TauCeti Metric Set Topology Function
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.StandardMarking

private def cylPolar (q : Circle × ℝ) : ℂ := Real.exp q.2 • (q.1 : ℂ)

private theorem norm_cylPolar (q : Circle × ℝ) : ‖cylPolar q‖ = Real.exp q.2 := by
  simp [cylPolar]

private theorem cylPolar_ne_zero (q : Circle × ℝ) : cylPolar q ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_cylPolar]; exact Real.exp_pos _)

private def polarInput : (Circle × ℝ) ≃ₜ (sphere (0 : ℂ) 1 × ℝ) :=
  Circle.homeomorphSphere.prodCongr (Homeomorph.addRight (1 : ℝ))

private theorem cylPolar_eq : cylPolar = polar ∘ polarInput := by
  funext q
  change Real.exp q.2 • (q.1 : ℂ) = Real.exp (q.2 + 1 - 1) • (q.1 : ℂ)
  rw [add_sub_cancel_right]

private theorem cylPolar_open : IsOpenEmbedding cylPolar := by
  rw [cylPolar_eq]
  exact isOpenEmbedding_polar.comp polarInput.isOpenEmbedding

private theorem cylPolar_range : range cylPolar = {z : ℂ | z ≠ 0} := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact cylPolar_ne_zero q
  · intro h
    obtain ⟨q,hq⟩ := mem_range_polar h
    exact ⟨polarInput.symm q,by rw [cylPolar_eq,comp_apply,polarInput.apply_symm_apply,hq]⟩

private abbrev Punctured := {z : ℂ // z ≠ 0}

private def cylPolarEquiv : (Circle × ℝ) ≃ₜ Punctured :=
  cylPolar_open.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr cylPolar_range)

private def expPhase : C(Punctured,Circle) :=
  ⟨fun z ↦ (cylPolarEquiv.symm z).1,continuous_fst.comp cylPolarEquiv.symm.continuous⟩

private theorem expPhase_cylPolar (q : Circle × ℝ) :
    expPhase ⟨cylPolar q,cylPolar_ne_zero q⟩ = q.1 :=
  congrArg Prod.fst (cylPolarEquiv.symm_apply_apply q)

private def phaseBoundary {C : Set ℂ} (e : Circle ≃ₜ C) (h : (0 : ℂ) ∉ C) :
    C(Circle,Circle) :=
  expPhase.comp ⟨fun w ↦ ⟨(e w).val,fun hw ↦ h (hw ▸ (e w).property)⟩,
    (continuous_subtypeVal.comp e.continuous).subtype_mk _⟩

private def rephaseAnnulus (f : Circle ≃ₜ Circle) (hf : f.toContinuousMap.circleDegree = 1) :
    (Circle × I) ≃ₜ (Circle × I) :=
  let Φ := (mem_ambientIsotopicToIdSubgroup.mp
    (Circle.mem_ambientIsotopicToIdSubgroup_of_circleDegree_eq_one f hf)).choose
  (Homeomorph.prodComm Circle I).trans (Φ.totalHomeomorph.trans (Homeomorph.prodComm I Circle))

private theorem rephaseAnnulus_zero (f : Circle ≃ₜ Circle) (hf : f.toContinuousMap.circleDegree = 1)
    (w : Circle) : rephaseAnnulus f hf (w,0) = (w,0) := by
  simp [rephaseAnnulus,Homeomorph.prodComm]

private theorem rephaseAnnulus_one (f : Circle ≃ₜ Circle) (hf : f.toContinuousMap.circleDegree = 1)
    (w : Circle) : rephaseAnnulus f hf (w,1) = (f w,1) := by
  have he := (mem_ambientIsotopicToIdSubgroup.mp
    (Circle.mem_ambientIsotopicToIdSubgroup_of_circleDegree_eq_one f hf)).choose_spec
  change ((mem_ambientIsotopicToIdSubgroup.mp
    (Circle.mem_ambientIsotopicToIdSubgroup_of_circleDegree_eq_one f hf)).choose.finalHomeomorph w,
    (1 : I)) = (f w,1)
  exact Prod.ext (congrArg (fun g : Circle ≃ₜ Circle ↦ g w) he) rfl

/-- Given a Jordan curve inside the exponential-radius circle, containing zero
in its bounded complementary region, and a boundary parametrization of angular
degree one, parametrize the annulus with both boundary values prescribed
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_planarAnnulus_both_boundary_phases {C : Set ℂ} (R : ℝ)
    (g : Circle ≃ₜ C)
    (hC : C ⊆ ball 0 (Real.exp R)) (h0 : (0 : ℂ) ∈ filledHull C \ C)
    (hg : (phaseBoundary g h0.2).circleDegree = 1) :
    ∃ F : (Circle × I) ≃ₜ ↥(closedBall 0 (Real.exp R) \ (filledHull C \ C)),
      (∀ w, (F (w,0)).val = cylPolar (w,R)) ∧
      (∀ w, (F (w,1)).val = (g w).val) := by
  let r := Real.exp R
  let ρ := Circle.homeomorphSphere
  let γ := (sphereCircleHomeomorph 0 (Real.exp_pos R)).symm
  have hsub : C ⊆ filledHull (sphere (0 : ℂ) r) \ sphere 0 r := by
    rw [filledHull_sphere _ (Real.exp_pos R).le,closedBall_sdiff_sphere]
    exact hC
  obtain ⟨F₀,hF₀,hF₁⟩ := exists_homeomorph_sphere_prod_unitInterval_of_homeomorph
    (isJordanCurve_iff.mpr ⟨g.symm⟩) hsub (ρ.symm.trans γ)
  let A := closedBall (0 : ℂ) r \ (filledHull C \ C)
  let F : Circle × I ≃ₜ A := ((ρ.prodCongr (Homeomorph.refl I)).trans F₀).trans
    (Homeomorph.setCongr (by rw [filledHull_sphere _ (Real.exp_pos R).le]))
  have hF0 (w : Circle) : (F (w,0)).val = cylPolar (w,R) := by
    change (F₀ (ρ w,0)).val = _
    rw [hF₀]
    simp [ρ,γ,cylPolar,Complex.real_smul]
  have hF1 : range (fun w : Circle ↦ (F (w,1)).val) = C := by
    rw [← hF₁,prod_singleton,← image_comp,image_univ]
    let f (z : sphere (0 : ℂ) 1) := (F₀ (z,1)).val
    change range (f ∘ ρ) = range f
    exact ρ.surjective.range_comp f
  let v (w : Circle) : C := ⟨(F (w,1)).val,hF1 ▸ mem_range_self w⟩
  have hv : Continuous v := (continuous_subtypeVal.comp
    (F.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _
  have hvI : Injective v := by
    intro x y h
    have he : F (x,1) = F (y,1) :=
      Subtype.ext (congrArg (fun z : C ↦ z.val) h)
    exact congrArg Prod.fst (F.injective he)
  have hvS : Surjective v := by
    intro z
    have hz : z.val ∈ range (fun w : Circle ↦ (F (w,1)).val) := hF1.symm ▸ z.property
    obtain ⟨w,hw⟩ := hz
    exact ⟨w,Subtype.ext hw⟩
  let η : Circle ≃ₜ C :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective v ⟨hvI,hvS⟩) hv
  have hA (z : A) : z.val ≠ 0 := fun h ↦ z.property.2 (h.symm ▸ h0)
  let P : C(A,Circle) := expPhase.comp
    ⟨fun z ↦ ⟨z.val,hA z⟩,continuous_subtypeVal.subtype_mk _⟩
  have hη : (phaseBoundary η h0.2).circleDegree = 1 := by
    let H : (ContinuousMap.id Circle).Homotopy (phaseBoundary η h0.2) :=
      { toFun := fun x ↦ P (F (x.2,x.1))
        continuous_toFun := P.continuous.comp (F.continuous.comp continuous_swap)
        map_zero_left := fun w ↦ by
          change expPhase ⟨(F (w,0)).val,_⟩ = w
          have he : (⟨(F (w,0)).val,hA _⟩ : Punctured) =
              ⟨cylPolar (w,R),cylPolar_ne_zero _⟩ := Subtype.ext (hF0 w)
          rw [he,expPhase_cylPolar]
        map_one_left := fun _ ↦ rfl }
    exact (ContinuousMap.Homotopic.circleDegree_eq ⟨H⟩).symm.trans
      ContinuousMap.circleDegree_id
  let k := g.trans η.symm
  have hk (w : Circle) : η (k w) = g w := η.apply_symm_apply _
  have he : phaseBoundary g h0.2 = (phaseBoundary η h0.2).comp k.toContinuousMap := by
    apply ContinuousMap.ext
    intro w
    change expPhase ⟨(g w).val,_⟩ = expPhase ⟨(η (k w)).val,_⟩
    exact congrArg expPhase (Subtype.ext (congrArg (fun z : C ↦ z.val) (hk w).symm))
  rw [he,ContinuousMap.circleDegree_comp,hη,one_mul] at hg
  refine ⟨(rephaseAnnulus k hg).trans F,?_ ,?_⟩
  · intro w
    simp only [Homeomorph.trans_apply,rephaseAnnulus_zero,hF0]
  · intro w
    simp only [Homeomorph.trans_apply,rephaseAnnulus_one]
    exact congrArg Subtype.val (hk w)

/-! ## The capped positive bicollar and its gap -/

private def positiveCap (J : Circle × ℝ → Circle × ℝ) (a : ℝ) : Set ℂ :=
  closedBall 0 1 ∪ (cylPolar ∘ J) '' (univ ×ˢ Icc 0 a)

private def capEdge (J : Circle × ℝ → Circle × ℝ) (a : ℝ) : Set ℂ :=
  range (fun w : Circle ↦ cylPolar (J (w,a)))

private def capParam (J : Circle × ℝ → Circle × ℝ) (hJ : IsOpenEmbedding J) (a : ℝ) :
    Circle ≃ₜ capEdge J a :=
  ((cylPolar_open.comp hJ).isEmbedding.comp (isEmbedding_prodMkLeft a)).toHomeomorph

private theorem cylPolar_norm_gt_one_iff (J : Circle × ℝ → Circle × ℝ)
    (hp : ∀ q, 0 < (J q).2 ↔ 0 < q.2) (q : Circle × ℝ) :
    1 < ‖cylPolar (J q)‖ ↔ 0 < q.2 := by
  rw [norm_cylPolar,← Real.exp_zero,Real.exp_lt_exp,hp]

private theorem preimage_positiveCap (J : Circle × ℝ → Circle × ℝ) (hJ : IsOpenEmbedding J)
    (hp : ∀ q, 0 < (J q).2 ↔ 0 < q.2) {a : ℝ} (ha : 0 < a) :
    (cylPolar ∘ J) ⁻¹' positiveCap J a = {q | q.2 ≤ a} := by
  ext q
  change ((cylPolar ∘ J) q ∈ closedBall 0 1 ∨
    (cylPolar ∘ J) q ∈ (cylPolar ∘ J) '' (univ ×ˢ Icc 0 a)) ↔ q.2 ≤ a
  rw [(cylPolar_open.comp hJ).injective.mem_set_image]
  have hn : (cylPolar ∘ J) q ∈ closedBall 0 1 ↔ q.2 ≤ 0 := by
    rw [mem_closedBall_zero_iff]
    change ‖cylPolar (J q)‖ ≤ 1 ↔ q.2 ≤ 0
    simpa only [not_lt] using not_congr (cylPolar_norm_gt_one_iff J hp q)
  rw [hn]
  constructor
  · rintro (h|h)
    · exact h.trans ha.le
    · exact h.2.2
  · intro h
    rcases le_total q.2 0 with hq | hq
    · exact Or.inl hq
    · exact Or.inr ⟨mem_univ _,hq,h⟩

private theorem center_preimage (J : Circle × ℝ → Circle × ℝ)
    (h0 : ∀ w, J (w, 0) = (w, 0)) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ w : Circle, (cylPolar ∘ J) (w,0) = z := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hm : z ∈ range cylPolar := cylPolar_range.symm ▸ (show z ∈ {x | x ≠ 0} from hn)
  obtain ⟨q,hq⟩ := hm
  have hd : q.2 = 0 := Real.exp_injective (by rw [← norm_cylPolar,hq,hz,Real.exp_zero])
  exact ⟨q.1,by
    change cylPolar (J (q.1,0)) = z
    rw [h0,← hd]
    exact hq⟩

private theorem cap_compact (J : Circle × ℝ → Circle × ℝ) (hJ : IsOpenEmbedding J) (a : ℝ) :
    IsCompact (positiveCap J a) :=
  (isCompact_closedBall (0 : ℂ) 1).union ((isCompact_univ.prod isCompact_Icc).image
    (cylPolar_open.comp hJ).continuous)

private theorem cap_open_part_subset_interior (J : Circle × ℝ → Circle × ℝ)
    (hJ : IsOpenEmbedding J) (hp : ∀ q, 0 < (J q).2 ↔ 0 < q.2) {a : ℝ} (ha : 0 < a) :
    (cylPolar ∘ J) '' {q | q.2 < a} ⊆ interior (positiveCap J a) := by
  apply interior_maximal
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := hz
    have hm : q ∈ (cylPolar ∘ J) ⁻¹' positiveCap J a := by
      rw [preimage_positiveCap J hJ hp ha]
      exact (show q.2 < a from hq).le
    exact hm
  · exact (cylPolar_open.comp hJ).isOpenMap _ (isOpen_lt continuous_snd continuous_const)

private theorem cap_disk_inside (J : Circle × ℝ → Circle × ℝ) (hJ : IsOpenEmbedding J)
    (h0 : ∀ w, J (w, 0) = (w, 0)) (hp : ∀ q, 0 < (J q).2 ↔ 0 < q.2)
    {a : ℝ} (ha : 0 < a) :
    closedBall 0 1 ⊆ interior (positiveCap J a) := by
  intro z hz
  have hn := mem_closedBall_zero_iff.mp hz
  rcases hn.lt_or_eq with hn | hn
  · exact interior_maximal (ball_subset_closedBall.trans subset_union_left) isOpen_ball
      (mem_ball_zero_iff.mpr hn)
  · obtain ⟨w,rfl⟩ := center_preimage J h0 hn
    exact cap_open_part_subset_interior J hJ hp ha ⟨(w,0),ha,rfl⟩

private theorem cap_frontier (J : Circle × ℝ → Circle × ℝ) (hJ : IsOpenEmbedding J)
    (h0 : ∀ w, J (w, 0) = (w, 0)) (hp : ∀ q, 0 < (J q).2 ↔ 0 < q.2)
    {a : ℝ} (ha : 0 < a) :
    frontier (positiveCap J a) = capEdge J a := by
  rw [frontier,(cap_compact J hJ a).isClosed.closure_eq]
  ext z
  constructor
  · rintro ⟨hz,hn⟩
    rcases hz with hz | ⟨q,hq,rfl⟩
    · exact (hn (cap_disk_inside J hJ h0 hp ha hz)).elim
    rcases hq.2.2.lt_or_eq with hl | he
    · exact (hn (cap_open_part_subset_interior J hJ hp ha ⟨q,hl,rfl⟩)).elim
    · exact ⟨q.1,by change (cylPolar ∘ J) (q.1,a) = (cylPolar ∘ J) q; rw [← he]⟩
  · rintro ⟨w,rfl⟩
    refine ⟨Or.inr ⟨(w,a),⟨mem_univ _,ha.le,le_rfl⟩,rfl⟩,?_⟩
    intro h
    let T (t : ℝ) := (cylPolar ∘ J) (w,t)
    have hT : Continuous T :=
      (cylPolar_open.comp hJ).continuous.comp (continuous_const.prodMk continuous_id)
    have hpre : T ⁻¹' interior (positiveCap J a) ⊆ Iic a := by
      intro t ht
      have ht' : (cylPolar ∘ J) (w,t) ∈ interior (positiveCap J a) := ht
      have hh : (w,t) ∈ (cylPolar ∘ J) ⁻¹' positiveCap J a := by
        change (cylPolar ∘ J) (w,t) ∈ positiveCap J a
        exact interior_subset ht'
      rwa [preimage_positiveCap J hJ hp ha] at hh
    have hi := interior_maximal hpre (isOpen_interior.preimage hT)
      (show a ∈ T ⁻¹' interior (positiveCap J a) from h)
    rw [interior_Iic] at hi
    exact lt_irrefl a hi

private theorem cap_eq_filledHull (J : Circle × ℝ → Circle × ℝ) (hJ : IsOpenEmbedding J)
    (h0 : ∀ w, J (w, 0) = (w, 0)) (hp : ∀ q, 0 < (J q).2 ↔ 0 < q.2)
    {a : ℝ} (ha : 0 < a) :
    filledHull (capEdge J a) = positiveCap J a := by
  have hC : IsJordanCurve (capEdge J a) := isJordanCurve_iff.mpr ⟨(capParam J hJ a).symm⟩
  rw [← cap_frontier J hJ h0 hp ha]
  exact (cap_frontier J hJ h0 hp ha ▸ hC).filledHull_frontier_eq
    (cap_compact J hJ a) ⟨0,cap_disk_inside J hJ h0 hp ha (mem_closedBall_self zero_le_one)⟩

private theorem capEdge_avoids_zero (J : Circle × ℝ → Circle × ℝ) (a : ℝ) :
    (0 : ℂ) ∉ capEdge J a := by
  rintro ⟨w,h⟩
  exact cylPolar_ne_zero _ h

private theorem capEdge_degree (J : Circle × ℝ → Circle × ℝ) (hJ : IsOpenEmbedding J)
    (h0 : ∀ w, J (w, 0) = (w, 0)) (a : ℝ) :
    (phaseBoundary (capParam J hJ a) (capEdge_avoids_zero J a)).circleDegree = 1 := by
  let H : (ContinuousMap.id Circle).Homotopy
      (phaseBoundary (capParam J hJ a) (capEdge_avoids_zero J a)) :=
    { toFun := fun x ↦ (J (x.2,(x.1 : ℝ) * a)).1
      continuous_toFun := continuous_fst.comp (hJ.continuous.comp (by fun_prop))
      map_zero_left := fun w ↦ by
        change (J (w,(0 : ℝ) * a)).1 = w
        rw [zero_mul,h0]
      map_one_left := fun w ↦ by
        change (J (w,(1 : ℝ) * a)).1 = expPhase ⟨cylPolar (J (w,a)),_⟩
        rw [one_mul,expPhase_cylPolar] }
  exact (ContinuousMap.Homotopic.circleDegree_eq ⟨H⟩).symm.trans
    ContinuousMap.circleDegree_id

/-- Given an open bicollar fixing the zero section and preserving the positive
side, a positive truncation height and an outer radius above the truncated
image, parametrize the complementary annulus with both boundary values matched
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_positive_bicollar_gap (J : Circle × ℝ → Circle × ℝ)
    (hJ : IsOpenEmbedding J) (h0 : ∀ w, J (w, 0) = (w, 0))
    (hpos : ∀ q, 0 < (J q).2 ↔ 0 < q.2) {a R : ℝ} (ha : 0 < a)
    (hR : ∀ w : Circle, (J (w,a)).2 < R) :
    ∃ F : (Circle × I) ≃ₜ
        ↥(closedBall 0 (Real.exp R) \ (positiveCap J a \ capEdge J a)),
      (∀ w, (F (w,0)).val = cylPolar (w,R)) ∧
      (∀ w, (F (w,1)).val = cylPolar (J (w,a))) := by
  let C := capEdge J a
  have hin : C ⊆ ball 0 (Real.exp R) := by
    rintro _ ⟨w,rfl⟩
    rw [mem_ball_zero_iff,norm_cylPolar,Real.exp_lt_exp]
    exact hR w
  have he : filledHull C = positiveCap J a := cap_eq_filledHull J hJ h0 hpos ha
  have hz : (0 : ℂ) ∈ filledHull C \ C :=
    ⟨he.symm ▸ Or.inl (mem_closedBall_self zero_le_one),capEdge_avoids_zero J a⟩
  obtain ⟨F,hF0,hF1⟩ := exists_planarAnnulus_both_boundary_phases R (capParam J hJ a)
    hin hz (capEdge_degree J hJ h0 a)
  let F' := F.trans (Homeomorph.setCongr (by rw [he]))
  exact ⟨F',hF0,hF1⟩

/-! ## Closing the positive band -/

private def positiveBand (R : ℝ) : Set (Circle × ℝ) := univ ×ˢ Icc 0 R

private def gapTime (a R u : ℝ) : I := projIcc 0 1 zero_le_one ((R-u)/(R-a))

private theorem gapTime_cont (a R : ℝ) : Continuous (gapTime a R) :=
  continuous_projIcc.comp (by fun_prop)

private theorem gapTime_value {a R u : ℝ} (haR : a < R) (hu : u ∈ Icc a R) :
    (gapTime a R u : ℝ) = (R-u)/(R-a) := by
  have hd : 0 < R-a := sub_pos.mpr haR
  have h : (R-u)/(R-a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hu.2) hd.le, (div_le_one hd).mpr (by linarith [hu.1])⟩
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one h)

private theorem gapTime_inner {a R : ℝ} (haR : a < R) : gapTime a R a = 1 := by
  apply Subtype.ext
  rw [gapTime_value haR ⟨le_rfl,haR.le⟩,div_self (sub_ne_zero.mpr haR.ne')]; rfl

private theorem gapTime_outer {a R : ℝ} (haR : a < R) : gapTime a R R = 0 := by
  apply Subtype.ext
  rw [gapTime_value haR ⟨haR.le,le_rfl⟩,sub_self,zero_div]; rfl

private theorem gapTime_injOn {a R : ℝ} (haR : a < R) : InjOn (gapTime a R) (Icc a R) := by
  intro u hu v hv h
  have he := congrArg Subtype.val h
  rw [gapTime_value haR hu,gapTime_value haR hv] at he
  have hn := (div_left_inj₀ (sub_ne_zero.mpr haR.ne')).mp he
  linarith

private theorem gapTime_surjOn {a R : ℝ} (haR : a < R) : SurjOn (gapTime a R) (Icc a R) univ := by
  intro t _
  let u := R - (R-a) * (t : ℝ)
  have hn := mul_nonneg (sub_nonneg.mpr haR.le) t.property.1
  have hp := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr haR.le)
  have hu : u ∈ Icc a R := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  refine ⟨u,hu,Subtype.ext ?_⟩
  rw [gapTime_value haR hu]
  apply (div_eq_iff (sub_ne_zero.mpr haR.ne')).mpr
  dsimp [u]
  ring

private theorem cylPolar_band_image (R : ℝ) :
    cylPolar '' positiveBand R = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp R} := by
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [mem_ofPred_eq,norm_cylPolar,← Real.exp_zero,Real.exp_le_exp,Real.exp_le_exp]
    exact hq.2
  · rintro ⟨hl,hu⟩
    have hz : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hm : z ∈ range cylPolar := cylPolar_range.symm ▸ (show z ∈ {x | x ≠ 0} from hz)
    obtain ⟨q,hq⟩ := hm
    rw [← hq,norm_cylPolar,← Real.exp_zero,Real.exp_le_exp] at hl
    rw [← hq,norm_cylPolar,Real.exp_le_exp] at hu
    exact ⟨q,⟨mem_univ _,hl,hu⟩,hq⟩

/-- Given an open bicollar fixing the zero section, preserving the positive
side and with image below `R`, and heights `0 < a < R`, extend its truncation
to a homeomorphism of the closed positive band, fixing the boundary circles
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_positive_bicollar_band (J : Circle × ℝ → Circle × ℝ)
    (hJ : IsOpenEmbedding J) (h0 : ∀ w, J (w, 0) = (w, 0))
    (hpos : ∀ q, 0 < (J q).2 ↔ 0 < q.2) {a R : ℝ} (ha : 0 < a) (haR : a < R)
    (hRJ : ∀ q, (J q).2 < R) :
    ∃ E : positiveBand R ≃ₜ positiveBand R,
      (∀ q : positiveBand R, q.val.2 ≤ a → (E q).val = J q.val) ∧
      ∀ q : positiveBand R, q.val.2 = R → E q = q := by
  obtain ⟨F,hF0,hF1⟩ := exists_positive_bicollar_gap J hJ h0 hpos ha (fun _ ↦ hRJ _)
  let K := positiveCap J a
  let C := capEdge J a
  let L : Circle × ℝ → ℂ := cylPolar ∘ J
  let G (q : Circle × ℝ) :=
    if q.2 ≤ a then L q else (F (q.1,gapTime a R q.2)).val
  have hL : IsOpenEmbedding L := cylPolar_open.comp hJ
  have hG₀ (q : Circle × ℝ) (hq : q.2 ≤ a) : G q = L q := ite_eq_left hq
  have hG₁ (q : Circle × ℝ) (hq : a ≤ q.2) : G q = (F (q.1,gapTime a R q.2)).val := by
    rcases hq.eq_or_lt with he | ht
    · rw [hG₀ q he.ge,← he,gapTime_inner haR,hF1]
      exact congrArg L (Prod.ext rfl he.symm)
    · exact ite_eq_right ht.not_ge
  have hGC : Continuous G := by
    let A : Set (Circle × ℝ) := {q | q.2 ≤ a}
    let B : Set (Circle × ℝ) := {q | a ≤ q.2}
    have hAB : A ∪ B = univ := eq_univ_of_forall fun q ↦ le_total q.2 a
    rw [← continuousOn_univ,← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_snd continuous_const) (isClosed_le continuous_const continuous_snd)
    · exact hL.continuous.continuousOn.congr fun q hq ↦ hG₀ q hq
    · have hcont : Continuous fun q : Circle × ℝ ↦ (F (q.1,gapTime a R q.2)).val :=
        continuous_subtypeVal.comp
          (F.continuous.comp (continuous_fst.prodMk ((gapTime_cont a R).comp continuous_snd)))
      exact hcont.continuousOn.congr fun q hq ↦ hG₁ q hq
  have hdisc : closedBall 0 1 ⊆ K \ C := by
    intro z hz
    refine ⟨Or.inl hz,?_⟩
    rintro ⟨w,rfl⟩
    exact (not_lt_of_ge (mem_closedBall_zero_iff.mp hz))
      ((cylPolar_norm_gt_one_iff J hpos (w,a)).mpr ha)
  have hFavoid (w : Circle) (t : I) (ht : t ≠ 1) : (F (w,t)).val ∉ K := by
    intro hK
    have hC : (F (w,t)).val ∈ C := by
      by_contra hc
      exact (F (w,t)).property.2 ⟨hK,hc⟩
    obtain ⟨u,hu⟩ := hC
    have he : F (u,1) = F (w,t) := Subtype.ext ((hF1 u).trans hu)
    exact ht (congrArg Prod.snd (F.injective he)).symm
  have hG_memK (q : Circle × ℝ) (hq : q ∈ positiveBand R) (hqa : q.2 ≤ a) : G q ∈ K := by
    rw [hG₀ q hqa]
    exact Or.inr ⟨q,⟨mem_univ _,hq.2.1,hqa⟩,rfl⟩
  have hG_notK (q : Circle × ℝ) (hq : q ∈ positiveBand R) (hqa : a < q.2) : G q ∉ K := by
    rw [hG₁ q hqa.le]
    refine hFavoid q.1 _ (fun ht ↦ hqa.ne ?_)
    exact (gapTime_injOn haR ⟨hqa.le,hq.2.2⟩ ⟨le_rfl,haR.le⟩
      (ht.trans (gapTime_inner haR).symm)).symm
  have hGinj : InjOn G (positiveBand R) := by
    intro q hq v hv he
    rcases le_or_gt q.2 a with hqa | hqa <;> rcases le_or_gt v.2 a with hva | hva
    · exact hL.injective ((hG₀ q hqa).symm.trans (he.trans (hG₀ v hva)))
    · exact False.elim (hG_notK v hv hva (he ▸ hG_memK q hq hqa))
    · exact False.elim (hG_notK q hq hqa (he.symm ▸ hG_memK v hv hva))
    · have hF : F (q.1,gapTime a R q.2) = F (v.1,gapTime a R v.2) :=
        Subtype.ext ((hG₁ q hqa.le).symm.trans (he.trans (hG₁ v hva.le)))
      have ht := F.injective hF
      exact Prod.ext (congrArg (fun x : Circle × I ↦ x.1) ht)
        (gapTime_injOn haR ⟨hqa.le,hq.2.2⟩ ⟨hva.le,hv.2.2⟩ (congrArg Prod.snd ht))
  have hGrange : G '' positiveBand R = cylPolar '' positiveBand R := by
    rw [cylPolar_band_image]
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      rcases le_or_gt q.2 a with hqa | hqa
      · rw [hG₀ q hqa]
        change 1 ≤ ‖cylPolar (J q)‖ ∧ ‖cylPolar (J q)‖ ≤ Real.exp R
        rw [norm_cylPolar,← Real.exp_zero,Real.exp_le_exp,Real.exp_le_exp]
        refine ⟨?_,(hRJ q).le⟩
        rcases hq.2.1.eq_or_lt with hz | hz
        · have hz' : q = (q.1,0) := Prod.ext rfl hz.symm
          rw [hz',h0]
        · exact ((hpos q).mpr hz).le
      · rw [hG₁ q hqa.le]
        let z := F (q.1,gapTime a R q.2)
        exact ⟨le_of_not_gt fun h ↦ z.property.2 (hdisc (mem_closedBall_zero_iff.mpr h.le)),
          mem_closedBall_zero_iff.mp z.property.1⟩
    · rintro ⟨hl,hu⟩
      by_cases hk : z ∈ K
      · rcases hk with hD | ⟨q,hq,rfl⟩
        · have hz := le_antisymm (mem_closedBall_zero_iff.mp hD) hl
          obtain ⟨w,hw⟩ := center_preimage J h0 hz
          exact ⟨(w,0),⟨mem_univ _,le_rfl,(ha.trans haR).le⟩,
            (hG₀ _ ha.le).trans hw⟩
        · exact ⟨q,⟨mem_univ _,hq.2.1,hq.2.2.trans haR.le⟩,hG₀ q hq.2.2⟩
      · have hz : z ∈ closedBall 0 (Real.exp R) \ (positiveCap J a \ capEdge J a) :=
          ⟨mem_closedBall_zero_iff.mpr hu,fun h ↦ hk h.1⟩
        obtain ⟨⟨w,t⟩,ht⟩ := F.surjective ⟨z,hz⟩
        obtain ⟨u,hu,htu⟩ := gapTime_surjOn haR (mem_univ t)
        refine ⟨(w,u),⟨mem_univ _,ha.le.trans hu.1,hu.2⟩,?_⟩
        rw [hG₁ _ hu.1,htu]
        exact congrArg Subtype.val ht
  let G' : positiveBand R → ℂ := G ∘ Subtype.val
  let P' : positiveBand R → ℂ := cylPolar ∘ Subtype.val
  have hcompact : IsCompact (positiveBand R) := isCompact_univ.prod isCompact_Icc
  let posBandCompact : CompactSpace (positiveBand R) := isCompact_iff_compactSpace.mp hcompact
  have hG' : IsEmbedding G' :=
    ((hGC.comp continuous_subtypeVal).isClosedEmbedding hGinj.injective).isEmbedding
  have hP' : IsEmbedding P' := cylPolar_open.isEmbedding.comp IsEmbedding.subtypeVal
  have hrange : range G' = range P' := by
    simpa only [G',P',range_comp,Subtype.range_coe] using hGrange
  let E := (hG'.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans hP'.toHomeomorph.symm
  have hE (q : positiveBand R) : cylPolar (E q).val = G q.val := by
    have he := hP'.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr hrange) (hG'.toHomeomorph q))
    exact congrArg Subtype.val he
  refine ⟨E,fun q hq ↦ cylPolar_open.injective ((hE q).trans (hG₀ q.val hq)),?_⟩
  intro q hq
  apply Subtype.ext
  apply cylPolar_open.injective
  have hx : a ≤ q.val.2 := by rw [hq]; exact haR.le
  rw [hE,hG₁ q.val hx,hq,gapTime_outer haR,hF0]
  exact congrArg cylPolar (Prod.ext rfl hq.symm)

/-! ## Extension over the cylinder and the marked surface -/

private def extendClosedFun {X : Type*} [TopologicalSpace X] {A : Set X}
    (E : A ≃ₜ A) (x : X) : X := by
  classical
  exact if hx : x ∈ A then (E ⟨x,hx⟩).val else x

private theorem extendClosedFun_inside {X : Type*} [TopologicalSpace X] {A : Set X}
    (E : A ≃ₜ A) (x : A) : extendClosedFun E x.val = (E x).val :=
  dite_eq_left x.property

private theorem extendClosedFun_outside {X : Type*} [TopologicalSpace X] {A : Set X}
    (E : A ≃ₜ A) {x : X} (hx : x ∉ A) : extendClosedFun E x = x :=
  dite_eq_right hx

private theorem extendClosedFun_continuous {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) (E : A ≃ₜ A) (hfront : ∀ x : A, x.val ∉ interior A → E x = x) :
    Continuous (extendClosedFun E) := by
  have hc : A ∪ (interior A)ᶜ = univ := eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · exact Or.inr (fun h ↦ hx (interior_subset h))
  rw [← continuousOn_univ,← hc]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA isOpen_interior.isClosed_compl
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp E.continuous).congr fun x ↦ (extendClosedFun_inside E x).symm
  · refine continuous_id.continuousOn.congr fun x hx ↦ ?_
    by_cases h : x ∈ A
    · rw [extendClosedFun_inside E (⟨x,h⟩ : A),hfront ⟨x,h⟩ hx]
      rfl
    · exact extendClosedFun_outside E h

private theorem extendClosedFun_inverse {X : Type*} [TopologicalSpace X] {A : Set X}
    (E : A ≃ₜ A) : LeftInverse (extendClosedFun E.symm) (extendClosedFun E) := by
  intro x
  by_cases hx : x ∈ A
  · rw [extendClosedFun_inside E (⟨x,hx⟩ : A),extendClosedFun_inside E.symm (E ⟨x,hx⟩),
      E.symm_apply_apply]
  · rw [extendClosedFun_outside E hx,extendClosedFun_outside E.symm hx]

private def extendClosed {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) (E : A ≃ₜ A) (hfront : ∀ x : A, x.val ∉ interior A → E x = x) :
    X ≃ₜ X where
  toFun := extendClosedFun E
  invFun := extendClosedFun E.symm
  left_inv := extendClosedFun_inverse E
  right_inv := extendClosedFun_inverse E.symm
  continuous_toFun := extendClosedFun_continuous hA E hfront
  continuous_invFun := extendClosedFun_continuous hA E.symm fun x hx ↦
    E.symm_apply_eq.mpr (hfront x hx).symm

private theorem exists_positive_bicollar_extension (J : Circle × ℝ → Circle × ℝ)
    (hJ : IsOpenEmbedding J) (h0 : ∀ w, J (w, 0) = (w, 0))
    (hpos : ∀ q, 0 < (J q).2 ↔ 0 < q.2) {a R : ℝ} (ha : 0 < a) (haR : a < R)
    (hRJ : ∀ q, (J q).2 < R) :
    ∃ E : (Circle × ℝ) ≃ₜ (Circle × ℝ),
      (∀ q, 0 ≤ q.2 → q.2 ≤ a → E q = J q) ∧
      (∀ q, q.2 ≤ 0 → E q = q) ∧ (∀ q, R ≤ q.2 → E q = q) := by
  obtain ⟨E,hE,hEtop⟩ := exists_positive_bicollar_band J hJ h0 hpos ha haR hRJ
  have hE0 (q : positiveBand R) (hq : q.val.2 = 0) : E q = q := by
    apply Subtype.ext
    have leq : q.val.2 ≤ a := hq ▸ ha.le
    rw [hE q leq]
    have he : q.val = (q.val.1,0) := Prod.ext rfl hq
    exact (congrArg J he).trans ((h0 q.val.1).trans he.symm)
  have hpart : {q : Circle × ℝ | q.2 ∈ Ioo 0 R} ⊆ interior (positiveBand R) :=
    interior_maximal (fun q hq ↦ ⟨mem_univ _,hq.1.le,hq.2.le⟩)
      (isOpen_Ioo.preimage continuous_snd)
  have hc : IsClosed (positiveBand R) := isClosed_univ.prod isClosed_Icc
  have hfront (q : positiveBand R) (hq : q.val ∉ interior (positiveBand R)) : E q = q := by
    rcases q.property.2.1.eq_or_lt with h | h
    · exact hE0 q h.symm
    rcases q.property.2.2.lt_or_eq with k | k
    · exact (hq (hpart ⟨h,k⟩)).elim
    · exact hEtop q k
  let G := extendClosed hc E hfront
  have hin (q : positiveBand R) : G q.val = (E q).val := extendClosedFun_inside E q
  have hout {q : Circle × ℝ} (hq : q ∉ positiveBand R) : G q = q :=
    extendClosedFun_outside E hq
  refine ⟨G,?_,?_,?_⟩
  · intro q hl hu
    exact (hin ⟨q,⟨mem_univ _,hl,hu.trans haR.le⟩⟩).trans
      (hE ⟨q,⟨mem_univ _,hl,hu.trans haR.le⟩⟩ hu)
  · intro q hq
    rcases hq.lt_or_eq with hq | hq
    · exact hout (fun h ↦ hq.not_ge h.2.1)
    · let q₀ : positiveBand R := ⟨q,⟨mem_univ _,hq.ge,hq.le.trans (ha.trans haR).le⟩⟩
      exact (hin q₀).trans (congrArg Subtype.val (hE0 q₀ hq))
  · intro q hq
    rcases hq.eq_or_lt with hq | hq
    · let q₀ : positiveBand R :=
        ⟨q,⟨mem_univ _,(ha.trans haR).le.trans hq.le,hq.ge⟩⟩
      exact (hin q₀).trans (congrArg Subtype.val (hEtop q₀ hq.symm))
    · exact hout (fun h ↦ hq.not_ge h.2.2)

private def reflectDepth : (Circle × ℝ) ≃ₜ (Circle × ℝ) :=
  (Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)

private theorem reflectDepth_involutive : Involutive reflectDepth := by
  intro q
  exact Prod.ext rfl (neg_neg q.2)

/-- Given an open cylinder bicollar fixing the zero section, preserving both
signs, and with image in the band `|q.2| < R` for `0 < R`, extend it near
the zero section by a cylinder homeomorphism equal to the identity outside
that band
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_relative_open_bicollar_extension
    (J : Circle × ℝ → Circle × ℝ) (hJ : IsOpenEmbedding J)
    (h0 : ∀ w, J (w, 0) = (w, 0))
    (hpos : ∀ q, 0 < (J q).2 ↔ 0 < q.2)
    (hneg : ∀ q, (J q).2 < 0 ↔ q.2 < 0)
    {R : ℝ} (hR : 0 < R) (hthin : ∀ q, |(J q).2| < R) :
    ∃ a : ℝ, 0 < a ∧ a < R ∧ ∃ E : (Circle × ℝ) ≃ₜ (Circle × ℝ),
      (∀ q, |q.2| ≤ a → E q = J q) ∧ (∀ q, R ≤ |q.2| → E q = q) := by
  let a := R / 2
  have ha : 0 < a := half_pos hR
  have haR : a < R := half_lt_self hR
  obtain ⟨Epos,posAgree,posLeft,posRight⟩ := exists_positive_bicollar_extension J hJ h0 hpos ha haR
    (fun q ↦ (abs_lt.mp (hthin q)).2)
  let J' := reflectDepth ∘ J ∘ reflectDepth
  have hJ' : IsOpenEmbedding J' := reflectDepth.isOpenEmbedding.comp
    (hJ.comp reflectDepth.isOpenEmbedding)
  have h0' (w : Circle) : J' (w,0) = (w,0) := by
    change reflectDepth (J (w,-(0:ℝ))) = _
    rw [neg_zero,h0]
    exact Prod.ext rfl neg_zero
  have hpos' (q : Circle × ℝ) : 0 < (J' q).2 ↔ 0 < q.2 := by
    change 0 < -(J (reflectDepth q)).2 ↔ 0 < q.2
    rw [neg_pos,hneg]
    exact neg_lt_zero
  have hthin' (q : Circle × ℝ) : (J' q).2 < R := by
    change -(J (reflectDepth q)).2 < R
    linarith [(abs_lt.mp (hthin (reflectDepth q))).1]
  obtain ⟨E',h',h'left,h'right⟩ :=
    exists_positive_bicollar_extension J' hJ' h0' hpos' ha haR hthin'
  let Eneg := reflectDepth.trans (E'.trans reflectDepth)
  have negAgree (q : Circle × ℝ) (hq : q.2 ≤ 0) (haq : -q.2 ≤ a) : Eneg q = J q := by
    change reflectDepth (E' (reflectDepth q)) = J q
    rw [h' (reflectDepth q) (neg_nonneg.mpr hq) haq]
    change reflectDepth (reflectDepth (J (reflectDepth (reflectDepth q)))) = J q
    rw [reflectDepth_involutive,reflectDepth_involutive]
  have negRight (q : Circle × ℝ) (hq : 0 ≤ q.2) : Eneg q = q := by
    change reflectDepth (E' (reflectDepth q)) = _
    rw [h'left (reflectDepth q) (neg_nonpos.mpr hq),reflectDepth_involutive]
  have negLeft (q : Circle × ℝ) (hq : R ≤ -q.2) : Eneg q = q := by
    change reflectDepth (E' (reflectDepth q)) = _
    rw [h'right (reflectDepth q) hq,reflectDepth_involutive]
  refine ⟨a,ha,haR,Eneg.trans Epos,?_,?_⟩
  · intro q hq
    rcases le_or_gt 0 q.2 with hz | hz
    · rw [Homeomorph.trans_apply,negRight q hz]
      exact posAgree q hz ((le_abs_self _).trans hq)
    · rw [Homeomorph.trans_apply,negAgree q hz.le ((neg_le_abs _).trans hq)]
      exact posLeft (J q) ((hneg q).mpr hz).le
  · intro q hq
    rcases le_or_gt 0 q.2 with hz | hz
    · rw [Homeomorph.trans_apply,negRight q hz]
      exact posRight q (by rwa [abs_of_nonneg hz] at hq)
    · rw [Homeomorph.trans_apply,negLeft q (by rwa [abs_of_neg hz] at hq)]
      exact posLeft q hz.le

/-- Given a full-source partial homeomorphism fixing the zero section,
preserving both signs and with image in the prescribed positive-width band,
construct the relative cylinder extension
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_relative_partial_bicollar_extension
    (J : OpenPartialHomeomorph (Circle × ℝ) (Circle × ℝ)) (hsource : J.source = univ)
    (h0 : ∀ w, J (w, 0) = (w, 0))
    (hpos : ∀ q, 0 < (J q).2 ↔ 0 < q.2)
    (hneg : ∀ q, (J q).2 < 0 ↔ q.2 < 0)
    {R : ℝ} (hR : 0 < R) (hthin : ∀ q, |(J q).2| < R) :
    ∃ a : ℝ, 0 < a ∧ a < R ∧ ∃ E : (Circle × ℝ) ≃ₜ (Circle × ℝ),
      (∀ q, |q.2| ≤ a → E q = J q) ∧ (∀ q, R ≤ |q.2| → E q = q) := by
  have hm (q : Circle × ℝ) : q ∈ J.source := hsource ▸ mem_univ q
  have hc : Continuous J := continuousOn_univ.mp (hsource ▸ J.continuousOn)
  have hinj : Injective J := fun _ _ he ↦ J.injOn (hm _) (hm _) he
  have hop : IsOpenMap J := fun _ ho ↦ J.isOpen_image_of_subset_source ho (fun q _ ↦ hm q)
  exact exists_relative_open_bicollar_extension J
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj hop) h0 hpos hneg hR hthin

/-- Given a cylinder homeomorphism equal to the identity for `R ≤ |q.2|`,
extend it at the specified marked cuff, fixing the complement of the open band
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_marked_cuff_extension_at_of_cylinder (j : Fin 3) (E : (Circle × ℝ) ≃ₜ (Circle × ℝ))
    {R : ℝ} (hfar : ∀ q, R ≤ |q.2| → E q = q) :
    ∃ H : MarkedSurface ≃ₜ MarkedSurface,
      (∀ q, H (cuffInclusion j q) = cuffInclusion j (E q)) ∧
      ∀ x ∉ cuffInclusion j '' {q | |q.2| < R}, H x = x := by
  let c := cuffInclusion j
  let B : Set (Circle × ℝ) := univ ×ˢ Icc (-R) R
  let A := c '' B
  have hb (q : Circle × ℝ) : q ∈ B ↔ |q.2| ≤ R := by
    change (q ∈ univ ×ˢ Icc (-R) R) ↔ _
    simp [abs_le]
  have hB (q : Circle × ℝ) : q ∈ B ↔ E q ∈ B := by
    constructor
    · intro hq
      by_contra hn
      have hf : E (E q) = E q := hfar _ (le_of_lt (not_le.mp (hn ∘ (hb (E q)).mpr)))
      exact hn ((E.injective hf).symm ▸ hq)
    · intro hq
      by_contra hn
      have hf : E q = q := hfar _ (le_of_lt (not_le.mp (hn ∘ (hb q).mpr)))
      exact hn (hf ▸ hq)
  let d := E.subtype hB
  have hi : IsOpenEmbedding c := isOpenEmbedding_cuffInclusion j
  have hBc : IsCompact B := isCompact_univ.prod isCompact_Icc
  have hAc : IsClosed A := (hBc.image hi.continuous).isClosed
  have hEmb : IsEmbedding (c ∘ (Subtype.val : B → Circle × ℝ)) :=
    hi.isEmbedding.comp IsEmbedding.subtypeVal
  have hRange : range (c ∘ (Subtype.val : B → Circle × ℝ)) = A := by
    rw [range_comp,Subtype.range_coe]
  let e := hEmb.toHomeomorph.trans (Homeomorph.setCongr hRange)
  have he (q : B) : (e q).val = c q.val := rfl
  let f := e.symm.trans (d.trans e)
  have hf (q : B) : f (e q) = e (d q) := by
    change e (d (e.symm (e q))) = _
    rw [e.symm_apply_apply]
  have hInt : c '' {q | |q.2| < R} ⊆ interior A := by
    apply interior_maximal
    · exact image_mono (fun q hq ↦ (hb q).mpr (show |q.2| < R from hq).le)
    · exact hi.isOpenMap _ (isOpen_lt continuous_snd.abs continuous_const)
  have hfront (x : A) (hx : x.val ∉ interior A) : f x = x := by
    obtain ⟨q,rfl⟩ := e.surjective x
    have hr : R ≤ |q.val.2| := le_of_not_gt fun h ↦
      hx (hInt ⟨q.val,h,rfl⟩)
    rw [hf,show d q = q from Subtype.ext (hfar q.val hr)]
  let H := extendClosed hAc f hfront
  have hH (q : Circle × ℝ) : H (c q) = c (E q) := by
    by_cases hq : q ∈ B
    · let q₀ : B := ⟨q,hq⟩
      change extendClosedFun f (e q₀).val = c (E q)
      rw [extendClosedFun_inside f (e q₀),hf,he]
      rfl
    · have hnot : c q ∉ A := by
        rintro ⟨q',hq',heq⟩
        exact hq (hi.injective heq ▸ hq')
      change extendClosedFun f (c q) = _
      rw [extendClosedFun_outside f hnot]
      exact congrArg c (hfar q (le_of_lt (not_le.mp (hq ∘ (hb q).mpr)))).symm
  refine ⟨H,hH,?_⟩
  intro x hx
  by_cases hxA : x ∈ A
  · obtain ⟨q,hq,rfl⟩ := hxA
    rw [hH,hfar q (le_of_not_gt fun h ↦ hx ⟨q,h,rfl⟩)]
  · exact extendClosedFun_outside f hxA

/-- Given a cylinder homeomorphism equal to the identity for `R ≤ |q.2|`,
extend it at the marked external cuff, fixing the complement of the open band
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_marked_cuff_extension_of_cylinder (E : (Circle × ℝ) ≃ₜ (Circle × ℝ))
    {R : ℝ} (hfar : ∀ q, R ≤ |q.2| → E q = q) :
    ∃ H : MarkedSurface ≃ₜ MarkedSurface,
      (∀ q, H (cuffInclusion 2 q) = cuffInclusion 2 (E q)) ∧
      ∀ x ∉ cuffInclusion 2 '' {q | |q.2| < R}, H x = x :=
  exists_marked_cuff_extension_at_of_cylinder 2 E hfar

/-- Given a full-source partial homeomorphism fixing the zero section,
preserving both signs and with image in a positive-width band, extend it near
the standard external cuff to a relative homeomorphism of the marked surface
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_relative_marked_cuff_bicollar_extension
    (J : OpenPartialHomeomorph (Circle × ℝ) (Circle × ℝ)) (hsource : J.source = univ)
    (h0 : ∀ w, J (w, 0) = (w, 0))
    (hpos : ∀ q, 0 < (J q).2 ↔ 0 < q.2)
    (hneg : ∀ q, (J q).2 < 0 ↔ q.2 < 0)
    {R : ℝ} (hR : 0 < R) (hthin : ∀ q, |(J q).2| < R) :
    ∃ a : ℝ, 0 < a ∧ a < R ∧ ∃ H : MarkedSurface ≃ₜ MarkedSurface,
      (∀ q, |q.2| ≤ a → H (cuffInclusion 2 q) = cuffInclusion 2 (J q)) ∧
      ∀ x ∉ cuffInclusion 2 '' {q | |q.2| < R}, H x = x := by
  obtain ⟨a,ha,haR,E,hE,hfar⟩ :=
    exists_relative_partial_bicollar_extension J hsource h0 hpos hneg hR hthin
  obtain ⟨H,hH,hHfar⟩ := exists_marked_cuff_extension_of_cylinder E hfar
  exact ⟨a,ha,haR,H,fun q hq ↦ (hH q).trans (congrArg (cuffInclusion 2) (hE q hq)),hHfar⟩

end ExoticS4.KnotBar.StandardMarking
