module

public import ExoticS4.Paper.Manifold.StationaryTaper

/-!
# Stationary product coordinates of seam 5

In the stationary C region, all tapered collar restrictions affect only the
positive base radius. Moving the radius at fixed fiber coordinate and base
phase takes a path between height-zero marks into the tapered collar
(X l.505–512, 633–646, 800–811).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.SeamFiveStationary

open BarPantsCollar

/-- The stationary fiber of the C end (X l.505–512). -/
abbrev Fiber := {f : ℂ // f ∉ punctures ∧ 2 < ‖f - 2‖}

/-- The positive base radii of the stationary C chart (X l.505–512). -/
noncomputable abbrev Radius := Ioo (0 : ℝ) (1 / 4)

/-- The C chart as circle phase times fiber coordinate and base radius
(X l.505–512). -/
noncomputable abbrev StationaryProduct := Circle × (Fiber × Radius)

/-- The positive taper radius of the C attaching collar (X l.509–512, 633–646). -/
noncomputable def collarRadius (p : Domain) : Radius :=
  ⟨baseSeamRadius p.2.1 p.2.2, baseSeamRadius_pos p.2.1.property p.2.2,
    (baseSeamRadius_lt_bound p.2.1.property p.2.2).trans
      (by nlinarith [pantsTaper_lt_one (p.2.1 : ℂ)])⟩

private theorem continuous_collarRadius : Continuous collarRadius :=
  ((continuous_const.mul (contDiff_unitSigmoid.continuous.comp
    (continuous_snd.comp continuous_snd))).mul
    (contDiff_pantsTaper.continuous.comp (continuous_subtypeVal.comp
      (continuous_fst.comp continuous_snd)))).subtype_mk _

/-- The actual tapered collar in the stationary product coordinates
(X l.505–512, 633–646). -/
noncomputable def embedCollar : C(Domain, StationaryProduct) :=
  ⟨fun p ↦ (p.1, (⟨seamFiveFiberMap p.2.1, seamFiveFiberMap_mem p.2.1.property⟩,
    collarRadius p)),
    continuous_fst.prodMk
      (((continuous_const.sub ((contDiffOn_outerFiberMap.continuousOn.comp_continuous
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))) (fun p ↦
          p.2.1.property.1))).subtype_mk _).prodMk continuous_collarRadius)⟩

private noncomputable def cProductAtHeightZero : C(StationaryProduct, Domain) :=
  ⟨fun p ↦ (p.1, (⟨seamFiveFiberInv p.2.1,
    seamFiveFiberInv_mem p.2.1.property.1 p.2.1.property.2⟩, 0)),
    continuous_fst.prodMk
      (((contDiffOn_outerFiberInv.continuousOn.comp_continuous
        (continuous_const.sub (continuous_subtypeVal.comp
          (continuous_fst.comp continuous_snd))) (fun p ↦
            show 2 < ‖(2 : ℂ) - p.2.1.val‖ from
              (norm_sub_rev (p.2.1 : ℂ) 2) ▸ p.2.1.property.2)).subtype_mk
              _).prodMk continuous_const)⟩

private theorem cProductAtHeightZero_embed (p : Domain) :
    cProductAtHeightZero (embedCollar p) = (p.1, (p.2.1, 0)) :=
  Prod.ext rfl (Prod.ext (Subtype.ext (seamFiveFiberInv_map p.2.1.property.1)) rfl)

private theorem cProductEmbed_heightZero_fiber (p : StationaryProduct) :
    (embedCollar (cProductAtHeightZero p)).2.1 = p.2.1 :=
  Subtype.ext (seamFiveFiberMap_inv p.2.1.property.2)

private noncomputable def cProductRadiusMotion (u : I) (p : StationaryProduct) : Radius :=
  ⟨AffineMap.lineMap p.2.2.val (collarRadius (cProductAtHeightZero p)).val (u : ℝ),
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 4)).lineMap_mem p.2.2.property
      (collarRadius (cProductAtHeightZero p)).property u.property⟩

private theorem continuous_cProductRadiusMotion :
    Continuous (fun up : I × StationaryProduct ↦ cProductRadiusMotion up.1 up.2) := by
  have h : Continuous (fun up : I × StationaryProduct ↦
      (collarRadius (cProductAtHeightZero up.2) : ℝ)) :=
    continuous_subtypeVal.comp
      (continuous_collarRadius.comp (cProductAtHeightZero.continuous.comp continuous_snd))
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply_ring]
  fun_prop

private noncomputable def cProductNormalizeMotion : C(I × StationaryProduct, StationaryProduct) :=
  ⟨fun up ↦ (up.2.1, (up.2.2.1, cProductRadiusMotion up.1 up.2)),
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        continuous_cProductRadiusMotion)⟩

private theorem cProductNormalizeMotion_zero (p : StationaryProduct) :
    cProductNormalizeMotion (0, p) = p :=
  Prod.ext rfl (Prod.ext rfl (Subtype.ext (AffineMap.lineMap_apply_zero _ _)))

private theorem cProductNormalizeMotion_one (p : StationaryProduct) :
    cProductNormalizeMotion (1, p) = embedCollar (cProductAtHeightZero p) :=
  Prod.ext rfl (Prod.ext (cProductEmbed_heightZero_fiber p).symm
    (Subtype.ext (AffineMap.lineMap_apply_one _ _)))


private theorem cProductNormal_atZeroHeight (p : Domain) (hp : p.2.2 = 0) :
    cProductAtHeightZero (embedCollar p) = p :=
  (cProductAtHeightZero_embed p).trans (Prod.ext rfl (Prod.ext rfl hp.symm))

private theorem cProductNormalizeMotion_fixed (p : Domain) (hp : p.2.2 = 0) (s : I) :
    cProductNormalizeMotion (s, embedCollar p) = embedCollar p := by
  refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
  change AffineMap.lineMap (collarRadius p).val
    (collarRadius (cProductAtHeightZero (embedCollar p))).val (s : ℝ) =
      (collarRadius p).val
  rw [cProductNormal_atZeroHeight p hp, AffineMap.lineMap_apply_ring]
  ring

/-- Any stationary path joining two height-zero collar points is homotopic relative to
its endpoints to a path in the tapered collar (X l.746–760, 800–811). -/
theorem path_from_collar {p q : Domain} (hp : p.2.2 = 0) (hq : q.2.2 = 0)
    (γ : Path (embedCollar p) (embedCollar q)) :
    ∃ δ : Path p q, γ.Homotopic (δ.map embedCollar.continuous) := by
  let δ := (γ.map cProductAtHeightZero.continuous).cast
    (cProductNormal_atZeroHeight p hp).symm (cProductNormal_atZeroHeight q hq).symm
  refine ⟨δ, ⟨{
    toFun := fun st ↦ cProductNormalizeMotion (st.1, γ st.2)
    continuous_toFun := cProductNormalizeMotion.continuous.comp
      (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
    map_zero_left := fun t ↦ cProductNormalizeMotion_zero (γ t)
    map_one_left := fun t ↦ cProductNormalizeMotion_one (γ t)
    prop' := ?_ }⟩⟩
  intro s t ht
  rcases ht with ht | ht
  · rw [Set.mem_singleton_iff.1 ht]
    change cProductNormalizeMotion (s, γ 0) = _
    rw [γ.source, cProductNormalizeMotion_fixed p hp]
    exact γ.source.symm
  · rw [Set.mem_singleton_iff.1 ht]
    change cProductNormalizeMotion (s, γ 1) = _
    rw [γ.target, cProductNormalizeMotion_fixed q hq]
    exact γ.target.symm

end ExoticS4.KnotBar.SeamFiveStationary
