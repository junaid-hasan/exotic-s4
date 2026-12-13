module

public import ExoticS4.Paper.Manifold.ProductBarPants
public import ExoticS4.Paper.Manifold.BarSelfTransport

/-!
# The opposite-pants path in torus coordinates

In the product handle bar, a transverse return at the vertical self cuff
can be slid to a parallel at the midpoint of the other pants. Both basing
paths start at the same torus foot of the external strip (X l.750–756).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

/-- Torus feet of the pants on the positive sheet, cut along the horizontal circle. -/
def horizontalPantsFeet : Set cutTorus := {q | q.val.2 ≠ 1}

/-- Torus feet of the pants on the negative sheet, cut along the vertical circle. -/
def verticalPantsFeet : Set cutTorus := {q | q.val.1 ≠ 1}

/-- The actual torus coordinate identifies the positive pants with its feet. -/
def horizontalPantsFeetHomeomorph : roundedPants true ≃ₜ horizontalPantsFeet :=
  (signedSheetDiffeomorph (sheetSign true) (sheetSign_sq true)).toHomeomorph.subtype
    (fun _ ↦ Iff.rfl)

/-- The actual torus coordinate identifies the negative pants with its feet. -/
def verticalPantsFeetHomeomorph : roundedPants false ≃ₜ verticalPantsFeet :=
  (signedSheetDiffeomorph (sheetSign false) (sheetSign_sq false)).toHomeomorph.subtype
    (fun _ ↦ Iff.rfl)

private def feetInclusion (S : Set cutTorus) : C(S, cutTorus) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

private theorem circle_re_ge_neg_one (u : Circle) : -1 ≤ (u : ℂ).re :=
  (abs_le.mp (by simpa using Complex.abs_re_le_norm (u : ℂ))).1

private def torusColumn (u : Circle) (hu : (1 / 2 : ℝ) < 1 + (u : ℂ).re) :
    C(Circle, cutTorus) :=
  ⟨fun v ↦ ⟨(u, v), by
    change 1 / 2 < torusRadiusSq (u, v)
    unfold torusRadiusSq
    linarith [circle_re_ge_neg_one v]⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩

private def torusRow (v : Circle) (hv : (1 / 2 : ℝ) < 1 + (v : ℂ).re) :
    C(Circle, cutTorus) :=
  ⟨fun u ↦ ⟨(u, v), by
    change 1 / 2 < torusRadiusSq (u, v)
    unfold torusRadiusSq
    linarith [circle_re_ge_neg_one u]⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

private theorem externalFoot_real :
    (((externalCuffCollar (1, 1)).val.val.1.1 : Circle) : ℂ).re = -1 / 4 := by
  let b := externalCuffCollar (1, 1)
  have hb := (Set.ext_iff.mp roundedCore_boundary b.val).mp b.property
  have hheight : b.val.val.2 = 1 / 2 := by
    rw [show b.val.val.2 = _ from externalCuffCollar_height 1 1, Real.arctan_one]
    field_simp [Real.pi_ne_zero]; norm_num
  change b.val.val.2 ^ 2 + 1 / 2 - torusRadiusSq b.val.val.1 = 0 at hb
  rw [hheight] at hb
  have hfoot : b.val.val.1.2 = (-1 : Circle) := externalCuffCollar_one_torus_snd 1
  simp only [torusRadiusSq, hfoot, Circle.coe_neg, Circle.coe_one, Complex.neg_re,
    Complex.one_re] at hb
  change (b.val.val.1.1 : ℂ).re = -1 / 4
  linarith

/-- The first torus coordinate at the common foot of the two marked external parallels. -/
def externalReference : slitCircle :=
  ⟨(externalCuffCollar (1, 1)).val.val.1.1, fun h ↦ by
    have hh := externalFoot_real
    rw [h] at hh
    norm_num at hh⟩

/-- The foot on the real half-angle ray lies outside the removed disk. -/
theorem externalReference_radius : (1 / 2 : ℝ) < 1 + (externalReference.val : ℂ).re := by
  change (1 / 2 : ℝ) < 1 + (((externalCuffCollar (1, 1)).val.val.1.1 : Circle) : ℂ).re
  rw [externalFoot_real]
  norm_num

/-- Both marked external parallels have the same torus foot at their angular basepoint. -/
theorem externalReference_torus (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (externalCuffCollar (1, s)).val.val.1 = (externalReference.val, -1) := by
  rcases hs with rfl | rfl
  · exact Prod.ext rfl (externalCuffCollar_one_torus_snd 1)
  · rw [externalCuffCollar_torus_neg]
    exact Prod.ext rfl (externalCuffCollar_one_torus_snd 1)

private def middleCircle : Circle := Circle.exp (Real.pi / 2)

private theorem middleCircle_re : (middleCircle : ℂ).re = 0 := by
  simp [middleCircle, Circle.coe_exp]

private theorem middleCircle_ne_one : middleCircle ≠ 1 := by
  intro h
  have := middleCircle_re
  rw [h] at this
  norm_num at this

private def middleSlit : slitCircle := ⟨middleCircle, middleCircle_ne_one⟩

private def middleRow : C(Circle, cutTorus) :=
  torusRow middleCircle (by rw [middleCircle_re]; norm_num)

private def cuffRow : C(Circle, cutTorus) := torusRow 1 (by norm_num)

private theorem slitCircle_pathConnected : PathConnectedSpace slitCircle := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  let e := (TauCeti.stereographicDiffeomorph (n := 1) (1 : Circle)).toHomeomorph
  exact e.symm.pathConnectedSpace

private def slitPath (u v : slitCircle) : Path u.val v.val :=
  letI := slitCircle_pathConnected
  (PathConnectedSpace.joined u v).somePath.map continuous_subtypeVal

private theorem slitPath_ne_one (u v : slitCircle) (t : I) : slitPath u v t ≠ 1 := by
  let := slitCircle_pathConnected
  exact ((PathConnectedSpace.joined u v).somePath t).property

private def liftFootPath {S : Set cutTorus} {a b : cutTorus} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ S) :
    Path (⟨a, γ.source ▸ hγ 0⟩ : S) ⟨b, γ.target ▸ hγ 1⟩ where
  toFun t := ⟨γ t, hγ t⟩
  continuous_toFun := γ.continuous.subtype_mk _
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

private theorem liftFootPath_map {S : Set cutTorus} {a b : cutTorus} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ S) :
    (liftFootPath γ hγ).map (feetInclusion S).continuous = γ :=
  Path.ext (funext fun _ ↦ rfl)

private theorem trans_mem {X : Type*} [TopologicalSpace X] {S : Set X} {a b c : X}
    {γ : Path a b} {δ : Path b c} (hγ : ∀ t, γ t ∈ S) (hδ : ∀ t, δ t ∈ S) :
    ∀ t, γ.trans δ t ∈ S := by
  intro t
  rw [Path.trans_apply]
  split_ifs <;> first | exact hγ _ | exact hδ _

private theorem slide_return {X : Type*} [TopologicalSpace X] {a b c d : X}
    {left : Path a c} {right : Path b d} {short : Path a b} {across : Path c d}
    (long : Path a b) (h : (short.trans right).Homotopic (left.trans across)) :
    PathGroup.conjPath left
      (pathClass (((left.symm.trans long).trans right).trans across.symm)) =
        pathClass (long.trans short.symm) := by
  let Q := @Path.Homotopic.Quotient X _
  let s : Q a b := .mk short
  let l : Q a c := .mk left
  let r : Q b d := .mk right
  let g : Q c d := .mk across
  have hq : s.trans r = l.trans g := Path.Homotopic.Quotient.eq.mpr h
  have hret : r.trans g.symm = s.symm.trans l := by
    have he := congrArg (fun v : Q a d ↦ s.symm.trans (v.trans g.symm)) hq
    rw [Path.Homotopic.Quotient.trans_assoc s r,
      ← Path.Homotopic.Quotient.trans_assoc s.symm s, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_assoc l g,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl] at he
    exact he
  let d' : Q a b := .mk long
  have hc : l.trans (l.symm.trans (d'.trans (r.trans g.symm))) = d'.trans (r.trans g.symm) := by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  apply conjPath_eq_of_homotopic
  rw [← Path.Homotopic.Quotient.eq]
  change (d'.trans s.symm).trans l = l.trans (((l.symm.trans d').trans r).trans g.symm)
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [hc, hret]

set_option backward.isDefEq.respectTransparency false in
/-- The detour through the vertical slit, closed by the transverse self-cuff arc,
rebases into the horizontal slit at the external strip's common torus foot.
The two feet of the transverse arc avoid the vertical cut and the whole arc is
in the band of real part greater than one half (X l.750–756). -/
theorem oppositePants_torusPaths (e u₀ u₁ : slitCircle)
    (he : (1 / 2 : ℝ) < 1 + (e.val : ℂ).re)
    (h₀ : (1 / 2 : ℝ) < (u₀.val : ℂ).re) (h₁ : (1 / 2 : ℝ) < (u₁.val : ℂ).re)
    (transverse : Path u₀.val u₁.val) (htransverse : ∀ t, (1 / 2 : ℝ) < (transverse t : ℂ).re) :
    let E := torusColumn e.val he slitCenter.val
    let A := cuffRow u₀.val
    let B := cuffRow u₁.val
    let incV := feetInclusion verticalPantsFeet
    let incH := feetInclusion horizontalPantsFeet
    let eH : horizontalPantsFeet := ⟨E, by
      change (-1 : Circle) ≠ 1
      exact slitCenter.property⟩
    ∃ (ρ : Path (⟨E, e.property⟩ : verticalPantsFeet) ⟨A, u₀.property⟩)
      (δ : Path (⟨A, u₀.property⟩ : verticalPantsFeet) ⟨B, u₁.property⟩),
      PathGroup.conjPath (ρ.map incV.continuous)
        (pathClass ((δ.map incV.continuous).trans (transverse.map cuffRow.continuous).symm)) ∈
          (PathGroup.map incH eH).range := by
  intro E A B incV incH eH
  let enter := (slitPath slitCenter middleSlit).map (torusColumn e.val he).continuous
  let approach := (slitPath e u₀).map middleRow.continuous
  let lead : Path E (middleRow u₀.val) := enter.trans approach
  let rise : Path middleCircle 1 := Circle.path middleCircle 1
  let left : Path (middleRow u₀.val) A :=
    rise.map (torusColumn u₀.val (by linarith)).continuous
  let right : Path (middleRow u₁.val) B :=
    rise.map (torusColumn u₁.val (by linarith)).continuous
  let short := transverse.map middleRow.continuous
  let across : Path A B := transverse.map cuffRow.continuous
  let long := (slitPath u₀ u₁).map middleRow.continuous
  have hleadH : ∀ t, lead t ∈ horizontalPantsFeet :=
    trans_mem (slitPath_ne_one slitCenter middleSlit) (fun _ ↦ middleCircle_ne_one)
  have hleadV : ∀ t, lead t ∈ verticalPantsFeet :=
    trans_mem (fun _ ↦ e.property) (slitPath_ne_one e u₀)
  have hρ : ∀ t, lead.trans left t ∈ verticalPantsFeet :=
    trans_mem hleadV (fun _ ↦ u₀.property)
  have hδ : ∀ t, ((left.symm.trans long).trans right) t ∈ verticalPantsFeet :=
    trans_mem (trans_mem (fun _ ↦ u₀.property) (slitPath_ne_one u₀ u₁)) (fun _ ↦ u₁.property)
  have hm : ∀ t, ((lead.trans (long.trans short.symm)).trans lead.symm) t ∈ horizontalPantsFeet :=
    trans_mem (trans_mem hleadH
      (trans_mem (fun _ ↦ middleCircle_ne_one) (fun _ ↦ middleCircle_ne_one)))
      (fun t ↦ hleadH (unitInterval.symm t))
  let square : C(I × I, cutTorus) :=
    ⟨fun p ↦ torusColumn (transverse p.1) (by linarith [htransverse p.1]) (rise p.2),
      ((transverse.continuous.comp continuous_fst).prodMk
        (rise.continuous.comp continuous_snd)).subtype_mk _⟩
  have hs : (short.trans right).Homotopic (left.trans across) := by
    apply homotopic_of_square square short right left across
    · intro t
      apply Subtype.ext
      exact congrArg (fun v ↦ (transverse t, v)) rise.source.symm
    · intro t
      apply Subtype.ext
      exact congrArg (fun u ↦ (u, rise t)) transverse.target.symm
    · intro t
      apply Subtype.ext
      exact congrArg (fun u ↦ (u, rise t)) transverse.source.symm
    · intro t
      apply Subtype.ext
      exact congrArg (fun v ↦ (transverse t, v)) rise.target.symm
  let lp := (lead.trans (long.trans short.symm)).trans lead.symm
  let loop : Path eH eH := liftFootPath lp hm
  have hmapped : PathGroup.map incH eH (pathClass loop) = pathClass lp :=
    (PathGroup.map_pathClass incH loop).trans (congrArg pathClass (liftFootPath_map lp hm))
  refine ⟨liftFootPath _ hρ, liftFootPath _ hδ, pathClass loop, hmapped.trans ?_⟩
  have hρmap : (liftFootPath _ hρ).map incV.continuous = lead.trans left := liftFootPath_map _ hρ
  have hδmap : (liftFootPath _ hδ).map incV.continuous = (left.symm.trans long).trans right :=
    liftFootPath_map _ hδ
  rw [hρmap, hδmap, PathGroup.conjPath_trans]
  exact (PathGroup.conjPath_pathClass lead (long.trans short.symm)).symm.trans
    (congrArg (PathGroup.conjPath lead) (slide_return long hs).symm)

end

end ExoticS4.KnotBar.ProductBar
