/-
Cycle-free Euler-characteristic and annulus-connectivity helpers for polygon cap closure.
-/
module

public import ExoticS4.Lib.Interfaces.HomotopySphere
public import ExoticS4.Paper.Manifold.OpenGlueVanKampen
public import ExoticS4.Paper.Manifold.PantsDegree
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Circle

/-!
# Topological helpers for polygon cap closure

This module provides the basic Mayer–Vietoris Euler-characteristic and open-annulus
path-connectivity lemmas needed by `PolygonCapClosure` and `PolygonCapFilling` without
pulling in the non-module four-bar manifold stack.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular
open scoped unitInterval

namespace ExoticS4.KnotBar.PolygonCap.Helpers

/-- Rational singular Euler characteristic adds over two disjoint open pieces. -/
theorem euler_disjointCover {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ) (hd : Disjoint U V)
    {a b : ℤ} (hA : HasEulerCharacteristic ℚ U a) (hB : HasEulerCharacteristic ℚ V b) :
    HasEulerCharacteristic ℚ X (a + b) := by
  have hI : HasEulerCharacteristic ℚ ↥(U ∩ V) 0 := by
    rw [disjoint_iff_inter_eq_empty.mp hd]
    exact HasEulerCharacteristic.empty
  have h : univ ⊆ interior U ∪ interior V := by rw [hU.interior_eq, hV.interior_eq, hcover]
  simpa using HasEulerCharacteristic.open_cover h hA hB hI

private def rightArc : Set Circle := {z | 0 < (z : ℂ).re}

private def leftArc : Set Circle := {z | (z : ℂ).re < 0}

private def arcSegment (p : I × rightArc) : ℂ :=
  (1 - (p.1 : ℝ)) • (p.2.val : ℂ) + (p.1 : ℝ) • (1 : ℂ)

private theorem arcSegment_re (p : I × rightArc) : 0 < (arcSegment p).re := by
  have hp : 0 < (p.2.val : ℂ).re := p.2.property
  simp only [arcSegment, Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.one_re, mul_one]
  rcases eq_or_lt_of_le p.1.property.1 with h | h
  · rw [← h, sub_zero, one_mul, add_zero]
    exact hp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr p.1.property.2) hp.le) h

private theorem arcSegment_ne (p : I × rightArc) : arcSegment p ≠ 0 :=
  fun h ↦ by simpa [h] using arcSegment_re p

private theorem rightArc_contractible : ContractibleSpace rightArc := by
  let u : rightArc := ⟨1, by simp [rightArc]⟩
  let H : C(I × rightArc, Circle) :=
    ⟨fun p ↦ PantsShear.circlePhase (arcSegment p) (arcSegment_ne p),
      (PantsShear.contDiffOn_phase.continuousOn.comp_continuous
        (show Continuous arcSegment by unfold arcSegment; fun_prop) arcSegment_ne).subtype_mk _⟩
  have hH (p : I × rightArc) : H p ∈ rightArc := by
    change 0 < (PantsShear.phase (arcSegment p)).re
    rw [PantsShear.phase, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (arcSegment_ne p))) (arcSegment_re p)
  refine (contractible_iff_id_nullhomotopic rightArc).2 ⟨u, ⟨{
    toFun := fun p ↦ ⟨H p, hH p⟩
    continuous_toFun := H.continuous.subtype_mk hH
    map_zero_left := ?_
    map_one_left := ?_
  }⟩⟩
  · intro z
    apply Subtype.ext
    apply Circle.ext
    change PantsShear.phase (arcSegment (0, z)) = (z.val : ℂ)
    simp [arcSegment, PantsShear.phase, Circle.norm_coe]
  · intro z
    apply Subtype.ext
    apply Circle.ext
    change PantsShear.phase (arcSegment (1, z)) = 1
    simp [arcSegment, PantsShear.phase]

private theorem leftArc_contractible : ContractibleSpace leftArc := by
  let e : rightArc ≃ₜ leftArc :=
    (Homeomorph.neg Circle).subtype (fun z ↦ by simp [rightArc, leftArc])
  let _ := rightArc_contractible
  exact e.symm.contractibleSpace

/-- A contractible factor preserves rational singular Euler characteristic. -/
theorem euler_contractibleFactor {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] {e : ℤ} (h : HasEulerCharacteristic ℚ Y e) :
    HasEulerCharacteristic ℚ (X × Y) e := by
  let E : ContinuousMap.HomotopyEquiv (X × Y) Y :=
    ((Classical.choice (ContractibleSpace.hequiv_unit X)).prodCongr
      (ContinuousMap.HomotopyEquiv.refl Y)).trans
      (((Homeomorph.prodComm Unit Y).trans (Homeomorph.prodUnique Y Unit)).toHomotopyEquiv)
  exact HasEulerCharacteristic.homotopyEquiv E.symm h

private theorem euler_prodRight {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] {e : ℤ} (h : HasEulerCharacteristic ℚ X e) :
    HasEulerCharacteristic ℚ (X × Y) e :=
  HasEulerCharacteristic.homeomorph (Homeomorph.prodComm Y X) (euler_contractibleFactor h)

private abbrev upperCircle : Set Circle := TauCeti.CircleArcs.upper
private abbrev lowerCircle : Set Circle := TauCeti.CircleArcs.lower

private instance : ContractibleSpace upperCircle := TauCeti.CircleArcs.contractibleSpace_upper
private instance : ContractibleSpace lowerCircle := TauCeti.CircleArcs.contractibleSpace_lower

open TauCeti.CircleArcs in
/-- A circle factor makes the product's rational singular Euler characteristic zero. -/
theorem euler_circleProd {Y : Type} [TopologicalSpace Y] {e : ℤ}
    (hY : HasEulerCharacteristic ℚ Y e) : HasEulerCharacteristic ℚ (Circle × Y) 0 := by
  let U : Set (Circle × Y) := upperCircle ×ˢ univ
  let V : Set (Circle × Y) := lowerCircle ×ˢ univ
  let L : Set ↥(U ∩ V) := Subtype.val ⁻¹' (leftArc ×ˢ univ)
  let R : Set ↥(U ∩ V) := Subtype.val ⁻¹' (rightArc ×ˢ univ)
  have hU : IsOpen U := isOpen_upper.prod isOpen_univ
  have hV : IsOpen V := isOpen_lower.prod isOpen_univ
  have hUV : univ ⊆ interior U ∪ interior V := by
    rw [hU.interior_eq, hV.interior_eq]
    intro p _
    have hp : p.1 ∈ upperCircle ∪ lowerCircle := upper_union_lower.symm ▸ mem_univ _
    exact hp.elim (fun hp ↦ .inl ⟨hp, trivial⟩) (fun hp ↦ .inr ⟨hp, trivial⟩)
  have hre : Continuous (fun z : Circle ↦ (z : ℂ).re) :=
    Complex.continuous_re.comp (show Continuous (fun z : Circle ↦ (z : ℂ)) from
      continuous_subtypeVal)
  have hL : IsOpen L := ((isOpen_lt hre (continuous_const (y := (0 : ℝ)))).prod
    isOpen_univ).preimage continuous_subtypeVal
  have hR : IsOpen R := ((isOpen_lt (continuous_const (y := (0 : ℝ))) hre).prod
    isOpen_univ).preimage continuous_subtypeVal
  have hLR : L ∪ R = univ := by
    apply eq_univ_of_forall
    intro p
    rcases (re_ne_zero_of_mem_inter ⟨p.property.1.1, p.property.2.1⟩).lt_or_gt with h | h
    · exact .inl ⟨h, trivial⟩
    · exact .inr ⟨h, trivial⟩
  have hd : Disjoint L R := by
    rw [Set.disjoint_left]
    rintro p ⟨hl, -⟩ ⟨hr, -⟩
    change (p.val.1 : ℂ).re < 0 at hl
    change 0 < (p.val.1 : ℂ).re at hr
    exact lt_asymm hl hr
  have hArc (A : Set Circle) (hA : A ⊆ upperCircle ∩ lowerCircle) :
      ↥(Subtype.val ⁻¹' (A ×ˢ (univ : Set Y)) : Set ↥(U ∩ V)) ≃ₜ (A × Y) := by
    let j :=
      (IsEmbedding.subtypeVal (p := fun x : Circle × Y ↦ x ∈ U ∩ V)).homeomorphOfSubsetRange
      (show A ×ˢ (univ : Set Y) ⊆ range (Subtype.val : ↥(U ∩ V) → Circle × Y) from by
        rw [Subtype.range_coe]
        intro p hp
        exact ⟨⟨(hA hp.1).1, trivial⟩, ⟨(hA hp.1).2, trivial⟩⟩)
    exact j.trans ((Homeomorph.Set.prod A univ).trans
      ((Homeomorph.refl A).prodCongr (Homeomorph.Set.univ Y)))
  have memArc {p : Circle} (hn : (p : ℂ).re ≠ 0) : p ∈ upperCircle ∩ lowerCircle :=
    ⟨mem_upper.mpr (fun h ↦ hn (by simp [h])), mem_lower.mpr (fun h ↦ hn (by simp [h]))⟩
  have heL : HasEulerCharacteristic ℚ L e := by
    let _ := leftArc_contractible
    exact HasEulerCharacteristic.homeomorph (hArc leftArc (fun _ hp ↦ memArc (ne_of_lt hp))).symm
      (euler_contractibleFactor hY)
  have heR : HasEulerCharacteristic ℚ R e := by
    let _ := rightArc_contractible
    exact HasEulerCharacteristic.homeomorph (hArc rightArc (fun _ hp ↦ memArc (ne_of_gt hp))).symm
      (euler_contractibleFactor hY)
  have heU : HasEulerCharacteristic ℚ U e :=
    HasEulerCharacteristic.homeomorph
      (((Homeomorph.Set.prod upperCircle univ).trans
        ((Homeomorph.refl upperCircle).prodCongr (Homeomorph.Set.univ Y))).symm)
      (euler_contractibleFactor hY)
  have heV : HasEulerCharacteristic ℚ V e :=
    HasEulerCharacteristic.homeomorph
      (((Homeomorph.Set.prod lowerCircle univ).trans
        ((Homeomorph.refl lowerCircle).prodCongr (Homeomorph.Set.univ Y))).symm)
      (euler_contractibleFactor hY)
  simpa using HasEulerCharacteristic.open_cover hUV heU heV
    (euler_disjointCover hL hR hLR hd heL heR)

/-- Euler additivity for a partial-homeomorphism attachment. -/
theorem euler_openGlue {M N K : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace K] (g : OpenPartialHomeomorph M N)
    (overlap : K ≃ₜ ↥(OpenGlue.leftImage g ∩ OpenGlue.rightImage g))
    {a b c : ℤ} (hM : HasEulerCharacteristic ℚ M a)
    (hN : HasEulerCharacteristic ℚ N b) (hK : HasEulerCharacteristic ℚ K c) :
    HasEulerCharacteristic ℚ (OpenGlue g) (a + b - c) :=
  HasEulerCharacteristic.open_cover (OpenGlue.interior_images_cover g).ge
    (HasEulerCharacteristic.homeomorph
      (OpenGlue.isOpenEmbedding_inl (e := g)).isEmbedding.toHomeomorph hM)
    (HasEulerCharacteristic.homeomorph
      (OpenGlue.isOpenEmbedding_inr (e := g)).isEmbedding.toHomeomorph hN)
    (HasEulerCharacteristic.homeomorph overlap hK)

private abbrev openAnnulus (a b : ℝ) := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}

private def annulusPolar {a b : ℝ} (ha : 0 ≤ a) :
    ↥(openAnnulus a b) ≃ₜ Circle × Ioo a b where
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
      (fun z : ↥(openAnnulus a b) ↦ norm_pos_iff.mp (ha.trans_lt z.property.1))).subtype_mk
      _).prodMk ((continuous_norm.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := by fun_prop

/-- A circular annulus factor gives Euler characteristic zero (X l.712–715). -/
theorem euler_prodAnnulus {X : Type} [TopologicalSpace X] {n : ℤ}
    (h : HasEulerCharacteristic ℚ X n) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    HasEulerCharacteristic ℚ (X × {z : ℂ // a < ‖z‖ ∧ ‖z‖ < b}) 0 := by
  let _ : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.mpr hab)
  let e : X × ↥(openAnnulus a b) ≃ₜ Circle × (X × Ioo a b) :=
    ((Homeomorph.refl X).prodCongr (annulusPolar ha)).trans
      ((Homeomorph.prodAssoc X Circle (Ioo a b)).symm.trans
        (((Homeomorph.prodComm X Circle).prodCongr (Homeomorph.refl (Ioo a b))).trans
          (Homeomorph.prodAssoc Circle X (Ioo a b))))
  exact HasEulerCharacteristic.homeomorph e.symm (euler_circleProd (euler_prodRight h))

/-- Every open complex annulus `{z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < r₁}` with `0 ≤ r₀ < r₁` is
path connected. -/
theorem isPathConnected_annulus {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (hlt : r₀ < r₁) :
    IsPathConnected {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < r₁} := by
  have hIoo : IsPathConnected (Ioo r₀ r₁) :=
    (convex_Ioo r₀ r₁).isPathConnected ⟨(r₀ + r₁) / 2, by linarith, by linarith⟩
  let _ : PathConnectedSpace ↥(Ioo r₀ r₁) := isPathConnected_iff_pathConnectedSpace.mp hIoo
  let polar : ↥(Ioo r₀ r₁) × ℝ → ℂ :=
    fun p ↦ ((p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hcont : Continuous polar := by
    change Continuous (fun p : ↥(Ioo r₀ r₁) × ℝ ↦
      ((p.1.val : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
    fun_prop
  have hrng : range polar = {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < r₁} := by
    ext z
    simp only [mem_range, mem_ofPred_eq, polar]
    constructor
    · rintro ⟨⟨⟨r, hr0, hr1⟩, θ⟩, rfl⟩
      have hrpos : 0 < r := lt_of_le_of_lt h0 hr0
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨hr0, hr1⟩
    · rintro ⟨hz0, hz1⟩
      refine ⟨(⟨‖z‖, hz0, hz1⟩, z.arg), ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I z
  exact hrng ▸ isPathConnected_range hcont

end ExoticS4.KnotBar.PolygonCap.Helpers
