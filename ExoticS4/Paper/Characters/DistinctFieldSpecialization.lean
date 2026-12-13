module

public import ExoticS4.Paper.Characters.DistinctFieldPrescriptions
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
public import TauCeti.FieldTheory.Finite.GaloisZHat
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.TensorProduct
public import TauCeti.FieldTheory.Galois.SemilinearDescent

/-! # Specialization of the two free edges of a cycle pants face

X 1559–1577 and 1595–1603. Two tests over fields of odd degree over a
single finite base field compare the same constant square class. The face
has the normalized labels of `exists_word_on_cycleFace_open`.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open IntermediateField TauCeti.GaloisDescent

section Constants

variable {B G : Type*} [Field B] [Finite B] [Field G]
    [Algebra B G] [Algebra (AlgebraicClosure B) G] [IsScalarTower B (AlgebraicClosure B) G]
    {C : IntermediateField B G}

local notation "L" => AlgebraicClosure B

open scoped TensorProduct in
/-- The exact finite constants and the compositum description of the geometric
function field give the multiplication isomorphism used at X 1595–1601. -/
theorem bijective_geometric_scalar_extension
    (hex : IsIntegrallyClosedIn B C) (hgeom : TauCeti.constantCompositum C L G = ⊤) :
    Function.Bijective (AlgHom.liftEquiv B L C G C.val) :=
  let f := IsScalarTower.toAlgHom B L G
  let m := Algebra.TensorProduct.productMap C.val f
  let swap := Algebra.TensorProduct.comm B L C
  have hm : Function.Bijective m :=
    ⟨TauCeti.productMap_injective_iff_linearDisjoint.mpr
        (TauCeti.linearDisjoint_fieldRange_of_isIntegrallyClosedIn hex),
      TauCeti.productMap_surjective_of_constantCompositum_eq_top (k := B) hgeom⟩
  have hmul : (AlgHom.liftEquiv B L C G C.val).restrictScalars B = m.comp swap.toAlgHom :=
    Algebra.TensorProduct.ext' fun a c ↦ by
      simp [m, f, swap, Algebra.smul_def, mul_comm]
  (congrArg DFunLike.coe hmul).symm ▸ hm.comp swap.bijective

private theorem mem_of_constant_frobenius_fixed [Fintype B]
    (hC : Function.Bijective (AlgHom.liftEquiv B L C G C.val)) {x : G}
    (hx : baseChangeAction hC (FiniteField.frobeniusAlgEquivOfAlgebraic B L) x = x) :
    x ∈ C :=
  let action := baseChangeAction hC
  letI : MulAction (L ≃ₐ[B] L) G := MulAction.compHom G action
  let H := MulAction.stabilizer (L ≃ₐ[B] L) x
  let Z := Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic B L)
  have hZH : Z ≤ H := Subgroup.zpowers_le.mpr hx
  have hclosed : IsClosed (H : Set (L ≃ₐ[B] L)) :=
    H.isClosed_of_isOpen (isOpen_baseChangeAction hC x)
  have htop : (⊤ : Subgroup (L ≃ₐ[B] L)) ≤ H :=
    (TauCeti.FiniteField.topologicalClosure_zpowers_frobeniusAlgEquivOfAlgebraic B L) ▸
      Z.topologicalClosure_minimal hZH hclosed
  have hfixed : x ∈ fixedField action.range :=
    (mem_fixedField_iff action.range x).mpr
      (fun _ ⟨σ, hσ⟩ ↦ hσ ▸ htop (Subgroup.mem_top σ))
  fixedField_baseChangeAction hC ▸ hfixed

/-- A square in the geometrically extended function field descends up to one
nonzero constant of the original finite field (X 1595–1601). The tensor map
in `hC` identifies `G` with the scalar extension of `C` to the algebraic
closure of its constants. -/
theorem exists_constant_mul_sq_of_geometric_square
    (hchar : ringChar B ≠ 2)
    (hC : Function.Bijective (AlgHom.liftEquiv B L C G C.val))
    {d : C} (hd : IsSquare (d : G)) :
    ∃ c : B, c ≠ 0 ∧ ∃ a : C, d = algebraMap B C c * a ^ 2 :=
  letI : Fintype B := Fintype.ofFinite B
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic B L
  let T := baseChangeAction hC σ
  let ⟨r, hr⟩ := hd.exists_sq
  have hT : T r ^ 2 = r ^ 2 :=
    calc
      T r ^ 2 = T (r ^ 2) := (map_pow T r 2).symm
      _ = T (d : G) := congrArg T hr.symm
      _ = d := baseChangeAction_apply_coe hC σ d
      _ = r ^ 2 := hr
  (sq_eq_sq_iff_eq_or_eq_neg.mp hT).elim
    (fun hfix ↦
      let a : C := ⟨r, mem_of_constant_frobenius_fixed hC hfix⟩
      ⟨1, one_ne_zero, a, Subtype.ext (by simpa using hr)⟩)
    (fun hneg ↦
      let ⟨c, hc⟩ := FiniteField.exists_nonsquare hchar
      have hc₀ : c ≠ 0 := fun e ↦ hc (e.symm ▸ IsSquare.zero)
      let ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap B L c) (by decide : 0 < 2)
      have hσα : σ α ^ 2 = α ^ 2 :=
        calc
          σ α ^ 2 = σ (α ^ 2) := (map_pow σ α 2).symm
          _ = σ (algebraMap B L c) := congrArg σ hα
          _ = algebraMap B L c := σ.commutes c
          _ = α ^ 2 := hα.symm
      have hαneg : σ α = -α := (sq_eq_sq_iff_eq_or_eq_neg.mp hσα).resolve_left
        (fun hfix ↦
          have hmem : α ∈ (⊥ : IntermediateField B L) :=
            TauCeti.fixedField_zpowers_frobeniusAlgEquivOfAlgebraic B L ▸
              (mem_fixedField_zpowers_iff σ α).mpr hfix
          let ⟨b, hb⟩ := mem_bot.mp hmem
          hc ((isSquare_iff_exists_sq _).mpr ⟨b, (algebraMap B L).injective
            (by rw [map_pow, hb, hα])⟩))
      let aα := algebraMap L G α
      have haα : aα ^ 2 = algebraMap B G c :=
        calc
          aα ^ 2 = algebraMap L G (α ^ 2) := (map_pow _ _ _).symm
          _ = algebraMap L G (algebraMap B L c) := congrArg (algebraMap L G) hα
          _ = algebraMap B G c := (IsScalarTower.algebraMap_apply B L G c).symm
      have haα₀ : aα ≠ 0 := fun e ↦
        (algebraMap B G).injective.ne hc₀ (by simpa [e] using haα.symm)
      have hTα : T aα = -aα := by
        simp only [T, aα, baseChangeAction_algebraMap, hαneg, map_neg]
      have hfix : T (r / aα) = r / aα := by
        simp only [map_div₀, hneg, hTα, neg_div_neg_eq]
      let a : C := ⟨r / aα, mem_of_constant_frobenius_fixed hC hfix⟩
      have hra : r = (a : G) * aα := (div_mul_cancel₀ r haα₀).symm
      ⟨c, hc₀, a, Subtype.ext (calc
        (d : G) = r ^ 2 := hr
        _ = ((a : G) * aα) ^ 2 := congrArg (· ^ 2) hra
        _ = (a : G) ^ 2 * aα ^ 2 := mul_pow _ _ _
        _ = algebraMap B G c * (a : G) ^ 2 := by rw [haα, mul_comm]
        _ = ((algebraMap B C c * a ^ 2 : C) : G) := rfl)⟩)

end Constants

private theorem isSquare_mul_sq_iff {K : Type*} [Field K] {c a : K} (ha : a ≠ 0) :
    IsSquare (c * a ^ 2) ↔ IsSquare c :=
  ⟨fun h ↦ by
    simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 ha)] using h.div (IsSquare.sq a),
   fun h ↦ h.mul (IsSquare.sq a)⟩

/-- A nonzero evaluation makes the original element a unit in the local ring
of that test point (X 1601–1603). -/
theorem isUnit_at_test {A K : Type*} [CommRing A] [Field K] (ev : A →+* K) {d : A}
    (hd : ev d ≠ 0) :
    let p := RingHom.ker ev
    letI : p.IsPrime := RingHom.ker_isPrime ev
    IsUnit (algebraMap A (Localization.AtPrime p) d) :=
  let p := RingHom.ker ev
  letI : p.IsPrime := RingHom.ker_isPrime ev
  (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p d).mpr hd

private theorem test_square_class {B A K : Type*} [Field B] [CommRing A] [Field K]
    [Algebra B A] [Algebra B K] (ev : A →ₐ[B] K) {d b : A} {c : B}
    (hb : d = algebraMap B A c * b ^ 2) (hu : IsUnit (ev d)) :
    IsSquare (ev d) ↔ IsSquare (algebraMap B K c) :=
  have he : ev d = algebraMap B K c * ev b ^ 2 := by
    simpa only [map_mul, AlgHom.commutes, map_pow] using congrArg ev hb
  have hb₀ : ev b ≠ 0 := fun e ↦ hu.ne_zero (by simp [he, e])
  he ▸ isSquare_mul_sq_iff hb₀

section Specialization

variable {B A G : Type*} [Field B] [Finite B] [CommRing A] [Algebra B A]
    [IsIntegrallyClosed A] [Field G] [Algebra B G] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G] {C : IntermediateField B G}
    [Algebra A C] [IsScalarTower B A C] [IsFractionRing A C]

omit [Finite B] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G] in
private theorem lift_corrected_square_root {d : A} {a : C} {c : B} (hc : c ≠ 0)
    (he : algebraMap A C d = algebraMap B C c * a ^ 2) :
    ∃ b : A, d = algebraMap B A c * b ^ 2 :=
  have ha : a ^ 2 = algebraMap A C (algebraMap B A c⁻¹ * d) :=
    calc
      a ^ 2 = algebraMap B C c⁻¹ * (algebraMap B C c * a ^ 2) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      _ = algebraMap B C c⁻¹ * algebraMap A C d := congrArg (algebraMap B C c⁻¹ * ·) he.symm
      _ = algebraMap A C (algebraMap B A c⁻¹ * d) := by
        rw [map_mul, ← IsScalarTower.algebraMap_apply]
  let ⟨b, hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) (ha ▸ isIntegral_algebraMap (R := A))
  ⟨b, (IsFractionRing.injective A C) (by
    rw [map_mul, map_pow, hb, ← IsScalarTower.algebraMap_apply, he])⟩

/-- A geometrically square product must give the same square class at two tests
of odd degrees over `B` (X 1595–1603). Work on one normal affine chart `A`
with function field `C`, and take both points as `B`-algebra evaluations on
that chart. This includes the paper's smooth affine case. The putative square
root after dividing by the common nonzero constant lies in `A`: its square
is already in `A`. Its evaluation is nonzero at both tests by the unit
hypotheses on the product, making the root a unit at both local rings. -/
theorem not_geometric_square_of_conflicting_tests {E F : Type*} [Field E] [Field F]
    [Finite E] [Finite F] [Algebra B E] [Algebra B F]
    (hchar : ringChar B ≠ 2)
    (hC : Function.Bijective (AlgHom.liftEquiv B (AlgebraicClosure B) C G C.val))
    (ev₀ : A →ₐ[B] E) (ev₁ : A →ₐ[B] F)
    (h₀ : Odd (Module.finrank B E)) (h₁ : Odd (Module.finrank B F))
    (d : A) (hunit₀ : IsUnit (ev₀ d)) (hunit₁ : IsUnit (ev₁ d))
    (hs : IsSquare (ev₀ d)) (hn : ¬ IsSquare (ev₁ d)) :
    ¬ IsSquare ((algebraMap A C d : C) : G) :=
  fun hd ↦
    let ⟨c, hc, _, ha⟩ := exists_constant_mul_sq_of_geometric_square hchar hC hd
    let ⟨_, hb⟩ := lift_corrected_square_root hc ha
    hn ((test_square_class ev₁ hb hunit₁).mpr ((isSquare_at_odd_tests_iff h₀ h₁ c).mp
      ((test_square_class ev₀ hb hunit₀).mp hs)))

end Specialization

section CycleFace

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-- The edge discriminant for a determinant-one lift (X 1559–1563, 1597). -/
def traceDiscriminant {R : Type*} [CommRing R] (M : SL₂ R) : R :=
  SL2.tr M ^ 2 - 4

/-- Each edge discriminant is invariant under changing that edge's lift
independently (X 1562, 1571). -/
@[simp] theorem traceDiscriminant_neg {R : Type*} [CommRing R] (M : SL₂ R) :
    traceDiscriminant (-M) = traceDiscriminant M := by
  simp [traceDiscriminant, SL2.tr, Matrix.SpecialLinearGroup.coe_neg]

/-- Reversing one edge leaves its discriminant unchanged (X 1571–1574). -/
@[simp] theorem traceDiscriminant_inv {R : Type*} [CommRing R] (M : SL₂ R) :
    traceDiscriminant M⁻¹ = traceDiscriminant M := by
  simp [traceDiscriminant]

open scoped Polynomial in
/-- Over an odd-characteristic test field, the determinant-one edge splits
exactly when its discriminant is square (X 1559–1563). Nonzero discriminant
is the regularity condition in these splitting tests. -/
theorem charpoly_splits_iff_isSquare_traceDiscriminant {K : Type*} [Field K]
    [NeZero (2 : K)] (M : SL₂ K) :
    M.val.charpoly.Splits ↔ IsSquare (traceDiscriminant M) :=
  have hp : M.val.charpoly = Polynomial.C 1 * Polynomial.X ^ 2 +
      Polynomial.C (-SL2.tr M) * Polynomial.X + Polynomial.C 1 := by
    simp [Matrix.charpoly_fin_two, SL2.tr, sub_eq_add_neg, neg_mul]
  calc
    M.val.charpoly.Splits ↔ IsSquare (discrim (1 : K) (-SL2.tr M) 1) :=
      hp ▸ Polynomial.splits_quadratic_iff_isSquare
    _ ↔ IsSquare (traceDiscriminant M) := by simp [discrim, traceDiscriminant]

/-- The determinant-one test representation is entrywise evaluation, expressed
in the chosen cycle eigenbasis (X 1523–1536, 1569–1571). -/
def cycleFaceTestRepresentation {A K Γ : Type*} [CommRing A] [Field K] [Group Γ]
    (ρ : Γ →* SL₂ A) (ev : A →+* K) (P : SL₂ K) : Γ →* SL₂ K :=
  (MulAut.conj P).toMonoidHom.comp ((Matrix.SpecialLinearGroup.map ev).comp ρ)

private theorem eval_traceDiscriminant {A K Γ : Type*} [CommRing A] [Field K] [Group Γ]
    (ρ : Γ →* SL₂ A) (ev : A →+* K) (P : SL₂ K) (w : Γ) :
    ev (traceDiscriminant (ρ w)) = traceDiscriminant (cycleFaceTestRepresentation ρ ev P w) :=
  have hmap : ev (SL2.tr (ρ w)) = SL2.tr (Matrix.SpecialLinearGroup.map ev (ρ w)) :=
    AddMonoidHom.map_trace ev _
  by
    simp only [traceDiscriminant, cycleFaceTestRepresentation, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, SL2.tr_conj, map_sub, map_pow, map_ofNat, hmap]

/-- The two noncycle edges `w⁻¹` and `μ * w⁻¹` of the named cycle pants face
`(1, μ, w)` have a geometrically nonsquare discriminant product (X 1552–1603).
At the first point choose both edges split, and at the second choose the
first split and the second nonsplit. The chart has exact finite constants
and a specified geometric compositum.
The two evaluations, their regular diagonal cycle anchors and individual
projective surjections are inputs. The finite product step uses distinct orders of
the projective groups and hence needs no Steinberg automorphism comparison. -/
theorem exists_word_on_cycleFace_nonsquare_discriminant_product
    {B A G Γ : Type*} [Field B] [Finite B] [CommRing A] [Algebra B A] [IsIntegrallyClosed A]
    [Field G] [Algebra B G] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G] {C : IntermediateField B G}
    [Algebra A C] [IsScalarTower B A C] [IsFractionRing A C] [Group Γ]
    (hchar : ringChar B ≠ 2)
    (hex : IsIntegrallyClosedIn B C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B) G = ⊤)
    (K : Fin 2 → Type*) [∀ i, Field (K i)] [∀ i, Finite (K i)] [∀ i, Algebra B (K i)]
    (hodd : ∀ i, Odd (Module.finrank B (K i)))
    (hsize : ∀ i, 4 ≤ Nat.card (K i))
    (hcard : Function.Injective fun i ↦ Nat.card (K i))
    (ev : ∀ i, A →ₐ[B] K i) (ρ : Γ →* SL₂ A) (P : ∀ i, SL₂ (K i))
    (hρ : ∀ i, Function.Surjective
      (((projectiveQuotient (K i)).comp (Matrix.SpecialLinearGroup.map (ev i).toRingHom)).comp ρ))
    (μ : Γ) (z : ∀ i, K i) (hz : ∀ i, z i ≠ 0) (hreg : ∀ i, z i ^ 2 ≠ 1)
    (hμ : ∀ i, (cycleFaceTestRepresentation ρ (ev i).toRingHom (P i) μ).val =
      !![z i, 0; 0, (z i)⁻¹]) :
    ∃ w : Γ,
      let σ (i : Fin 2) := cycleFaceTestRepresentation ρ (ev i).toRingHom (P i)
      let d := traceDiscriminant (ρ w⁻¹)
      let d' := traceDiscriminant (ρ (μ * w⁻¹))
      (∀ i,
        let q := RingHom.ker (ev i).toRingHom
        letI : q.IsPrime := RingHom.ker_isPrime (ev i).toRingHom
        IsUnit (algebraMap A (Localization.AtPrime q) d) ∧
          IsUnit (algebraMap A (Localization.AtPrime q) d')) ∧
      (∀ i, (σ i w⁻¹).val.charpoly.Splits) ∧
      (σ 0 (μ * w⁻¹)).val.charpoly.Splits ∧ ¬ (σ 1 (μ * w⁻¹)).val.charpoly.Splits ∧
      IsSquare (ev 0 (d * d')) ∧ ¬ IsSquare (ev 1 (d * d')) ∧
      ¬ IsSquare ((algebraMap A C (d * d') : C) : G) :=
  letI (i : Fin 2) : Fintype (K i) := Fintype.ofFinite (K i)
  have hcharK (i : Fin 2) : ringChar (K i) ≠ 2 :=
    (Algebra.ringChar_eq B (K i)) ▸ hchar
  letI (i : Fin 2) : NeZero (2 : K i) := ⟨Ring.two_ne_zero (hcharK i)⟩
  have targets (i : Fin 2) := exists_split_nonsplit_traces (hcharK i)
    (by simpa only [Nat.card_eq_fintype_card] using Nat.lt_of_succ_le (hsize i))
  let s (i : Fin 2) := (targets i).choose
  let n (i : Fin 2) := (targets i).choose_spec.choose
  have hs (i : Fin 2) : s i ^ 2 ≠ 4 ∧ IsSquare (s i ^ 2 - 4) :=
    (targets i).choose_spec.choose_spec.1
  have hn (i : Fin 2) : n i ^ 2 ≠ 4 ∧ ¬ IsSquare (n i ^ 2 - 4) :=
    (targets i).choose_spec.choose_spec.2
  let t (i : Fin 2) := if i = 0 then s i else n i
  have ht (i : Fin 2) : t i ^ 2 ≠ 4 :=
    if hi : i = 0 then by simpa [t, hi] using (hs i).1 else by simpa [t, hi] using (hn i).1
  let σ (i : Fin 2) := cycleFaceTestRepresentation ρ (ev i).toRingHom (P i)
  have hσ (i : Fin 2) : Function.Surjective ((projectiveQuotient (K i)).comp (σ i)) :=
    let π := projectiveQuotient (K i)
    let basis := MulAut.conj (π (P i))
    fun g ↦
      let ⟨v, hv⟩ := hρ i (basis.symm g)
      have hv' : π (Matrix.SpecialLinearGroup.map (ev i).toRingHom (ρ v)) = basis.symm g := hv
      ⟨v, calc
        π (σ i v) = basis (π (Matrix.SpecialLinearGroup.map (ev i).toRingHom (ρ v))) := by
          simp only [σ, cycleFaceTestRepresentation, MonoidHom.comp_apply,
            MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv, basis]
        _ = g := hv' ▸ basis.apply_symm_apply g⟩
  let ⟨w, hw⟩ := exists_word_on_cycleFace_distinct_tests K hsize hcard σ hσ μ z hz hreg hμ s t
  let d := traceDiscriminant (ρ w⁻¹)
  let d' := traceDiscriminant (ρ (μ * w⁻¹))
  have he (i : Fin 2) : ev i d = s i ^ 2 - 4 ∧ ev i d' = t i ^ 2 - 4 :=
    have prescribe (a : Γ) (c : K i)
        (h : SL2.tr (σ i a) = c ∨ SL2.tr (σ i a) = -c) :
        ev i (traceDiscriminant (ρ a)) = c ^ 2 - 4 :=
      (eval_traceDiscriminant ρ (ev i).toRingHom (P i) a).trans
        (h.elim (congrArg (fun x ↦ x ^ 2 - 4))
          (fun e ↦ (congrArg (fun x ↦ x ^ 2 - 4) e).trans (congrArg (· - 4) (neg_sq c))))
    ⟨prescribe w⁻¹ (s i) (Or.imp And.left And.left (hw i)),
      prescribe (μ * w⁻¹) (t i) (Or.imp And.right And.right (hw i))⟩
  have hd (i : Fin 2) : ev i d ≠ 0 := (he i).1 ▸ sub_ne_zero.mpr (hs i).1
  have hd' (i : Fin 2) : ev i d' ≠ 0 := (he i).2 ▸ sub_ne_zero.mpr (ht i)
  have hprod (i : Fin 2) : IsUnit (ev i (d * d')) :=
    isUnit_iff_ne_zero.mpr (by simpa only [map_mul] using mul_ne_zero (hd i) (hd' i))
  have hs₀' : IsSquare (ev 0 d') := by
    simpa only [(he 0).2, t, ite_eq_left rfl] using (hs 0).2
  have hn₁' : ¬ IsSquare (ev 1 d') := by
    simpa only [(he 1).2, t, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using (hn 1).2
  have split (i : Fin 2) (a : Γ) :
      (σ i a).val.charpoly.Splits ↔ IsSquare (ev i (traceDiscriminant (ρ a))) :=
    (eval_traceDiscriminant ρ (ev i).toRingHom (P i) a).symm ▸
      charpoly_splits_iff_isSquare_traceDiscriminant (σ i a)
  have hs₀ : IsSquare (ev 0 (d * d')) := by
    simpa only [map_mul, (he 0).1] using (hs 0).2.mul hs₀'
  have hn₁ : ¬ IsSquare (ev 1 (d * d')) :=
    let ⟨r, hr⟩ := (hs 1).2.exists_sq
    have hr₀ : r ≠ 0 := fun hr₀ ↦ (hs 1).1 (sub_eq_zero.mp (by simp [hr, hr₀]))
    have he₁ : ev 1 (d * d') = ev 1 d' * r ^ 2 := by
      simp only [map_mul, (he 1).1, hr, mul_comm]
    fun h ↦ hn₁' ((isSquare_mul_sq_iff hr₀).mp (he₁ ▸ h))
  ⟨w, (fun i ↦ ⟨isUnit_at_test (ev i).toRingHom (hd i), isUnit_at_test (ev i).toRingHom (hd' i)⟩),
    (fun i ↦ (split i w⁻¹).mpr ((he i).1.symm ▸ (hs i).2)),
    (split 0 (μ * w⁻¹)).mpr hs₀', fun h ↦ hn₁' ((split 1 (μ * w⁻¹)).mp h),
    hs₀, hn₁, not_geometric_square_of_conflicting_tests hchar
      (bijective_geometric_scalar_extension hex hgeom) (ev 0) (ev 1)
      (hodd 0) (hodd 1) _ (hprod 0) (hprod 1) hs₀ hn₁⟩

end CycleFace

end ExoticS4.Characters.Marking
