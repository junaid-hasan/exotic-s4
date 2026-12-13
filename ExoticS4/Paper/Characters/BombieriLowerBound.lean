module

public import ExoticS4.Paper.Characters.BombieriAuxiliary
public import ExoticS4.Paper.Characters.BombieriDescent
public import ExoticS4.Paper.Characters.BombieriTwists
public import ExoticS4.Paper.Characters.PinAffineLowerBound
public import Mathlib.FieldTheory.Finite.Extension
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.TensorProduct
public import TauCeti.FieldTheory.FunctionField.Different.Divisor
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
import all ExoticS4.Paper.Characters.BombieriTwists
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Degree
import all TauCeti.FieldTheory.FunctionField.Place.Map
import all TauCeti.FieldTheory.FunctionField.Place.Equiv
import all TauCeti.FieldTheory.FunctionField.Place.ConstantField
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Bombieri's Hasse–Weil lower bound for curves over finite fields

Assemble the Stepanov–Bombieri upper estimate (`BombieriAuxiliary`), Galois descent
of Frobenius twists (`BombieriDescent`), and the coset-averaging transfer
(`BombieriTwists`) into a uniform lower bound on rational places of any
geometrically integral algebraic function field over a finite field, and deduce
`PinSliceHasseWeilLowerBound` for the normalized affine pin slice (X l.1537–1545).

Reference: E. Bombieri, *Counting points on curves over finite fields*, §II–III.
-/

@[expose] public section

namespace ExoticS4.Characters.Bombieri

open TauCeti IntermediateField
open scoped BigOperators TensorProduct

section TwistTransfer

variable {G I A : Type*} [Group G] [Fintype G] [Fintype I] [CommGroup A] [Fintype A]

open Classical in
private theorem card_filter_hom_eq_mul (f : G →* A) (hf : Function.Surjective f) (a₀ : A) :
    (Finset.univ.filter fun γ : G ↦ f γ = a₀).card * Fintype.card A = Fintype.card G := by
  obtain ⟨g₀, rfl⟩ := hf a₀
  have hbij : (Finset.univ.filter fun γ : G ↦ f γ = f g₀).card = Nat.card f.ker := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun γ hγ ↦ (⟨g₀⁻¹ * γ, ?_⟩ : f.ker)) ?_ ?_ ?_
    · have h : f γ = f g₀ := (Finset.mem_filter.mp hγ).2
      simp [MonoidHom.mem_ker, h]
    · intro _ _
      exact Finset.mem_univ _
    · intro γ₁ _ γ₂ _ h
      exact mul_left_cancel (congrArg Subtype.val h)
    · intro k _
      refine ⟨g₀ * k.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext ?_⟩
      · simp [map_mul, MonoidHom.mem_ker.mp k.property]
      · simp
  rw [hbij, ← Nat.card_eq_fintype_card (α := A), ← Nat.card_eq_fintype_card (α := G)]
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv, mul_comm]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker).symm

open Classical in
private theorem card_filter_subgroup_hom_eq_mul (H : Subgroup G) (f : G →* A)
    (hfH : Function.Surjective (f.comp H.subtype)) (a₀ : A) :
    ((H : Set G).toFinset.filter fun γ : G ↦ f γ = a₀).card * Fintype.card A = Nat.card H := by
  have heq : ((H : Set G).toFinset.filter fun γ : G ↦ f γ = a₀).card =
      (Finset.univ.filter fun h : H ↦ f.comp H.subtype h = a₀).card := by
    refine Finset.card_bij (fun γ hγ ↦ ⟨γ, by simpa using (Finset.mem_filter.mp hγ).1⟩) ?_ ?_ ?_
    · intro γ hγ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hγ).2⟩
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro h hh
      refine ⟨h.val, Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hh).2⟩, Subtype.ext rfl⟩
  rw [heq, card_filter_hom_eq_mul (f.comp H.subtype) hfH a₀, Nat.card_eq_fintype_card]

omit [Fintype A] in
private theorem twistCount_eq_zero_of_hom_ne (f : G →* A) (a₀ : A) (σ : I → G)
    (hσ : ∀ i, f (σ i) = a₀) {γ : G} (hγ : f γ ≠ a₀) : twistCount σ γ = 0 := by
  classical
  unfold twistCount
  refine Finset.sum_eq_zero fun i _ ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
  intro u _ hu
  apply hγ
  have h := congrArg f hu
  simp only [map_mul, map_inv, hσ i] at h
  rw [← h, mul_comm _ (f u), ← mul_assoc, mul_inv_cancel, one_mul]

/-- Weighted Bombieri lower-bound transfer in the presence of a constant-field
character `f : G →* A` (where `A = Gal(L/E)` is finite abelian). Only twists in
the Frobenius coset `f⁻¹(a₀)` contribute, each scaled by `|A|`. -/
theorem lower_fixedCosetCount_of_hom (H : Subgroup G) (f : G →* A) (a₀ : A) (σ : I → G)
    (q R e : ℕ) (hfH : Function.Surjective (f.comp H.subtype)) (hσ : ∀ i, f (σ i) = a₀)
    (hbase : q ≤ Fintype.card I + R)
    (hupper : ∀ γ ∉ H, f γ = a₀ → twistCount σ γ ≤ Fintype.card A * (q + e)) :
    q ≤ fixedCosetCount H σ + Nat.card (G ⧸ H) * R + (Nat.card (G ⧸ H) - 1) * e := by
  classical
  by_cases hm : Fintype.card A = 1
  · refine lower_fixedCosetCount H σ q R e hbase fun γ hγ ↦ ?_
    have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hm.le
    simpa [hm] using hupper γ hγ (Subsingleton.elim _ _)
  let S := (H : Set G).toFinset
  have hf : Function.Surjective f := fun a ↦ let ⟨h, hh⟩ := hfH a; ⟨h.val, hh⟩
  have hsum := Finset.sum_add_sum_compl S (twistCount σ)
  rw [sum_twistCount, show ∑ i ∈ S, twistCount σ i = _ from sum_twistCount_subgroup H σ] at hsum
  have hsplit : ∑ γ ∈ Sᶜ, twistCount σ γ =
      ∑ γ ∈ Sᶜ.filter (fun γ ↦ f γ = a₀), twistCount σ γ := by
    refine (Finset.sum_filter_of_ne fun γ _ hne ↦ ?_).symm
    by_contra h
    exact hne (twistCount_eq_zero_of_hom_ne f a₀ σ hσ h)
  have hcom : ∑ γ ∈ Sᶜ, twistCount σ γ ≤
      (Sᶜ.filter fun γ ↦ f γ = a₀).card * (Fintype.card A * (q + e)) := by
    rw [hsplit]
    exact (Finset.sum_le_sum fun γ hγ ↦ hupper γ
      (by simpa [S] using (Finset.mem_filter.mp hγ).1) (Finset.mem_filter.mp hγ).2).trans_eq
      (by simp)
  have hpart : (S.filter fun γ ↦ f γ = a₀).card + (Sᶜ.filter fun γ ↦ f γ = a₀).card =
      (Finset.univ.filter fun γ ↦ f γ = a₀).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
    congr 1
    ext γ
    by_cases h : γ ∈ S <;> simp [Finset.mem_filter, h]
  have hG : Fintype.card G = Nat.card (G ⧸ H) * Nat.card H :=
    Nat.card_eq_fintype_card.symm.trans H.card_eq_card_quotient_mul_card_subgroup
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := G ⧸ H)).ne'
  have hcomplCard : (Sᶜ.filter fun γ ↦ f γ = a₀).card * Fintype.card A = d * Nat.card H := by
    have h1 := card_filter_hom_eq_mul f hf a₀
    have h2 := card_filter_subgroup_hom_eq_mul H f hfH a₀
    have h3 := congrArg (· * Fintype.card A) hpart
    rw [add_mul, h2, h1, hG, hd, Nat.succ_mul] at h3
    omega
  rw [← mul_assoc, hcomplCard] at hcom
  have hweighted := Nat.mul_le_mul_right (Fintype.card G) hbase
  simp only [hG, hd, Nat.succ_eq_add_one, Nat.add_sub_cancel] at hsum hcom hweighted ⊢
  exact le_of_mul_le_mul_right
    (show q * Nat.card H ≤ _ * Nat.card H by linarith only [hsum, hcom, hweighted])
    Nat.card_pos

end TwistTransfer

section SemilinearTensor

/-- Type synonym carrying a Frobenius-twisted `L`-algebra structure for constructing
semilinear tensor automorphisms of `M ⊗[L] L'`. -/
private def TwistedBase (_L : Type*) (R : Type*) : Type _ := R

private instance {L R : Type*} [CommRing R] : CommRing (TwistedBase L R) :=
  inferInstanceAs (CommRing R)

/-- Given `E`-automorphisms `γ` of `M` and `φ'` of `L'` agreeing with `φ₀` on `L`,
construct the induced `E`-algebra map `γ ⊗ φ'` of `M ⊗[L] L'`. -/
private noncomputable def semilinearTensorHom {E L M L' : Type*}
    [Field E] [Field L] [Field M] [Field L']
    [Algebra E L] [Algebra L M] [Algebra E M] [IsScalarTower E L M]
    [Algebra L L'] [Algebra E L']
    (γ : M →ₐ[E] M) (φ' : L' →ₐ[E] L') (φ₀ : L →ₐ[E] L)
    (hγ : ∀ c : L, γ (algebraMap L M c) = algebraMap L M (φ₀ c))
    (hφ' : ∀ c : L, φ' (algebraMap L L' c) = algebraMap L L' (φ₀ c)) :
    (M ⊗[L] L') →ₐ[E] (M ⊗[L] L') := by
  letI : Algebra L (TwistedBase L (M ⊗[L] L')) :=
    (((Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := M) (B := L')).toRingHom.comp
      ((algebraMap L M).comp φ₀.toRingHom))).toAlgebra
  have htw (c : L) :
      algebraMap L (TwistedBase L (M ⊗[L] L')) c =
        (algebraMap L M (φ₀ c)) ⊗ₜ[L] (1 : L') := rfl
  let fM : M →ₐ[L] TwistedBase L (M ⊗[L] L') :=
    { toFun x := γ x ⊗ₜ[L] (1 : L')
      map_one' := by rw [map_one]; exact Algebra.TensorProduct.one_def.symm
      map_mul' x y := by
        change γ (x * y) ⊗ₜ[L] (1 : L') = (γ x ⊗ₜ[L] (1 : L')) * (γ y ⊗ₜ[L] (1 : L'))
        rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := by rw [map_zero, TensorProduct.zero_tmul]; rfl
      map_add' x y := by rw [map_add, TensorProduct.add_tmul]; rfl
      commutes' c := by rw [htw, hγ c] }
  let fL' : L' →ₐ[L] TwistedBase L (M ⊗[L] L') :=
    { toFun y := (1 : M) ⊗ₜ[L] φ' y
      map_one' := by rw [map_one]; exact Algebra.TensorProduct.one_def.symm
      map_mul' x y := by
        change (1 : M) ⊗ₜ[L] φ' (x * y) = ((1 : M) ⊗ₜ[L] φ' x) * ((1 : M) ⊗ₜ[L] φ' y)
        rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := by rw [map_zero, TensorProduct.tmul_zero]; rfl
      map_add' x y := by rw [map_add, TensorProduct.tmul_add]; rfl
      commutes' c := by
        rw [htw, hφ' c, Algebra.algebraMap_eq_smul_one (R := L) (A := L'),
          Algebra.algebraMap_eq_smul_one (R := L) (A := M), TensorProduct.smul_tmul] }
  let h : (M ⊗[L] L') →ₐ[L] TwistedBase L (M ⊗[L] L') :=
    Algebra.TensorProduct.productMap fM fL'
  exact
    { toRingHom := h.toRingHom
      commutes' a := by
        have h1 : (algebraMap E (M ⊗[L] L') a : M ⊗[L] L') =
            (algebraMap E M a) ⊗ₜ[L] (1 : L') := by
          rw [IsScalarTower.algebraMap_apply E L (M ⊗[L] L'),
            IsScalarTower.algebraMap_apply E L M, Algebra.TensorProduct.algebraMap_apply]
        change h (algebraMap E (M ⊗[L] L') a) = algebraMap E (M ⊗[L] L') a
        rw [h1]
        change (γ (algebraMap E M a) ⊗ₜ[L] (1 : L')) * ((1 : M) ⊗ₜ[L] φ' 1) = _
        rw [γ.commutes, map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one] }

private theorem semilinearTensorHom_tmul {E L M L' : Type*}
    [Field E] [Field L] [Field M] [Field L']
    [Algebra E L] [Algebra L M] [Algebra E M] [IsScalarTower E L M]
    [Algebra L L'] [Algebra E L']
    (γ : M →ₐ[E] M) (φ' : L' →ₐ[E] L') (φ₀ : L →ₐ[E] L)
    (hγ : ∀ c : L, γ (algebraMap L M c) = algebraMap L M (φ₀ c))
    (hφ' : ∀ c : L, φ' (algebraMap L L' c) = algebraMap L L' (φ₀ c)) (x : M) (y : L') :
    semilinearTensorHom γ φ' φ₀ hγ hφ' (x ⊗ₜ[L] y) = γ x ⊗ₜ[L] φ' y := by
  change (γ x ⊗ₜ[L] (1 : L')) * ((1 : M) ⊗ₜ[L] φ' y) = _
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Given `E`-automorphisms `γ` of `M` and `φ'` of `L'` agreeing with `φ₀` on `L`,
construct the `E`-algebra equivalence `γ ⊗ φ'` of `M ⊗[L] L'`. -/
private noncomputable def semilinearTensorEquiv {E L M L' : Type*}
    [Field E] [Field L] [Field M] [Field L']
    [Algebra E L] [Algebra L M] [Algebra E M] [IsScalarTower E L M]
    [Algebra L L'] [Algebra E L']
    (γ : M ≃ₐ[E] M) (φ' : L' ≃ₐ[E] L') (φ₀ : L ≃ₐ[E] L)
    (hγ : ∀ c : L, γ (algebraMap L M c) = algebraMap L M (φ₀ c))
    (hφ' : ∀ c : L, φ' (algebraMap L L' c) = algebraMap L L' (φ₀ c)) :
    (M ⊗[L] L') ≃ₐ[E] (M ⊗[L] L') := by
  have hγ_hom : ∀ c : L, γ.toAlgHom (algebraMap L M c) = algebraMap L M (φ₀.toAlgHom c) := hγ
  have hφ'_hom : ∀ c : L, φ'.toAlgHom (algebraMap L L' c) = algebraMap L L' (φ₀.toAlgHom c) := hφ'
  have hγ' : ∀ c : L, γ.symm.toAlgHom (algebraMap L M c) = algebraMap L M (φ₀.symm.toAlgHom c) :=
    fun c ↦ by
      apply γ.injective
      simp [hγ]
  have hφ'' : ∀ c : L,
      φ'.symm.toAlgHom (algebraMap L L' c) = algebraMap L L' (φ₀.symm.toAlgHom c) :=
    fun c ↦ by
      apply φ'.injective
      simp [hφ']
  let f := semilinearTensorHom γ.toAlgHom φ'.toAlgHom φ₀.toAlgHom hγ_hom hφ'_hom
  let g := semilinearTensorHom γ.symm.toAlgHom φ'.symm.toAlgHom φ₀.symm.toAlgHom hγ' hφ''
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g]
      rw [semilinearTensorHom_tmul, semilinearTensorHom_tmul]
      simp
    | add a b ha hb =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at ha hb ⊢
      rw [map_add, map_add, ha, hb]
  · apply AlgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g]
      rw [semilinearTensorHom_tmul, semilinearTensorHom_tmul]
      simp
    | add a b ha hb =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at ha hb ⊢
      rw [map_add, map_add, ha, hb]

private theorem semilinearTensorEquiv_tmul {E L M L' : Type*}
    [Field E] [Field L] [Field M] [Field L']
    [Algebra E L] [Algebra L M] [Algebra E M] [IsScalarTower E L M]
    [Algebra L L'] [Algebra E L']
    (γ : M ≃ₐ[E] M) (φ' : L' ≃ₐ[E] L') (φ₀ : L ≃ₐ[E] L)
    (hγ : ∀ c : L, γ (algebraMap L M c) = algebraMap L M (φ₀ c))
    (hφ' : ∀ c : L, φ' (algebraMap L L' c) = algebraMap L L' (φ₀ c)) (x : M) (y : L') :
    semilinearTensorEquiv γ φ' φ₀ hγ hφ' (x ⊗ₜ[L] y) = γ x ⊗ₜ[L] φ' y :=
  semilinearTensorHom_tmul γ.toAlgHom φ'.toAlgHom φ₀.toAlgHom hγ hφ' x y

private theorem semilinearTensorEquiv_pow_tmul {E L M L' : Type*}
    [Field E] [Field L] [Field M] [Field L']
    [Algebra E L] [Algebra L M] [Algebra E M] [IsScalarTower E L M]
    [Algebra L L'] [Algebra E L']
    (γ : M ≃ₐ[E] M) (φ' : L' ≃ₐ[E] L') (φ₀ : L ≃ₐ[E] L)
    (hγ : ∀ c : L, γ (algebraMap L M c) = algebraMap L M (φ₀ c))
    (hφ' : ∀ c : L, φ' (algebraMap L L' c) = algebraMap L L' (φ₀ c))
    (k : ℕ) (x : M) (y : L') :
    (semilinearTensorEquiv γ φ' φ₀ hγ hφ' ^ k) (x ⊗ₜ[L] y) =
      (γ ^ k) x ⊗ₜ[L] (φ' ^ k) y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply, ih, semilinearTensorEquiv_tmul]

end SemilinearTensor

section FixedFieldGalois

variable {E K F M L : Type*}
    [Field E] [Field K] [Field F] [Field M] [Field L]
    [Algebra E K] [Algebra K F] [Algebra E F] [IsScalarTower E K F]
    [Algebra F M] [Algebra K M] [Algebra E M]
    [IsScalarTower K F M] [IsScalarTower E F M] [IsScalarTower E K M]
    [Algebra E L] [Algebra L M] [IsScalarTower E L M]

private theorem constRestrict_mem [Finite L] (hM : IsFunctionField E M)
    (hML : IsFunctionField L M) (hexML : IsIntegrallyClosedIn L M)
    (γ : M ≃ₐ[K] M) (a : L) :
    γ (algebraMap L M a) ∈ Set.range (algebraMap L M) := by
  rw [← hM.isAlgebraic_iff_mem_range_algebraMap hML hexML]
  have ha : IsAlgebraic E (algebraMap L M a) :=
    (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := E) a)).isAlgebraic
  exact ha.algHom (γ.restrictScalars E).toAlgHom

private noncomputable def constRestrictHom [Finite L] (hM : IsFunctionField E M)
    (hML : IsFunctionField L M) (hexML : IsIntegrallyClosedIn L M)
    (γ : M ≃ₐ[K] M) : L →ₐ[E] L where
  toFun a := (constRestrict_mem (E := E) (K := K) hM hML hexML γ a).choose
  map_one' := (algebraMap L M).injective <| by
    rw [(constRestrict_mem hM hML hexML γ 1).choose_spec, map_one, map_one]
  map_mul' a b := (algebraMap L M).injective <| by
    rw [(constRestrict_mem hM hML hexML γ (a * b)).choose_spec, map_mul, map_mul, map_mul,
      (constRestrict_mem hM hML hexML γ a).choose_spec,
      (constRestrict_mem hM hML hexML γ b).choose_spec]
  map_zero' := (algebraMap L M).injective <| by
    rw [(constRestrict_mem hM hML hexML γ 0).choose_spec, map_zero, map_zero]
  map_add' a b := (algebraMap L M).injective <| by
    rw [(constRestrict_mem hM hML hexML γ (a + b)).choose_spec, map_add, map_add, map_add,
      (constRestrict_mem hM hML hexML γ a).choose_spec,
      (constRestrict_mem hM hML hexML γ b).choose_spec]
  commutes' c := (algebraMap L M).injective <| by
    rw [(constRestrict_mem hM hML hexML γ (algebraMap E L c)).choose_spec,
      ← IsScalarTower.algebraMap_apply E L M, IsScalarTower.algebraMap_apply E K M, γ.commutes,
      ← IsScalarTower.algebraMap_apply E K M, IsScalarTower.algebraMap_apply E L M]

private theorem algebraMap_constRestrictHom [Finite L] (hM : IsFunctionField E M)
    (hML : IsFunctionField L M) (hexML : IsIntegrallyClosedIn L M)
    (γ : M ≃ₐ[K] M) (a : L) :
    algebraMap L M (constRestrictHom (E := E) (K := K) hM hML hexML γ a) =
      γ (algebraMap L M a) :=
  (constRestrict_mem hM hML hexML γ a).choose_spec

/-- An automorphism of `M` over `K` restricts to an `E`-automorphism of the exact
constant field `L` of `M`. -/
private noncomputable def constRestrict [Finite L] (hM : IsFunctionField E M)
    (hML : IsFunctionField L M) (hexML : IsIntegrallyClosedIn L M) :
    (M ≃ₐ[K] M) →* (L ≃ₐ[E] L) := by
  have hcomp (γ₁ γ₂ : M ≃ₐ[K] M) :
      (constRestrictHom hM hML hexML γ₁).comp (constRestrictHom hM hML hexML γ₂) =
        constRestrictHom hM hML hexML (γ₁ * γ₂) := by
    ext a
    apply (algebraMap L M).injective
    simp only [AlgHom.comp_apply, algebraMap_constRestrictHom]
    rfl
  have hone : constRestrictHom hM hML hexML (1 : M ≃ₐ[K] M) = AlgHom.id E L := by
    ext a
    apply (algebraMap L M).injective
    simp [algebraMap_constRestrictHom]
  exact
    { toFun γ := AlgEquiv.ofAlgHom (constRestrictHom hM hML hexML γ)
        (constRestrictHom hM hML hexML γ⁻¹)
        (by rw [hcomp, mul_inv_cancel, hone]) (by rw [hcomp, inv_mul_cancel, hone])
      map_one' := by ext a; exact congrArg (fun f : L →ₐ[E] L ↦ f a) hone
      map_mul' γ₁ γ₂ := by
        ext a
        exact (congrArg (fun f : L →ₐ[E] L ↦ f a) (hcomp γ₁ γ₂)).symm }

private theorem algebraMap_constRestrict [Finite L] (hM : IsFunctionField E M)
    (hML : IsFunctionField L M) (hexML : IsIntegrallyClosedIn L M)
    (γ : M ≃ₐ[K] M) (a : L) :
    algebraMap L M (constRestrict (E := E) (K := K) hM hML hexML γ a) =
      γ (algebraMap L M a) :=
  algebraMap_constRestrictHom hM hML hexML γ a

omit [IsScalarTower E K F] in
private theorem constRestrict_comp_fixingSubgroup_surjective [Finite L]
    [IsGalois K M] (hM : IsFunctionField E M)
    (hML : IsFunctionField L M) (hexML : IsIntegrallyClosedIn L M)
    (hexF : IsIntegrallyClosedIn E F) :
    Function.Surjective
      ((constRestrict (E := E) (K := K) hM hML hexML).comp
        ((IsScalarTower.toAlgHom K F M).fieldRange.fixingSubgroup.subtype)) := by
  set H := (IsScalarTower.toAlgHom K F M).fieldRange.fixingSubgroup
  set img := ((constRestrict (E := E) (K := K) hM hML hexML).comp H.subtype).range
  rw [← MonoidHom.range_eq_top]
  change img = ⊤
  have hfix : fixedField img = ⊥ := by
    refine eq_bot_iff.mpr fun a ha ↦ mem_bot.mpr ?_
    have hMfix : ∀ σ ∈ H, σ (algebraMap L M a) = algebraMap L M a := fun σ hσ ↦ by
      rw [← algebraMap_constRestrict (E := E) (K := K) hM hML hexML σ a]
      exact congrArg (algebraMap L M) ((mem_fixedField_iff img a).mp ha _ ⟨⟨σ, hσ⟩, rfl⟩)
    have hmemF : algebraMap L M a ∈ (IsScalarTower.toAlgHom K F M).fieldRange := by
      rw [← IntermediateField.fixedField_fixingSubgroup (IsScalarTower.toAlgHom K F M).fieldRange]
      exact (mem_fixedField_iff H _).mpr hMfix
    obtain ⟨b, hb⟩ := hmemF
    have hbint : IsIntegral E b := by
      have ha' : IsIntegral E (algebraMap L M a) :=
        IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := E) a)
      have hb' : IsIntegral E (algebraMap F M b) := by
        simpa [IsScalarTower.coe_toAlgHom'] using hb.symm ▸ ha'
      exact isIntegral_algebraMap_iff.mp hb'
    obtain ⟨c, rfl⟩ := hexF.algebraMap_eq_of_integral hbint
    refine ⟨c, (algebraMap L M).injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply E L M, IsScalarTower.algebraMap_apply E F M]
    exact hb
  rw [← IntermediateField.fixingSubgroup_fixedField img, hfix, IntermediateField.fixingSubgroup_bot]

/-- Frobenius substitution at a place `Q` of `M / E` lying over an unramified
rational place `P` of `K / E`. -/
private theorem exists_frobenius_at_place [Fintype E] [FiniteDimensional K M] [IsGalois K M]
    (hK : IsFunctionField E K) (Q : Place E M)
    (hPdeg : (Q.restrict E K).degree = 1) (hram : Q.ramificationIdx K = 1) :
    ∃ σ : M ≃ₐ[K] M,
      σ • Q = Q ∧
      (∀ z ∈ Q.integers, Q.valuation (σ z - z ^ Fintype.card E) < 1) ∧
      Subgroup.zpowers σ = Q.integers.decompositionSubgroup K ∧
      orderOf σ = Q.degree := by
  set P := Q.restrict E K
  have hM : IsFunctionField E M := hK.finite_extension (E := M)
  have : FiniteDimensional E Q.ResidueField := Q.finiteDimensional_residueField hM
  have : Finite Q.ResidueField := Module.finite_of_finite E
  let : Fintype Q.ResidueField := Fintype.ofFinite _
  have : FiniteDimensional E P.ResidueField := P.finiteDimensional_residueField hK
  have : Finite P.ResidueField := Module.finite_of_finite E
  let : Fintype P.ResidueField := Fintype.ofFinite _
  have : Algebra.IsSeparable P.ResidueField Q.ResidueField := inferInstance
  have hinert : Q.integers.inertiaSubgroup K = ⊥ := by
    have hc := Place.card_inertiaSubgroup K Q
    rw [hram, Nat.card_eq_one_iff_unique] at hc
    have : Subsingleton (Q.integers.inertiaSubgroup K) := hc.1
    exact Subgroup.eq_bot_of_subsingleton (H := Q.integers.inertiaSubgroup K)
  have hbij : Function.Bijective (Place.residueAut K Q) := by
    refine ⟨?_, Place.residueAut_surjective K Q⟩
    rw [← MonoidHom.ker_eq_bot_iff, Place.ker_residueAut, hinert]
  let e : Q.integers.decompositionSubgroup K ≃*
      (Q.ResidueField ≃ₐ[P.ResidueField] Q.ResidueField) :=
    MulEquiv.ofBijective (Place.residueAut K Q) hbij
  let φres := FiniteField.frobeniusAlgEquivOfAlgebraic P.ResidueField Q.ResidueField
  let g := e.symm φres
  let σ : M ≃ₐ[K] M := g.val
  have hσQ : σ • Q = Q := by
    rw [← MulAction.mem_stabilizer_iff, Place.stabilizer_eq_decompositionSubgroup]
    exact g.property
  have hPcard : Fintype.card P.ResidueField = Fintype.card E :=
    Fintype.card_congr (P.residueFieldEquivOfDegreeEqOne hPdeg).symm.toEquiv
  have hσfrob : ∀ z ∈ Q.integers, Q.valuation (σ z - z ^ Fintype.card E) < 1 := by
    intro z hz
    let z' : Q.integers := ⟨z, hz⟩
    have hres : Place.residueAut K Q g (IsLocalRing.residue Q.integers z') =
        (IsLocalRing.residue Q.integers z') ^ Fintype.card E := by
      have hg : Place.residueAut K Q g = φres := e.apply_symm_apply φres
      rw [hg, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hPcard]
    rw [Place.residueAut_residue] at hres
    have hsub : IsLocalRing.residue Q.integers (g • z' - z' ^ Fintype.card E) = 0 := by
      rw [map_sub, map_pow, hres, sub_self]
    exact (Q.residue_eq_zero_iff_valuation_lt_one).mp hsub
  have hzpow : Subgroup.zpowers σ = Q.integers.decompositionSubgroup K := by
    refine le_antisymm (Subgroup.zpowers_le.mpr g.property) fun τ hτ ↦ ?_
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
      P.ResidueField Q.ResidueField).surjective (e ⟨τ, hτ⟩)
    have hgn : g ^ (n : ℕ) = ⟨τ, hτ⟩ := e.injective <| by
      rw [map_pow, e.apply_symm_apply]
      exact hn
    exact ⟨(n : ℤ), by simpa [zpow_natCast] using congrArg Subtype.val hgn⟩
  have hord : orderOf σ = Q.degree := by
    rw [← Nat.card_zpowers, hzpow, Place.card_decompositionSubgroup K Q, hram, one_mul,
      Place.degree_eq_degree_restrict_mul_relativeDegree E K Q, hPdeg, one_mul]
  exact ⟨σ, hσQ, hσfrob, hzpow, hord⟩

private theorem constRestrict_eq_frobenius_of_frob_at_place [Fintype E] [Finite L]
    (hM : IsFunctionField E M) (hML : IsFunctionField L M) (hexML : IsIntegrallyClosedIn L M)
    (Q : Place E M) (σ : M ≃ₐ[K] M)
    (hσfrob : ∀ z ∈ Q.integers, Q.valuation (σ z - z ^ Fintype.card E) < 1) :
    constRestrict (E := E) (K := K) hM hML hexML σ =
      FiniteField.frobeniusAlgEquivOfAlgebraic E L := by
  ext a
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  let QL := Place.constantsEquiv E L M Q
  have ha : algebraMap L M a ∈ Q.integers := by
    rw [← Place.integers_constantsEquiv (k' := L) Q]
    exact QL.algebraMap_mem_integers a
  have hlt := hσfrob (algebraMap L M a) ha
  rw [← algebraMap_constRestrict (E := E) (K := K) hM hML hexML σ a, ← map_pow, ← map_sub] at hlt
  by_contra hne
  have h1 : QL.valuation (algebraMap L M (constRestrict hM hML hexML σ a - a ^ Fintype.card E)) =
      1 :=
    QL.isTrivialOn.eq_one _ (sub_ne_zero.mpr hne)
  rw [Place.valuation_constantsEquiv] at h1
  exact hlt.ne h1

omit [IsScalarTower E F M] in
/-- Fixed cosets of `Gal(M/K) / Gal(M/F)` under the local Frobenius substitutions
inject into rational places of `F / E`. -/
private theorem fixedCosetCount_le_card_rational_places [FiniteDimensional K M] [IsGalois K M]
    (I : Finset (Place E K)) (hIdeg : ∀ P ∈ I, P.degree = 1)
    (Q : I → Place E M) (hQ : ∀ i, (Q i).restrict E K = i.val)
    (σ : I → (M ≃ₐ[K] M))
    (hσzpow : ∀ i, Subgroup.zpowers (σ i) = (Q i).integers.decompositionSubgroup K) :
    let H := (IsScalarTower.toAlgHom K F M).fieldRange.fixingSubgroup
    ∃ S : Finset (Place E F), (∀ R ∈ S, R.degree = 1) ∧ fixedCosetCount H σ ≤ S.card := by
  classical
  intro H
  set Fr := (IsScalarTower.toAlgHom K F M).fieldRange
  let eF : F ≃ₐ[K] Fr := (IsScalarTower.toAlgHom K F M).equivFieldRange
  let emb : Place E Fr ↪ Place E F :=
    ⟨fun R ↦ R.map (eF.symm.restrictScalars E),
      fun R₁ R₂ h ↦ by
        have h1 := congrArg (Place.map (eF.restrictScalars E)) h
        have hcomp : (eF.symm.restrictScalars E).trans (eF.restrictScalars E) = AlgEquiv.refl := by
          ext; simp
        rwa [Place.map_map, Place.map_map, hcomp, Place.map_refl, Place.map_refl] at h1⟩
  let toPlace (i : I) (x : {x : (M ≃ₐ[K] M) ⧸ H // σ i • x = x}) : Place E Fr :=
    ((Quotient.out x.val)⁻¹ • Q i).restrict E Fr
  have hres (i : I) (u : M ≃ₐ[K] M) : ((u⁻¹ • Q i).restrict E Fr).restrict E K = i.val := by
    rw [Place.restrict_restrict, Place.restrict_smul, hQ i]
  have hdeg (i : I) (x : {x : (M ≃ₐ[K] M) ⧸ H // σ i • x = x}) : (toPlace i x).degree = 1 := by
    set u := Quotient.out x.val
    have hx : σ i • (u : (M ≃ₐ[K] M) ⧸ H) = (u : (M ≃ₐ[K] M) ⧸ H) := by
      simpa only [u, Quotient.out_eq] using x.property
    have hmem : u⁻¹ * σ i * u ∈ H := by
      rw [mul_assoc, ← QuotientGroup.eq, eq_comm]
      exact hx
    have hDle : (u⁻¹ • Q i).integers.decompositionSubgroup K ≤ H := by
      rw [Place.decompositionSubgroup_integers_smul, ← hσzpow i, Subgroup.map_le_iff_le_comap,
        Subgroup.zpowers_le]
      simpa [MulAut.conj_apply] using hmem
    have hrel := Place.ramificationIdx_mul_relativeDegree_restrict_eq_relIndex (k := E) (F := K)
      (u⁻¹ • Q i) Fr
    have hone : H.relIndex ((u⁻¹ • Q i).integers.decompositionSubgroup K) = 1 :=
      Subgroup.relIndex_eq_one.mpr hDle
    change Place.ramificationIdx K (toPlace i x) * Place.relativeDegree E K (toPlace i x) =
      H.relIndex ((u⁻¹ • Q i).integers.decompositionSubgroup K) at hrel
    rw [hone, mul_eq_one] at hrel
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree E K (toPlace i x), hrel.2, mul_one,
      hres i u]
    exact hIdeg i.val i.property
  have hinj : Function.Injective
      (fun p : Σ i : I, {x : (M ≃ₐ[K] M) ⧸ H // σ i • x = x} ↦ emb (toPlace p.1 p.2)) := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    have hEq : toPlace i₁ x₁ = toPlace i₂ x₂ := emb.injective h
    have hi : i₁ = i₂ := Subtype.ext <| by
      have h1 : (toPlace i₁ x₁).restrict E K = (toPlace i₂ x₂).restrict E K := by rw [hEq]
      dsimp only [toPlace] at h1
      rwa [hres i₁ _, hres i₂ _] at h1
    subst hi
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    set u₁ := Quotient.out x₁.val
    set u₂ := Quotient.out x₂.val
    obtain ⟨h', hh'⟩ := Place.exists_smul_eq_of_restrict_eq (k := E) (F := Fr) hEq
    have hstab : u₂ * h'.restrictScalars K * u₁⁻¹ ∈ (Q i₁).integers.decompositionSubgroup K := by
      rw [← Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff,
        mul_smul, mul_smul, Place.restrictScalars_smul, hh', smul_inv_smul]
    have hx₁' : σ i₁ • (u₁ : (M ≃ₐ[K] M) ⧸ H) = (u₁ : (M ≃ₐ[K] M) ⧸ H) := by
      simpa only [u₁, Quotient.out_eq] using x₁.property
    have hx₁ : u₁⁻¹ * σ i₁ * u₁ ∈ H := by
      rw [mul_assoc, ← QuotientGroup.eq, eq_comm]
      exact hx₁'
    have hconj : u₁⁻¹ * (u₂ * h'.restrictScalars K * u₁⁻¹) * u₁ ∈ H := by
      have hle : ((Q i₁).integers.decompositionSubgroup K).map (MulAut.conj u₁⁻¹) ≤ H := by
        rw [← hσzpow i₁, Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
        simpa [MulAut.conj_apply] using hx₁
      exact hle (Subgroup.mem_map_of_mem _ hstab)
    have hh'H : h'.restrictScalars K ∈ H :=
      (IntermediateField.mem_fixingSubgroup_iff Fr _).mpr fun y hy ↦ h'.commutes ⟨y, hy⟩
    have hprod : u₁⁻¹ * u₂ * h'.restrictScalars K ∈ H := by
      simpa [mul_assoc] using hconj
    have hu₁₂ : u₁⁻¹ * u₂ ∈ H := by
      have := H.mul_mem hprod (H.inv_mem hh'H)
      simpa [mul_assoc] using this
    rw [← Quotient.out_eq x₁.val, ← Quotient.out_eq x₂.val]
    exact QuotientGroup.eq.mpr hu₁₂
  let S : Finset (Place E F) := Finset.univ.image
    (fun p : Σ i : I, {x : (M ≃ₐ[K] M) ⧸ H // σ i • x = x} ↦ emb (toPlace p.1 p.2))
  refine ⟨S, ?_, ?_⟩
  · intro R hR
    obtain ⟨⟨i, x⟩, -, rfl⟩ := Finset.mem_image.mp hR
    change (Place.map (eF.symm.restrictScalars E) (toPlace i x)).degree = 1
    rw [Place.degree_map]
    exact hdeg i x
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sigma]
    simp only [fixedCosetCount, Nat.card_eq_fintype_card]
    exact le_rfl

private theorem degree_constantsEquiv_mul [Finite L] (hM : IsFunctionField E M)
    (Q : Place E M) :
    Module.finrank E L * (Place.constantsEquiv E L M Q).degree = Q.degree := by
  let QL := Place.constantsEquiv E L M Q
  have hQfin : FiniteDimensional E Q.ResidueField := Q.finiteDimensional_residueField hM
  let : Algebra E QL.ResidueField :=
    ((algebraMap L QL.ResidueField).comp (algebraMap E L)).toAlgebra
  have : IsScalarTower E L QL.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
  let eInt : Q.integers ≃+* QL.integers :=
    { toFun x := ⟨x.val, x.property⟩
      invFun x := ⟨x.val, x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  let eRes : Q.ResidueField ≃+* QL.ResidueField := IsLocalRing.ResidueField.mapEquiv eInt
  have hcomm : eRes.toRingHom.comp (algebraMap E Q.ResidueField) =
      algebraMap E QL.ResidueField := by
    ext c
    change eRes (IsLocalRing.residue Q.integers (algebraMap E Q.integers c)) =
      IsLocalRing.residue QL.integers (algebraMap L QL.integers (algebraMap E L c))
    rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
    congr 1
    apply Subtype.ext
    change algebraMap E M c = algebraMap L M (algebraMap E L c)
    exact IsScalarTower.algebraMap_apply E L M c
  let eAlg : Q.ResidueField ≃ₐ[E] QL.ResidueField :=
    AlgEquiv.ofCommutes (e := eRes) (fun c ↦ congrFun (congrArg DFunLike.coe hcomm) c)
  rw [Place.degree_eq_finrank, Place.degree_eq_finrank,
    Module.finrank_mul_finrank E L QL.ResidueField]
  exact eAlg.symm.toLinearEquiv.finrank_eq

private theorem isGalois_of_constantCompositum_eq_top {L' M' : Type*} [Field L'] [Field M']
    [Algebra L L'] [FiniteDimensional L L'] [IsGalois L L']
    [Algebra L M'] [Algebra M M'] [Algebra L' M']
    [IsScalarTower L M M'] [IsScalarTower L L' M']
    (hcomp : constantCompositum M L' M' = ⊤) :
    FiniteDimensional M M' ∧ IsGalois M M' := by
  have hfin : FiniteDimensional M M' :=
    finiteDimensional_of_constantCompositum_eq_top (k := L) hcomp
  have hsep : Algebra.IsSeparable M M' :=
    isSeparable_of_constantCompositum_eq_top (k := L) hcomp
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L L'
  set f := minpoly L α
  have hsplit : (f.map (algebraMap L L')).Splits := Normal.splits (F := L) (K := L') inferInstance α
  have hsplitM : ((f.map (algebraMap L M)).map (algebraMap M M')).Splits := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq L M M',
      IsScalarTower.algebraMap_eq L L' M', ← Polynomial.map_map]
    exact hsplit.map _
  have hmem : algebraMap L' M' α ∈ (f.map (algebraMap L M)).rootSet M' := by
    rw [Polynomial.mem_rootSet]
    refine ⟨Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)), ?_⟩
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  set Ktop := IntermediateField.adjoin M ((f.map (algebraMap L M)).rootSet M')
  have hKtop : Ktop = ⊤ := by
    refine top_unique ?_
    rw [← hcomp, constantCompositum_eq_adjoin_of_adjoin_eq_top M L' M' {α} hα, Set.image_singleton]
    exact IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin M _ hmem)
  have : Polynomial.IsSplittingField M Ktop (f.map (algebraMap L M)) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplitM
  have : Normal M Ktop := Normal.of_isSplittingField (f.map (algebraMap L M))
  have : Normal M M' := Normal.of_algEquiv ((IntermediateField.equivOfEq hKtop).trans
    (IntermediateField.topEquiv (F := M) (E := M')))
  exact ⟨hfin, ⟨⟩⟩

omit [Algebra E K] [Algebra E M] [Algebra E L] [IsScalarTower E K M] [IsScalarTower E L M] in
/-- Every place of `M' = M · L'` lying over a place `QL` of `M / L` whose Frobenius is `γ`
(with `QL.degree = [L' : L]`) has degree one over `L'` and is fixed by `τ' = γ ⊗ φ'`. -/
private theorem degree_and_valuation_fixed_of_frob [Fintype E] [Finite L]
    {L' M' : Type*} [Field L'] [Field M']
    [Algebra L L'] [FiniteDimensional L L'] [IsGalois L L']
    [Algebra E M'] [Algebra L M'] [Algebra M M'] [Algebra L' M'] [Algebra.IsIntegral M M']
    [IsScalarTower L M M'] [IsScalarTower L L' M']
    (hML : IsFunctionField L M) (hexML : IsIntegrallyClosedIn L M)
    (hcomp : constantCompositum M L' M' = ⊤)
    (γ : M ≃ₐ[K] M) (τ' : M' ≃ₐ[E] M')
    (hτM : ∀ x : M, τ' (algebraMap M M' x) = algebraMap M M' (γ x))
    (hτL' : ∀ c : L', τ' (algebraMap L' M' c) = algebraMap L' M' (c ^ Fintype.card E))
    (QL : Place L M) (hQLdeg : QL.degree = Module.finrank L L')
    (hQLemb : Nonempty (QL.ResidueField →ₐ[L] L'))
    (hQLval : ∀ x : M, QL.valuation (γ x) = QL.valuation x)
    (hQLfrob : ∀ z ∈ QL.integers, QL.valuation (γ z - z ^ Fintype.card E) < 1)
    (Q' : Place L' M') (hQ' : Q'.restrict L M = QL) :
    Q'.degree = 1 ∧ ∀ z : M', Q'.valuation (τ' z) = Q'.valuation z := by
  subst QL
  have ⟨hfinMM', hgalMM'⟩ := isGalois_of_constantCompositum_eq_top (L := L) hcomp
  have hM'L' : IsFunctionField L' M' := hML.of_constantCompositum_eq_top hcomp
  have hexM'L' : IsIntegrallyClosedIn L' M' := hexML.of_constantCompositum_eq_top hcomp
  obtain ⟨φemb⟩ := hQLemb
  have hQ'deg : Q'.degree = 1 :=
    Place.degree_eq_one_of_constantCompositum_eq_top hML hexML hcomp Q' φemb
  refine ⟨hQ'deg, ?_⟩
  let Q₁' : Place L' M' :=
    { valuation := Q'.valuation.comap τ'.toRingHom
      valuation_surjective := fun w ↦
        let ⟨z, hz⟩ := Q'.valuation_surjective w
        ⟨τ'.symm z, by simpa using hz⟩
      isTrivialOn := ⟨fun c hc ↦ by
        change Q'.valuation (τ' (algebraMap L' M' c)) = 1
        rw [hτL' c]
        exact Q'.isTrivialOn.eq_one _ (pow_ne_zero _ hc)⟩ }
  have hQ₁'res : Q₁'.restrict L M = Q'.restrict L M := by
    rw [Place.restrict_eq_iff_integers_le]
    intro x hx
    change Q'.valuation (τ' (algebraMap M M' x)) ≤ 1
    rw [hτM x, ← Place.mem_integers_iff, ← Place.mem_integers_restrict_iff L M Q',
      Place.mem_integers_iff, hQLval x]
    exact (Q'.restrict L M).mem_integers_iff.mp hx
  let Q_L : Place L M' := (Place.constantsEquiv L L' M').symm Q'
  let Q₁_L : Place L M' := (Place.constantsEquiv L L' M').symm Q₁'
  have hQLres : Q_L.restrict L M = Q'.restrict L M := Place.ext <| Valuation.ext fun x ↦ rfl
  have hQ₁Lres : Q₁_L.restrict L M = Q'.restrict L M := Place.ext <| Valuation.ext fun x ↦ by
    change (Q₁_L.restrict L M).valuation x = (Q'.restrict L M).valuation x
    rw [← hQ₁'res]
    rfl
  obtain ⟨h, hh⟩ := Place.exists_smul_eq_of_restrict_eq (k := L) (F := M)
    (hQLres.trans hQ₁Lres.symm)
  have hresSurj :
      Function.Surjective (algebraMap (Q'.restrict L M).ResidueField Q'.ResidueField) := by
    let : Algebra L Q'.ResidueField :=
      ((algebraMap L' Q'.ResidueField).comp (algebraMap L L')).toAlgebra
    have : IsScalarTower L L' Q'.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower L (Q'.restrict L M).ResidueField Q'.ResidueField :=
      .of_algebraMap_eq fun c ↦ by
        rw [IsScalarTower.algebraMap_apply L L' Q'.ResidueField]
        exact (Place.algebraMap_residueField_algebraMap Q' c).symm
    have : FiniteDimensional L (Q'.restrict L M).ResidueField :=
      (Q'.restrict L M).finiteDimensional_residueField hML
    have : FiniteDimensional L Q'.ResidueField := by
      have : FiniteDimensional L' Q'.ResidueField := Q'.finiteDimensional_residueField hM'L'
      exact Module.Finite.trans L' Q'.ResidueField
    have hfinQ' : Module.finrank L Q'.ResidueField =
        Module.finrank L (Q'.restrict L M).ResidueField := by
      rw [← Place.degree_eq_finrank, hQLdeg,
        ← Module.finrank_mul_finrank L L' Q'.ResidueField, ← Place.degree_eq_finrank, hQ'deg,
        mul_one]
    let fLin : (Q'.restrict L M).ResidueField →ₗ[L] Q'.ResidueField :=
      (IsScalarTower.toAlgHom L (Q'.restrict L M).ResidueField Q'.ResidueField).toLinearMap
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := fLin) hfinQ'.symm).mp
      (algebraMap (Q'.restrict L M).ResidueField Q'.ResidueField).injective
  have hfixL' (c : L') : h.symm (algebraMap L' M' c) = algebraMap L' M' c := by
    obtain ⟨y, hy⟩ := hresSurj (algebraMap L' Q'.ResidueField c)
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := (Q'.restrict L M).integers) y
    have hlt : Q'.valuation (algebraMap M M' x.val - algebraMap L' M' c) < 1 := by
      have hx' : algebraMap M M' x.val ∈ Q'.integers :=
        (Place.mem_integers_restrict_iff L M Q' x.val).mp x.property
      have hsubMem : algebraMap M M' x.val - algebraMap L' M' c ∈ Q'.integers :=
        Q'.integers.sub_mem hx' (Q'.algebraMap_mem_integers c)
      rw [← Place.residue_eq_zero_iff_valuation_lt_one (f := ⟨_, hsubMem⟩)]
      have hres : IsLocalRing.residue Q'.integers ⟨algebraMap M M' x.val, hx'⟩ =
          algebraMap L' Q'.ResidueField c := by
        rw [← hy, IsLocalRing.ResidueField.algebraMap_residue]
        congr 1
      rw [show (⟨algebraMap M M' x.val - algebraMap L' M' c, hsubMem⟩ : Q'.integers) =
        ⟨algebraMap M M' x.val, hx'⟩ - algebraMap L' Q'.integers c from Subtype.ext rfl,
        map_sub, hres, Place.algebraMap_residueField, sub_self]
    have hlt1 : Q₁'.valuation (algebraMap M M' x.val - algebraMap L' M' c) < 1 := by
      change Q'.valuation (τ' (algebraMap M M' x.val - algebraMap L' M' c)) < 1
      rw [map_sub, hτM, hτL']
      have hpow : (algebraMap M M' x.val - algebraMap L' M' c) ^ Fintype.card E =
          algebraMap M M' (x.val ^ Fintype.card E) - algebraMap L' M' (c ^ Fintype.card E) := by
        rw [← Nat.card_eq_fintype_card, TauCeti.FiniteField.sub_pow_natCard E M',
          map_pow, map_pow]
      have hsplit : algebraMap M M' (γ x.val) - algebraMap L' M' (c ^ Fintype.card E) =
          algebraMap M M' (γ x.val - x.val ^ Fintype.card E) +
            (algebraMap M M' x.val - algebraMap L' M' c) ^ Fintype.card E := by
        rw [hpow, map_sub]
        ring
      rw [hsplit]
      refine Q'.valuation.map_add_lt ?_ ?_
      · have hram1 : Q'.ramificationIdx M = 1 :=
          Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := L) hcomp Q'
        have hltQL := hQLfrob x.val x.property
        have hvalEq : Q'.valuation (algebraMap M M' (γ x.val - x.val ^ Fintype.card E)) =
            (Q'.restrict L M).valuation (γ x.val - x.val ^ Fintype.card E) := by
          rw [Place.valuation_algebraMap_restrict L M Q', hram1, pow_one]
        rwa [hvalEq]
      · rw [map_pow]
        exact pow_lt_one₀ zero_le hlt Fintype.card_ne_zero
    have hlt2 : Q'.valuation (algebraMap M M' x.val - h.symm (algebraMap L' M' c)) < 1 := by
      have hvalh : Q₁'.valuation (algebraMap M M' x.val - algebraMap L' M' c) =
          Q'.valuation (h.symm (algebraMap M M' x.val - algebraMap L' M' c)) := by
        change Q₁_L.valuation _ = Q_L.valuation _
        rw [← hh, Place.valuation_smul]
      rw [hvalh, map_sub, h.symm.commutes] at hlt1
      exact hlt1
    have hltDiff : Q'.valuation (h.symm (algebraMap L' M' c) - algebraMap L' M' c) < 1 := by
      have heq : h.symm (algebraMap L' M' c) - algebraMap L' M' c =
          (algebraMap M M' x.val - algebraMap L' M' c) -
            (algebraMap M M' x.val - h.symm (algebraMap L' M' c)) := by ring
      rw [heq]
      exact Q'.valuation.map_sub_lt hlt hlt2
    have hmemL' : h.symm (algebraMap L' M' c) ∈ Set.range (algebraMap L' M') := by
      have hM'L : IsFunctionField L M' := hML.finite_extension (E := M')
      rw [← hM'L.isAlgebraic_iff_mem_range_algebraMap hM'L' hexM'L']
      have hc : IsAlgebraic L (algebraMap L' M' c) :=
        (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := L) c)).isAlgebraic
      exact hc.algHom (h.symm.restrictScalars L).toAlgHom
    obtain ⟨d, hd⟩ := hmemL'
    rw [← hd, ← map_sub] at hltDiff
    by_contra hne
    have hne' : d - c ≠ 0 := sub_ne_zero.mpr fun hdc ↦ hne (by rw [← hd, hdc])
    exact hltDiff.ne (Q'.isTrivialOn.eq_one _ hne')
  have hh1 : h = 1 := by
    have hsymm1 : h.symm = 1 := by
      ext z
      have hz : z ∈ constantCompositum M L' M' := hcomp ▸ IntermediateField.mem_top
      rw [constantCompositum_def] at hz
      induction hz using IntermediateField.adjoin_induction with
      | mem y hy =>
        obtain ⟨c, rfl⟩ := hy
        exact hfixL' c
      | algebraMap x => exact h.symm.commutes x
      | add a b _ _ ha hb => simp [ha, hb]
      | mul a b _ _ ha hb => simp [ha, hb]
      | inv a _ ha => simp [ha]
    exact h.symm_symm ▸ congrArg AlgEquiv.symm hsymm1
  intro z
  have hQeq : Q₁_L = Q_L := by rw [← hh, hh1, one_smul]
  exact congrArg (fun P : Place L M' ↦ P.valuation z) hQeq

open Classical in
private theorem card_twistPairs_le_mul_card_image [Finite L]
    [FiniteDimensional K M] [IsGalois K M]
    (I : Finset (Place E K)) (Q : I → Place E M) (hQ : ∀ i, (Q i).restrict E K = i.val)
    (σ : I → (M ≃ₐ[K] M))
    (hσzpow : ∀ i, Subgroup.zpowers (σ i) = (Q i).integers.decompositionSubgroup K)
    (γ : M ≃ₐ[K] M) :
    let Aγ := (Finset.univ : Finset (I × (M ≃ₐ[K] M))).filter fun x ↦ x.2⁻¹ * σ x.1 * x.2 = γ
    let toQL : I × (M ≃ₐ[K] M) → Place L M := fun x ↦ Place.constantsEquiv E L M (x.2⁻¹ • Q x.1)
    twistCount σ γ = Aγ.card ∧ Aγ.card ≤ orderOf γ * (Aγ.image toQL).card := by
  intro Aγ toQL
  refine ⟨?_, ?_⟩
  · unfold twistCount
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_filter]
  · refine Finset.card_le_mul_card_image Aγ (orderOf γ) fun QL hQL ↦ ?_
    obtain ⟨⟨i₀, u₀⟩, h₀, rfl⟩ := Finset.mem_image.mp hQL
    have hconj₀ : u₀⁻¹ * σ i₀ * u₀ = γ := (Finset.mem_filter.mp h₀).2
    have hDcard : Nat.card ((Q i₀).integers.decompositionSubgroup K) = orderOf γ := by
      rw [← hσzpow i₀, Nat.card_zpowers]
      simpa only [← hconj₀, MulAut.conj_apply, inv_inv] using
        ((MulAut.conj u₀⁻¹).orderOf_eq (σ i₀)).symm
    let fib := Aγ.filter fun x ↦ toQL x = toQL (i₀, u₀)
    have hfib_le : fib.card ≤ Nat.card ((Q i₀).integers.decompositionSubgroup K) := by
      let Dset : Finset (M ≃ₐ[K] M) := ((Q i₀).integers.decompositionSubgroup K : Set _).toFinset
      have hDset : Dset.card = Nat.card ((Q i₀).integers.decompositionSubgroup K) := by
        simp [Dset, Nat.card_eq_fintype_card]
      rw [← hDset]
      refine Finset.card_le_card_of_injOn (fun x ↦ u₀ * x.2⁻¹) ?_ ?_
      · intro x hx
        have hxEq : x.2⁻¹ • Q x.1 = u₀⁻¹ • Q i₀ :=
          (Place.constantsEquiv E L M).injective (Finset.mem_filter.mp hx).2
        have hxi : x.1 = i₀ := Subtype.ext <| by
          have h1 : (x.2⁻¹ • Q x.1).restrict E K = (u₀⁻¹ • Q i₀).restrict E K := by rw [hxEq]
          simpa only [Place.restrict_smul, hQ] using h1
        simp only [Dset, Set.mem_toFinset, SetLike.mem_coe]
        rw [← Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff,
          mul_smul, ← hxi, hxEq, smul_inv_smul, hxi]
      · intro x₁ hx₁ x₂ hx₂ heq
        have hEq₁ : x₁.2⁻¹ • Q x₁.1 = u₀⁻¹ • Q i₀ :=
          (Place.constantsEquiv E L M).injective (Finset.mem_filter.mp hx₁).2
        have hEq₂ : x₂.2⁻¹ • Q x₂.1 = u₀⁻¹ • Q i₀ :=
          (Place.constantsEquiv E L M).injective (Finset.mem_filter.mp hx₂).2
        have hi₁ : x₁.1 = i₀ := Subtype.ext <| by
          have h1 : (x₁.2⁻¹ • Q x₁.1).restrict E K = (u₀⁻¹ • Q i₀).restrict E K := by rw [hEq₁]
          simpa only [Place.restrict_smul, hQ] using h1
        have hi₂ : x₂.1 = i₀ := Subtype.ext <| by
          have h2 : (x₂.2⁻¹ • Q x₂.1).restrict E K = (u₀⁻¹ • Q i₀).restrict E K := by rw [hEq₂]
          simpa only [Place.restrict_smul, hQ] using h2
        have hu : x₁.2 = x₂.2 := inv_injective (mul_left_cancel heq)
        exact Prod.ext (hi₁.trans hi₂.symm) hu
    exact hfib_le.trans_eq hDcard

/-- For a Frobenius twist `γ ∈ Gal(M/K)` acting as `q`-Frobenius on `L`, bound
`twistCount σ γ` by `|Gal(L/E)| * (q + (12 g(M/L) + 10) p √q)` via constant extension
to `L'` of degree `orderOf γ` over `E`, Galois descent (`BombieriDescent`), and the
Stepanov–Bombieri upper estimate (`BombieriAuxiliary`). -/
private theorem twistCount_le_of_constRestrict_eq_frobenius [Fintype E] [Finite L]
    [FiniteDimensional K M] [IsGalois K M] (p : ℕ) [CharP E p]
    (hK : IsFunctionField E K) (hML : IsFunctionField L M) (hexML : IsIntegrallyClosedIn L M)
    (I : Finset (Place E K)) (Q : I → Place E M) (hQ : ∀ i, (Q i).restrict E K = i.val)
    (σ : I → (M ≃ₐ[K] M)) (hσQ : ∀ i, σ i • Q i = Q i)
    (hσfrob : ∀ i, ∀ z ∈ (Q i).integers, (Q i).valuation (σ i z - z ^ Fintype.card E) < 1)
    (hσzpow : ∀ i, Subgroup.zpowers (σ i) = (Q i).integers.decompositionSubgroup K)
    (hσord : ∀ i, orderOf (σ i) = (Q i).degree)
    (γ : M ≃ₐ[K] M)
    (hγ : constRestrict (E := E) (K := K) (hK.finite_extension (E := M)) hML hexML γ =
      FiniteField.frobeniusAlgEquivOfAlgebraic E L) :
    twistCount σ γ ≤
      Fintype.card (L ≃ₐ[E] L) *
        (Fintype.card E + (12 * genus L M + 10) * p * Nat.sqrt (Fintype.card E)) := by
  classical
  have hM : IsFunctionField E M := hK.finite_extension (E := M)
  have hp : p.Prime := CharP.char_is_prime E p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap E L).injective p
  let m := Module.finrank E L
  let n := orderOf γ
  have hm_dvd : m ∣ n := by
    have hmap := orderOf_map_dvd (constRestrict (E := E) (K := K) hM hML hexML) γ
    rwa [hγ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] at hmap
  have hn_pos : 0 < n := orderOf_pos γ
  let r := n / m
  have hmr : m * r = n := Nat.mul_div_cancel' hm_dvd
  have hr_pos : 0 < r := Nat.pos_of_mul_pos_left (hmr ▸ hn_pos)
  have : NeZero r := ⟨hr_pos.ne'⟩
  let L' := FiniteField.Extension L p r
  let : Algebra E L' := ((algebraMap L L').comp (algebraMap E L)).toAlgebra
  have : IsScalarTower E L L' := .of_algebraMap_eq fun _ ↦ rfl
  have hfinEL' : Module.finrank E L' = n := by
    rw [← Module.finrank_mul_finrank E L L', FiniteField.finrank_extension L p r, hmr]
  let M' := M ⊗[L] L'
  have : Algebra.EssFiniteType L M := hML.essFiniteType
  have : Algebra.IsGeometricallyReduced L M := isGeometricallyReduced_of_isSeparablyGenerated
  have : IsDomain M' := isDomain_tensorProduct_of_isGeometricallyReduced hexML L'
  let : Field M' :=
    (Algebra.TensorProduct.isField_of_isAlgebraic L M L' (.inr inferInstance)).toField
  let : Algebra L' M' := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  have : IsScalarTower L L' M' := .of_algebraMap_eq fun c ↦ by
    change (algebraMap L M c) ⊗ₜ[L] (1 : L') = (1 : M) ⊗ₜ[L] (algebraMap L L' c)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have : IsScalarTower E L' M' := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply E L L', ← IsScalarTower.algebraMap_apply L L' M',
      ← IsScalarTower.algebraMap_apply E L M']
  have hcomp : constantCompositum M L' M' = ⊤ := by
    have hmem (z : M') : z ∈ constantCompositum M L' M' := by
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
        rw [show x ⊗ₜ[L] y = algebraMap M M' x * algebraMap L' M' y by
          change x ⊗ₜ[L] y = (x ⊗ₜ[L] (1 : L')) * ((1 : M) ⊗ₜ[L] y)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
        exact (constantCompositum M L' M').mul_mem
          ((constantCompositum M L' M').algebraMap_mem x)
          (algebraMap_mem_constantCompositum M L' M' y)
      | add a b ha hb => exact (constantCompositum M L' M').add_mem ha hb
    exact eq_top_iff.mpr fun z _ ↦ hmem z
  have hfinMM' : FiniteDimensional M M' :=
    finiteDimensional_of_constantCompositum_eq_top (k := L) hcomp
  have hM'L' : IsFunctionField L' M' := hML.of_constantCompositum_eq_top hcomp
  have hexM'L' : IsIntegrallyClosedIn L' M' := hexML.of_constantCompositum_eq_top hcomp
  have hgen : genus L' M' = genus L M :=
    genus_eq_genus_of_constantCompositum_eq_top hML hexML hcomp
  let φL := FiniteField.frobeniusAlgEquivOfAlgebraic E L
  let φL' := FiniteField.frobeniusAlgEquivOfAlgebraic E L'
  have hγL (c : L) : (γ.restrictScalars E) (algebraMap L M c) = algebraMap L M (φL c) := by
    change γ (algebraMap L M c) = algebraMap L M (φL c)
    rw [← algebraMap_constRestrict (E := E) (K := K) hM hML hexML γ c, hγ]
  have hφL' (c : L) : φL' (algebraMap L L' c) = algebraMap L L' (φL c) := by
    simp [φL, φL']
  let τ' : M' ≃ₐ[E] M' := semilinearTensorEquiv (γ.restrictScalars E) φL' φL hγL hφL'
  have hτM (x : M) : τ' (algebraMap M M' x) = algebraMap M M' (γ x) := by
    change τ' (x ⊗ₜ[L] (1 : L')) = γ x ⊗ₜ[L] (1 : L')
    rw [semilinearTensorEquiv_tmul, map_one]
    rfl
  have hτL' (c : L') : τ' (algebraMap L' M' c) = algebraMap L' M' (c ^ Fintype.card E) := by
    change τ' ((1 : M) ⊗ₜ[L] c) = (1 : M) ⊗ₜ[L] (c ^ Fintype.card E)
    rw [semilinearTensorEquiv_tmul, map_one]
    rfl
  have hτpow : τ' ^ Module.finrank E L' = 1 := by
    apply AlgEquiv.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [semilinearTensorEquiv_pow_tmul, hfinEL']
      have hγn : (γ.restrictScalars E) ^ n = 1 := by
        have hhom : (γ.restrictScalars E) ^ n = (γ ^ n).restrictScalars E :=
          (map_pow (AlgEquiv.restrictScalarsHom E) γ n).symm
        rw [hhom, pow_orderOf_eq_one]
        rfl
      have hφn : φL' ^ n = 1 := by
        rw [← hfinEL', ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic E L', pow_orderOf_eq_one]
      rw [hγn, hφn]
      rfl
    | add a b ha hb =>
      rw [map_add, AlgEquiv.one_apply, ha, hb]
      rfl
  let Aγ : Finset (I × (M ≃ₐ[K] M)) :=
    Finset.univ.filter fun x ↦ x.2⁻¹ * σ x.1 * x.2 = γ
  let toQL : I × (M ≃ₐ[K] M) → Place L M := fun x ↦ Place.constantsEquiv E L M (x.2⁻¹ • Q x.1)
  let Bγ : Finset (Place L M) := Aγ.image toQL
  obtain ⟨htwistEq, hA_le⟩ := card_twistPairs_le_mul_card_image (L := L) I Q hQ σ hσzpow γ
  have hQL_props (QL : Place L M) (hQL : QL ∈ Bγ) :
      QL.degree = r ∧ Nonempty (QL.ResidueField →ₐ[L] L') ∧
      (∀ x : M, QL.valuation (γ x) = QL.valuation x) ∧
      (∀ z ∈ QL.integers, QL.valuation (γ z - z ^ Fintype.card E) < 1) := by
    obtain ⟨⟨i, u⟩, hmem, rfl⟩ := Finset.mem_image.mp hQL
    have hconj : u⁻¹ * σ i * u = γ := (Finset.mem_filter.mp hmem).2
    have hdegQ : (u⁻¹ • Q i).degree = n := by
      rw [Place.degree_smul, ← hσord i]
      change orderOf (σ i) = orderOf γ
      simpa only [← hconj, MulAut.conj_apply, inv_inv] using
        ((MulAut.conj u⁻¹).orderOf_eq (σ i)).symm
    have hdegQL : (toQL (i, u)).degree = r := by
      have hm := degree_constantsEquiv_mul (E := E) (L := L) hM (u⁻¹ • Q i)
      rw [hdegQ, ← hmr] at hm
      exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hm
    have hemb : Nonempty ((toQL (i, u)).ResidueField →ₐ[L] L') :=
      ⟨(FiniteField.algEquivExtension L p r (toQL (i, u)).ResidueField hdegQL).toAlgHom⟩
    have hγfix : γ • (u⁻¹ • Q i) = u⁻¹ • Q i := by
      rw [← hconj, mul_smul, mul_smul, smul_inv_smul, hσQ i]
    have hval (x : M) : (toQL (i, u)).valuation (γ x) = (toQL (i, u)).valuation x := by
      change (u⁻¹ • Q i).valuation (γ x) = (u⁻¹ • Q i).valuation x
      conv_lhs => rw [← hγfix]
      exact Place.valuation_smul_apply γ (u⁻¹ • Q i) x
    have hfrob (z : M) (hz : z ∈ (toQL (i, u)).integers) :
        (toQL (i, u)).valuation (γ z - z ^ Fintype.card E) < 1 := by
      have huz : u z ∈ (Q i).integers := by
        change (u⁻¹ • Q i).valuation z ≤ 1 at hz
        rwa [Place.valuation_smul, show (u⁻¹).symm = u from rfl] at hz
      have hlt := hσfrob i (u z) huz
      have heq : u (γ z - z ^ Fintype.card E) = σ i (u z) - (u z) ^ Fintype.card E := by
        rw [map_sub, map_pow, ← hconj]
        simp
      change (u⁻¹ • Q i).valuation (γ z - z ^ Fintype.card E) < 1
      rw [Place.valuation_smul, show (u⁻¹).symm = u from rfl, heq]
      exact hlt
    exact ⟨hdegQL, hemb, hval, hfrob⟩
  let fib (QL : Place L M) : Finset (Place L' M') :=
    (Place.finite_setOf_restrict_eq (k' := L') (F' := M') L M QL).toFinset
  let S'γ : Finset (Place L' M') := Bγ.biUnion fib
  have hS'_card : S'γ.card = r * Bγ.card := by
    rw [Finset.card_biUnion]
    · have hterm (QL : Place L M) (hQL : QL ∈ Bγ) : (fib QL).card = r := by
        obtain ⟨hdegQL, ⟨φemb⟩, -, -⟩ := hQL_props QL hQL
        have hnc := Place.ncard_setOf_restrict_eq_eq_degree_of_constantCompositum_eq_top
          hML hexML hcomp QL φemb
        rw [Set.ncard_eq_toFinset_card _
          (Place.finite_setOf_restrict_eq (k' := L') (F' := M') L M QL)] at hnc
        exact hnc.trans hdegQL
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro QL₁ _ QL₂ _ hne
      refine Finset.disjoint_left.mpr fun Q' h₁ h₂ ↦ hne ?_
      have h1 : Q'.restrict L M = QL₁ := by simpa [fib] using h₁
      have h2 : Q'.restrict L M = QL₂ := by simpa [fib] using h₂
      exact h1.symm.trans h2
  have hS'_good (Q' : Place L' M') (hQ' : Q' ∈ S'γ) :
      Q'.degree = 1 ∧ ∀ z : M', Q'.valuation (τ' z) = Q'.valuation z := by
    obtain ⟨QL, hQL, hmem⟩ := Finset.mem_biUnion.mp hQ'
    have hres : Q'.restrict L M = QL := by simpa [fib] using hmem
    obtain ⟨hdegQL, hemb, hval, hfrob⟩ := hQL_props QL hQL
    exact degree_and_valuation_fixed_of_frob (E := E) (K := K) hML hexML hcomp γ τ' hτM hτL'
      QL (by rw [hdegQL, FiniteField.finrank_extension L p r]) hemb hval hfrob Q' hres
  obtain ⟨K', hK', hexK', hgenK', T, hTcard, hTdeg⟩ :=
    descend_frobenius_places (k := E) (L := L') (F := M') τ' hτpow hτL' hM'L' hexM'L' S'γ
      (fun Q' hQ' ↦ (hS'_good Q' hQ').1) (fun Q' hQ' ↦ (hS'_good Q' hQ').2)
  have hTbound := card_rational_places_le (k := E) (F := K') p hK' hexK' T hTdeg
  rw [hgenK', hgen, ← hTcard] at hTbound
  have hmCard : m = Fintype.card (L ≃ₐ[E] L) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  calc
    twistCount σ γ = Aγ.card := htwistEq
    _ ≤ n * Bγ.card := hA_le
    _ = m * (r * Bγ.card) := by rw [← hmr, mul_assoc]
    _ = Fintype.card (L ≃ₐ[E] L) * S'γ.card := by rw [← hmCard, ← hS'_card]
    _ ≤ Fintype.card (L ≃ₐ[E] L) *
          (Fintype.card E + (12 * genus L M + 10) * p * Nat.sqrt (Fintype.card E)) :=
      Nat.mul_le_mul_left _ hTbound

/-- Bombieri lower bound for a fixed intermediate cover `K ⊆ F ⊆ M` over a finite field `E`,
with `M / K` finite Galois, exact constants `E` in `F` and `L` in `M`, and an unramified
rational locus `I` of `K / E` missing at most `R` points of `E`. -/
theorem exists_rational_places_lower_bound_of_galois [Fintype E] [Finite L]
    [FiniteDimensional K M] [IsGalois K M] (p : ℕ) [CharP E p]
    (hK : IsFunctionField E K) (hexF : IsIntegrallyClosedIn E F)
    (hML : IsFunctionField L M) (hexML : IsIntegrallyClosedIn L M)
    (I : Finset (Place E K)) (R : ℕ) (hIdeg : ∀ P ∈ I, P.degree = 1)
    (hIram : ∀ P ∈ I, ∀ Q : Place E M, Q.restrict E K = P → Q.ramificationIdx K = 1)
    (hbase : Fintype.card E ≤ I.card + R) :
    ∃ S : Finset (Place E F), (∀ P ∈ S, P.degree = 1) ∧
      Fintype.card E ≤ S.card + Module.finrank K F * R +
        (Module.finrank K F - 1) * ((12 * genus L M + 10) * p * Nat.sqrt (Fintype.card E)) := by
  have hM : IsFunctionField E M := hK.finite_extension (E := M)
  have hQex (i : I) : ∃ Q : Place E M, Q.restrict E K = i.val :=
    Place.restrict_surjective_of_finiteDimensional hK hM i.val
  choose Q hQ using hQex
  have hfrobEx (i : I) := exists_frobenius_at_place (E := E) (K := K) hK (Q i)
    (by rw [hQ i]; exact hIdeg i.val i.property) (hIram i.val i.property (Q i) (hQ i))
  choose σ hσQ hσfrob hσzpow hσord using hfrobEx
  set Fr := (IsScalarTower.toAlgHom K F M).fieldRange
  set H := Fr.fixingSubgroup
  have hindex : Nat.card ((M ≃ₐ[K] M) ⧸ H) = Module.finrank K F := by
    have h1 := IntermediateField.finrank_fixedField_eq_card H
    rw [IntermediateField.fixedField_fixingSubgroup] at h1
    have h2 := H.card_eq_card_quotient_mul_card_subgroup
    rw [IsGalois.card_aut_eq_finrank K M, ← h1, ← Module.finrank_mul_finrank K Fr M] at h2
    have h3 : Nat.card ((M ≃ₐ[K] M) ⧸ H) = Module.finrank K Fr :=
      Nat.eq_of_mul_eq_mul_right Module.finrank_pos h2.symm
    exact h3.trans (IsScalarTower.toAlgHom K F M).equivFieldRange.symm.toLinearEquiv.finrank_eq
  let : CommGroup (L ≃ₐ[E] L) :=
    { (inferInstance : Group (L ≃ₐ[E] L)) with
      mul_comm := fun a b ↦ by
        obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow E L).surjective a
        obtain ⟨j, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow E L).surjective b
        rw [← pow_add, ← pow_add, add_comm] }
  let res := constRestrict (E := E) (K := K) hM hML hexML
  let φL := FiniteField.frobeniusAlgEquivOfAlgebraic E L
  have hlow := lower_fixedCosetCount_of_hom H res φL σ (Fintype.card E) R
    ((12 * genus L M + 10) * p * Nat.sqrt (Fintype.card E))
    (constRestrict_comp_fixingSubgroup_surjective hM hML hexML hexF)
    (fun i ↦ constRestrict_eq_frobenius_of_frob_at_place hM hML hexML (Q i) (σ i) (hσfrob i))
    (by simpa using hbase)
    (fun γ _ hγ ↦ twistCount_le_of_constRestrict_eq_frobenius p hK hML hexML I Q hQ σ
      hσQ hσfrob hσzpow hσord γ hγ)
  obtain ⟨S, hSdeg, hScard⟩ :=
    fixedCosetCount_le_card_rational_places (F := F) I hIdeg Q hQ σ hσzpow
  refine ⟨S, hSdeg, ?_⟩
  rw [hindex] at hlow
  dsimp only [H, Fr] at hlow
  omega

end FixedFieldGalois

section UniformLowerBound

/-- On a rational function field `KE = K₀ · E ≃ RatFunc E`, removing places lying over a
fixed finite branch locus `T₀` of `K₀ / k` leaves at least `|E| - ∑_{P₀ ∈ T₀} deg P₀`
rational places of `KE / E`. -/
private theorem exists_unramified_rational_locus {k K₀ E KE : Type*}
    [Field k] [Field K₀] [Algebra k K₀]
    [Field E] [Fintype E] [Algebra k E] [Algebra.IsAlgebraic k E]
    [Field KE] [Algebra E KE] [Algebra K₀ KE] [Algebra k KE]
    [IsScalarTower k E KE] [IsScalarTower k K₀ KE] [Algebra.IsIntegral K₀ KE]
    (hK₀ : IsFunctionField k K₀) (hcompKE : constantCompositum K₀ E KE = ⊤)
    (eRat : RatFunc E ≃ₐ[E] KE) (T₀ : Finset (Place k K₀)) :
    ∃ I : Finset (Place E KE), (∀ P ∈ I, P.degree = 1) ∧
      (∀ P ∈ I, P.restrict k K₀ ∉ T₀) ∧
      Fintype.card E ≤ I.card + ∑ P₀ ∈ T₀, P₀.degree := by
  classical
  let emb : Option E → Place E KE := fun a ↦ (Place.ratFuncDegreeOneEquiv E a).val.map eRat
  have hembInj : Function.Injective emb := fun a b h ↦ by
    have h1 := congrArg (Place.map eRat.symm) h
    have hcomp : eRat.trans eRat.symm = AlgEquiv.refl := by ext; simp
    rw [Place.map_map, Place.map_map, hcomp, Place.map_refl, Place.map_refl] at h1
    exact (Place.ratFuncDegreeOneEquiv E).injective (Subtype.ext h1)
  let allRat : Finset (Place E KE) := Finset.univ.image emb
  have hallCard : allRat.card = Fintype.card E + 1 := by
    rw [Finset.card_image_of_injective _ hembInj, Finset.card_univ, Fintype.card_option]
  have hallDeg : ∀ P ∈ allRat, P.degree = 1 := by
    intro P hP
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hP
    dsimp only [emb]
    rw [Place.degree_map]
    exact (Place.ratFuncDegreeOneEquiv E a).property
  let I : Finset (Place E KE) := allRat.filter fun P ↦ P.restrict k K₀ ∉ T₀
  let bad : Finset (Place E KE) := allRat.filter fun P ↦ P.restrict k K₀ ∈ T₀
  have hpart : I.card + bad.card = allRat.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
    congr 1
    ext P
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hbad : bad.card ≤ ∑ P₀ ∈ T₀, P₀.degree := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := bad) (t := T₀)
      (f := fun P : Place E KE ↦ P.restrict k K₀)
      (fun P hP ↦ (Finset.mem_filter.mp hP).2)
    rw [hfib]
    refine Finset.sum_le_sum fun P₀ _ ↦ ?_
    exact Place.card_le_degree_of_constantCompositum_eq_top hK₀ hcompKE P₀ _
      (fun P hP ↦ (Finset.mem_filter.mp hP).2)
  refine ⟨I, fun P hP ↦ hallDeg P (Finset.mem_filter.mp hP).1,
    fun P hP ↦ (Finset.mem_filter.mp hP).2, ?_⟩
  omega

/-- Ramification index `1` descends across the diamond `K₀ ⊆ KE, N ⊆ ME` whenever
`ME = N · L` is a separable constant extension of `N / kN` and `N / K₀` is unramified
over `P ∩ K₀`. -/
private theorem ramificationIdx_eq_one_of_diamond {k K₀ E KE N kN L ME : Type*}
    [Field k] [Field K₀] [Algebra k K₀]
    [Field E] [Algebra k E]
    [Field KE] [Algebra E KE] [Algebra K₀ KE] [Algebra k KE]
    [IsScalarTower k E KE] [IsScalarTower k K₀ KE] [Algebra.IsIntegral K₀ KE]
    [Field N] [Algebra k N] [Algebra K₀ N] [IsScalarTower k K₀ N] [Algebra.IsIntegral K₀ N]
    [Field kN] [Algebra kN N]
    [Field L] [Algebra E L] [Algebra kN L] [Algebra.IsSeparable kN L] [Algebra.IsIntegral E L]
    [Field ME] [Algebra E ME] [Algebra KE ME] [Algebra K₀ ME] [Algebra k ME]
    [Algebra N ME] [Algebra kN ME] [Algebra L ME]
    [IsScalarTower k E ME] [IsScalarTower E KE ME] [IsScalarTower K₀ KE ME]
    [IsScalarTower k K₀ ME] [IsScalarTower K₀ N ME] [IsScalarTower k N ME]
    [IsScalarTower kN N ME] [IsScalarTower kN L ME] [IsScalarTower E L ME]
    [Algebra.IsIntegral KE ME] [Algebra.IsIntegral N ME]
    (hcompNL : constantCompositum N L ME = ⊤) (T₀ : Finset (Place k K₀))
    (hT₀ : ∀ Q₀ : Place k N, Q₀.restrict k K₀ ∉ T₀ → Q₀.ramificationIdx K₀ = 1)
    {P : Place E KE} (hP : P.restrict k K₀ ∉ T₀)
    {Q : Place E ME} (hQP : Q.restrict E KE = P) : Q.ramificationIdx KE = 1 := by
  let QL : Place L ME := Place.constantsEquiv E L ME Q
  have hramN : Q.ramificationIdx N = 1 := by
    have h1 := Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := kN) hcompNL QL
    simpa only [QL, Place.ramificationIdx_def, Place.valuation_constantsEquiv] using h1
  let Q₀ : Place k N := Q.restrict k N
  have hQ₀res : Q₀.restrict k K₀ = P.restrict k K₀ := by
    rw [← hQP]
    exact (Place.restrict_restrict Q).trans (Place.restrict_restrict Q).symm
  have hramK₀ : Q₀.ramificationIdx K₀ = 1 := hT₀ Q₀ (hQ₀res ▸ hP)
  have h1 := Place.ramificationIdx_restrict_mul (k₁ := k) (F₀ := K₀) (F₁ := N) Q
  have h2 := Place.ramificationIdx_restrict_mul (k₁ := E) (F₀ := K₀) (F₁ := KE) Q
  have hprod : Q.ramificationIdx KE * (Q.restrict E KE).ramificationIdx K₀ = 1 := by
    rw [← h2, h1, hramN, hramK₀, one_mul]
  exact (mul_eq_one.mp hprod).1

/-- Construct the Galois cover `ME = N · E` over `KE = K₀ · E` inside `AlgebraicClosure F'`
and apply `exists_rational_places_lower_bound_of_galois`, keeping the genus and branch
bound independent of `E`. -/
private theorem exists_galois_cover_for_extension {k F K₀ N kN E F' KE : Type}
    [Field k] [Finite k] [Field F] [Algebra k F]
    [Field K₀] [Algebra k K₀] [Algebra K₀ F]
    [Field N] [Algebra k N] [Algebra K₀ N] [Algebra F N]
    [IsScalarTower k K₀ N] [IsScalarTower K₀ F N]
    [FiniteDimensional K₀ N] [IsGalois K₀ N]
    [Field kN] [Finite kN] [Algebra k kN] [Algebra kN N] [IsScalarTower k kN N]
    [Field E] [Fintype E] [Algebra k E] (p : ℕ) [CharP E p]
    [Field F'] [Algebra E F'] [Algebra F F'] [Algebra k F'] [Algebra K₀ F']
    [IsScalarTower k E F'] [IsScalarTower k F F'] [IsScalarTower K₀ F F']
    [Field KE] [Algebra E KE] [Algebra KE F'] [Algebra K₀ KE] [Algebra k KE]
    [IsScalarTower E KE F'] [IsScalarTower k E KE] [IsScalarTower k K₀ KE]
    [IsScalarTower K₀ KE F']
    (hK₀ : IsFunctionField k K₀) (hNkN : IsFunctionField kN N)
    (hexNkN : IsIntegrallyClosedIn kN N) (hexF : IsIntegrallyClosedIn k F)
    (hcompF : constantCompositum F E F' = ⊤) (hcompKE : constantCompositum K₀ E KE = ⊤)
    (hKE : IsFunctionField E KE) (eRat : RatFunc E ≃ₐ[E] KE)
    (T₀ : Finset (Place k K₀))
    (hT₀ : ∀ Q₀ : Place k N, Q₀.restrict k K₀ ∉ T₀ → Q₀.ramificationIdx K₀ = 1) :
    ∃ S : Finset (Place E F'), (∀ P ∈ S, P.degree = 1) ∧
      Fintype.card E ≤ S.card + Module.finrank KE F' * (∑ P₀ ∈ T₀, P₀.degree) +
        (Module.finrank KE F' - 1) *
          ((12 * genus kN N + 10) * p * Nat.sqrt (Fintype.card E)) := by
  have : FiniteDimensional k E := Module.Finite.of_finite
  have : Algebra.IsSeparable k E := inferInstance
  have : FiniteDimensional K₀ KE := finiteDimensional_of_constantCompositum_eq_top (k := k) hcompKE
  have : Algebra.IsIntegral F N := Algebra.IsIntegral.tower_top K₀
  have hexF' : IsIntegrallyClosedIn E F' := hexF.of_constantCompositum_eq_top hcompF
  let Ω := AlgebraicClosure F'
  let ι : N →ₐ[F] Ω := IsAlgClosed.lift (R := F) (S := N) (M := Ω)
  let ME : IntermediateField F' Ω := IntermediateField.adjoin F' (Set.range ι)
  have : IsScalarTower k E ME := .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap k Ω c = algebraMap E Ω (algebraMap k E c)
    exact IsScalarTower.algebraMap_apply k E Ω c
  have : IsScalarTower E KE ME := .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap E Ω c = algebraMap KE Ω (algebraMap E KE c)
    exact IsScalarTower.algebraMap_apply E KE Ω c
  have : IsScalarTower K₀ KE ME := .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap K₀ Ω c = algebraMap KE Ω (algebraMap K₀ KE c)
    exact IsScalarTower.algebraMap_apply K₀ KE Ω c
  have : IsScalarTower k K₀ ME := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k E ME, IsScalarTower.algebraMap_apply E KE ME,
      ← IsScalarTower.algebraMap_apply k E KE, IsScalarTower.algebraMap_apply k K₀ KE,
      ← IsScalarTower.algebraMap_apply K₀ KE ME]
  let ιM : N →+* ME :=
    ι.toRingHom.codRestrict ME.toSubfield fun y ↦ IntermediateField.subset_adjoin F' _ ⟨y, rfl⟩
  let : Algebra N ME := ιM.toAlgebra
  have hK₀NME : IsScalarTower K₀ N ME := .of_algebraMap_eq fun y ↦ Subtype.ext <| by
    change algebraMap K₀ Ω y = ι (algebraMap K₀ N y)
    rw [IsScalarTower.algebraMap_apply K₀ F N, ι.commutes,
      IsScalarTower.algebraMap_apply K₀ F Ω]
  have hkNME : IsScalarTower k N ME := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k K₀ ME, IsScalarTower.algebraMap_apply K₀ N ME,
      ← IsScalarTower.algebraMap_apply k K₀ N]
  have hFM_alg : IsScalarTower F N ME := .of_algebraMap_eq fun y ↦ Subtype.ext <| by
    change algebraMap F Ω y = ι (algebraMap F N y)
    exact (ι.commutes y).symm
  let L : IntermediateField E ME :=
    IntermediateField.adjoin E (Set.range fun c : kN ↦ algebraMap N ME (algebraMap kN N c))
  have : FiniteDimensional E L := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨c, rfl⟩
    have hc : IsIntegral k (algebraMap N ME (algebraMap kN N c)) := by
      have h1 : IsIntegral k (algebraMap kN N c) :=
        IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := k) c)
      exact h1.algebraMap
    exact hc.tower_top
  have : Finite L := Module.finite_of_finite E
  let : Algebra kN ME := ((algebraMap N ME).comp (algebraMap kN N)).toAlgebra
  have : IsScalarTower kN N ME := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra kN L :=
    (((algebraMap N ME).comp (algebraMap kN N)).codRestrict L.toSubfield
      fun c ↦ IntermediateField.subset_adjoin E _ ⟨c, rfl⟩).toAlgebra
  have : IsScalarTower kN L ME := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional kN L := Module.Finite.of_finite
  have : Algebra.IsSeparable kN L := inferInstance
  have hF'mem (Msub : IntermediateField N ME) (hE : ∀ e : E, algebraMap E ME e ∈ Msub)
      (f' : F') : algebraMap F' ME f' ∈ Msub := by
    have hf' : f' ∈ constantCompositum F E F' := hcompF ▸ IntermediateField.mem_top
    rw [constantCompositum_def] at hf'
    induction hf' using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨e, rfl⟩ := hy
      simpa only [← IsScalarTower.algebraMap_apply E F' ME] using hE e
    | algebraMap y =>
      rw [← IsScalarTower.algebraMap_apply F F' ME, IsScalarTower.algebraMap_apply F N ME]
      exact Msub.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Msub.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact Msub.mul_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact Msub.inv_mem ha
  have hcompNL : constantCompositum N L ME = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz : z.val ∈ IntermediateField.adjoin F' (Set.range ι) := z.property
    have hle : ME ≤ ((constantCompositum N L ME).toSubfield.map
        (ME.val : ME →+* Ω)).toIntermediateField (fun f' ↦
        ⟨algebraMap F' ME f', hF'mem _ (fun e ↦ algebraMap_mem_constantCompositum N L ME
          (algebraMap E L e)) f', rfl⟩) := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨algebraMap N ME y, (constantCompositum N L ME).algebraMap_mem y, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hle hz
    exact Subtype.ext hwz ▸ hw
  have hcompKEN : constantCompositum KE N ME = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz : z.val ∈ IntermediateField.adjoin F' (Set.range ι) := z.property
    have hF'in (f' : F') : algebraMap F' ME f' ∈ constantCompositum KE N ME := by
      have hf' : f' ∈ constantCompositum F E F' := hcompF ▸ IntermediateField.mem_top
      rw [constantCompositum_def] at hf'
      induction hf' using IntermediateField.adjoin_induction with
      | mem y hy =>
        obtain ⟨e, rfl⟩ := hy
        rw [← IsScalarTower.algebraMap_apply E F' ME, IsScalarTower.algebraMap_apply E KE ME]
        exact (constantCompositum KE N ME).algebraMap_mem _
      | algebraMap y =>
        rw [← IsScalarTower.algebraMap_apply F F' ME, IsScalarTower.algebraMap_apply F N ME]
        exact algebraMap_mem_constantCompositum KE N ME _
      | add a b _ _ ha hb => rw [map_add]; exact (constantCompositum KE N ME).add_mem ha hb
      | mul a b _ _ ha hb => rw [map_mul]; exact (constantCompositum KE N ME).mul_mem ha hb
      | inv a _ ha => rw [map_inv₀]; exact (constantCompositum KE N ME).inv_mem ha
    have hle : ME ≤ ((constantCompositum KE N ME).toSubfield.map
        (ME.val : ME →+* Ω)).toIntermediateField
        (fun f' ↦ ⟨algebraMap F' ME f', hF'in f', rfl⟩) := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨algebraMap N ME y, algebraMap_mem_constantCompositum KE N ME y, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hle hz
    exact Subtype.ext hwz ▸ hw
  have ⟨hfinKEME, hgalKEME⟩ :=
    isGalois_of_constantCompositum_eq_top (L := K₀) (M := KE) (L' := N) (M' := ME) hcompKEN
  have : FiniteDimensional N ME := finiteDimensional_of_constantCompositum_eq_top (k := kN) hcompNL
  have : Algebra.IsIntegral K₀ ME := Algebra.IsIntegral.trans (R := K₀) (A := KE) (B := ME)
  have hML : IsFunctionField L ME := hNkN.of_constantCompositum_eq_top hcompNL
  have hexML : IsIntegrallyClosedIn L ME := hexNkN.of_constantCompositum_eq_top hcompNL
  have hgen : genus L ME = genus kN N :=
    genus_eq_genus_of_constantCompositum_eq_top hNkN hexNkN hcompNL
  obtain ⟨I, hIdeg, hIunram, hIbase⟩ :=
    exists_unramified_rational_locus (k := k) (K₀ := K₀) hK₀ hcompKE eRat T₀
  have hIram : ∀ P ∈ I, ∀ Q : Place E ME, Q.restrict E KE = P → Q.ramificationIdx KE = 1 :=
    fun P hP Q hQP ↦ ramificationIdx_eq_one_of_diamond (k := k) (K₀ := K₀) (N := N) (kN := kN)
      (L := L) hcompNL T₀ hT₀ (hIunram P hP) hQP
  obtain ⟨S, hSdeg, hSbound⟩ := exists_rational_places_lower_bound_of_galois (E := E) (K := KE)
    (F := F') (M := ME) (L := L) p hKE hexF' hML hexML I (∑ P₀ ∈ T₀, P₀.degree)
    hIdeg hIram hIbase
  exact ⟨S, hSdeg, hgen ▸ hSbound⟩

private theorem isFunctionField_adjoin_simple {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) : IsFunctionField k k⟮x⟯ := by
  let x₀ : k⟮x⟯ := ⟨x, mem_adjoin_simple_self k x⟩
  have hx₀ : Transcendental k x₀ := fun h ↦ hx (by simpa [x₀] using h.algHom k⟮x⟯.val)
  have htop : k⟮x₀⟯ = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz : z.val ∈ k⟮x⟯ := z.property
    have hle : k⟮x⟯ ≤ k⟮x₀⟯.map k⟮x⟯.val :=
      IntermediateField.adjoin_simple_le_iff.mpr ⟨x₀, mem_adjoin_simple_self k x₀, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hle hz
    exact Subtype.ext hwz ▸ hw
  have hrank : Module.finrank k⟮x₀⟯ k⟮x⟯ = 1 :=
    IntermediateField.finrank_eq_one_iff_eq_top.mpr htop
  have : FiniteDimensional k⟮x₀⟯ k⟮x⟯ := Module.finite_of_finrank_pos (hrank ▸ Nat.one_pos)
  exact IsFunctionField.of_finiteDimensional_adjoin hx₀

private theorem exists_uniform_of_separating_base {k K₀ F : Type}
    [Field k] [Finite k] [Field K₀] [Algebra k K₀]
    [Field F] [Algebra k F] [Algebra K₀ F] [IsScalarTower k K₀ F]
    [FiniteDimensional K₀ F] [Algebra.IsSeparable K₀ F]
    (hK₀ : IsFunctionField k K₀) (hex : IsIntegrallyClosedIn k F)
    (x : F) (hx : Transcendental k x) (x₀ : K₀) (hx₀ : algebraMap K₀ F x₀ = x)
    (hK₀le : ∀ y : K₀, algebraMap K₀ F y ∈ k⟮x⟯) :
    ∃ A C : ℕ, ∀ (E F' : Type) [Field E] [Fintype E] [Algebra k E]
      [Field F'] [Algebra E F'] [Algebra F F'] [Algebra k F']
      [IsScalarTower k E F'] [IsScalarTower k F F'],
      constantCompositum F E F' = ⊤ →
      ∃ S : Finset (Place E F'), (∀ P ∈ S, P.degree = 1) ∧
        Fintype.card E ≤ S.card + A + C * Nat.sqrt (Fintype.card E) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists k
  have : PerfectField k := inferInstance
  let Ω₀ := AlgebraicClosure K₀
  let N := IntermediateField.normalClosure K₀ F Ω₀
  have : FiniteDimensional K₀ N := normalClosure.is_finiteDimensional K₀ F Ω₀
  have : Algebra.IsSeparable K₀ N := by
    have hrange (f : F →ₐ[K₀] Ω₀) : Algebra.IsSeparable K₀ f.fieldRange :=
      AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField f)
    apply (le_separableClosure_iff K₀ Ω₀ N).mp
    dsimp only [N]
    rw [normalClosure_def]
    exact iSup_le fun f ↦ le_separableClosure K₀ Ω₀ f.fieldRange
  have : IsGalois K₀ N := ⟨⟩
  have : IsScalarTower k K₀ N := .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap k Ω₀ c = algebraMap K₀ Ω₀ (algebraMap k K₀ c)
    exact IsScalarTower.algebraMap_apply k K₀ Ω₀ c
  let f₀ : F →ₐ[K₀] Ω₀ := IsAlgClosed.lift (R := K₀) (S := F) (M := Ω₀)
  let jFN : F →+* N :=
    f₀.toRingHom.codRestrict N.toSubfield fun y ↦ f₀.fieldRange_le_normalClosure ⟨y, rfl⟩
  let : Algebra F N := jFN.toAlgebra
  have : IsScalarTower K₀ F N := .of_algebraMap_eq fun y ↦ Subtype.ext <| by
    change algebraMap K₀ Ω₀ y = f₀ (algebraMap K₀ F y)
    exact (f₀.commutes y).symm
  have : IsScalarTower k F N := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k K₀ N, IsScalarTower.algebraMap_apply K₀ F N,
      ← IsScalarTower.algebraMap_apply k K₀ F]
  have hNk : IsFunctionField k N := hK₀.finite_extension (E := N)
  let kN := algebraicClosure k N
  have : FiniteDimensional k kN := hNk.finiteDimensional_algebraicClosure
  have : Finite kN := Module.finite_of_finite k
  have hNkN : IsFunctionField kN N := hNk.algebraicClosure
  have hexNkN : IsIntegrallyClosedIn kN N := inferInstance
  let T₀ : Finset (Place k K₀) :=
    (Place.finite_setOf_ramificationIdx_ne_one (k' := k) (F' := N) k K₀ hK₀).toFinset.image
      (fun Q₀ : Place k N ↦ Q₀.restrict k K₀)
  let d := Module.finrank K₀ F
  let R := ∑ P₀ ∈ T₀, P₀.degree
  refine ⟨d * R, (d - 1) * ((12 * genus kN N + 10) * p), ?_⟩
  intro E F' _ _ _ _ _ _ _ _ _ hcompF
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  have : FiniteDimensional k E := Module.Finite.of_finite
  have : Algebra.IsSeparable k E := inferInstance
  let xE : F' := algebraMap F F' x
  have hxE : Transcendental E xE := hx.algebraMap_of_isAlgebraic
  let KE := E⟮xE⟯
  have hKE : IsFunctionField E KE := isFunctionField_adjoin_simple hxE
  have hfinKEF' : Module.finrank KE F' = d := by
    have h1 := finrank_over_adjoin_simple_eq_of_constantCompositum_eq_top hex hcompF x
    have h2 : Module.finrank k⟮x⟯ F = d := by
      let eK : K₀ ≃ₐ[k] k⟮x⟯ := AlgEquiv.ofBijective
        ((IsScalarTower.toAlgHom k K₀ F).codRestrict k⟮x⟯.toSubalgebra hK₀le)
        ⟨fun a b h ↦ (algebraMap K₀ F).injective (congrArg Subtype.val h), fun z ↦ by
          have hz : z.val ∈ k⟮x⟯ := z.property
          have hle : k⟮x⟯ ≤ (IsScalarTower.toAlgHom k K₀ F).fieldRange :=
            IntermediateField.adjoin_simple_le_iff.mpr ⟨x₀, hx₀⟩
          obtain ⟨y, hy⟩ := hle hz
          exact ⟨y, Subtype.ext hy⟩⟩
      exact (Algebra.finrank_eq_of_equiv_equiv eK.toRingEquiv (RingEquiv.refl F)
        (RingHom.ext fun _ ↦ rfl)).symm
    exact h1.trans h2
  have hK₀toKE (y : K₀) : algebraMap F F' (algebraMap K₀ F y) ∈ KE := by
    have hmem : algebraMap K₀ F y ∈ k⟮x⟯ := hK₀le y
    have hle : k⟮x⟯.map (IsScalarTower.toAlgHom k F F') ≤ KE.restrictScalars k := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      exact IntermediateField.adjoin_simple_le_iff.mpr (mem_adjoin_simple_self E xE)
    exact hle ⟨algebraMap K₀ F y, hmem, rfl⟩
  let jK : K₀ →+* KE :=
    ((algebraMap F F').comp (algebraMap K₀ F)).codRestrict KE.toSubfield hK₀toKE
  let : Algebra K₀ KE := jK.toAlgebra
  let : Algebra K₀ F' := ((algebraMap F F').comp (algebraMap K₀ F)).toAlgebra
  have : IsScalarTower K₀ F F' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k K₀ KE := .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap k F' c = algebraMap F F' (algebraMap K₀ F (algebraMap k K₀ c))
    rw [← IsScalarTower.algebraMap_apply k K₀ F, IsScalarTower.algebraMap_apply k F F']
  have : IsScalarTower K₀ KE F' := .of_algebraMap_eq fun _ ↦ rfl
  have hcompKE : constantCompositum K₀ E KE = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz : z.val ∈ E⟮xE⟯ := z.property
    have hle : E⟮xE⟯ ≤ ((constantCompositum K₀ E KE).toSubfield.map
        (KE.val : KE →+* F')).toIntermediateField (fun e ↦
        ⟨algebraMap E KE e, algebraMap_mem_constantCompositum K₀ E KE e, rfl⟩) := by
      refine IntermediateField.adjoin_simple_le_iff.mpr ?_
      exact ⟨algebraMap K₀ KE x₀, (constantCompositum K₀ E KE).algebraMap_mem x₀,
        by change algebraMap F F' (algebraMap K₀ F x₀) = xE; rw [hx₀]⟩
    obtain ⟨w, hw, hwz⟩ := hle hz
    exact Subtype.ext hwz ▸ hw
  have hT₀ : ∀ Q₀ : Place k N, Q₀.restrict k K₀ ∉ T₀ → Q₀.ramificationIdx K₀ = 1 := by
    intro Q₀ hQ₀
    by_contra hne
    exact hQ₀ (Finset.mem_image.mpr ⟨Q₀, by simpa using hne, rfl⟩)
  obtain ⟨S, hSdeg, hSbound⟩ :=
    exists_galois_cover_for_extension (k := k) (F := F) (K₀ := K₀) (N := N) (kN := kN)
      (E := E) (F' := F') (KE := KE) p hK₀ hNkN hexNkN hex hcompF hcompKE hKE
      (RatFunc.algEquivOfTranscendental xE hxE) T₀ hT₀
  refine ⟨S, hSdeg, ?_⟩
  rw [hfinKEF'] at hSbound
  simpa only [mul_assoc, R] using hSbound

/-- Uniform Bombieri Hasse–Weil lower bound on rational places of a geometrically
integral algebraic function field over a finite field, across all finite extensions
of the constant field (X l.1537–1545). -/
theorem exists_uniform_rational_places_lower_bound {k F : Type}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ A C : ℕ, ∀ (E F' : Type) [Field E] [Fintype E] [Algebra k E]
      [Field F'] [Algebra E F'] [Algebra F F'] [Algebra k F']
      [IsScalarTower k E F'] [IsScalarTower k F F'],
      constantCompositum F E F' = ⊤ →
      ∃ S : Finset (Place E F'), (∀ P ∈ S, P.degree = 1) ∧
        Fintype.card E ≤ S.card + A + C * Nat.sqrt (Fintype.card E) := by
  have : PerfectField k := inferInstance
  obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  exact exists_uniform_of_separating_base (K₀ := k⟮x⟯) (isFunctionField_adjoin_simple hx) hex x hx
    ⟨x, mem_adjoin_simple_self k x⟩ rfl (fun y ↦ y.property)

end UniformLowerBound

end ExoticS4.Characters.Bombieri

namespace ExoticS4.Characters.Marking

open TauCeti
open scoped TensorProduct

/-- Bombieri Hasse–Weil lower bound on any normal finite-type affine curve `U` over its
exact finite field of constants `k` (X l.1537–1545). -/
theorem exists_pinSliceHasseWeilLowerBound {k U F : Type}
    [Field k] [Finite k] [CommRing U] [IsDedekindDomain U] [Algebra k U] [Algebra.FiniteType k U]
    [Field F] [Algebra k F] [Algebra U F] [IsScalarTower k U F] [IsFractionRing U F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ g R : ℕ, PinSliceHasseWeilLowerBound k U g R := by
  obtain ⟨A, C, hcount⟩ := Bombieri.exists_uniform_rational_places_lower_bound hF hex
  obtain ⟨R, hR⟩ := pinSliceHasseWeilLowerBound_of_place_estimate (U := U) hF hex A C 0
    fun E _ _ _ _ _ ↦ by
      let A' := E ⊗[k] U
      let L := FractionRing A'
      let j : U →ₐ[k] L :=
        (IsScalarTower.toAlgHom k A' L).comp Algebra.TensorProduct.includeRight
      have hj : Function.Injective j := (IsFractionRing.injective A' L).comp
        (Algebra.TensorProduct.includeRight_injective (algebraMap k E).injective)
      let φ : F →ₐ[k] L := IsFractionRing.liftAlgHom hj
      let : Algebra F L := φ.toRingHom.toAlgebra
      have : IsScalarTower k F L :=
        IsScalarTower.of_algebraMap_eq fun b ↦ (φ.commutes b).symm
      have hmap (a : E) (u : U) : algebraMap A' L (a ⊗ₜ[k] u) =
          algebraMap E L a * algebraMap F L (algebraMap U F u) := by
        change _ = algebraMap E L a * IsFractionRing.lift hj (algebraMap U F u)
        rw [IsFractionRing.lift_algebraMap]
        change _ = algebraMap E L a * algebraMap A' L (1 ⊗ₜ[k] u)
        rw [IsScalarTower.algebraMap_apply E A' L a, ← map_mul]
        simp [A', Algebra.TensorProduct.algebraMap_apply]
      let comp := constantCompositum F E L
      have hA' (z : A') : algebraMap A' L z ∈ comp := by
        induction z using TensorProduct.inductionOn with
        | tmul a u =>
          rw [hmap]
          exact comp.mul_mem (algebraMap_mem_constantCompositum F E L a) (comp.algebraMap_mem _)
        | add a b ha hb => rw [map_add]; exact comp.add_mem ha hb
      have hcomp : comp = ⊤ := by
        apply top_unique
        intro z _
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A' z
        exact comp.div_mem (hA' a) (hA' b)
      exact hcount E L hcomp
  exact ⟨C, R, hR⟩

/-- Bombieri Hasse–Weil lower bound on a principal open `Localization.Away s` of the
normalized affine pin-slice model `C` over its exact finite constants `B` (X l.1537–1545). -/
theorem exists_pinSliceHasseWeilLowerBound_away {B C F : Type}
    [Field B] [Finite B] [CommRing C] [IsDedekindDomain C] [Algebra B C] [Algebra.FiniteType B C]
    [Field F] [Algebra B F] [Algebra C F] [IsScalarTower B C F] [IsFractionRing C F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F) {s : C} (hs : s ≠ 0) :
    ∃ g R : ℕ, PinSliceHasseWeilLowerBound B (Localization.Away s) g R := by
  let U := Localization.Away s
  have hs0 : Submonoid.powers s ≤ nonZeroDivisors C :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hs)
  have : IsDomain U := IsLocalization.isDomain_of_le_nonZeroDivisors U hs0
  have : IsDedekindDomain U := IsLocalization.isDedekindDomain C hs0 U
  have : Algebra.FiniteType B U := Algebra.FiniteType.trans (S := C) inferInstance inferInstance
  have hsU : IsUnit (algebraMap C F s) :=
    isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors (algebraMap C F)
      (IsFractionRing.injective C F) (mem_nonZeroDivisors_of_ne_zero hs))
  let j : U →+* F := IsLocalization.Away.lift s hsU
  let : Algebra U F := j.toAlgebra
  have : IsScalarTower C U F := IsScalarTower.of_algebraMap_eq fun c ↦
    (IsLocalization.Away.lift_eq s hsU c).symm
  have : IsScalarTower B U F := IsScalarTower.of_algebraMap_eq fun b ↦ by
    rw [IsScalarTower.algebraMap_apply B C U, ← IsScalarTower.algebraMap_apply C U F,
      ← IsScalarTower.algebraMap_apply B C F]
  have : IsFractionRing U F :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers s) U F hs0
  exact exists_pinSliceHasseWeilLowerBound (U := U) hF hex

end ExoticS4.Characters.Marking
