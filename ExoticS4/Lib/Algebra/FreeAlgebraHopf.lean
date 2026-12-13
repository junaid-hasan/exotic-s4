/-
Homogeneous projections, Euler degree derivation, and cocommutative Hopf algebra structure on
`FreeAlgebra ℚ α`.
-/
module

public import ExoticS4.Lib.Algebra.NilpotentBCHLaw

/-!
# Hopf Algebra Structure on `FreeAlgebra ℚ α`

Continuing `ExoticS4.Lib.Algebra.NilpotentBCHLaw`: defines homogeneous projections, the Euler
derivation `degOp`, and the Hopf operations `counitAlgHom`, `comulAlgHom`, and `antipodeAlgHom`
on `FreeAlgebra ℚ α`.
-/

@[expose] public noncomputable section

namespace ExoticS4.NilpotentBCHMalcev

open Finset
open scoped Nat commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 3: Hopf structure on `FreeAlgebra ℚ α`, Dynkin–Specht–Wever, and Lie closure -/

section FreeAlgebraHopfDynkin

open TensorProduct

variable {α : Type*}

/-- Monomial basis element of `FreeAlgebra ℚ α` indexed by a word `w : FreeMonoid α`. -/
def wordMonomial (w : FreeMonoid α) : FreeAlgebra ℚ α :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := α)).symm
    (MonoidAlgebra.single w (1 : ℚ))

/-- The underlying `Finsupp` of word coefficients of `p : FreeAlgebra ℚ α`. -/
def freeToFinsupp (p : FreeAlgebra ℚ α) : FreeMonoid α →₀ ℚ :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := α) p).coeff

/-- `freeToFinsupp` as a `ℚ`-linear map `FreeAlgebra ℚ α →ₗ[ℚ] (FreeMonoid α →₀ ℚ)`. -/
def freeToFinsuppLin : FreeAlgebra ℚ α →ₗ[ℚ] (FreeMonoid α →₀ ℚ) where
  toFun := freeToFinsupp
  map_add' p q := by
    unfold freeToFinsupp
    rw [map_add]
    rfl
  map_smul' c p := by
    unfold freeToFinsupp
    rw [map_smul]
    rfl

/-- Coefficient of a word `w : FreeMonoid α` in `p : FreeAlgebra ℚ α`. -/
def wordCoeff (w : FreeMonoid α) (p : FreeAlgebra ℚ α) : ℚ :=
  freeToFinsupp p w

/-- Length of a word `w : FreeMonoid α`. -/
def wordLen (w : FreeMonoid α) : ℕ :=
  (FreeMonoid.toList w).length

@[simp]
theorem wordLen_one : wordLen (1 : FreeMonoid α) = 0 := rfl

@[simp]
theorem wordLen_of (a : α) : wordLen (FreeMonoid.of a) = 1 := rfl

@[simp]
theorem wordLen_mul (u v : FreeMonoid α) : wordLen (u * v) = wordLen u + wordLen v :=
  List.length_append

@[simp]
theorem wordMonomial_one : wordMonomial (1 : FreeMonoid α) = 1 := by
  unfold wordMonomial
  have h1 : MonoidAlgebra.single (1 : FreeMonoid α) (1 : ℚ) = 1 := rfl
  rw [h1, map_one]

@[simp]
theorem wordMonomial_of (a : α) : wordMonomial (FreeMonoid.of a) = FreeAlgebra.ι ℚ a := by
  unfold wordMonomial
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := α)).injective
  rw [AlgEquiv.apply_symm_apply]
  change MonoidAlgebra.single (FreeMonoid.of a) (1 : ℚ) =
    FreeAlgebra.lift ℚ (fun x : α => MonoidAlgebra.single (FreeMonoid.of x) (1 : ℚ))
      (FreeAlgebra.ι ℚ a)
  rw [FreeAlgebra.lift_ι_apply]

@[simp]
theorem wordMonomial_mul (u v : FreeMonoid α) :
    wordMonomial (u * v) = wordMonomial u * wordMonomial v := by
  unfold wordMonomial
  rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]

@[simp]
theorem freeToFinsupp_wordMonomial (v : FreeMonoid α) :
    freeToFinsupp (wordMonomial v) = Finsupp.single v (1 : ℚ) := by
  unfold freeToFinsupp wordMonomial
  rw [AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_single]

@[simp]
theorem wordCoeff_wordMonomial_self (w : FreeMonoid α) :
    wordCoeff w (wordMonomial w) = 1 := by
  unfold wordCoeff
  rw [freeToFinsupp_wordMonomial, Finsupp.single_eq_same]

theorem wordCoeff_wordMonomial_ne {u v : FreeMonoid α} (h : v ≠ u) :
    wordCoeff u (wordMonomial v) = 0 := by
  unfold wordCoeff
  rw [freeToFinsupp_wordMonomial, Finsupp.single_eq_of_ne h.symm]

theorem wordCoeff_add (w : FreeMonoid α) (p q : FreeAlgebra ℚ α) :
    wordCoeff w (p + q) = wordCoeff w p + wordCoeff w q := by
  change (freeToFinsuppLin (p + q)) w = _
  rw [map_add, Finsupp.add_apply]
  rfl

theorem wordCoeff_smul (w : FreeMonoid α) (c : ℚ) (p : FreeAlgebra ℚ α) :
    wordCoeff w (c • p) = c * wordCoeff w p := by
  change (freeToFinsuppLin (c • p)) w = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

theorem wordCoeff_zero (w : FreeMonoid α) : wordCoeff w (0 : FreeAlgebra ℚ α) = 0 := by
  change (freeToFinsuppLin (0 : FreeAlgebra ℚ α)) w = 0
  rw [map_zero, Finsupp.zero_apply]

theorem freeAlgebra_ext_wordCoeff {p q : FreeAlgebra ℚ α}
    (h : ∀ w : FreeMonoid α, wordCoeff w p = wordCoeff w q) : p = q := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := α)).injective
  apply MonoidAlgebra.coeff_injective
  ext w
  exact h w

/-- Construct a `ℚ`-linear map out of `FreeAlgebra ℚ α` by specifying its values on words. -/
def freeLinearMapOfWord {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : FreeMonoid α → M) : FreeAlgebra ℚ α →ₗ[ℚ] M :=
  (Finsupp.lsum ℚ fun w : FreeMonoid α => LinearMap.toSpanSingleton ℚ M (f w)).comp
    freeToFinsuppLin

@[simp]
theorem freeLinearMapOfWord_wordMonomial {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : FreeMonoid α → M) (w : FreeMonoid α) :
    freeLinearMapOfWord f (wordMonomial w) = f w := by
  unfold freeLinearMapOfWord
  rw [LinearMap.comp_apply]
  change (Finsupp.lsum ℚ fun u : FreeMonoid α => LinearMap.toSpanSingleton ℚ M (f u))
    (freeToFinsupp (wordMonomial w)) = f w
  rw [freeToFinsupp_wordMonomial, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]

theorem eq_sum_wordMonomial (p : FreeAlgebra ℚ α) :
    p = ∑ w ∈ (freeToFinsupp p).support, wordCoeff w p • wordMonomial w := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := α)).injective
  apply MonoidAlgebra.coeff_injective
  change freeToFinsupp p = freeToFinsuppLin (∑ w ∈ (freeToFinsupp p).support,
    wordCoeff w p • wordMonomial w)
  rw [map_sum]
  conv_lhs => rw [← Finsupp.sum_single (freeToFinsupp p)]
  rw [Finsupp.sum]
  refine sum_congr rfl fun w _ => ?_
  rw [map_smul]
  change Finsupp.single w (freeToFinsupp p w) = wordCoeff w p • freeToFinsupp (wordMonomial w)
  rw [freeToFinsupp_wordMonomial, Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

theorem freeLinearMap_ext_wordMonomial {M : Type*} [AddCommGroup M] [Module ℚ M]
    {f g : FreeAlgebra ℚ α →ₗ[ℚ] M}
    (h : ∀ w : FreeMonoid α, f (wordMonomial w) = g (wordMonomial w)) : f = g := by
  ext p
  rw [eq_sum_wordMonomial p, map_sum, map_sum]
  refine sum_congr rfl fun w _ => by rw [map_smul, map_smul, h w]

theorem wordMonomial_list_prod (l : List α) :
    wordMonomial (FreeMonoid.ofList l) = (l.map (FreeAlgebra.ι ℚ)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ← ih]
    rw [← wordMonomial_of a, ← wordMonomial_mul]
    rfl

theorem lift_wordMonomial {A : Type*} [Ring A] [Algebra ℚ A] (f : α → A) (w : FreeMonoid α) :
    FreeAlgebra.lift ℚ f (wordMonomial w) = ((FreeMonoid.toList w).map f).prod := by
  rw [← FreeMonoid.ofList_toList w, wordMonomial_list_prod, map_list_prod, List.map_map]
  congr 1
  ext a
  simp

theorem lift_smul_wordMonomial {A : Type*} [Ring A] [Algebra ℚ A]
    (t : ℚ) (f : α → A) (w : FreeMonoid α) :
    FreeAlgebra.lift ℚ (fun a => t • f a) (wordMonomial w) =
      t ^ wordLen w • FreeAlgebra.lift ℚ f (wordMonomial w) := by
  rw [lift_wordMonomial, lift_wordMonomial]
  unfold wordLen
  induction FreeMonoid.toList w with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ',
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (t ^ l.length) t]

/-! #### Homogeneous projections, Euler degree derivation, and truncation ideals -/

/-- Projection onto the degree-`m` homogeneous component of `FreeAlgebra ℚ α`. -/
def homogPart (m : ℕ) : FreeAlgebra ℚ α →ₗ[ℚ] FreeAlgebra ℚ α :=
  freeLinearMapOfWord fun w => if wordLen w = m then wordMonomial w else 0

/-- Projection onto the sum of homogeneous components of degree `< N`. -/
def projLt (N : ℕ) : FreeAlgebra ℚ α →ₗ[ℚ] FreeAlgebra ℚ α :=
  freeLinearMapOfWord fun w => if wordLen w < N then wordMonomial w else 0

/-- Predicate that `p : FreeAlgebra ℚ α` is homogeneous of degree `m`. -/
def IsHomogeneous (m : ℕ) (p : FreeAlgebra ℚ α) : Prop :=
  homogPart m p = p

/-- Euler degree derivation `degOp`: multiplies every word of length `k` by `k : ℚ`. -/
def degOp : FreeAlgebra ℚ α →ₗ[ℚ] FreeAlgebra ℚ α :=
  freeLinearMapOfWord fun w => (wordLen w : ℚ) • wordMonomial w

@[simp]
theorem homogPart_wordMonomial (m : ℕ) (w : FreeMonoid α) :
    homogPart m (wordMonomial w) = if wordLen w = m then wordMonomial w else 0 :=
  freeLinearMapOfWord_wordMonomial _ w

@[simp]
theorem projLt_wordMonomial (N : ℕ) (w : FreeMonoid α) :
    projLt N (wordMonomial w) = if wordLen w < N then wordMonomial w else 0 :=
  freeLinearMapOfWord_wordMonomial _ w

@[simp]
theorem degOp_wordMonomial (w : FreeMonoid α) :
    degOp (wordMonomial w) = (wordLen w : ℚ) • wordMonomial w :=
  freeLinearMapOfWord_wordMonomial _ w

@[simp]
theorem degOp_one : degOp (1 : FreeAlgebra ℚ α) = 0 := by
  rw [← wordMonomial_one, degOp_wordMonomial]
  simp

@[simp]
theorem degOp_ι (a : α) : degOp (FreeAlgebra.ι ℚ a) = FreeAlgebra.ι ℚ a := by
  rw [← wordMonomial_of a, degOp_wordMonomial]
  simp

theorem degOp_mul (p q : FreeAlgebra ℚ α) :
    degOp (p * q) = degOp p * q + p * degOp q := by
  conv_lhs => rw [eq_sum_wordMonomial p, eq_sum_wordMonomial q]
  conv_rhs => rw [eq_sum_wordMonomial p, eq_sum_wordMonomial q]
  simp only [sum_mul, mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul,
    ← wordMonomial_mul, degOp_wordMonomial, wordLen_mul, Nat.cast_add, add_smul,
    smul_add, sum_add_distrib, smul_sum]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  congr 1
  ext u
  simp only [smul_smul]
  ring_nf

theorem degOp_lie (p q : FreeAlgebra ℚ α) :
    degOp ⁅p, q⁆ = ⁅degOp p, q⁆ + ⁅p, degOp q⁆ := by
  simp only [LieRing.of_associative_ring_bracket, map_sub, degOp_mul]
  abel

theorem degOp_homogPart (m : ℕ) (p : FreeAlgebra ℚ α) :
    degOp (homogPart m p) = (m : ℚ) • homogPart m p := by
  have h : (degOp (α := α)).comp (homogPart m) = (m : ℚ) • homogPart (α := α) m := by
    refine freeLinearMap_ext_wordMonomial fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, homogPart_wordMonomial]
    split_ifs with hw
    · rw [degOp_wordMonomial, hw]
    · simp
  exact LinearMap.congr_fun h p

theorem homogPart_degOp (m : ℕ) (p : FreeAlgebra ℚ α) :
    homogPart m (degOp p) = (m : ℚ) • homogPart m p := by
  have h : (homogPart (α := α) m).comp degOp = (m : ℚ) • homogPart (α := α) m := by
    refine freeLinearMap_ext_wordMonomial fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, degOp_wordMonomial, map_smul,
      homogPart_wordMonomial]
    split_ifs with hw
    · rw [hw]
    · simp
  exact LinearMap.congr_fun h p

theorem degOp_of_isHomogeneous {m : ℕ} {p : FreeAlgebra ℚ α} (hp : IsHomogeneous m p) :
    degOp p = (m : ℚ) • p := by
  rw [← hp, degOp_homogPart]

theorem projLt_eq_sum_homogPart (N : ℕ) (p : FreeAlgebra ℚ α) :
    projLt N p = ∑ m ∈ range N, homogPart m p := by
  have h : projLt N = ∑ m ∈ range N, homogPart (α := α) m := by
    refine freeLinearMap_ext_wordMonomial fun w => ?_
    rw [projLt_wordMonomial, LinearMap.sum_apply]
    by_cases hw : wordLen w < N
    · simp only [hw, ↓reduceIte]
      rw [sum_eq_single (wordLen w)]
      · simp
      · intro m _ hm
        simp [Ne.symm hm]
      · intro hmem
        exact absurd (mem_range.mpr hw) hmem
    · simp only [hw, ↓reduceIte]
      refine (sum_eq_zero fun m hm => ?_).symm
      have hne : wordLen w ≠ m := by
        have := mem_range.mp hm
        omega
      simp [hne]
  rw [h, LinearMap.sum_apply]

theorem projLt_idem (N : ℕ) (p : FreeAlgebra ℚ α) :
    projLt N (projLt N p) = projLt N p := by
  have h : (projLt N).comp (projLt N) = projLt (α := α) N := by
    refine freeLinearMap_ext_wordMonomial fun w => ?_
    simp only [LinearMap.comp_apply, projLt_wordMonomial]
    split_ifs <;> simp [*]
  exact LinearMap.congr_fun h p

theorem wordCoeff_projLt (N : ℕ) (w : FreeMonoid α) (p : FreeAlgebra ℚ α) :
    wordCoeff w (projLt N p) = if wordLen w < N then wordCoeff w p else 0 := by
  classical
  conv_lhs => rw [eq_sum_wordMonomial p, map_sum]
  simp only [map_smul, projLt_wordMonomial]
  have hlin : ∀ s : Finset (FreeMonoid α), ∀ f : FreeMonoid α → FreeAlgebra ℚ α,
      wordCoeff w (∑ u ∈ s, f u) = ∑ u ∈ s, wordCoeff w (f u) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [wordCoeff_zero]
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, wordCoeff_add, ih]
  rw [hlin]
  by_cases hw : wordLen w < N
  · simp only [hw, ↓reduceIte]
    by_cases hsup : w ∈ (freeToFinsupp p).support
    · rw [sum_eq_single w]
      · simp [hw, wordCoeff_smul]
      · intro u _ hu
        split_ifs
        · rw [wordCoeff_smul, wordCoeff_wordMonomial_ne hu, mul_zero]
        · rw [smul_zero, wordCoeff_zero]
      · intro h; exact absurd hsup h
    · rw [Finsupp.notMem_support_iff] at hsup
      have h0 : wordCoeff w p = 0 := hsup
      rw [h0]
      refine sum_eq_zero fun u hu => ?_
      have hne : u ≠ w := fun h => Finsupp.mem_support_iff.mp hu (by rwa [h])
      split_ifs
      · rw [wordCoeff_smul, wordCoeff_wordMonomial_ne hne, mul_zero]
      · rw [smul_zero, wordCoeff_zero]
  · simp only [hw, ↓reduceIte]
    refine sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · have hne : u ≠ w := fun h => hw (by rwa [← h])
      rw [wordCoeff_smul, wordCoeff_wordMonomial_ne hne, mul_zero]
    · rw [smul_zero, wordCoeff_zero]

theorem exists_projLt_eq_self (p : FreeAlgebra ℚ α) :
    ∃ N : ℕ, projLt N p = p := by
  classical
  let s := (freeToFinsupp p).support
  refine ⟨s.sup wordLen + 1, ?_⟩
  refine freeAlgebra_ext_wordCoeff fun w => ?_
  rw [wordCoeff_projLt]
  by_cases hw : w ∈ s
  · have hle : wordLen w ≤ s.sup wordLen := Finset.le_sup hw
    simp [Nat.lt_succ_of_le hle]
  · rw [Finsupp.notMem_support_iff] at hw
    have h0 : wordCoeff w p = 0 := hw
    rw [h0]
    split_ifs <;> rfl

theorem lift_smul_homogPart {A : Type*} [Ring A] [Algebra ℚ A]
    (t : ℚ) (f : α → A) (m : ℕ) (p : FreeAlgebra ℚ α) :
    FreeAlgebra.lift ℚ (fun a => t • f a) (homogPart m p) =
      t ^ m • FreeAlgebra.lift ℚ f (homogPart m p) := by
  rw [eq_sum_wordMonomial p, map_sum, map_sum, map_sum, smul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [map_smul, homogPart_wordMonomial]
  split_ifs with hw
  · rw [lift_smul_wordMonomial, hw, smul_comm]
  · simp

theorem lift_homogPart_mem_idealPow {A : Type*} [Ring A] [Algebra ℚ A]
    {I : TwoSidedIdeal A} {f : α → A} (hf : ∀ a, f a ∈ I) (m : ℕ) (p : FreeAlgebra ℚ α) :
    FreeAlgebra.lift ℚ f (homogPart m p) ∈ idealPow I m := by
  rw [eq_sum_wordMonomial p, map_sum, map_sum]
  refine sum_mem_twoSidedIdeal fun w _ => ?_
  simp only [map_smul, homogPart_wordMonomial]
  split_ifs with hw
  · refine smul_mem_twoSidedIdeal _ ?_
    rw [lift_wordMonomial]
    have hlen : ((FreeMonoid.toList w).map f).length = m := by
      rw [List.length_map]
      exact hw
    rw [← hlen]
    refine listProd_mem_idealPow fun a ha => ?_
    rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
    exact hf b
  · simp

/-- The two-sided ideal of `FreeAlgebra ℚ α` consisting of elements supported on words of
length `≥ N`. -/
def degGeIdeal (N : ℕ) (α : Type*) : TwoSidedIdeal (FreeAlgebra ℚ α) :=
  TwoSidedIdeal.mk'
    {p : FreeAlgebra ℚ α | projLt N p = 0}
    (map_zero _)
    (fun ha hb => by change projLt N (_ + _) = 0; rw [map_add, ha, hb, add_zero])
    (fun ha => by change projLt N (-_) = 0; rw [map_neg, ha, neg_zero])
    (fun {r p} hp => by
      change projLt N p = 0 at hp
      change projLt N (r * p) = 0
      rw [eq_sum_wordMonomial r, eq_sum_wordMonomial p, sum_mul, map_sum]
      refine sum_eq_zero fun u _ => ?_
      rw [mul_sum, map_sum]
      refine sum_eq_zero fun v hv => ?_
      have hv_ge : N ≤ wordLen v := by
        by_contra hlt
        push Not at hlt
        have hcoeff : wordCoeff v (projLt N p) = 0 := by rw [hp, wordCoeff_zero]
        rw [wordCoeff_projLt] at hcoeff
        simp only [hlt, ↓reduceIte] at hcoeff
        exact (Finsupp.mem_support_iff.mp hv) hcoeff
      have hge' : ¬ wordLen u + wordLen v < N := by omega
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, ← wordMonomial_mul,
        projLt_wordMonomial, wordLen_mul]
      simp [hge'])
    (fun {p r} hp => by
      change projLt N p = 0 at hp
      change projLt N (p * r) = 0
      rw [eq_sum_wordMonomial p, eq_sum_wordMonomial r, sum_mul, map_sum]
      refine sum_eq_zero fun u hu => ?_
      rw [mul_sum, map_sum]
      refine sum_eq_zero fun v _ => ?_
      have hu_ge : N ≤ wordLen u := by
        by_contra hlt
        push Not at hlt
        have hcoeff : wordCoeff u (projLt N p) = 0 := by rw [hp, wordCoeff_zero]
        rw [wordCoeff_projLt] at hcoeff
        simp only [hlt, ↓reduceIte] at hcoeff
        exact (Finsupp.mem_support_iff.mp hu) hcoeff
      have hge' : ¬ wordLen u + wordLen v < N := by omega
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, ← wordMonomial_mul,
        projLt_wordMonomial, wordLen_mul]
      simp [hge'])

@[simp]
theorem mem_degGeIdeal {N : ℕ} {p : FreeAlgebra ℚ α} :
    p ∈ degGeIdeal N α ↔ projLt N p = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ p

theorem sub_projLt_mem_degGeIdeal (N : ℕ) (p : FreeAlgebra ℚ α) :
    p - projLt N p ∈ degGeIdeal N α := by
  rw [mem_degGeIdeal, map_sub, projLt_idem, sub_self]

/-- The augmentation ideal of `FreeAlgebra ℚ α` (elements with zero constant term). -/
abbrev augIdeal (α : Type*) : TwoSidedIdeal (FreeAlgebra ℚ α) :=
  degGeIdeal 1 α

theorem idealPow_augIdeal_le_degGeIdeal (N : ℕ) (α : Type*) :
    idealPow (augIdeal α) N ≤ degGeIdeal N α := by
  induction N with
  | zero =>
    intro p _
    rw [mem_degGeIdeal]
    refine freeAlgebra_ext_wordCoeff fun w => ?_
    rw [wordCoeff_projLt, wordCoeff_zero]
    simp
  | succ N ih =>
    rw [idealPow_succ, idealMul_le_iff]
    intro p hp q hq
    have hpN : projLt N p = 0 := mem_degGeIdeal.mp (ih hp)
    have hq1 : projLt 1 q = 0 := mem_degGeIdeal.mp hq
    rw [mem_degGeIdeal, eq_sum_wordMonomial p, eq_sum_wordMonomial q, sum_mul, map_sum]
    refine sum_eq_zero fun u hu => ?_
    rw [mul_sum, map_sum]
    refine sum_eq_zero fun v hv => ?_
    have hu_ge : N ≤ wordLen u := by
      by_contra hlt
      push Not at hlt
      have h0 : wordCoeff u (projLt N p) = 0 := by rw [hpN, wordCoeff_zero]
      rw [wordCoeff_projLt] at h0
      simp only [hlt, ↓reduceIte] at h0
      exact (Finsupp.mem_support_iff.mp hu) h0
    have hv_ge : 1 ≤ wordLen v := by
      by_contra hlt
      push Not at hlt
      have h0 : wordCoeff v (projLt 1 q) = 0 := by rw [hq1, wordCoeff_zero]
      rw [wordCoeff_projLt] at h0
      simp only [hlt, ↓reduceIte] at h0
      exact (Finsupp.mem_support_iff.mp hv) h0
    have hge' : ¬ wordLen u + wordLen v < N + 1 := by omega
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, ← wordMonomial_mul,
      projLt_wordMonomial, wordLen_mul]
    simp [hge']

/-! #### Hopf algebra operations on `FreeAlgebra ℚ α` -/

/-- Counit (augmentation) `ε : FreeAlgebra ℚ α →ₐ[ℚ] ℚ` sending every generator to `0`. -/
def counitAlgHom : FreeAlgebra ℚ α →ₐ[ℚ] ℚ :=
  FreeAlgebra.lift ℚ (fun _ : α => (0 : ℚ))

/-- Coproduct `Δ : FreeAlgebra ℚ α →ₐ[ℚ] FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α` with
`Δ(ι a) = ι a ⊗ₜ 1 + 1 ⊗ₜ ι a`. -/
def comulAlgHom :
    FreeAlgebra ℚ α →ₐ[ℚ] FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α :=
  FreeAlgebra.lift ℚ fun a =>
    FreeAlgebra.ι ℚ a ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ α) +
      (1 : FreeAlgebra ℚ α) ⊗ₜ[ℚ] FreeAlgebra.ι ℚ a

/-- Antipode `S : FreeAlgebra ℚ α →ₐ[ℚ] (FreeAlgebra ℚ α)ᵐᵒᵖ` sending `ι a ↦ op (-ι a)`. -/
def antipodeAlgHom : FreeAlgebra ℚ α →ₐ[ℚ] (FreeAlgebra ℚ α)ᵐᵒᵖ :=
  FreeAlgebra.lift ℚ fun a => MulOpposite.op (-FreeAlgebra.ι ℚ a)

/-- The antipode viewed as a `ℚ`-linear endomorphism of `FreeAlgebra ℚ α`. -/
def antipodeLin : FreeAlgebra ℚ α →ₗ[ℚ] FreeAlgebra ℚ α :=
  (MulOpposite.opLinearEquiv ℚ).symm.toLinearMap.comp antipodeAlgHom.toLinearMap

@[simp]
theorem counitAlgHom_ι (a : α) : counitAlgHom (FreeAlgebra.ι ℚ a) = 0 :=
  FreeAlgebra.lift_ι_apply _ a

theorem counitAlgHom_wordMonomial_one :
    counitAlgHom (wordMonomial (1 : FreeMonoid α)) = 1 := by
  rw [wordMonomial_one, map_one]

theorem counitAlgHom_wordMonomial_ne {w : FreeMonoid α} (hw : w ≠ 1) :
    counitAlgHom (wordMonomial w) = 0 := by
  rw [counitAlgHom, lift_wordMonomial]
  cases h : FreeMonoid.toList w with
  | nil =>
    have h1 : w = 1 := by rw [← FreeMonoid.ofList_toList w, h]; rfl
    exact absurd h1 hw
  | cons a l => simp

theorem counitAlgHom_eq_wordCoeff_one (p : FreeAlgebra ℚ α) :
    counitAlgHom p = wordCoeff 1 p := by
  classical
  conv_lhs => rw [eq_sum_wordMonomial p, map_sum]
  by_cases h1 : (1 : FreeMonoid α) ∈ (freeToFinsupp p).support
  · rw [sum_eq_single 1]
    · rw [map_smul, counitAlgHom_wordMonomial_one, smul_eq_mul, mul_one]
    · intro w _ hw
      rw [map_smul, counitAlgHom_wordMonomial_ne hw, smul_zero]
    · intro h; exact absurd h1 h
  · rw [Finsupp.notMem_support_iff] at h1
    have h0 : wordCoeff 1 p = 0 := h1
    rw [h0]
    refine sum_eq_zero fun w hw => ?_
    have hne : w ≠ 1 := fun h => Finsupp.mem_support_iff.mp hw (by rwa [h])
    rw [map_smul, counitAlgHom_wordMonomial_ne hne, smul_zero]

theorem mem_augIdeal_iff_counit_eq_zero {p : FreeAlgebra ℚ α} :
    p ∈ augIdeal α ↔ counitAlgHom p = 0 := by
  rw [mem_degGeIdeal, counitAlgHom_eq_wordCoeff_one]
  constructor
  · intro hp
    have h := congr_arg (wordCoeff (1 : FreeMonoid α)) hp
    rw [wordCoeff_projLt, wordCoeff_zero] at h
    simpa using h
  · intro h0
    refine freeAlgebra_ext_wordCoeff fun w => ?_
    rw [wordCoeff_projLt, wordCoeff_zero]
    split_ifs with hw
    · have hw1 : w = 1 := by
        have hlen : (FreeMonoid.toList w).length = 0 := by unfold wordLen at hw; omega
        rw [← FreeMonoid.ofList_toList w, List.eq_nil_of_length_eq_zero hlen]
        rfl
      rw [hw1, h0]
    · rfl

@[simp]
theorem comulAlgHom_ι (a : α) :
    comulAlgHom (FreeAlgebra.ι ℚ a) =
      FreeAlgebra.ι ℚ a ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ α) +
        (1 : FreeAlgebra ℚ α) ⊗ₜ[ℚ] FreeAlgebra.ι ℚ a :=
  FreeAlgebra.lift_ι_apply _ a

@[simp]
theorem antipodeLin_one : antipodeLin (1 : FreeAlgebra ℚ α) = 1 := by
  simp [antipodeLin, antipodeAlgHom]

@[simp]
theorem antipodeLin_ι (a : α) :
    antipodeLin (FreeAlgebra.ι ℚ a) = -FreeAlgebra.ι ℚ a := by
  simp [antipodeLin, antipodeAlgHom]

theorem antipodeLin_mul (p q : FreeAlgebra ℚ α) :
    antipodeLin (p * q) = antipodeLin q * antipodeLin p := by
  change (MulOpposite.unop (antipodeAlgHom (p * q))) = _
  rw [map_mul, MulOpposite.unop_mul]
  rfl

/-- Multiplication followed by `antipodeLin ⊗ id` on `FreeAlgebra ℚ α ⊗ FreeAlgebra ℚ α`. -/
def mulAntipodeId :
    FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α →ₗ[ℚ] FreeAlgebra ℚ α :=
  (LinearMap.mul' ℚ (FreeAlgebra ℚ α)).comp (TensorProduct.map antipodeLin LinearMap.id)

/-- Multiplication followed by `antipodeLin ⊗ degOp` on `FreeAlgebra ℚ α ⊗ FreeAlgebra ℚ α`. -/
def mulAntipodeDeg :
    FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α →ₗ[ℚ] FreeAlgebra ℚ α :=
  (LinearMap.mul' ℚ (FreeAlgebra ℚ α)).comp (TensorProduct.map antipodeLin degOp)

private theorem mulAntipodeId_mul_prim (t : FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α) (a : α) :
    mulAntipodeId (t * (FreeAlgebra.ι ℚ a ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ a)) =
      ⁅mulAntipodeId t, FreeAlgebra.ι ℚ a⁆ := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      map_add, mul_one, mul_one]
    simp only [mulAntipodeId, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.mul'_apply, antipodeLin_mul, antipodeLin_ι, neg_mul, mul_assoc,
      LieRing.of_associative_ring_bracket]
    abel
  | add t₁ t₂ h₁ h₂ =>
    rw [add_mul, map_add, map_add, h₁, h₂, add_lie]

theorem mulAntipodeDeg_mul_prim (t : FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α) (a : α) :
    mulAntipodeDeg (t * (FreeAlgebra.ι ℚ a ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ a)) =
      ⁅mulAntipodeDeg t, FreeAlgebra.ι ℚ a⁆ + mulAntipodeId t * FreeAlgebra.ι ℚ a := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      map_add, mul_one, mul_one]
    simp only [mulAntipodeDeg, mulAntipodeId, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.mul'_apply, antipodeLin_mul, antipodeLin_ι, degOp_mul,
      degOp_ι, neg_mul, mul_add, mul_assoc, LieRing.of_associative_ring_bracket]
    abel
  | add t₁ t₂ h₁ h₂ =>
    rw [add_mul, map_add, map_add, map_add, h₁, h₂, add_lie, add_mul]
    abel

/-- **Hopf antipode identity** on `FreeAlgebra ℚ α`:
`μ ∘ (S ⊗ id) ∘ Δ = algebraMap ℚ _ ∘ ε`. -/
theorem mul_antipode_comp_comul (p : FreeAlgebra ℚ α) :
    mulAntipodeId (comulAlgHom p) = algebraMap ℚ (FreeAlgebra ℚ α) (counitAlgHom p) := by
  have hlin : mulAntipodeId.comp comulAlgHom.toLinearMap =
      (Algebra.linearMap ℚ (FreeAlgebra ℚ α)).comp counitAlgHom.toLinearMap := by
    refine freeLinearMap_ext_wordMonomial fun w => ?_
    rw [← FreeMonoid.ofList_toList w]
    induction FreeMonoid.toList w using List.reverseRecOn with
    | nil =>
      change mulAntipodeId (comulAlgHom (wordMonomial 1)) = _
      simp [mulAntipodeId, Algebra.TensorProduct.one_def]
    | append_singleton l a ih =>
      have hmul : wordMonomial (FreeMonoid.ofList (l ++ [a])) =
          wordMonomial (FreeMonoid.ofList l) * FreeAlgebra.ι ℚ a := by
        rw [wordMonomial_list_prod, wordMonomial_list_prod, List.map_append, List.prod_append]
        simp
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at ih ⊢
      rw [hmul, map_mul, comulAlgHom_ι, mulAntipodeId_mul_prim, ih, map_mul, counitAlgHom_ι,
        mul_zero, map_zero, Algebra.linearMap_apply, LieRing.of_associative_ring_bracket,
        Algebra.commutes, sub_self]
  exact LinearMap.congr_fun hlin p


end FreeAlgebraHopfDynkin

end ExoticS4.NilpotentBCHMalcev
