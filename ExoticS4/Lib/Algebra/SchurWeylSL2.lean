module

public import ExoticS4.Lib.Algebra.SchurWeylSL2.Duality

/-!
# The symplectic pairing of matching tensors

Given the standard two-dimensional representation, these are ordinary algebraic
results about its tensor powers. They provide matching and representation-theoretic
calculations relevant to X 1748–1768; no geometric comparison is asserted.
-/

@[expose] public noncomputable section

open Finset ExoticS4.ClebschGordanSL2 ExoticS4.TemperleyLiebAction

namespace ExoticS4.SchurWeylSL2

/-! ### Section 6: Symplectic Invariant Pairing and Loop-Counting Inner Product -/

section LoopCounting

open NoncrossingMatching

variable (k : Type*) [CommRing k]

/-- The canonical `sl₂`-invariant tensor-power symplectic pairing on `TensorPower k m`,
induced by `ω(e_x, e_y) = arcCoeff k x y` on every tensor factor. -/
def sympPairing (m : ℕ) : TensorPower k m →ₗ[k] TensorPower k m →ₗ[k] k where
  toFun f :=
    { toFun := fun g =>
        ∑ u : Fin m → Bool, (∏ i : Fin m, flipSign k (u i)) * f u * g (fun i => !(u i))
      map_add' := fun g₁ g₂ => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r g => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_; ring }
  map_add' f₁ f₂ := LinearMap.ext fun g => by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r f := LinearMap.ext fun g => by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_; ring

theorem sympPairing_apply {m : ℕ} (f g : TensorPower k m) :
    sympPairing k m f g =
      ∑ u : Fin m → Bool, (∏ i : Fin m, flipSign k (u i)) * f u * g (fun i => !(u i)) :=
  rfl

/-- `sympPairing k m` equals the tensor product of the symplectic form `ω = arcCoeff` on every
tensor factor. -/
theorem sympPairing_eq_tensorSymp {m : ℕ} (f g : TensorPower k m) :
    sympPairing k m f g =
      ∑ u : Fin m → Bool, ∑ v : Fin m → Bool,
        (∏ i : Fin m, arcCoeff k (u i) (v i)) * f u * g v := by
  rw [sympPairing_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (fun i => !(u i))]
  · congr 2
    refine Finset.prod_congr rfl fun i _ => (arcCoeff_not_right k (u i)).symm
  · intro v _ hv
    have hex : ∃ i : Fin m, v i ≠ !(u i) := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨i, hi⟩
    have hzero : ∏ j : Fin m, arcCoeff k (u j) (v j) = 0 := by
      refine Finset.prod_eq_zero (mem_univ i) ?_
      cases h1 : u i <;> cases h2 : v i <;> simp_all [arcCoeff]
    rw [hzero, zero_mul, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- `sl₂`-invariance of `sympPairing` under `opE`:
`sympPairing (opE f) g + sympPairing f (opE g) = 0`. -/
theorem sympPairing_opE_add {m : ℕ} (f g : TensorPower k m) :
    sympPairing k m (opE k m f) g + sympPairing k m f (opE k m g) = 0 := by
  simp only [sympPairing_apply, opE_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ)
    (f := fun u i => (∏ j : Fin m, flipSign k (u j)) * f u *
      if (!(u i)) = false then g (Function.update (fun j => !(u j)) i true) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  let flipI : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun u => Function.update u i (!(u i))
      invFun := fun u => Function.update u i (!(u i))
      left_inv := fun u => by
        ext j; by_cases hji : j = i <;> simp [hji]
      right_inv := fun u => by
        ext j; by_cases hji : j = i <;> simp [hji] }
  rw [← Equiv.sum_comp flipI (fun u => (∏ j : Fin m, flipSign k (u j)) * f u *
      if (!(u i)) = false then g (Function.update (fun j => !(u j)) i true) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  cases hui : u i
  · have hfi : flipI u i = true := by simp [flipI, hui]
    have hnot : (!(flipI u i)) = false := by simp [hfi]
    have hupd1 : flipI u = Function.update u i true := by
      ext j; by_cases hji : j = i <;> simp [flipI, hji, hui]
    have hupd2 : Function.update (fun j => !(flipI u j)) i true = fun j => !(u j) := by
      ext j; by_cases hji : j = i <;> simp [flipI, hji, hui]
    have hprod : (∏ j : Fin m, flipSign k (flipI u j)) = -(∏ j : Fin m, flipSign k (u j)) := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i),
        hfi, hui, flipSign_true, flipSign_false, neg_one_mul, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [flipI, hji]
    simp only [hnot, ↓reduceIte]
    rw [hprod, hupd2, hupd1]
    ring
  · have hfi : flipI u i = false := by simp [flipI, hui]
    simp [hfi]

/-- `sl₂`-invariance of `sympPairing` under `opF`:
`sympPairing (opF f) g + sympPairing f (opF g) = 0`. -/
theorem sympPairing_opF_add {m : ℕ} (f g : TensorPower k m) :
    sympPairing k m (opF k m f) g + sympPairing k m f (opF k m g) = 0 := by
  simp only [sympPairing_apply, opF_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ)
    (f := fun u i => (∏ j : Fin m, flipSign k (u j)) * f u *
      if (!(u i)) = true then g (Function.update (fun j => !(u j)) i false) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  let flipI : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun u => Function.update u i (!(u i))
      invFun := fun u => Function.update u i (!(u i))
      left_inv := fun u => by
        ext j; by_cases hji : j = i <;> simp [hji]
      right_inv := fun u => by
        ext j; by_cases hji : j = i <;> simp [hji] }
  rw [← Equiv.sum_comp flipI (fun u => (∏ j : Fin m, flipSign k (u j)) * f u *
      if (!(u i)) = true then g (Function.update (fun j => !(u j)) i false) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  cases hui : u i
  · have hfi : flipI u i = true := by simp [flipI, hui]
    simp [hfi]
  · have hfi : flipI u i = false := by simp [flipI, hui]
    have hnot : (!(flipI u i)) = true := by simp [hfi]
    have hupd1 : flipI u = Function.update u i false := by
      ext j; by_cases hji : j = i <;> simp [flipI, hji, hui]
    have hupd2 : Function.update (fun j => !(flipI u j)) i false = fun j => !(u j) := by
      ext j; by_cases hji : j = i <;> simp [flipI, hji, hui]
    have hprod : (∏ j : Fin m, flipSign k (flipI u j)) = -(∏ j : Fin m, flipSign k (u j)) := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i),
        hfi, hui, flipSign_false, flipSign_true, one_mul, neg_one_mul, neg_neg]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [flipI, hji]
    simp only [hnot, ↓reduceIte]
    rw [hprod, hupd2, hupd1]
    ring

/-- `sl₂`-invariance of `sympPairing` under `opH`:
`sympPairing (opH f) g + sympPairing f (opH g) = 0`. -/
theorem sympPairing_opH_add {m : ℕ} (f g : TensorPower k m) :
    sympPairing k m (opH k m f) g + sympPairing k m f (opH k m g) = 0 := by
  simp only [sympPairing_apply, opH_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hneg : negCount u + negCount (fun i => !(u i)) = m := by
    unfold negCount
    have hdisj : Disjoint (univ.filter fun i : Fin m => u i = true)
        (univ.filter fun i : Fin m => (!(u i)) = true) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1] at h2
    have hunion : (univ.filter fun i : Fin m => u i = true) ∪
        (univ.filter fun i : Fin m => (!(u i)) = true) = univ := by
      ext i; cases h : u i <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hsum_zero : (((m : ℤ) - 2 * (negCount u : ℤ) : ℤ) : k) +
      (((m : ℤ) - 2 * (negCount (fun i => !(u i)) : ℤ) : ℤ) : k) = 0 := by
    rw [← Int.cast_add]
    have : ((m : ℤ) - 2 * (negCount u : ℤ)) +
        ((m : ℤ) - 2 * (negCount (fun i => !(u i)) : ℤ)) = 0 := by omega
    rw [this, Int.cast_zero]
  linear_combination ((∏ i : Fin m, flipSign k (u i)) * f u * g (fun i => !(u i))) * hsum_zero

/-- The even-vertex transition permutation `i ↦ (M₂(M₁(2i))) / 2` on `Fin m`, whose cycles are
in bijection with the closed loops in the union `M₁ ∪ M₂`. -/
def loopPerm {m : ℕ} (M₁ M₂ : NoncrossingMatching m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(M₂.partner (M₁.partner (evenIdx i))).val / 2, by omega⟩
  invFun i := ⟨(M₁.partner (M₂.partner (evenIdx i))).val / 2, by omega⟩
  left_inv i := by
    have hp1 : (M₁.partner (evenIdx i)).val % 2 = 1 := M₁.partner_evenIdx_mod_two i
    have hp2 : (M₂.partner (M₁.partner (evenIdx i))).val % 2 = 0 := by
      have := M₂.partner_parity (M₁.partner (evenIdx i)); omega
    have heq : evenIdx (⟨(M₂.partner (M₁.partner (evenIdx i))).val / 2, by omega⟩ : Fin m) =
        M₂.partner (M₁.partner (evenIdx i)) := Fin.ext (by simp only [evenIdx_val]; omega)
    ext; dsimp only; rw [heq, M₂.partner_partner, M₁.partner_partner, evenIdx_val]; omega
  right_inv i := by
    have hp1 : (M₂.partner (evenIdx i)).val % 2 = 1 := M₂.partner_evenIdx_mod_two i
    have hp2 : (M₁.partner (M₂.partner (evenIdx i))).val % 2 = 0 := by
      have := M₁.partner_parity (M₂.partner (evenIdx i)); omega
    have heq : evenIdx (⟨(M₁.partner (M₂.partner (evenIdx i))).val / 2, by omega⟩ : Fin m) =
        M₁.partner (M₂.partner (evenIdx i)) := Fin.ext (by simp only [evenIdx_val]; omega)
    ext; dsimp only; rw [heq, M₁.partner_partner, M₂.partner_partner, evenIdx_val]; omega

theorem evenIdx_loopPerm {m : ℕ} (M₁ M₂ : NoncrossingMatching m) (i : Fin m) :
    evenIdx (loopPerm M₁ M₂ i) = M₂.partner (M₁.partner (evenIdx i)) := by
  have hp1 : (M₁.partner (evenIdx i)).val % 2 = 1 := M₁.partner_evenIdx_mod_two i
  have hp2 : (M₂.partner (M₁.partner (evenIdx i))).val % 2 = 0 := by
    have := M₂.partner_parity (M₁.partner (evenIdx i)); omega
  exact Fin.ext (by simp only [evenIdx_val, loopPerm]; dsimp; omega)

theorem evenIdx_loopPerm_symm {m : ℕ} (M₁ M₂ : NoncrossingMatching m) (i : Fin m) :
    evenIdx ((loopPerm M₁ M₂).symm i) = M₁.partner (M₂.partner (evenIdx i)) := by
  have hp1 : (M₂.partner (evenIdx i)).val % 2 = 1 := M₂.partner_evenIdx_mod_two i
  have hp2 : (M₁.partner (M₂.partner (evenIdx i))).val % 2 = 0 := by
    have := M₁.partner_parity (M₂.partner (evenIdx i)); omega
  exact Fin.ext (by simp only [evenIdx_val, loopPerm]; dsimp; omega)

/-- Equivalence relation on `Fin m` whose equivalence classes are the closed loops of `M₁ ∪ M₂`. -/
def loopSetoid {m : ℕ} (M₁ M₂ : NoncrossingMatching m) : Setoid (Fin m) :=
  Relation.EqvGen.setoid (fun i j => loopPerm M₁ M₂ i = j)

/-- The number of closed loops formed by superimposing two noncrossing matchings `M₁` and `M₂`
on `Fin (2 * m)`. -/
def numLoops {m : ℕ} (M₁ M₂ : NoncrossingMatching m) : ℕ := by
  classical
  exact Fintype.card (Quotient (loopSetoid M₁ M₂))

/-- Superimposing a noncrossing matching `M` with itself produces `m` closed loops. -/
theorem numLoops_self {m : ℕ} (M : NoncrossingMatching m) : numLoops M M = m := by
  classical
  unfold numLoops
  have hperm : loopPerm M M = 1 := by
    ext i; dsimp [loopPerm]; rw [M.partner_partner, evenIdx_val]; omega
  have heq_rel : ∀ i j : Fin m, (loopSetoid M M).r i j ↔ i = j := by
    intro i j
    constructor
    · intro h
      induction h with
      | rel x y hxy => simpa [hperm] using hxy
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl; exact Relation.EqvGen.refl i
  have hequiv : Quotient (loopSetoid M M) ≃ Fin m :=
    { toFun := Quotient.lift id (fun a b hab => (heq_rel a b).mp hab)
      invFun := fun i => ⟦i⟧
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_fin]

/-- Loop count is symmetric in `M₁` and `M₂`. -/
theorem numLoops_symm {m : ℕ} (M₁ M₂ : NoncrossingMatching m) :
    numLoops M₁ M₂ = numLoops M₂ M₁ := by
  classical
  unfold numLoops
  have hrel : ∀ i j : Fin m, (loopSetoid M₁ M₂).r i j ↔ (loopSetoid M₂ M₁).r i j := by
    have hfwd : ∀ (A B : NoncrossingMatching m) (i j : Fin m),
        (loopSetoid A B).r i j → (loopSetoid B A).r i j := by
      intro A B i j h
      induction h with
      | rel x y hxy =>
        apply Relation.EqvGen.symm
        apply Relation.EqvGen.rel
        have h1 : loopPerm B A y = (loopPerm A B).symm y := by
          ext; rfl
        rw [h1, ← hxy, Equiv.symm_apply_apply]
      | refl x => exact Relation.EqvGen.refl x
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    intro i j; exact ⟨hfwd M₁ M₂ i j, hfwd M₂ M₁ i j⟩
  refine Fintype.card_congr
    { toFun := Quotient.lift (fun i => (⟦i⟧ : Quotient (loopSetoid M₂ M₁)))
        (fun a b hab => Quotient.sound ((hrel a b).mp hab))
      invFun := Quotient.lift (fun i => (⟦i⟧ : Quotient (loopSetoid M₁ M₂)))
        (fun a b hab => Quotient.sound ((hrel a b).mpr hab))
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

/-- **Kauffman Loop-Counting Inner Product**: for any two noncrossing matchings
`M₁ M₂ : NoncrossingMatching m` and any commutative ring `k`, the symplectic pairing of
`matchingTensor k M₁` and `matchingTensor k M₂` equals `2 ^ (numLoops M₁ M₂)`. -/
theorem matchingPairing_eq_two_pow_loops {m : ℕ} (M₁ M₂ : NoncrossingMatching m) :
    sympPairing k (2 * m) (matchingTensor k M₁) (matchingTensor k M₂) =
      (2 : k) ^ numLoops M₁ M₂ := by
  classical
  let compat (u : Fin (2 * m) → Bool) : Prop :=
    ∀ j : Fin (2 * m), u (M₁.partner j) = !(u j) ∧ u (M₂.partner j) = !(u j)
  have hterm : ∀ u : Fin (2 * m) → Bool,
      (∏ j : Fin (2 * m), flipSign k (u j)) *
          matchingTensor k M₁ u * matchingTensor k M₂ (fun j => !(u j)) =
        if compat u then (1 : k) else 0 := by
    intro u
    by_cases hc : compat u
    · simp only [hc, ↓reduceIte]
      have hM1 : matchingTensor k M₁ u = ∏ i : Fin m, flipSign k (u (evenIdx i)) :=
        matchingTensor_compat_eq_prod_flipSign k M₁ fun j => (hc j).1
      have hM2_compat : ∀ j : Fin (2 * m), (!(u (M₂.partner j))) = !(!(u j)) := fun j => by
        rw [(hc j).2]
      have hM2 : matchingTensor k M₂ (fun j => !(u j)) =
          ∏ i : Fin m, flipSign k (!(u (evenIdx i))) :=
        matchingTensor_compat_eq_prod_flipSign k M₂ hM2_compat
      have hflip : (∏ j : Fin (2 * m), flipSign k (u j)) = (-1 : k) ^ m := by
        rw [← Equiv.prod_comp M₁.arcSplitEquiv, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
        have hpair : ∀ i : Fin m,
            flipSign k (u (M₁.arcSplitEquiv (Sum.inl i))) *
              flipSign k (u (M₁.arcSplitEquiv (Sum.inr i))) = (-1 : k) := fun i => by
          change flipSign k (u (evenIdx i)) * flipSign k (u (M₁.partner (evenIdx i))) = -1
          rw [(hc (evenIdx i)).1, flipSign_not, mul_neg, flipSign_mul_self]
        simp [hpair]
      have hM2_sign : (∏ i : Fin m, flipSign k (!(u (evenIdx i)))) =
          (-1 : k) ^ m * ∏ i : Fin m, flipSign k (u (evenIdx i)) := by
        calc
          (∏ i : Fin m, flipSign k (!(u (evenIdx i))))
              = ∏ i : Fin m, ((-1 : k) * flipSign k (u (evenIdx i))) :=
                Finset.prod_congr rfl fun i _ => by rw [flipSign_not, neg_one_mul]
          _ = (-1 : k) ^ m * ∏ i : Fin m, flipSign k (u (evenIdx i)) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
      rw [hflip, hM1, hM2, hM2_sign]
      have hsq1 : ((-1 : k) ^ m) * ((-1 : k) ^ m) = 1 := by
        rw [← mul_pow]; norm_num
      have hsq2 : (∏ i : Fin m, flipSign k (u (evenIdx i))) *
          (∏ i : Fin m, flipSign k (u (evenIdx i))) = 1 := by
        rw [← Finset.prod_mul_distrib]; simp [flipSign_mul_self]
      calc
        (-1 : k) ^ m * (∏ i : Fin m, flipSign k (u (evenIdx i))) *
            ((-1 : k) ^ m * ∏ i : Fin m, flipSign k (u (evenIdx i)))
            = ((-1 : k) ^ m * (-1 : k) ^ m) *
                ((∏ i : Fin m, flipSign k (u (evenIdx i))) *
                  (∏ i : Fin m, flipSign k (u (evenIdx i)))) := by ring
        _ = 1 := by rw [hsq1, hsq2, one_mul]
    · simp only [hc, ↓reduceIte]
      by_contra hnz
      apply hc
      intro j
      have hnz1 : matchingTensor k M₁ u ≠ 0 := by
        intro h; rw [h, mul_zero, zero_mul] at hnz; exact hnz rfl
      have hnz2 : matchingTensor k M₂ (fun i => !(u i)) ≠ 0 := by
        intro h; rw [h, mul_zero] at hnz; exact hnz rfl
      refine ⟨matchingTensor_ne_zero_compat k M₁ hnz1 j, ?_⟩
      have h2 := matchingTensor_ne_zero_compat k M₂ hnz2 j
      simpa using h2
  rw [sympPairing_apply]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hbij : {u : Fin (2 * m) → Bool // compat u} ≃ (Quotient (loopSetoid M₁ M₂) → Bool) :=
    { toFun := fun ⟨u, hu⟩ =>
        Quotient.lift (fun i : Fin m => u (evenIdx i)) (fun a b hab => by
          change Relation.EqvGen _ a b at hab
          induction hab with
          | rel x y hxy =>
            rw [← hxy, evenIdx_loopPerm, (hu _).2, (hu _).1, Bool.not_not]
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
      invFun := fun g =>
        ⟨fun j => if h : j.val % 2 = 0 then g (⟦⟨j.val / 2, by omega⟩⟧)
          else !(g (⟦⟨(M₁.partner j).val / 2, by omega⟩⟧)), by
          intro j
          constructor
          · by_cases hj : j.val % 2 = 0
            · have hp : (M₁.partner j).val % 2 ≠ 0 := by have := M₁.partner_parity j; omega
              simp only [hj, hp, ↓reduceDIte, M₁.partner_partner]
            · have hp : (M₁.partner j).val % 2 = 0 := by have := M₁.partner_parity j; omega
              simp only [hj, hp, ↓reduceDIte, Bool.not_not]
          · by_cases hj : j.val % 2 = 0
            · have hp : (M₂.partner j).val % 2 ≠ 0 := by have := M₂.partner_parity j; omega
              simp only [hj, hp, ↓reduceDIte]
              congr 1
              apply congrArg g
              apply Quotient.sound
              apply Relation.EqvGen.rel
              have hj_eq : j = evenIdx ⟨j.val / 2, by omega⟩ := Fin.ext (by simp [evenIdx]; omega)
              have h1 : evenIdx ⟨(M₁.partner (M₂.partner j)).val / 2, by omega⟩ =
                  M₁.partner (M₂.partner j) := by
                have hp2 : (M₁.partner (M₂.partner j)).val % 2 = 0 := by
                  have := M₁.partner_parity (M₂.partner j); omega
                exact Fin.ext (by simp [evenIdx]; omega)
              apply evenIdx_injective m
              rw [evenIdx_loopPerm, h1, M₁.partner_partner, M₂.partner_partner, ← hj_eq]
            · have hp : (M₂.partner j).val % 2 = 0 := by have := M₂.partner_parity j; omega
              simp only [hj, hp, ↓reduceDIte, Bool.not_not]
              apply congrArg g
              apply Quotient.sound
              apply Relation.EqvGen.symm
              apply Relation.EqvGen.rel
              have h1 : evenIdx ⟨(M₁.partner j).val / 2, by omega⟩ = M₁.partner j := by
                have hp1 : (M₁.partner j).val % 2 = 0 := by have := M₁.partner_parity j; omega
                exact Fin.ext (by simp [evenIdx]; omega)
              apply evenIdx_injective m
              rw [evenIdx_loopPerm, h1, M₁.partner_partner]
              exact Fin.ext (by simp [evenIdx]; omega)⟩
      left_inv := fun ⟨u, hu⟩ => by
        apply Subtype.ext
        ext j
        by_cases hj : j.val % 2 = 0
        · simp only [hj, ↓reduceDIte]
          change u (evenIdx ⟨j.val / 2, by omega⟩) = u j
          have h1 : evenIdx (⟨j.val / 2, by omega⟩ : Fin m) = j :=
            Fin.ext (by simp only [evenIdx_val]; omega)
          rw [h1]
        · simp only [hj, ↓reduceDIte]
          change (!(u (evenIdx ⟨(M₁.partner j).val / 2, by omega⟩))) = u j
          have hp : (M₁.partner j).val % 2 = 0 := by have := M₁.partner_parity j; omega
          have h1 : evenIdx (⟨(M₁.partner j).val / 2, by omega⟩ : Fin m) = M₁.partner j :=
            Fin.ext (by simp only [evenIdx_val]; omega)
          rw [h1, (hu j).1, Bool.not_not]
      right_inv := fun g => by
        funext q
        refine Quotient.inductionOn q fun i => ?_
        have he : (evenIdx i).val % 2 = 0 := by simp only [evenIdx_val]; omega
        change (if h : (evenIdx i).val % 2 = 0 then g (⟦⟨(evenIdx i).val / 2, by omega⟩⟧)
          else !(g (⟦⟨(M₁.partner (evenIdx i)).val / 2, by omega⟩⟧))) = g (⟦i⟧)
        simp only [he, ↓reduceDIte]
        have hi : (⟨(evenIdx i).val / 2, by omega⟩ : Fin m) = i :=
          Fin.ext (by simp only [evenIdx_val]; omega)
        rw [hi] }
  have hcard : (univ.filter compat).card = 2 ^ numLoops M₁ M₂ := by
    rw [← Fintype.card_subtype, Fintype.card_congr hbij, Fintype.card_fun, Fintype.card_bool]
    rfl
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- The symplectic self-pairing of `matchingTensor k M` equals `2 ^ m`. -/
theorem matchingPairing_self {m : ℕ} (M : NoncrossingMatching m) :
    sympPairing k (2 * m) (matchingTensor k M) (matchingTensor k M) = (2 : k) ^ m := by
  rw [matchingPairing_eq_two_pow_loops, numLoops_self]

end LoopCounting

end ExoticS4.SchurWeylSL2
