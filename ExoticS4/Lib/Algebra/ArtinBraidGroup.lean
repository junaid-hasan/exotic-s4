/-
Artin braid groups `ArtinBraid n`, permutation homomorphism, pure braids, writhe, abelianization,
Garside half-twist `Δ_n`, Coxeter power identity, and centrality of the full twist `Δ_n²`.
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Artin Braid Groups and Garside Twists

Foundational theory of Artin's braid groups `B_n` (`ArtinBraid n`), pure braids, writhe,
abelianization, and Garside half- and full-twists `Δ_n`, `Δ_n²` (supporting the braid-group
context of Paper X §2.1–2.2, l.492, l.736, and Paper F §2.1–2.4).
-/

@[expose] public noncomputable section

namespace ExoticS4.ArtinBraidBurau

open scoped Matrix

/-! ### Section 1: Artin braid group `ArtinBraid n` and universal property -/

/-- The far-commutation relator `σ_i σ_j (σ_j σ_i)⁻¹` in `FreeGroup (Fin (n - 1))`. -/
def braidFarRel {n : ℕ} (i j : Fin (n - 1)) : FreeGroup (Fin (n - 1)) :=
  FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹

/-- The adjacent Artin braid relator `σ_i σ_j σ_i (σ_j σ_i σ_j)⁻¹` in `FreeGroup (Fin (n - 1))`. -/
def braidAdjRel {n : ℕ} (i j : Fin (n - 1)) : FreeGroup (Fin (n - 1)) :=
  FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
    (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹

/-- The defining set of Artin braid relations on `n - 1` generators. -/
def braidRels (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | (∃ i j : Fin (n - 1), i.val + 2 ≤ j.val ∧ r = braidFarRel i j) ∨
       (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧ r = braidAdjRel i j)}

/-- Artin's braid group `B_n` on `n` strands, presented on `n - 1` generators `σ_0, …, σ_{n-2}`. -/
abbrev ArtinBraid (n : ℕ) : Type := PresentedGroup (braidRels n)

/-- The `i`-th Artin braid generator `σ_i ∈ ArtinBraid n`. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : ArtinBraid n :=
  PresentedGroup.of i

/-- Far-commutation relation `σ_i * σ_j = σ_j * σ_i` when `i + 2 ≤ j`. -/
theorem braid_comm_far_of_le {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    sigma i * sigma j = sigma j * sigma i := by
  refine PresentedGroup.mk_eq_mk_of_mul_inv_mem ?_
  exact Or.inl ⟨i, j, h, rfl⟩

/-- Far-commutation relation `σ_i * σ_j = σ_j * σ_i` whenever `|i - j| ≥ 2`. -/
theorem braid_comm_far {n : ℕ} {i j : Fin (n - 1)}
    (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    sigma i * sigma j = sigma j * sigma i := by
  rcases h with hij | hji
  · exact braid_comm_far_of_le hij
  · exact (braid_comm_far_of_le hji).symm

/-- Adjacent Artin braid relation `σ_i * σ_j * σ_i = σ_j * σ_i * σ_j` when `j = i + 1`. -/
theorem braid_adj_rel {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  refine PresentedGroup.mk_eq_mk_of_mul_inv_mem ?_
  exact Or.inr ⟨i, j, h, rfl⟩

/-- Universal lifting property of `ArtinBraid n`: any assignment `Fin (n - 1) → G` satisfying
far-commutation (`i + 2 ≤ j`) and adjacent Artin braid relations (`i + 1 = j`) extends uniquely
to a group homomorphism `ArtinBraid n →* G`. -/
def lift {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hfar : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hadj : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      f i * f j * f i = f j * f i * f j) :
    ArtinBraid n →* G :=
  PresentedGroup.toGroup (f := f) fun r hr => by
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simp only [braidFarRel, map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hfar i j hij, mul_inv_cancel]
    · simp only [braidAdjRel, map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hadj i j hij, mul_inv_cancel]

@[simp]
theorem lift_sigma {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hfar : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hadj : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      f i * f j * f i = f j * f i * f j)
    (i : Fin (n - 1)) :
    lift f hfar hadj (sigma i) = f i :=
  PresentedGroup.toGroup.of _

theorem hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : ArtinBraid n →* G}
    (h : ∀ i : Fin (n - 1), φ (sigma i) = ψ (sigma i)) : φ = ψ :=
  PresentedGroup.ext h

theorem closure_range_sigma (n : ℕ) :
    Subgroup.closure (Set.range (sigma (n := n))) = ⊤ :=
  PresentedGroup.closure_range_of (braidRels n)

theorem generated_by_sigma {n : ℕ} (H : Subgroup (ArtinBraid n))
    (h : ∀ i : Fin (n - 1), sigma i ∈ H) (b : ArtinBraid n) : b ∈ H :=
  PresentedGroup.generated_by (braidRels n) H h b

/-- `ArtinBraid 0` is trivial. -/
theorem subsingleton_artinBraid_zero : Subsingleton (ArtinBraid 0) := by
  refine ⟨fun a b => ?_⟩
  have ha : a ∈ (⊥ : Subgroup (ArtinBraid 0)) :=
    generated_by_sigma ⊥ (fun i => Fin.elim0 i) a
  have hb : b ∈ (⊥ : Subgroup (ArtinBraid 0)) :=
    generated_by_sigma ⊥ (fun i => Fin.elim0 i) b
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]

/-- `ArtinBraid 1` is trivial. -/
theorem subsingleton_artinBraid_one : Subsingleton (ArtinBraid 1) := by
  refine ⟨fun a b => ?_⟩
  have ha : a ∈ (⊥ : Subgroup (ArtinBraid 1)) :=
    generated_by_sigma ⊥ (fun i => Fin.elim0 i) a
  have hb : b ∈ (⊥ : Subgroup (ArtinBraid 1)) :=
    generated_by_sigma ⊥ (fun i => Fin.elim0 i) b
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]

/-- `ArtinBraid 2` is isomorphic to `Multiplicative ℤ`, generated by `σ_0`. -/
def artinBraidTwoEquiv : ArtinBraid 2 ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (lift (fun _ => Multiplicative.ofAdd (1 : ℤ))
      (fun i j hij => absurd hij (by omega))
      (fun i j hij => absurd hij (by omega)))
    (zpowersHom (ArtinBraid 2) (sigma ⟨0, by omega⟩))
    (hom_ext fun i => by
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      simp [zpowersHom])
    (MonoidHom.ext fun x => by
      induction x using Multiplicative.rec with
      | ofAdd k =>
        apply Multiplicative.toAdd.injective
        simp [zpowersHom, toAdd_zpow])

/-! #### Stabilization embeddings -/

/-- Canonical embedding `ArtinBraid k →* ArtinBraid (k + 1)` adding an idle strand on the right. -/
def embedSucc (k : ℕ) : ArtinBraid k →* ArtinBraid (k + 1) :=
  lift (fun i => sigma ⟨i.val, by omega⟩)
    (fun i j hij => braid_comm_far_of_le (by simpa using hij))
    (fun i j hij => braid_adj_rel (by simpa using hij))

@[simp]
theorem embedSucc_sigma (k : ℕ) (i : Fin (k - 1)) :
    embedSucc k (sigma i) = sigma ⟨i.val, by omega⟩ :=
  lift_sigma _ _ _ i

/-- Shifted embedding `ArtinBraid k →* ArtinBraid (k + 1)` adding an idle strand on the left. -/
def embedShift (k : ℕ) : ArtinBraid k →* ArtinBraid (k + 1) :=
  lift (fun i => sigma ⟨i.val + 1, by omega⟩)
    (fun i j hij => braid_comm_far_of_le (by simpa using hij))
    (fun i j hij => braid_adj_rel (by simpa using hij))

@[simp]
theorem embedShift_sigma (k : ℕ) (i : Fin (k - 1)) :
    embedShift k (sigma i) = sigma ⟨i.val + 1, by omega⟩ :=
  lift_sigma _ _ _ i

/-- Canonical embedding `ArtinBraid k →* ArtinBraid m` for `k ≤ m`. -/
def embedLe {k m : ℕ} (h : k ≤ m) : ArtinBraid k →* ArtinBraid m :=
  lift (fun i => sigma ⟨i.val, by omega⟩)
    (fun i j hij => braid_comm_far_of_le (by simpa using hij))
    (fun i j hij => braid_adj_rel (by simpa using hij))

@[simp]
theorem embedLe_sigma {k m : ℕ} (h : k ≤ m) (i : Fin (k - 1)) :
    embedLe h (sigma i) = sigma ⟨i.val, by omega⟩ :=
  lift_sigma _ _ _ i

theorem embedLe_refl (k : ℕ) : embedLe (le_refl k) = MonoidHom.id (ArtinBraid k) :=
  hom_ext fun i => by simp

theorem embedLe_comp_embedSucc {k m : ℕ} (h : k + 1 ≤ m) :
    (embedLe h).comp (embedSucc k) = embedLe (Nat.le_of_succ_le h) :=
  hom_ext fun i => by simp

theorem embedSucc_comp_embedShift (k : ℕ) :
    (embedSucc (k + 1)).comp (embedShift k) = (embedShift (k + 1)).comp (embedSucc k) :=
  hom_ext fun i => by simp

theorem embedSucc_embedSucc_comm_sigma_last (k : ℕ) (x : ArtinBraid k) :
    embedSucc (k + 1) (embedSucc k x) * sigma ⟨k, by omega⟩ =
      sigma ⟨k, by omega⟩ * embedSucc (k + 1) (embedSucc k x) := by
  let H : Subgroup (ArtinBraid k) :=
    { carrier := {x | embedSucc (k + 1) (embedSucc k x) * sigma ⟨k, by omega⟩ =
        sigma ⟨k, by omega⟩ * embedSucc (k + 1) (embedSucc k x)}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
        calc embedSucc (k + 1) (embedSucc k a) * embedSucc (k + 1) (embedSucc k b) *
              sigma ⟨k, by omega⟩
            = embedSucc (k + 1) (embedSucc k a) *
                (embedSucc (k + 1) (embedSucc k b) * sigma ⟨k, by omega⟩) := mul_assoc _ _ _
          _ = embedSucc (k + 1) (embedSucc k a) *
                (sigma ⟨k, by omega⟩ * embedSucc (k + 1) (embedSucc k b)) := by rw [hb]
          _ = (embedSucc (k + 1) (embedSucc k a) * sigma ⟨k, by omega⟩) *
                embedSucc (k + 1) (embedSucc k b) := (mul_assoc _ _ _).symm
          _ = (sigma ⟨k, by omega⟩ * embedSucc (k + 1) (embedSucc k a)) *
                embedSucc (k + 1) (embedSucc k b) := by rw [ha]
          _ = sigma ⟨k, by omega⟩ *
                (embedSucc (k + 1) (embedSucc k a) * embedSucc (k + 1) (embedSucc k b)) :=
              mul_assoc _ _ _
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_inv] at ha ⊢
        have := congrArg (fun t => (embedSucc (k + 1) (embedSucc k a))⁻¹ * t *
          (embedSucc (k + 1) (embedSucc k a))⁻¹) ha.symm
        simpa [mul_assoc] using this }
  exact generated_by_sigma H (fun i => by
    change embedSucc (k + 1) (embedSucc k (sigma i)) * sigma ⟨k, by omega⟩ =
      sigma ⟨k, by omega⟩ * embedSucc (k + 1) (embedSucc k (sigma i))
    simp only [embedSucc_sigma]
    exact braid_comm_far_of_le (by dsimp; omega)) x

/-! ### Section 2: Permutation homomorphism, pure braids, writhe, and abelianization -/

/-- Adjacent transposition `(i, i + 1)` in `Equiv.Perm (Fin n)`. -/
def swapGen {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

theorem swapGen_comm_far {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    swapGen i * swapGen j = swapGen j * swapGen i := by
  ext k
  simp only [Equiv.Perm.mul_apply, swapGen]
  set i0 : Fin n := ⟨i.val, by omega⟩
  set i1 : Fin n := ⟨i.val + 1, by omega⟩
  set j0 : Fin n := ⟨j.val, by omega⟩
  set j1 : Fin n := ⟨j.val + 1, by omega⟩
  have hne00 : i0 ≠ j0 := by intro heq; have := congrArg Fin.val heq; dsimp [i0, j0] at this; omega
  have hne01 : i0 ≠ j1 := by intro heq; have := congrArg Fin.val heq; dsimp [i0, j1] at this; omega
  have hne10 : i1 ≠ j0 := by intro heq; have := congrArg Fin.val heq; dsimp [i1, j0] at this; omega
  have hne11 : i1 ≠ j1 := by intro heq; have := congrArg Fin.val heq; dsimp [i1, j1] at this; omega
  by_cases hk0 : k = i0
  · subst hk0; simp [Equiv.swap_apply_of_ne_of_ne, hne00, hne01, hne10, hne11]
  · by_cases hk1 : k = i1
    · subst hk1; simp [Equiv.swap_apply_of_ne_of_ne, hne00, hne01, hne10, hne11]
    · by_cases hk2 : k = j0
      · subst hk2
        simp [Equiv.swap_apply_of_ne_of_ne, hne00.symm, hne01.symm, hne10.symm, hne11.symm]
      · by_cases hk3 : k = j1
        · subst hk3
          simp [Equiv.swap_apply_of_ne_of_ne, hne00.symm, hne01.symm, hne10.symm, hne11.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne, hk0, hk1, hk2, hk3]

theorem swapGen_adj_rel {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    swapGen i * swapGen j * swapGen i = swapGen j * swapGen i * swapGen j := by
  ext k
  simp only [Equiv.Perm.mul_apply, swapGen]
  set i0 : Fin n := ⟨i.val, by omega⟩
  set i1 : Fin n := ⟨i.val + 1, by omega⟩
  set i2 : Fin n := ⟨j.val + 1, by omega⟩
  have hj0 : (⟨j.val, by omega⟩ : Fin n) = i1 := Fin.ext h.symm
  rw [hj0]
  have h01 : i0 ≠ i1 := by intro heq; have := congrArg Fin.val heq; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := by intro heq; have := congrArg Fin.val heq; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := by intro heq; have := congrArg Fin.val heq; dsimp [i1, i2] at this; omega
  by_cases hk0 : k = i0
  · subst hk0
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm,
      Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hk1 : k = i1
    · subst hk1
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm,
        Equiv.swap_apply_right]
    · by_cases hk2 : k = i2
      · subst hk2
        rw [Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right,
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02]
      · simp [Equiv.swap_apply_of_ne_of_ne, hk0, hk1, hk2]

/-- The canonical permutation homomorphism `ArtinBraid n →* Equiv.Perm (Fin n)`
sending `σ_i` to the adjacent transposition `(i, i + 1)`. -/
def braidToPerm (n : ℕ) : ArtinBraid n →* Equiv.Perm (Fin n) :=
  lift (swapGen (n := n)) (fun _ _ h => swapGen_comm_far h) (fun _ _ h => swapGen_adj_rel h)

@[simp]
theorem braidToPerm_sigma {n : ℕ} (i : Fin (n - 1)) :
    braidToPerm n (sigma i) = swapGen i :=
  lift_sigma _ _ _ i

private theorem swap_mem_range_braidToPerm_of_lt {n : ℕ} :
    ∀ d : ℕ, ∀ a b : Fin n, a.val < b.val → b.val - a.val = d →
      Equiv.swap a b ∈ (braidToPerm n).range
  | 0, a, b, hlt, hd => by omega
  | 1, a, b, hlt, hd => by
    refine ⟨sigma ⟨a.val, by have := b.isLt; omega⟩, ?_⟩
    rw [braidToPerm_sigma]
    unfold swapGen
    have hb : (⟨a.val + 1, by have := b.isLt; omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
    rw [hb]
  | d + 2, a, b, hlt, hd => by
    let c : Fin n := ⟨a.val + 1, by omega⟩
    have hac : Equiv.swap a c ∈ (braidToPerm n).range := by
      refine ⟨sigma ⟨a.val, by omega⟩, ?_⟩
      rw [braidToPerm_sigma]
      rfl
    have hcb : Equiv.swap c b ∈ (braidToPerm n).range :=
      swap_mem_range_braidToPerm_of_lt (d + 1) c b (by dsimp [c]; omega) (by dsimp [c]; omega)
    have hac_ne : a ≠ c := by intro heq; have := congrArg Fin.val heq; dsimp [c] at this; omega
    have hab_ne : a ≠ b := by intro heq; have := congrArg Fin.val heq; omega
    have hcb_ne : c ≠ b := by intro heq; have := congrArg Fin.val heq; dsimp [c] at this; omega
    have hEq : Equiv.swap a b = Equiv.swap a c * Equiv.swap c b * Equiv.swap a c := by
      ext k
      simp only [Equiv.Perm.mul_apply]
      by_cases hka : k = a
      · subst hka
        simp [Equiv.swap_apply_of_ne_of_ne, hab_ne.symm, hcb_ne.symm]
      · by_cases hkb : k = b
        · subst hkb
          simp [Equiv.swap_apply_of_ne_of_ne, hab_ne.symm, hcb_ne.symm]
        · by_cases hkc : k = c
          · subst hkc
            simp [Equiv.swap_apply_of_ne_of_ne, hac_ne, hab_ne, hcb_ne, hac_ne.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne, hka, hkb, hkc]
    rw [hEq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hac hcb) hac

/-- `braidToPerm n : ArtinBraid n →* Equiv.Perm (Fin n)` is surjective for all `n`. -/
theorem braidToPerm_surjective (n : ℕ) : Function.Surjective (braidToPerm n) := by
  intro π
  suffices h : π ∈ (braidToPerm n).range from h
  refine Equiv.Perm.swap_induction_on π (one_mem _) fun f x y hxy hf => ?_
  have hswap : Equiv.swap x y ∈ (braidToPerm n).range := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
    · exact swap_mem_range_braidToPerm_of_lt (y.val - x.val) x y hlt rfl
    · rw [Equiv.swap_comm]
      exact swap_mem_range_braidToPerm_of_lt (x.val - y.val) y x hgt rfl
  exact Subgroup.mul_mem _ hswap hf

/-- The pure braid group `P_n := ker (braidToPerm n)`. -/
def PureBraid (n : ℕ) : Subgroup (ArtinBraid n) :=
  (braidToPerm n).ker

/-- Every squared generator `σ_i²` is a pure braid. -/
theorem sigma_sq_mem_pureBraid {n : ℕ} (i : Fin (n - 1)) :
    sigma i ^ 2 ∈ PureBraid n := by
  rw [PureBraid, MonoidHom.mem_ker, map_pow, braidToPerm_sigma, sq]
  exact Equiv.swap_mul_self _ _

/-- The writhe (exponent-sum) homomorphism `ArtinBraid n →* Multiplicative ℤ`. -/
def writhe (n : ℕ) : ArtinBraid n →* Multiplicative ℤ :=
  lift (fun _ => Multiplicative.ofAdd (1 : ℤ))
    (fun _ _ _ => mul_comm _ _)
    (fun _ _ _ => by simp [mul_comm])

@[simp]
theorem writhe_sigma {n : ℕ} (i : Fin (n - 1)) :
    writhe n (sigma i) = Multiplicative.ofAdd (1 : ℤ) :=
  lift_sigma _ _ _ i

/-- The integer-valued writhe `b ↦ toAdd (writhe n b)`. -/
def writheInt {n : ℕ} (b : ArtinBraid n) : ℤ :=
  Multiplicative.toAdd (writhe n b)

@[simp]
theorem writheInt_one (n : ℕ) : writheInt (1 : ArtinBraid n) = 0 := by
  simp [writheInt]

@[simp]
theorem writheInt_sigma {n : ℕ} (i : Fin (n - 1)) : writheInt (sigma i) = 1 := by
  simp [writheInt]

@[simp]
theorem writheInt_mul {n : ℕ} (a b : ArtinBraid n) :
    writheInt (a * b) = writheInt a + writheInt b := by
  simp [writheInt]

@[simp]
theorem writheInt_inv {n : ℕ} (a : ArtinBraid n) :
    writheInt a⁻¹ = -writheInt a := by
  simp [writheInt]

@[simp]
theorem writheInt_pow {n : ℕ} (a : ArtinBraid n) (k : ℕ) :
    writheInt (a ^ k) = k * writheInt a := by
  simp [writheInt]

@[simp]
theorem writheInt_zpow {n : ℕ} (a : ArtinBraid n) (k : ℤ) :
    writheInt (a ^ k) = k * writheInt a := by
  simp [writheInt]

theorem writheInt_embedSucc {k : ℕ} (x : ArtinBraid k) :
    writheInt (embedSucc k x) = writheInt x := by
  have h : (writhe (k + 1)).comp (embedSucc k) = writhe k :=
    hom_ext fun i => by simp
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h x)

/-- In `Group.Abelianization (ArtinBraid n)`, all Artin generators `σ_i` have the same image. -/
theorem abelianization_sigma_eq {n : ℕ} (i j : Fin (n - 1)) :
    Group.Abelianization.of (sigma i) = Group.Abelianization.of (sigma j) := by
  have hadj : ∀ m : ℕ, (hm : m + 1 < n - 1) →
      Group.Abelianization.of (sigma (n := n) ⟨m, by omega⟩) =
      Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩) := fun m hm => by
    have hrel := congrArg Group.Abelianization.of
      (braid_adj_rel (n := n) (i := ⟨m, by omega⟩) (j := ⟨m + 1, hm⟩) rfl)
    simp only [map_mul] at hrel
    have h1 :
        Group.Abelianization.of (sigma (n := n) ⟨m, by omega⟩) *
          Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩) *
          Group.Abelianization.of (sigma (n := n) ⟨m, by omega⟩) =
        Group.Abelianization.of (sigma (n := n) ⟨m, by omega⟩) *
          Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩) *
          Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩) := by
      calc _ = Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩) *
              Group.Abelianization.of (sigma (n := n) ⟨m, by omega⟩) *
              Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩) := hrel
        _ = _ := by rw [mul_comm (Group.Abelianization.of (sigma (n := n) ⟨m + 1, hm⟩))]
    exact mul_left_cancel h1
  have hzero : ∀ k : ℕ, (hk : k < n - 1) →
      Group.Abelianization.of (sigma (n := n) ⟨k, hk⟩) =
      Group.Abelianization.of (sigma (n := n) ⟨0, by omega⟩) := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [← hadj m hm, ih (by omega)]
  rw [hzero i.val i.isLt, hzero j.val j.isLt]

/-- For every `n ≥ 2`, the abelianization of `ArtinBraid n` is isomorphic to `Multiplicative ℤ`
via the writhe homomorphism. -/
def abelianizationArtinBraidEquiv {n : ℕ} (hn : 2 ≤ n) :
    Group.Abelianization (ArtinBraid n) ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift (writhe n))
    (zpowersHom (Group.Abelianization (ArtinBraid n))
      (Group.Abelianization.of (sigma ⟨0, by omega⟩)))
    (MonoidHom.ext fun x => QuotientGroup.induction_on x fun b => by
      change (zpowersHom _ _).comp ((Group.Abelianization.lift (writhe n)).comp
        Group.Abelianization.of) b = Group.Abelianization.of b
      have h : (zpowersHom (Group.Abelianization (ArtinBraid n))
          (Group.Abelianization.of (sigma ⟨0, by omega⟩))).comp
          ((Group.Abelianization.lift (writhe n)).comp Group.Abelianization.of) =
          Group.Abelianization.of :=
        hom_ext fun i => by
          simp only [MonoidHom.comp_apply, Group.Abelianization.lift_apply_of, writhe_sigma]
          change (Group.Abelianization.of (sigma (n := n) ⟨0, by omega⟩)) ^ (1 : ℤ) = _
          rw [zpow_one]
          exact abelianization_sigma_eq ⟨0, by omega⟩ i
      exact DFunLike.congr_fun h b)
    (MonoidHom.ext fun x => by
      induction x using Multiplicative.rec with
      | ofAdd k =>
        apply Multiplicative.toAdd.injective
        simp [zpowersHom, toAdd_zpow])

/-! ### Section 3: Garside half-twist `Δ_n`, Coxeter power, and centrality of `Δ_n²` -/

/-- The positive sweep braid `β_k = σ_0 * σ_1 * ⋯ * σ_{k-1} ∈ ArtinBraid (k + 1)`. -/
def sweep : (k : ℕ) → ArtinBraid (k + 1)
  | 0 => 1
  | k + 1 => embedSucc (k + 1) (sweep k) * sigma ⟨k, by omega⟩

/-- The reversed sweep braid `γ_k = σ_{k-1} * ⋯ * σ_1 * σ_0 ∈ ArtinBraid (k + 1)`. -/
def revSweep : (k : ℕ) → ArtinBraid (k + 1)
  | 0 => 1
  | k + 1 => embedShift (k + 1) (revSweep k) * sigma ⟨0, by omega⟩

@[simp]
theorem sweep_zero : sweep 0 = 1 := rfl

@[simp]
theorem sweep_one : sweep 1 = sigma ⟨0, by omega⟩ := by
  simp [sweep]

@[simp]
theorem revSweep_zero : revSweep 0 = 1 := rfl

@[simp]
theorem revSweep_one : revSweep 1 = sigma ⟨0, by omega⟩ := by
  simp [revSweep]

/-- Alternative decomposition `β_{k+1} = σ_0 * embedShift (k + 1) β_k`. -/
theorem sweep_eq_sigma_zero_mul_embedShift :
    ∀ k : ℕ, sweep (k + 1) = sigma ⟨0, by omega⟩ * embedShift (k + 1) (sweep k)
  | 0 => by simp [sweep]
  | k + 1 => by
    conv_lhs => rw [sweep, sweep_eq_sigma_zero_mul_embedShift k, map_mul, embedSucc_sigma]
    have hcomp := DFunLike.congr_fun (embedSucc_comp_embedShift (k + 1)) (sweep k)
    simp only [MonoidHom.comp_apply] at hcomp
    rw [hcomp, mul_assoc, ← embedShift_sigma (k + 2) ⟨k, by omega⟩, ← map_mul]
    rfl

/-- Pushing a generator `σ_i` (`i < k - 1`) through the sweep shifts its index by `+1`:
`β_k * σ_i = σ_{i+1} * β_k`. -/
theorem sweep_mul_sigma_lt :
    ∀ (k : ℕ) (i : Fin (k - 1)),
      sweep k * sigma ⟨i.val, by omega⟩ = sigma ⟨i.val + 1, by omega⟩ * sweep k
  | 0, i => Fin.elim0 i
  | 1, i => Fin.elim0 i
  | k + 2, i => by
    by_cases hi : i.val + 1 < k + 1
    · rw [sweep, mul_assoc]
      have hcomm :
          sigma (n := k + 3) ⟨k + 1, by omega⟩ * sigma ⟨i.val, by omega⟩ =
          sigma ⟨i.val, by omega⟩ * sigma ⟨k + 1, by omega⟩ :=
        braid_comm_far (Or.inr (by dsimp; omega))
      rw [hcomm, ← mul_assoc, ← embedSucc_sigma (k + 2) ⟨i.val, by omega⟩, ← map_mul]
      rw [sweep_mul_sigma_lt (k + 1) ⟨i.val, by omega⟩, map_mul, embedSucc_sigma, mul_assoc]
    · have hik : i.val = k := by have := i.isLt; omega
      have hfi : (⟨i.val, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext hik
      have hfi1 : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfi, hfi1]
      change (embedSucc (k + 2) (embedSucc (k + 1) (sweep k) * sigma ⟨k, by omega⟩) *
        sigma ⟨k + 1, by omega⟩) * sigma ⟨k, by omega⟩ =
        sigma ⟨k + 1, by omega⟩ *
        (embedSucc (k + 2) (embedSucc (k + 1) (sweep k) * sigma ⟨k, by omega⟩) *
        sigma ⟨k + 1, by omega⟩)
      rw [map_mul, embedSucc_sigma]
      have hadj := braid_adj_rel (n := k + 3) (i := ⟨k, by omega⟩) (j := ⟨k + 1, by omega⟩) rfl
      have hcomm := embedSucc_embedSucc_comm_sigma_last (k + 1) (sweep k)
      calc embedSucc (k + 2) (embedSucc (k + 1) (sweep k)) * sigma ⟨k, by omega⟩ *
            sigma ⟨k + 1, by omega⟩ * sigma ⟨k, by omega⟩
          = embedSucc (k + 2) (embedSucc (k + 1) (sweep k)) *
              (sigma ⟨k, by omega⟩ * sigma ⟨k + 1, by omega⟩ * sigma ⟨k, by omega⟩) := by
            group
        _ = embedSucc (k + 2) (embedSucc (k + 1) (sweep k)) *
              (sigma ⟨k + 1, by omega⟩ * sigma ⟨k, by omega⟩ * sigma ⟨k + 1, by omega⟩) := by
            rw [hadj]
        _ = (embedSucc (k + 2) (embedSucc (k + 1) (sweep k)) * sigma ⟨k + 1, by omega⟩) *
              sigma ⟨k, by omega⟩ * sigma ⟨k + 1, by omega⟩ := by group
        _ = (sigma ⟨k + 1, by omega⟩ * embedSucc (k + 2) (embedSucc (k + 1) (sweep k))) *
              sigma ⟨k, by omega⟩ * sigma ⟨k + 1, by omega⟩ := by rw [hcomm]
        _ = sigma ⟨k + 1, by omega⟩ *
              (embedSucc (k + 2) (embedSucc (k + 1) (sweep k)) * sigma ⟨k, by omega⟩ *
              sigma ⟨k + 1, by omega⟩) := by group

/-- Conjugating `embedSucc k x` by `β_k` produces `embedShift k x`. -/
theorem sweep_mul_embedSucc (k : ℕ) (x : ArtinBraid k) :
    sweep k * embedSucc k x = embedShift k x * sweep k := by
  let conjHom : ArtinBraid k →* ArtinBraid (k + 1) :=
    (MulAut.conj (sweep k)).toMonoidHom.comp (embedSucc k)
  have h : conjHom = embedShift k :=
    hom_ext fun i => by
      simp only [conjHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        embedSucc_sigma, embedShift_sigma]
      rw [sweep_mul_sigma_lt k i, mul_inv_cancel_right]
  have hx := DFunLike.congr_fun h x
  simp only [conjHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx
  exact eq_mul_of_mul_inv_eq hx

/-- Key square identity `β_{k+1} * β_{k+1} = σ_0 * β_{k+1} * embedSucc (k + 1) β_k`. -/
theorem sweep_sq (k : ℕ) :
    sweep (k + 1) * sweep (k + 1) =
      sigma ⟨0, by omega⟩ * sweep (k + 1) * embedSucc (k + 1) (sweep k) := by
  calc sweep (k + 1) * sweep (k + 1)
      = (sigma ⟨0, by omega⟩ * embedShift (k + 1) (sweep k)) * sweep (k + 1) := by
        rw [← sweep_eq_sigma_zero_mul_embedShift k]
    _ = sigma ⟨0, by omega⟩ * (embedShift (k + 1) (sweep k) * sweep (k + 1)) := mul_assoc _ _ _
    _ = sigma ⟨0, by omega⟩ * (sweep (k + 1) * embedSucc (k + 1) (sweep k)) := by
        rw [← sweep_mul_embedSucc (k + 1) (sweep k)]
    _ = sigma ⟨0, by omega⟩ * sweep (k + 1) * embedSucc (k + 1) (sweep k) :=
        (mul_assoc _ _ _).symm

/-- The Garside half-twist `Δ_n ∈ ArtinBraid n`, defined inductively by
`Δ_0 = 1` and `Δ_{k+1} = β_k * embedSucc k Δ_k`. -/
def garsideHalfTwist : (n : ℕ) → ArtinBraid n
  | 0 => 1
  | k + 1 => sweep k * embedSucc k (garsideHalfTwist k)

/-- The Garside full twist `Δ_n² ∈ ArtinBraid n`. -/
def garsideFullTwist (n : ℕ) : ArtinBraid n :=
  garsideHalfTwist n ^ 2

@[simp]
theorem garsideHalfTwist_zero : garsideHalfTwist 0 = 1 := rfl

@[simp]
theorem garsideHalfTwist_one : garsideHalfTwist 1 = 1 := by
  simp [garsideHalfTwist]

@[simp]
theorem garsideHalfTwist_two : garsideHalfTwist 2 = sigma ⟨0, by omega⟩ := by
  simp [garsideHalfTwist]

theorem garsideHalfTwist_three :
    garsideHalfTwist 3 = sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩ := by
  simp [garsideHalfTwist, sweep]

/-- Garside's generator-reversing conjugation identity:
`Δ_n * σ_i = σ_{n - 2 - i} * Δ_n` for all `i : Fin (n - 1)`. -/
theorem garside_conj_sigma :
    ∀ (n : ℕ) (i : Fin (n - 1)),
      garsideHalfTwist n * sigma i = sigma ⟨n - 2 - i.val, by omega⟩ * garsideHalfTwist n
  | 0, i => Fin.elim0 i
  | 1, i => Fin.elim0 i
  | 2, i => by
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi
    simp [garsideHalfTwist]
  | k + 3, i => by
    by_cases hi : i.val < k + 1
    · rw [garsideHalfTwist, mul_assoc, ← embedSucc_sigma (k + 2) ⟨i.val, by omega⟩, ← map_mul]
      rw [garside_conj_sigma (k + 2) ⟨i.val, by omega⟩, map_mul, embedSucc_sigma, ← mul_assoc]
      have hsw := sweep_mul_sigma_lt (k + 2) ⟨k - i.val, by omega⟩
      have hidx1 : (⟨k + 2 - 2 - i.val, by omega⟩ : Fin (k + 2)) =
          ⟨(⟨k - i.val, by omega⟩ : Fin (k + 1)).val, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨(⟨k - i.val, by omega⟩ : Fin (k + 1)).val + 1, by omega⟩ : Fin (k + 2)) =
          ⟨k + 3 - 2 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1, hsw, hidx2, mul_assoc]
    · have hik : i.val = k + 1 := by have := i.isLt; omega
      have hfi : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hik
      subst hfi
      have hfi0 : (⟨k + 3 - 2 - (k + 1), by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfi0]
      change sweep (k + 2) * embedSucc (k + 2) (sweep (k + 1) *
          embedSucc (k + 1) (garsideHalfTwist (k + 1))) * sigma ⟨k + 1, by omega⟩ =
        sigma ⟨0, by omega⟩ * (sweep (k + 2) * embedSucc (k + 2) (sweep (k + 1) *
          embedSucc (k + 1) (garsideHalfTwist (k + 1))))
      rw [map_mul]
      have hcomm := embedSucc_embedSucc_comm_sigma_last (k + 1) (garsideHalfTwist (k + 1))
      have hsw_last : embedSucc (k + 2) (sweep (k + 1)) * sigma ⟨k + 1, by omega⟩ =
          sweep (k + 2) := rfl
      calc sweep (k + 2) * (embedSucc (k + 2) (sweep (k + 1)) *
              embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1)))) *
            sigma ⟨k + 1, by omega⟩
          = sweep (k + 2) * embedSucc (k + 2) (sweep (k + 1)) *
              (embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1))) *
              sigma ⟨k + 1, by omega⟩) := by group
        _ = sweep (k + 2) * embedSucc (k + 2) (sweep (k + 1)) *
              (sigma ⟨k + 1, by omega⟩ *
              embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1)))) := by
            rw [hcomm]
        _ = sweep (k + 2) * (embedSucc (k + 2) (sweep (k + 1)) * sigma ⟨k + 1, by omega⟩) *
              embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1))) := by group
        _ = (sweep (k + 2) * sweep (k + 2)) *
              embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1))) := by
            rw [hsw_last]
        _ = (sigma ⟨0, by omega⟩ * sweep (k + 2) * embedSucc (k + 2) (sweep (k + 1))) *
              embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1))) := by
            rw [sweep_sq (k + 1)]
        _ = sigma ⟨0, by omega⟩ * (sweep (k + 2) * (embedSucc (k + 2) (sweep (k + 1)) *
              embedSucc (k + 2) (embedSucc (k + 1) (garsideHalfTwist (k + 1))))) := by group

/-- The full twist `Δ_n²` commutes with every generator `σ_i`. -/
theorem garsideFullTwist_comm_sigma {n : ℕ} (i : Fin (n - 1)) :
    garsideHalfTwist n ^ 2 * sigma i = sigma i * garsideHalfTwist n ^ 2 := by
  rw [sq, mul_assoc, garside_conj_sigma n i, ← mul_assoc,
    garside_conj_sigma n ⟨n - 2 - i.val, by omega⟩, mul_assoc]
  have hi : (⟨n - 2 - (n - 2 - i.val), by omega⟩ : Fin (n - 1)) = i :=
    Fin.ext (by dsimp; have := i.isLt; omega)
  rw [hi]

/-- The Garside full twist `Δ_n²` belongs to the center of `ArtinBraid n` for all `n`. -/
theorem garsideFullTwist_mem_center (n : ℕ) :
    garsideHalfTwist n ^ 2 ∈ Subgroup.center (ArtinBraid n) := by
  rw [Subgroup.mem_center_iff]
  intro b
  let H : Subgroup (ArtinBraid n) :=
    { carrier := {x | x * garsideHalfTwist n ^ 2 = garsideHalfTwist n ^ 2 * x}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        calc x * y * garsideHalfTwist n ^ 2
            = x * (y * garsideHalfTwist n ^ 2) := mul_assoc _ _ _
          _ = x * (garsideHalfTwist n ^ 2 * y) := by rw [hy]
          _ = (x * garsideHalfTwist n ^ 2) * y := (mul_assoc _ _ _).symm
          _ = (garsideHalfTwist n ^ 2 * x) * y := by rw [hx]
          _ = garsideHalfTwist n ^ 2 * (x * y) := mul_assoc _ _ _
      one_mem' := by simp
      inv_mem' := fun {x} hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        have := congrArg (fun t => x⁻¹ * t * x⁻¹) hx.symm
        simpa [mul_assoc] using this }
  exact generated_by_sigma H (fun i => (garsideFullTwist_comm_sigma i).symm) b

/-- The writhe of `β_k` is `k`. -/
theorem writheInt_sweep : ∀ k : ℕ, writheInt (sweep k) = k
  | 0 => by simp [sweep]
  | k + 1 => by
    rw [sweep, writheInt_mul, writheInt_embedSucc, writheInt_sweep k, writheInt_sigma]
    omega

/-- The writhe of the Garside half-twist `Δ_n` is `n * (n - 1) / 2`. -/
theorem writheInt_garsideHalfTwist :
    ∀ n : ℕ, writheInt (garsideHalfTwist n) = ((n * (n - 1) / 2 : ℕ) : ℤ)
  | 0 => by simp
  | k + 1 => by
    rw [garsideHalfTwist, writheInt_mul, writheInt_sweep, writheInt_embedSucc,
      writheInt_garsideHalfTwist k]
    have hnat : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
      cases k with
      | zero => simp
      | succ m =>
        have hmul : (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
        rw [Nat.add_sub_cancel, hmul, Nat.mul_add_div (by omega : 0 < 2)]
    have : ((k : ℤ) + ((k * (k - 1) / 2 : ℕ) : ℤ)) = (((k + 1) * k / 2 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    simpa using this

/-- The writhe of `Δ_n` in `Multiplicative ℤ`. -/
theorem writhe_garsideHalfTwist (n : ℕ) :
    writhe n (garsideHalfTwist n) = Multiplicative.ofAdd ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have := writheInt_garsideHalfTwist n
  unfold writheInt at this
  exact (Equiv.eq_symm_apply Multiplicative.toAdd).mp this

private theorem braidToPerm_embedSucc (k : ℕ) (x : ArtinBraid k) :
    ∀ j : Fin (k + 1),
      braidToPerm (k + 1) (embedSucc k x) j =
        if hj : j.val < k then ⟨(braidToPerm k x ⟨j.val, hj⟩).val, by omega⟩ else j := by
  let H : Subgroup (ArtinBraid k) :=
    { carrier := {x | ∀ j : Fin (k + 1),
        braidToPerm (k + 1) (embedSucc k x) j =
          if hj : j.val < k then ⟨(braidToPerm k x ⟨j.val, hj⟩).val, by omega⟩ else j}
      mul_mem' := fun {a b} ha hb j => by
        simp only [map_mul, Equiv.Perm.mul_apply, hb j]
        split_ifs with hj
        · have h1 := ha ⟨(braidToPerm k b ⟨j.val, hj⟩).val, by omega⟩
          simp only [(braidToPerm k b ⟨j.val, hj⟩).isLt, ↓reduceDIte] at h1
          exact h1
        · exact (ha j).trans (by simp [hj])
      one_mem' := fun j => by simp
      inv_mem' := fun {a} ha j => by
        have h1 : braidToPerm (k + 1) (embedSucc k a)
            (if hj : j.val < k then
              ⟨(braidToPerm k a⁻¹ ⟨j.val, hj⟩).val, by omega⟩ else j) = j := by
          split_ifs with hj
          · rw [ha]
            simp
          · rw [ha]
            simp [hj]
        have h2 := congrArg (braidToPerm (k + 1) (embedSucc k a⁻¹)) h1
        simpa [← map_mul] using h2.symm }
  exact generated_by_sigma H (fun i j => by
    apply Fin.ext
    simp only [embedSucc_sigma, braidToPerm_sigma, swapGen]
    have hi := i.isLt
    by_cases h1 : j.val = i.val
    · have hilt : i.val < k := by omega
      have hjeq : j = ⟨i.val, by omega⟩ := Fin.ext h1
      simp only [hjeq, Equiv.swap_apply_left, hilt, ↓reduceDIte]
    · by_cases h2 : j.val = i.val + 1
      · have hilt : i.val + 1 < k := by omega
        have hjeq : j = ⟨i.val + 1, by omega⟩ := Fin.ext h2
        simp only [hjeq, Equiv.swap_apply_right, hilt, ↓reduceDIte]
      · have hne0 : j ≠ ⟨i.val, by omega⟩ := fun h => h1 (congrArg Fin.val h)
        have hne1 : j ≠ ⟨i.val + 1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        split_ifs with hjlt
        · have hne0' : (⟨j.val, hjlt⟩ : Fin k) ≠ ⟨i.val, by omega⟩ :=
            fun h => h1 (congrArg Fin.val h)
          have hne1' : (⟨j.val, hjlt⟩ : Fin k) ≠ ⟨i.val + 1, by omega⟩ :=
            fun h => h2 (congrArg Fin.val h)
          simp only [Equiv.swap_apply_of_ne_of_ne hne0' hne1']
        · rfl) x

private theorem braidToPerm_sweep_val :
    ∀ (k : ℕ) (j : Fin (k + 1)),
      (braidToPerm (k + 1) (sweep k) j).val = if j.val < k then j.val + 1 else 0
  | 0, j => by
    simp [sweep]
  | k + 1, j => by
    rw [sweep, map_mul, Equiv.Perm.mul_apply, braidToPerm_sigma, swapGen,
      braidToPerm_embedSucc (k + 1) (sweep k)]
    by_cases hjk : j.val = k
    · have hjeq : j = ⟨k, by omega⟩ := Fin.ext hjk
      rw [hjeq, Equiv.swap_apply_left]
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      have : k < k + 1 := Nat.lt_succ_self k
      simp [this]
    · by_cases hjk1 : j.val = k + 1
      · have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext hjk1
        rw [hjeq, Equiv.swap_apply_right]
        have hlt : k < k + 1 := Nat.lt_succ_self k
        simp only [hlt, ↓reduceDIte]
        rw [braidToPerm_sweep_val k ⟨k, hlt⟩]
        simp
      · have hne0 : j ≠ ⟨k, by omega⟩ := fun h => hjk (congrArg Fin.val h)
        have hne1 : j ≠ ⟨k + 1, by omega⟩ := fun h => hjk1 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        have hjlt : j.val < k := by have := j.isLt; omega
        have hjlt' : j.val < k + 1 := by omega
        simp only [hjlt', ↓reduceDIte]
        rw [braidToPerm_sweep_val k ⟨j.val, hjlt'⟩]
        simp [hjlt]

/-- The Garside half-twist `Δ_n` maps under `braidToPerm n` to the order-reversing permutation
`j ↦ n - 1 - j`. -/
theorem braidToPerm_garsideHalfTwist :
    ∀ (n : ℕ) (j : Fin n),
      braidToPerm n (garsideHalfTwist n) j = ⟨n - 1 - j.val, by omega⟩
  | 0, j => Fin.elim0 j
  | k + 1, j => by
    apply Fin.ext
    rw [garsideHalfTwist, map_mul, Equiv.Perm.mul_apply, braidToPerm_sweep_val,
      braidToPerm_embedSucc]
    by_cases hj : j.val < k
    · simp only [hj, ↓reduceDIte]
      have hih := congrArg Fin.val (braidToPerm_garsideHalfTwist k ⟨j.val, hj⟩)
      dsimp only at hih ⊢
      rw [hih]
      have hlt : k - 1 - j.val < k := by omega
      simp [hlt]
      omega
    · simp only [hj, ↓reduceDIte]
      have hj' : j.val = k := by have := j.isLt; omega
      simp [hj']

/-! #### Reversal automorphism and Coxeter power identity `(β_{n-1})^n = Δ_n²` -/

/-- The generator-reversing automorphism `σ_i ↦ σ_{n - 2 - i}` of `ArtinBraid n`. -/
def revAut (n : ℕ) : ArtinBraid n →* ArtinBraid n :=
  lift (fun i => sigma ⟨n - 2 - i.val, by omega⟩)
    (fun i j hij => braid_comm_far (Or.inr (by dsimp; omega)))
    (fun i j hij => (braid_adj_rel (by dsimp; omega)).symm)

@[simp]
theorem revAut_sigma (n : ℕ) (i : Fin (n - 1)) :
    revAut n (sigma i) = sigma ⟨n - 2 - i.val, by omega⟩ :=
  lift_sigma _ _ _ i

/-- Conjugating any braid `x` by `Δ_n` applies `revAut n`. -/
theorem garside_conj_elem (n : ℕ) (x : ArtinBraid n) :
    garsideHalfTwist n * x = revAut n x * garsideHalfTwist n := by
  let conjHom : ArtinBraid n →* ArtinBraid n :=
    (MulAut.conj (garsideHalfTwist n)).toMonoidHom
  have h : conjHom = revAut n :=
    hom_ext fun i => by
      simp only [conjHom, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, revAut_sigma]
      rw [garside_conj_sigma n i, mul_inv_cancel_right]
  have hx := DFunLike.congr_fun h x
  simp only [conjHom, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx
  exact eq_mul_of_mul_inv_eq hx

theorem revAut_comp_embedSucc (k : ℕ) :
    (revAut (k + 2)).comp (embedSucc (k + 1)) = (embedShift (k + 1)).comp (revAut (k + 1)) :=
  hom_ext fun i => by
    simp only [MonoidHom.comp_apply, embedSucc_sigma, revAut_sigma, embedShift_sigma]
    congr 1
    exact Fin.ext (by dsimp; omega)

theorem revAut_sweep : ∀ k : ℕ, revAut (k + 1) (sweep k) = revSweep k
  | 0 => by simp [sweep, revSweep]
  | k + 1 => by
    rw [sweep, map_mul, revAut_sigma]
    have hcomp := DFunLike.congr_fun (revAut_comp_embedSucc k) (sweep k)
    simp only [MonoidHom.comp_apply] at hcomp
    rw [hcomp, revAut_sweep k, revSweep]
    congr 2
    exact Fin.ext (by dsimp; omega)

theorem garside_mul_sweep (k : ℕ) :
    garsideHalfTwist (k + 1) * sweep k = revSweep k * garsideHalfTwist (k + 1) := by
  rw [garside_conj_elem, revAut_sweep]

private theorem embedLe_comp_embedShift {m r : ℕ} (h : m + 2 ≤ r + 2) :
    (embedLe h).comp (embedShift (m + 1)) =
      (embedShift (r + 1)).comp (embedLe (by omega : m + 1 ≤ r + 1)) :=
  hom_ext fun i => by simp

private theorem sweep_pow_step (r : ℕ) :
    ∀ m : ℕ, (hm : m ≤ r + 1) →
      sweep (r + 1) ^ (m + 1) =
        embedLe (by omega : m + 1 ≤ r + 2) (revSweep m) * sweep (r + 1) *
          embedSucc (r + 1) (sweep r) ^ m
  | 0, _ => by simp [revSweep]
  | m + 1, hm => by
    have ih := sweep_pow_step r m (by omega)
    rw [pow_succ', ih]
    have hle : embedLe (by omega : m + 1 ≤ r + 2) (revSweep m) =
        embedSucc (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m)) := by
      have h3 : (embedSucc (r + 1)).comp (embedLe (by omega : m + 1 ≤ r + 1)) =
          embedLe (by omega : m + 1 ≤ r + 2) :=
        hom_ext fun i => by simp
      exact (DFunLike.congr_fun h3 (revSweep m)).symm
    have hshift :
        embedShift (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m)) *
          sigma ⟨0, by omega⟩ =
        embedLe (by omega : m + 2 ≤ r + 2) (revSweep (m + 1)) := by
      rw [revSweep, map_mul, embedLe_sigma]
      have hcomp := DFunLike.congr_fun (embedLe_comp_embedShift (by omega : m + 2 ≤ r + 2))
        (revSweep m)
      simp only [MonoidHom.comp_apply] at hcomp
      rw [hcomp]
    calc sweep (r + 1) * (embedLe (by omega : m + 1 ≤ r + 2) (revSweep m) * sweep (r + 1) *
            embedSucc (r + 1) (sweep r) ^ m)
        = (sweep (r + 1) * embedSucc (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m))) *
            sweep (r + 1) * embedSucc (r + 1) (sweep r) ^ m := by
          rw [hle]; group
      _ = (embedShift (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m)) *
            sweep (r + 1)) * sweep (r + 1) * embedSucc (r + 1) (sweep r) ^ m := by
          rw [sweep_mul_embedSucc]
      _ = embedShift (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m)) *
            (sweep (r + 1) * sweep (r + 1)) * embedSucc (r + 1) (sweep r) ^ m := by group
      _ = embedShift (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m)) *
            (sigma ⟨0, by omega⟩ * sweep (r + 1) * embedSucc (r + 1) (sweep r)) *
            embedSucc (r + 1) (sweep r) ^ m := by
          rw [sweep_sq r]
      _ = (embedShift (r + 1) (embedLe (by omega : m + 1 ≤ r + 1) (revSweep m)) *
            sigma ⟨0, by omega⟩) * sweep (r + 1) *
            (embedSucc (r + 1) (sweep r) * embedSucc (r + 1) (sweep r) ^ m) := by group
      _ = embedLe (by omega : m + 2 ≤ r + 2) (revSweep (m + 1)) * sweep (r + 1) *
            embedSucc (r + 1) (sweep r) ^ (m + 1) := by
          rw [hshift, pow_succ']

/-- The Coxeter power identity: `(σ_0 * σ_1 * ⋯ * σ_{k-1})^{k+1} = Δ_{k+1}²` for all `k`. -/
theorem sweep_pow_eq_garsideFullTwist :
    ∀ k : ℕ, sweep k ^ (k + 1) = garsideHalfTwist (k + 1) ^ 2
  | 0 => by simp [sweep, garsideHalfTwist]
  | r + 1 => by
    have hstep := sweep_pow_step r (r + 1) (le_refl (r + 1))
    rw [embedLe_refl, MonoidHom.id_apply] at hstep
    rw [hstep, ← map_pow, sweep_pow_eq_garsideFullTwist r, sq, map_mul]
    calc revSweep (r + 1) * sweep (r + 1) *
          (embedSucc (r + 1) (garsideHalfTwist (r + 1)) *
           embedSucc (r + 1) (garsideHalfTwist (r + 1)))
        = (revSweep (r + 1) * (sweep (r + 1) * embedSucc (r + 1) (garsideHalfTwist (r + 1)))) *
          embedSucc (r + 1) (garsideHalfTwist (r + 1)) := by group
      _ = (revSweep (r + 1) * garsideHalfTwist (r + 2)) *
          embedSucc (r + 1) (garsideHalfTwist (r + 1)) := rfl
      _ = (garsideHalfTwist (r + 2) * sweep (r + 1)) *
          embedSucc (r + 1) (garsideHalfTwist (r + 1)) := by
          rw [garside_mul_sweep (r + 1)]
      _ = garsideHalfTwist (r + 2) *
          (sweep (r + 1) * embedSucc (r + 1) (garsideHalfTwist (r + 1))) := mul_assoc _ _ _
      _ = garsideHalfTwist (r + 2) ^ 2 := by rw [sq]; rfl


end ExoticS4.ArtinBraidBurau
