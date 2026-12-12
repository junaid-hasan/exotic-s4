/-
Fundamental theorem of `sl₂`-invariant theory, noncrossing matching basis, `sl₂`-equivariant
bending isomorphism, Temperley–Lieb Schur–Weyl duality, and Kauffman loop-counting inner product
(Paper X §4, §7.2).
-/
module

public import ExoticS4.Lib.Interfaces.Gl2Disk
public import ExoticS4.Lib.Algebra.ClebschGordanSL2
public import ExoticS4.Lib.Algebra.TemperleyLiebAction
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Logic.Relation

/-!
# Noncrossing matchings and Catalan enumeration

Given the standard two-dimensional representation, compare its usual Lie algebra
operators, define noncrossing matchings, and count them by Catalan numbers.
Later modules construct the invariant matching tensors and prove Schur–Weyl duality.
The algebraic calculations are relevant to X 1748–1768.
-/

@[expose] public noncomputable section

open Finset ExoticS4.ClebschGordanSL2 ExoticS4.TemperleyLiebAction

namespace ExoticS4.SchurWeylSL2

/-! ### Section 1: Compatibility of `sl₂`-Operators, Invariants, and Commutant Subalgebra -/

section Compatibility

variable (k : Type*) [CommRing k]

/-- `ClebschGordanSL2.opE` agrees identically with `TemperleyLiebAction.sl2EOp`. -/
theorem opE_eq_sl2EOp (n : ℕ) : opE k n = sl2EOp k n := by
  apply end_ext
  intro f u
  rw [opE_apply]
  simp only [sl2EOp, lieMatOp, LinearMap.sum_apply, Finset.sum_apply, factorMatOp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases hu : u i <;> simp

/-- `ClebschGordanSL2.opF` agrees identically with `TemperleyLiebAction.sl2FOp`. -/
theorem opF_eq_sl2FOp (n : ℕ) : opF k n = sl2FOp k n := by
  apply end_ext
  intro f u
  rw [opF_apply]
  simp only [sl2FOp, lieMatOp, LinearMap.sum_apply, Finset.sum_apply, factorMatOp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases hu : u i <;> simp

/-- `ClebschGordanSL2.opH` agrees identically with `TemperleyLiebAction.sl2HOp`. -/
theorem opH_eq_sl2HOp (n : ℕ) : opH k n = sl2HOp k n := by
  apply end_ext
  intro f u
  simp only [opH, sl2HOp, lieMatOp, LinearMap.sum_apply, Finset.sum_apply, siteH,
    LinearMap.coe_mk, AddHom.coe_mk, factorMatOp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases hu : u i
  · have hupd : Function.update u i false = u := Function.update_eq_self_iff.mpr hu.symm
    simp [hupd]
  · have hupd : Function.update u i true = u := Function.update_eq_self_iff.mpr hu.symm
    simp [hupd]

/-- The `sl₂`-invariant subspace `ker opE ⊓ ker opF ⊓ ker opH` inside `TensorPower k n`. -/
def sl2Invariants (n : ℕ) : Submodule k (TensorPower k n) :=
  LinearMap.ker (opE k n) ⊓ LinearMap.ker (opF k n) ⊓ LinearMap.ker (opH k n)

theorem mem_sl2Invariants {n : ℕ} {f : TensorPower k n} :
    f ∈ sl2Invariants k n ↔ opE k n f = 0 ∧ opF k n f = 0 ∧ opH k n f = 0 := by
  simp only [sl2Invariants, Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

/-- The `sl₂`-commutant subalgebra of `End_k(V^{⊗ n})`, consisting of endomorphisms commuting
with `opE`, `opF`, and `opH`. -/
def sl2EndSubalgebra (n : ℕ) : Subalgebra k (Module.End k (TensorPower k n)) where
  carrier := {T | T * opE k n = opE k n * T ∧
                  T * opF k n = opF k n * T ∧
                  T * opH k n = opH k n * T}
  mul_mem' {S T} hS hT := by
    rcases hS with ⟨hSE, hSF, hSH⟩
    rcases hT with ⟨hTE, hTF, hTH⟩
    exact ⟨by rw [mul_assoc, hTE, ← mul_assoc, hSE, mul_assoc],
           by rw [mul_assoc, hTF, ← mul_assoc, hSF, mul_assoc],
           by rw [mul_assoc, hTH, ← mul_assoc, hSH, mul_assoc]⟩
  one_mem' := by simp
  add_mem' {S T} hS hT := by
    rcases hS with ⟨hSE, hSF, hSH⟩
    rcases hT with ⟨hTE, hTF, hTH⟩
    exact ⟨by rw [add_mul, mul_add, hSE, hTE],
           by rw [add_mul, mul_add, hSF, hTF],
           by rw [add_mul, mul_add, hSH, hTH]⟩
  zero_mem' := by simp
  algebraMap_mem' r := by
    simp [Algebra.algebraMap_eq_smul_one]

theorem mem_sl2EndSubalgebra {n : ℕ} {T : Module.End k (TensorPower k n)} :
    T ∈ sl2EndSubalgebra k n ↔
      T * opE k n = opE k n * T ∧ T * opF k n = opF k n * T ∧ T * opH k n = opH k n * T :=
  Iff.rfl

/-- Every Temperley–Lieb operator commutes with the `sl₂`-action:
`tlSubalgebra k n ≤ sl2EndSubalgebra k n`. -/
theorem tlSubalgebra_le_sl2EndSubalgebra (n : ℕ) :
    tlSubalgebra k n ≤ sl2EndSubalgebra k n := by
  rw [tlSubalgebra, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  change cupCapOp k n i ∈ sl2EndSubalgebra k n
  rw [mem_sl2EndSubalgebra, opE_eq_sl2EOp, opF_eq_sl2FOp, opH_eq_sl2HOp]
  exact ⟨cupCapOp_comm_sl2E k n i, cupCapOp_comm_sl2F k n i, cupCapOp_comm_sl2H k n i⟩

end Compatibility

/-! ### Section 2: Noncrossing Matchings, Parity, Leading Words, and Catalan Enumeration -/

section NoncrossingMatchings

/-- The disk's crossingless matchings, reused for the invariant tensors
(F l.1201–1206, X l.1761–1768). -/
abbrev NoncrossingMatching (m : ℕ) := ExoticS4.Matching m

namespace NoncrossingMatching

/-- The endpoint paired by the disk matching involution (F l.1201–1206). -/
abbrev partner {m : ℕ} (M : NoncrossingMatching m) : Fin (2 * m) → Fin (2 * m) := M.σ

theorem involutive {m : ℕ} (M : NoncrossingMatching m) : Function.Involutive M.partner := M.invol

theorem no_fixed {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    M.partner i ≠ i := M.noFix i

@[ext] theorem ext {m : ℕ} {M N : NoncrossingMatching m}
    (h : M.partner = N.partner) : M = N := by
  cases M
  cases N
  congr 1
  exact Equiv.ext (congrFun h)

/-- Given a fixed-point-free involution satisfying the noncrossing condition,
construct the disk matching (F l.1201–1206). -/
abbrev ofPartner {m : ℕ} (p : Fin (2 * m) → Fin (2 * m))
    (hi : ∀ i, p (p i) = i) (hn : ∀ i, p i ≠ i)
    (hc : ∀ a b, a < b → b < p a → a < p b ∧ p b < p a) : NoncrossingMatching m :=
  ⟨Function.Involutive.toPerm p hi, hi, hn, hc⟩

@[simp] theorem partner_ofPartner {m : ℕ} (p : Fin (2 * m) → Fin (2 * m))
    (hi : ∀ i, p (p i) = i) (hn : ∀ i, p i ≠ i)
    (hc : ∀ a b, a < b → b < p a → a < p b ∧ p b < p a) :
    (ofPartner p hi hn hc).partner = p := rfl

/-- Given an arc and an endpoint inside it, the paired endpoint is also inside
(F l.1201–1206). -/
theorem partner_noncrossing {m : ℕ} (M : NoncrossingMatching m)
    (a b : Fin (2 * m)) (hab : a < b) (hba : b < M.partner a) :
    a < M.partner b ∧ M.partner b < M.partner a := M.noncrossing a b hab hba

@[simp]
theorem partner_partner {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    M.partner (M.partner i) = i :=
  M.involutive i

theorem partner_injective {m : ℕ} (M : NoncrossingMatching m) :
    Function.Injective M.partner :=
  M.involutive.injective

/-- The canonical bijection `Equiv.Perm (Fin (2 * m))` associated to `M.partner`. -/
def partnerEquiv {m : ℕ} (M : NoncrossingMatching m) : Equiv.Perm (Fin (2 * m)) :=
  M.involutive.toPerm

@[simp]
theorem partnerEquiv_apply {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    M.partnerEquiv i = M.partner i := rfl

@[simp]
theorem partnerEquiv_symm {m : ℕ} (M : NoncrossingMatching m) :
    M.partnerEquiv.symm = M.partnerEquiv := rfl

instance instDecidableEq (m : ℕ) : DecidableEq (NoncrossingMatching m) := fun M₁ M₂ =>
  decidable_of_iff (M₁.partner = M₂.partner)
    ⟨fun h => NoncrossingMatching.ext h, fun h => congrArg NoncrossingMatching.partner h⟩

/-- Embedding of `NoncrossingMatching m` into functions `Fin (2 * m) → Fin (2 * m)`. -/
def toSubtype (m : ℕ) :
    NoncrossingMatching m ≃
      {f : Fin (2 * m) → Fin (2 * m) //
        Function.Involutive f ∧ (∀ i, f i ≠ i) ∧
        (∀ a b, a < b → b < f a → a < f b ∧ f b < f a)} where
  toFun M := ⟨M.partner, M.involutive, M.no_fixed, M.partner_noncrossing⟩
  invFun f := ofPartner f.val f.property.1 f.property.2.1 f.property.2.2
  left_inv _ := ext rfl
  right_inv _ := rfl

instance instFintype (m : ℕ) : Fintype (NoncrossingMatching m) := by
  classical
  exact Fintype.ofEquiv _ (toSubtype m).symm

/-- The canonical nested ("rainbow" / identity tangle) matching pairing `i` with `2 * m - 1 - i`. -/
def idMatching (m : ℕ) : NoncrossingMatching m :=
  ofPartner
    (fun i => ⟨2 * m - 1 - i.val, by omega⟩
    )
    (fun i => by ext; dsimp; omega
    )
    (fun i h => by have := congrArg Fin.val h; dsimp at this; omega
    )
    (fun a b hab hba => by
      have h1 : a.val < b.val := hab
      have h2 : b.val < 2 * m - 1 - a.val := hba
      exact ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩
    )

instance instNonempty (m : ℕ) : Nonempty (NoncrossingMatching m) := ⟨idMatching m⟩

instance instUniqueZero : Unique (NoncrossingMatching 0) where
  default := idMatching 0
  uniq M := by ext i; exact Fin.elim0 i

/-- Any finset of `Fin N` admitting a fixed-point-free involution has even cardinality. -/
private theorem even_card_of_invol {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Fin N)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hnf : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  let Slo := S.filter fun x => x < f x
  let Shi := S.filter fun x => f x < x
  have hdisj : Disjoint Slo Shi := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact lt_asymm h1 h2
  have hunion : Slo ∪ Shi = S := by
    ext x
    simp only [Slo, Shi, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_trichotomy x (f x) with hlt | heq | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact absurd heq.symm (hnf x hx)
      · exact Or.inr ⟨hx, hgt⟩
  have hcard_eq : Slo.card = Shi.card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      simp only [Slo, Shi, mem_filter] at hx ⊢
      exact ⟨hmem x hx.1, by rw [hinv x hx.1]; exact hx.2⟩
    · intro x hx y hy hxy
      have hxS : x ∈ S := (mem_filter.mp hx).1
      have hyS : y ∈ S := (mem_filter.mp hy).1
      rw [← hinv x hxS, ← hinv y hyS, hxy]
    · intro y hy
      simp only [Slo, Shi, mem_filter] at hy ⊢
      exact ⟨f y, ⟨hmem y hy.1, by rw [hinv y hy.1]; exact hy.2⟩, hinv y hy.1⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
  exact ⟨Shi.card, rfl⟩

/-- Every arc of a noncrossing matching connects an even index to an odd index. -/
theorem partner_parity {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    (M.partner i).val % 2 ≠ i.val % 2 := by
  suffices hlt : ∀ a : Fin (2 * m), a < M.partner a → (M.partner a).val % 2 ≠ a.val % 2 by
    rcases lt_trichotomy i (M.partner i) with h1 | h2 | h3
    · exact hlt i h1
    · exact absurd h2.symm (M.no_fixed i)
    · have h := hlt (M.partner i) (by rwa [M.partner_partner])
      rw [M.partner_partner] at h
      exact h.symm
  intro a ha
  let S : Finset (Fin (2 * m)) := univ.filter fun x => a < x ∧ x < M.partner a
  have heven : Even S.card := by
    refine even_card_of_invol S M.partner ?_ (fun x _ => M.partner_partner x)
      (fun x _ => M.no_fixed x)
    intro x hx
    simp only [S, mem_filter, mem_univ, true_and] at hx ⊢
    exact M.partner_noncrossing a x hx.1 hx.2
  have hcard : S.card = (M.partner a).val - a.val - 1 := by
    have hbij : S.card = (Finset.Ioo a.val (M.partner a).val).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        simp only [S, mem_filter, mem_univ, true_and] at hx
        exact Finset.mem_Ioo.mpr ⟨hx.1, hx.2⟩
      · intro x _ y _ hxy; exact Fin.ext hxy
      · intro k hk
        rw [Finset.mem_Ioo] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp only [S, mem_filter, mem_univ, true_and]
        exact ⟨hk.1, hk.2⟩
    rw [hbij, Nat.card_Ioo]
  rw [hcard] at heven
  rcases heven with ⟨r, hr⟩
  have hlt_val : a.val < (M.partner a).val := ha
  omega

/-- The `i`-th even vertex `2 * i` in `Fin (2 * m)`. -/
def evenIdx {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val, by omega⟩

@[simp]
theorem evenIdx_val {m : ℕ} (i : Fin m) : (evenIdx i).val = 2 * i.val := rfl

theorem evenIdx_injective (m : ℕ) : Function.Injective (evenIdx (m := m)) := by
  intro i j hij
  have := congrArg Fin.val hij
  exact Fin.ext (by simp at this; omega)

theorem partner_evenIdx_mod_two {m : ℕ} (M : NoncrossingMatching m) (i : Fin m) :
    (M.partner (evenIdx i)).val % 2 = 1 := by
  have h := M.partner_parity (evenIdx i)
  have he : (evenIdx i).val % 2 = 0 := by simp [evenIdx]
  omega

theorem evenIdx_ne_partner_evenIdx {m : ℕ} (M : NoncrossingMatching m) (i j : Fin m) :
    evenIdx i ≠ M.partner (evenIdx j) := by
  intro h
  have h1 := M.partner_evenIdx_mod_two j
  have h2 : (evenIdx i).val % 2 = 0 := by simp [evenIdx]
  rw [← h] at h1
  omega

/-- Bijection `Fin m ⊕ Fin m ≃ Fin (2 * m)` pairing `Sum.inl i ↦ 2 * i` and
`Sum.inr i ↦ M.partner (2 * i)`. -/
def arcSplitEquiv {m : ℕ} (M : NoncrossingMatching m) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun s := match s with
    | Sum.inl i => evenIdx i
    | Sum.inr i => M.partner (evenIdx i)
  invFun j :=
    if h : j.val % 2 = 0 then
      Sum.inl ⟨j.val / 2, by omega⟩
    else
      Sum.inr ⟨(M.partner j).val / 2, by omega⟩
  left_inv s := by
    cases s with
    | inl i =>
      simp [evenIdx]
    | inr i =>
      have ho : (M.partner (evenIdx i)).val % 2 ≠ 0 := by
        have := M.partner_evenIdx_mod_two i; omega
      simp only [ho, ↓reduceDIte, M.partner_partner, evenIdx_val]
      congr 1; ext; dsimp; omega
  right_inv j := by
    by_cases h : j.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      exact Fin.ext (by simp [evenIdx]; omega)
    · simp only [h, ↓reduceDIte]
      have hp : (M.partner j).val % 2 = 0 := by
        have := M.partner_parity j; omega
      have heq : evenIdx (⟨(M.partner j).val / 2, by omega⟩ : Fin m) = M.partner j :=
        Fin.ext (by simp [evenIdx]; omega)
      rw [heq, M.partner_partner]

/-! #### Catalan Decomposition of `NoncrossingMatching (m + 1)` -/

/-- Index `i : Fin (m + 1)` determined by `M.partner 0 = 2 * i + 1`. -/
def zeroPartnerHalf {m : ℕ} (M : NoncrossingMatching (m + 1)) : Fin (m + 1) :=
  ⟨(M.partner 0).val / 2, by omega⟩

theorem partner_zero_val {m : ℕ} (M : NoncrossingMatching (m + 1)) :
    (M.partner 0).val = 2 * (M.zeroPartnerHalf).val + 1 := by
  have h := M.partner_parity 0
  have h0 : (0 : Fin (2 * (m + 1))).val % 2 = 0 := by simp
  dsimp [zeroPartnerHalf]
  omega

/-- Left sub-matching inside `(0, M.partner 0)`. -/
def leftSub {m : ℕ} (M : NoncrossingMatching (m + 1)) :
    NoncrossingMatching (M.zeroPartnerHalf).val :=
  ofPartner
    (fun x =>
      have hp := M.partner_zero_val
      have hx1 : (0 : Fin (2 * (m + 1))) < ⟨x.val + 1, by omega⟩ :=
        Fin.lt_def.mpr (by simp)
      have hx2 : (⟨x.val + 1, by omega⟩ : Fin (2 * (m + 1))) < M.partner 0 :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hnc := M.partner_noncrossing 0 ⟨x.val + 1, by omega⟩ hx1 hx2
      ⟨(M.partner ⟨x.val + 1, by omega⟩).val - 1, by
        have hlt : (M.partner ⟨x.val + 1, by omega⟩).val < (M.partner 0).val := hnc.2
        omega⟩
    )
    (fun x => by
      have hp := M.partner_zero_val
      have hx1 : (0 : Fin (2 * (m + 1))) < ⟨x.val + 1, by omega⟩ :=
        Fin.lt_def.mpr (by simp)
      have hx2 : (⟨x.val + 1, by omega⟩ : Fin (2 * (m + 1))) < M.partner 0 :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hnc := M.partner_noncrossing 0 ⟨x.val + 1, by omega⟩ hx1 hx2
      have hpos : 0 < (M.partner ⟨x.val + 1, by omega⟩).val := hnc.1
      have heq : (⟨(M.partner ⟨x.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin (2 * (m + 1))) =
          M.partner ⟨x.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      ext
      dsimp only
      rw [heq, M.partner_partner]
      rfl
    )
    (fun x h => by
      have hp := M.partner_zero_val
      have hx1 : (0 : Fin (2 * (m + 1))) < ⟨x.val + 1, by omega⟩ :=
        Fin.lt_def.mpr (by simp)
      have hx2 : (⟨x.val + 1, by omega⟩ : Fin (2 * (m + 1))) < M.partner 0 :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hpos : 0 < (M.partner ⟨x.val + 1, by omega⟩).val :=
        (M.partner_noncrossing 0 ⟨x.val + 1, by omega⟩ hx1 hx2).1
      have hv : (M.partner ⟨x.val + 1, by omega⟩).val - 1 = x.val := congrArg Fin.val h
      exact M.no_fixed ⟨x.val + 1, by omega⟩ (Fin.ext (by dsimp; omega))
    )
    (fun a b hab hba => by
      have hp := M.partner_zero_val
      have ha1 : (0 : Fin (2 * (m + 1))) < ⟨a.val + 1, by omega⟩ :=
        Fin.lt_def.mpr (by simp)
      have ha2 : (⟨a.val + 1, by omega⟩ : Fin (2 * (m + 1))) < M.partner 0 :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hpa_pos : 0 < (M.partner ⟨a.val + 1, by omega⟩).val :=
        (M.partner_noncrossing 0 ⟨a.val + 1, by omega⟩ ha1 ha2).1
      have hb1 : (0 : Fin (2 * (m + 1))) < ⟨b.val + 1, by omega⟩ :=
        Fin.lt_def.mpr (by simp)
      have hb2 : (⟨b.val + 1, by omega⟩ : Fin (2 * (m + 1))) < M.partner 0 :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hpb_pos : 0 < (M.partner ⟨b.val + 1, by omega⟩).val :=
        (M.partner_noncrossing 0 ⟨b.val + 1, by omega⟩ hb1 hb2).1
      have hba' : b.val < (M.partner ⟨a.val + 1, by omega⟩).val - 1 := hba
      have hnc := M.partner_noncrossing ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
      have h1 : a.val + 1 < (M.partner ⟨b.val + 1, by omega⟩).val := hnc.1
      have h2 : (M.partner ⟨b.val + 1, by omega⟩).val < (M.partner ⟨a.val + 1, by omega⟩).val := hnc.2
      exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
    )

/-- Helper: vertices strictly above `M.partner 0` have partners strictly above `M.partner 0`. -/
theorem partner_gt_partner_zero {m : ℕ} (M : NoncrossingMatching (m + 1))
    {y : Fin (2 * (m + 1))} (hy : M.partner 0 < y) : M.partner 0 < M.partner y := by
  rcases lt_trichotomy (M.partner y) (M.partner 0) with hlt | heq | hgt
  · by_cases h0 : M.partner y = 0
    · have : y = M.partner 0 := by rw [← M.partner_partner y, h0]
      exact absurd this (ne_of_gt hy)
    · have h0lt : (0 : Fin (2 * (m + 1))) < M.partner y :=
        Fin.pos_of_ne_zero h0
      have hnc := M.partner_noncrossing 0 (M.partner y) h0lt hlt
      rw [M.partner_partner] at hnc
      exact absurd hnc.2 (not_lt.mpr (le_of_lt hy))
  · have : y = 0 := by rw [← M.partner_partner y, heq, M.partner_partner]
    have hpos : (0 : Fin (2 * (m + 1))) < M.partner 0 :=
      Fin.pos_of_ne_zero (M.no_fixed 0)
    exact absurd (this ▸ hy) (lt_asymm hpos)
  · exact hgt

/-- Right sub-matching above `M.partner 0`. -/
def rightSub {m : ℕ} (M : NoncrossingMatching (m + 1)) :
    NoncrossingMatching (m - (M.zeroPartnerHalf).val) :=
  ofPartner
    (fun y =>
      have hp := M.partner_zero_val
      have hy : M.partner 0 < ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hpy : (M.partner 0).val <
          (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩).val :=
        M.partner_gt_partner_zero hy
      ⟨(M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩).val -
        (2 * (M.zeroPartnerHalf).val + 2), by omega⟩
    )
    (fun y => by
      have hp := M.partner_zero_val
      have hy : M.partner 0 < ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hpy : (M.partner 0).val <
          (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩).val :=
        M.partner_gt_partner_zero hy
      have heq : (⟨2 * (M.zeroPartnerHalf).val + 2 +
          ((M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩).val -
            (2 * (M.zeroPartnerHalf).val + 2)), by omega⟩ : Fin (2 * (m + 1))) =
          M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      ext
      dsimp only
      rw [heq, M.partner_partner]
      dsimp
      omega
    )
    (fun y h => by
      have hp := M.partner_zero_val
      have hy : M.partner 0 < ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hpy : (M.partner 0).val <
          (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩).val :=
        M.partner_gt_partner_zero hy
      have hv : (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩).val -
          (2 * (M.zeroPartnerHalf).val + 2) = y.val := congrArg Fin.val h
      exact M.no_fixed ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩
        (Fin.ext (by dsimp; omega))
    )
    (fun a b hab hba => by
      have hp := M.partner_zero_val
      have ha : M.partner 0 < ⟨2 * (M.zeroPartnerHalf).val + 2 + a.val, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hb : M.partner 0 < ⟨2 * (M.zeroPartnerHalf).val + 2 + b.val, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hpa : (M.partner 0).val <
          (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + a.val, by omega⟩).val :=
        M.partner_gt_partner_zero ha
      have hpb : (M.partner 0).val <
          (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + b.val, by omega⟩).val :=
        M.partner_gt_partner_zero hb
      have hba' : b.val <
          (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + a.val, by omega⟩).val -
            (2 * (M.zeroPartnerHalf).val + 2) := hba
      have hnc := M.partner_noncrossing
        ⟨2 * (M.zeroPartnerHalf).val + 2 + a.val, by omega⟩
        ⟨2 * (M.zeroPartnerHalf).val + 2 + b.val, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by dsimp; omega))
      have h1 : 2 * (M.zeroPartnerHalf).val + 2 + a.val <
          (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + b.val, by omega⟩).val := hnc.1
      have h2 : (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + b.val, by omega⟩).val <
          (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + a.val, by omega⟩).val := hnc.2
      exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
    )

/-- Assemble a `NoncrossingMatching (m + 1)` from `i : Fin (m + 1)`, a matching on `i` pairs
nested under `(0, 2i + 1)`, and a matching on `m - i` pairs to the right of `2i + 1`. -/
def glue {m : ℕ} (i : Fin (m + 1)) (M₁ : NoncrossingMatching i.val)
    (M₂ : NoncrossingMatching (m - i.val)) : NoncrossingMatching (m + 1) :=
  ofPartner
    (fun x =>
      if h0 : x.val = 0 then ⟨2 * i.val + 1, by omega⟩
      else if h1 : x.val < 2 * i.val + 1 then
        ⟨(M₁.partner ⟨x.val - 1, by omega⟩).val + 1, by omega⟩
      else if h2 : x.val = 2 * i.val + 1 then 0
      else
        ⟨2 * i.val + 2 + (M₂.partner ⟨x.val - (2 * i.val + 2), by omega⟩).val, by omega⟩
    )
    (fun x => by
      by_cases h0 : x.val = 0
      · simp only [h0, ↓reduceDIte]
        have hne0 : 2 * i.val + 1 ≠ 0 := by omega
        have hnlt : ¬ (2 * i.val + 1 < 2 * i.val + 1) := by omega
        simp only [hne0, hnlt, ↓reduceDIte]
        exact Fin.ext h0.symm
      · by_cases h1 : x.val < 2 * i.val + 1
        · simp only [h0, h1, ↓reduceDIte]
          have hp_lt := (M₁.partner ⟨x.val - 1, by omega⟩).isLt
          have hne0 : (M₁.partner ⟨x.val - 1, by omega⟩).val + 1 ≠ 0 := by omega
          have hlt1 : (M₁.partner ⟨x.val - 1, by omega⟩).val + 1 < 2 * i.val + 1 := by omega
          simp only [hne0, hlt1, ↓reduceDIte]
          have heq : (⟨(M₁.partner ⟨x.val - 1, by omega⟩).val + 1 - 1, by omega⟩ : Fin (2 * i.val)) =
              M₁.partner ⟨x.val - 1, by omega⟩ := Fin.ext (by dsimp)
          ext; dsimp only; rw [heq, M₁.partner_partner]; dsimp; omega
        · by_cases h2 : x.val = 2 * i.val + 1
          · simp only [h2, ↓reduceDIte]
            have hne0 : 2 * i.val + 1 ≠ 0 := by omega
            have hnlt : ¬ (2 * i.val + 1 < 2 * i.val + 1) := by omega
            simp only [hne0, hnlt, ↓reduceDIte]
            ext; simp [h2]
          · simp only [h0, h1, h2, ↓reduceDIte]
            have hne0 : 2 * i.val + 2 +
                (M₂.partner ⟨x.val - (2 * i.val + 2), by omega⟩).val ≠ 0 := by omega
            have hnlt : ¬ (2 * i.val + 2 +
                (M₂.partner ⟨x.val - (2 * i.val + 2), by omega⟩).val < 2 * i.val + 1) := by omega
            have hne2 : 2 * i.val + 2 +
                (M₂.partner ⟨x.val - (2 * i.val + 2), by omega⟩).val ≠ 2 * i.val + 1 := by omega
            simp only [hne0, hnlt, hne2, ↓reduceDIte]
            have heq : (⟨2 * i.val + 2 +
                (M₂.partner ⟨x.val - (2 * i.val + 2), by omega⟩).val - (2 * i.val + 2), by omega⟩ :
                Fin (2 * (m - i.val))) = M₂.partner ⟨x.val - (2 * i.val + 2), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            ext; dsimp only; rw [heq, M₂.partner_partner]; dsimp; omega
    )
    (fun x h => by
      have hv := congrArg Fin.val h
      by_cases h0 : x.val = 0
      · simp only [h0, ↓reduceDIte] at hv; omega
      · by_cases h1 : x.val < 2 * i.val + 1
        · simp only [h0, h1, ↓reduceDIte] at hv
          exact M₁.no_fixed ⟨x.val - 1, by omega⟩ (Fin.ext (by dsimp; omega))
        · by_cases h2 : x.val = 2 * i.val + 1
          · simp only [h2, ↓reduceDIte] at hv
            have hne0 : 2 * i.val + 1 ≠ 0 := by omega
            have hnlt : ¬ (2 * i.val + 1 < 2 * i.val + 1) := by omega
            simp only [hne0, hnlt, ↓reduceDIte, Fin.val_zero] at hv
            omega
          · simp only [h0, h1, h2, ↓reduceDIte] at hv
            exact M₂.no_fixed ⟨x.val - (2 * i.val + 2), by omega⟩ (Fin.ext (by dsimp; omega))
    )
    (fun a b hab hba => by
      have hab' : a.val < b.val := hab
      by_cases ha0 : a.val = 0
      · simp only [ha0, ↓reduceDIte] at hba ⊢
        have hba' : b.val < 2 * i.val + 1 := hba
        have hb0 : b.val ≠ 0 := by omega
        simp only [hb0, hba', ↓reduceDIte]
        have hplt := (M₁.partner ⟨b.val - 1, by omega⟩).isLt
        exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
      · by_cases ha1 : a.val < 2 * i.val + 1
        · simp only [ha0, ha1, ↓reduceDIte] at hba ⊢
          have hpa_lt := (M₁.partner ⟨a.val - 1, by omega⟩).isLt
          have hba' : b.val < (M₁.partner ⟨a.val - 1, by omega⟩).val + 1 := hba
          have hb0 : b.val ≠ 0 := by omega
          have hb1 : b.val < 2 * i.val + 1 := by omega
          simp only [hb0, hb1, ↓reduceDIte]
          have hnc := M₁.partner_noncrossing ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          have h1 : a.val - 1 < (M₁.partner ⟨b.val - 1, by omega⟩).val := hnc.1
          have h2 : (M₁.partner ⟨b.val - 1, by omega⟩).val <
              (M₁.partner ⟨a.val - 1, by omega⟩).val := hnc.2
          exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
        · by_cases ha2 : a.val = 2 * i.val + 1
          · simp only [ha2, ↓reduceDIte] at hba
            have hne0 : 2 * i.val + 1 ≠ 0 := by omega
            have hnlt : ¬ (2 * i.val + 1 < 2 * i.val + 1) := by omega
            simp only [hne0, hnlt, ↓reduceDIte] at hba
            simp at hba
          · simp only [ha0, ha1, ha2, ↓reduceDIte] at hba ⊢
            have hba' : b.val < 2 * i.val + 2 +
                (M₂.partner ⟨a.val - (2 * i.val + 2), by omega⟩).val := hba
            have hb0 : b.val ≠ 0 := by omega
            have hb1 : ¬ (b.val < 2 * i.val + 1) := by omega
            have hb2 : b.val ≠ 2 * i.val + 1 := by omega
            simp only [hb0, hb1, hb2, ↓reduceDIte]
            have hnc := M₂.partner_noncrossing
              ⟨a.val - (2 * i.val + 2), by omega⟩
              ⟨b.val - (2 * i.val + 2), by omega⟩
              (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
            have h1 : a.val - (2 * i.val + 2) <
                (M₂.partner ⟨b.val - (2 * i.val + 2), by omega⟩).val := hnc.1
            have h2 : (M₂.partner ⟨b.val - (2 * i.val + 2), by omega⟩).val <
                (M₂.partner ⟨a.val - (2 * i.val + 2), by omega⟩).val := hnc.2
            exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
    )

/-- Catalan recursion bijection:
`NoncrossingMatching (m + 1) ≃
  Σ i : Fin (m + 1), NoncrossingMatching i × NoncrossingMatching (m - i)`. -/
def succEquiv (m : ℕ) :
    NoncrossingMatching (m + 1) ≃
      Σ i : Fin (m + 1), NoncrossingMatching i.val × NoncrossingMatching (m - i.val) where
  toFun M := ⟨M.zeroPartnerHalf, M.leftSub, M.rightSub⟩
  invFun p := glue p.1 p.2.1 p.2.2
  left_inv M := by
    ext x
    have hp := M.partner_zero_val
    simp only [glue, leftSub, rightSub, partner_ofPartner]
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceDIte]
      have hx : x = 0 := Fin.ext h0
      rw [hx]; omega
    · by_cases h1 : x.val < 2 * (M.zeroPartnerHalf).val + 1
      · simp only [h0, h1, ↓reduceDIte]
        have hx1 : (0 : Fin (2 * (m + 1))) < x := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
        have hx2 : x < M.partner 0 := Fin.lt_def.mpr (by omega)
        have hpos : 0 < (M.partner x).val := (M.partner_noncrossing 0 x hx1 hx2).1
        have heq : (⟨x.val - 1 + 1, by omega⟩ : Fin (2 * (m + 1))) = x := Fin.ext (by dsimp; omega)
        rw [heq]; omega
      · by_cases h2 : x.val = 2 * (M.zeroPartnerHalf).val + 1
        · simp only [h2, ↓reduceDIte]
          have hne0 : 2 * (M.zeroPartnerHalf).val + 1 ≠ 0 := by omega
          have hnlt : ¬ (2 * (M.zeroPartnerHalf).val + 1 < 2 * (M.zeroPartnerHalf).val + 1) := by
            omega
          simp only [hne0, hnlt, ↓reduceDIte]
          have hx : x = M.partner 0 := Fin.ext (by omega)
          rw [hx, M.partner_partner]
        · simp only [h0, h1, h2, ↓reduceDIte]
          have hx : M.partner 0 < x := Fin.lt_def.mpr (by omega)
          have hpx : (M.partner 0).val < (M.partner x).val := M.partner_gt_partner_zero hx
          have heq : (⟨2 * (M.zeroPartnerHalf).val + 2 +
              (x.val - (2 * (M.zeroPartnerHalf).val + 2)), by omega⟩ : Fin (2 * (m + 1))) = x :=
            Fin.ext (by dsimp; omega)
          rw [heq]; omega
  right_inv p := by
    rcases p with ⟨i, M₁, M₂⟩
    have hi : (glue i M₁ M₂).zeroPartnerHalf = i := by
      ext; dsimp [zeroPartnerHalf, glue]; omega
    refine Sigma.ext hi ?_
    change HEq ((glue i M₁ M₂).leftSub, (glue i M₁ M₂).rightSub) (M₁, M₂)
    have hheq : ∀ (j : Fin (m + 1)) (h : j = i)
        (A : NoncrossingMatching j.val × NoncrossingMatching (m - j.val)),
        (∀ x : Fin (2 * j.val),
          (A.1.partner x).val = (M₁.partner ⟨x.val, by rw [← h]; exact x.isLt⟩).val) →
        (∀ y : Fin (2 * (m - j.val)),
          (A.2.partner y).val = (M₂.partner ⟨y.val, by rw [← h]; exact y.isLt⟩).val) →
        HEq A (M₁, M₂) := by
      rintro j rfl ⟨A₁, A₂⟩ h1 h2
      rw [heq_iff_eq]
      exact Prod.ext (NoncrossingMatching.ext (funext fun x => Fin.ext (h1 x)))
        (NoncrossingMatching.ext (funext fun y => Fin.ext (h2 y)))
    refine hheq _ hi _ (fun x => ?_) (fun y => ?_)
    · have hi_val : (glue i M₁ M₂).zeroPartnerHalf.val = i.val := congrArg Fin.val hi
      have hx_lt : x.val < 2 * i.val := by have := x.isLt; omega
      simp only [leftSub, glue, partner_ofPartner]
      have hne0 : x.val + 1 ≠ 0 := by omega
      have hlt1 : x.val + 1 < 2 * i.val + 1 := by omega
      simp only [hne0, hlt1, ↓reduceDIte]
      have heq : (⟨x.val + 1 - 1, by omega⟩ : Fin (2 * i.val)) =
          ⟨x.val, hx_lt⟩ := Fin.ext rfl
      rw [heq]; omega
    · have hi_val : (glue i M₁ M₂).zeroPartnerHalf.val = i.val := congrArg Fin.val hi
      have hy_lt : y.val < 2 * (m - i.val) := by have := y.isLt; omega
      change ((glue i M₁ M₂).partner
          ⟨2 * (glue i M₁ M₂).zeroPartnerHalf.val + 2 + y.val, by omega⟩).val -
        (2 * (glue i M₁ M₂).zeroPartnerHalf.val + 2) = (M₂.partner ⟨y.val, hy_lt⟩).val
      have hy_eq : (⟨2 * (glue i M₁ M₂).zeroPartnerHalf.val + 2 + y.val, by omega⟩ :
          Fin (2 * (m + 1))) = ⟨2 * i.val + 2 + y.val, by omega⟩ := Fin.ext (by dsimp; omega)
      have hp_val : ((glue i M₁ M₂).partner ⟨2 * i.val + 2 + y.val, by omega⟩).val =
          2 * i.val + 2 + (M₂.partner ⟨y.val, hy_lt⟩).val := by
        simp only [glue, partner_ofPartner]
        have hne0 : 2 * i.val + 2 + y.val ≠ 0 := by omega
        have hnlt : ¬ (2 * i.val + 2 + y.val < 2 * i.val + 1) := by omega
        have hne2 : 2 * i.val + 2 + y.val ≠ 2 * i.val + 1 := by omega
        simp only [hne0, hnlt, hne2, ↓reduceDIte]
        have heq : (⟨2 * i.val + 2 + y.val - (2 * i.val + 2), by omega⟩ :
            Fin (2 * (m - i.val))) = ⟨y.val, hy_lt⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
      rw [hy_eq, hp_val]; omega

/-- The number of noncrossing perfect matchings on `Fin (2 * m)` is the `m`-th Catalan number. -/
theorem card_noncrossingMatching (m : ℕ) :
    Fintype.card (NoncrossingMatching m) = catalan m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [Fintype.card_unique, catalan_zero]
    | succ n =>
      rw [Fintype.card_congr (succEquiv n), Fintype.card_sigma, catalan_succ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.card_prod, ih i.val (by omega), ih (n - i.val) (by omega)]

end NoncrossingMatching

open NoncrossingMatching

/-! #### Canonical Leading Dyck Word and Weight Triangularity -/

/-- The canonical leading Dyck word of a noncrossing matching `M`: `false` (`v₊`, opening bracket)
at left endpoints `i < M.partner i` and `true` (`v₋`, closing bracket) at right endpoints
`M.partner i < i`. -/
def leadingWord {m : ℕ} (M : NoncrossingMatching m) : Fin (2 * m) → Bool :=
  fun i => decide (M.partner i < i)

theorem leadingWord_eq_false_iff {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    leadingWord M i = false ↔ i < M.partner i := by
  unfold leadingWord
  simp only [decide_eq_false_iff_not, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h (M.no_fixed i).symm, fun h => le_of_lt h⟩

theorem leadingWord_eq_true_iff {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    leadingWord M i = true ↔ M.partner i < i := by
  simp [leadingWord]

theorem leadingWord_partner {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    leadingWord M (M.partner i) = !(leadingWord M i) := by
  cases h : leadingWord M i
  · rw [leadingWord_eq_false_iff] at h
    rw [Bool.not_false, leadingWord_eq_true_iff, M.partner_partner]
    exact h
  · rw [leadingWord_eq_true_iff] at h
    rw [Bool.not_true, leadingWord_eq_false_iff, M.partner_partner]
    exact h

/-- A noncrossing matching is uniquely determined by its leading Dyck word. -/
theorem leadingWord_injective (m : ℕ) : Function.Injective (leadingWord (m := m)) := by
  intro M₁ M₂ h
  have hopen : ∀ a : Fin (2 * m), leadingWord M₁ a = false → M₁.partner a = M₂.partner a := by
    intro a ha
    have hlt_imp : ∀ (A B : NoncrossingMatching m),
        leadingWord A = leadingWord B → leadingWord A a = false → ¬ A.partner a < B.partner a := by
      intro A B hAB haA hlt
      let r := A.partner a
      have har : a < r := (leadingWord_eq_false_iff A a).mp haA
      let I := univ.filter fun x : Fin (2 * m) => a ≤ x ∧ x ≤ r
      let Ifalse := I.filter fun x => leadingWord A x = false
      let Itrue := I.filter fun x => leadingWord A x = true
      have heq_card : Ifalse.card = Itrue.card := by
        refine Finset.card_bij (fun x _ => A.partner x) ?_ ?_ ?_
        · intro x hx
          simp only [Ifalse, Itrue, I, mem_filter, mem_univ, true_and] at hx ⊢
          refine ⟨?_, by rw [leadingWord_partner, hx.2]; rfl⟩
          by_cases hxa : x = a
          · subst hxa; exact ⟨le_of_lt har, le_rfl⟩
          · by_cases hxr : x = r
            · subst hxr; rw [A.partner_partner]; exact ⟨le_rfl, le_of_lt har⟩
            · have hnc := A.partner_noncrossing a x (lt_of_le_of_ne hx.1.1 (Ne.symm hxa))
                (lt_of_le_of_ne hx.1.2 hxr)
              exact ⟨le_of_lt hnc.1, le_of_lt hnc.2⟩
        · intro x _ y _ hxy; exact A.partner_injective hxy
        · intro y hy
          simp only [Ifalse, Itrue, I, mem_filter, mem_univ, true_and] at hy ⊢
          refine ⟨A.partner y, ⟨?_, by rw [leadingWord_partner, hy.2]; rfl⟩, A.partner_partner y⟩
          by_cases hya : y = a
          · subst hya; exact ⟨le_of_lt har, le_rfl⟩
          · by_cases hyr : y = r
            · subst hyr; rw [A.partner_partner]; exact ⟨le_rfl, le_of_lt har⟩
            · have hnc := A.partner_noncrossing a y (lt_of_le_of_ne hy.1.1 (Ne.symm hya))
                (lt_of_le_of_ne hy.1.2 hyr)
              exact ⟨le_of_lt hnc.1, le_of_lt hnc.2⟩
      have hstrict : Itrue.card < Ifalse.card := by
        have ha_mem : a ∈ Ifalse := by
          simp only [Ifalse, I, mem_filter, mem_univ, true_and]
          exact ⟨⟨le_rfl, le_of_lt har⟩, haA⟩
        have hle : Itrue.card ≤ (Ifalse.erase a).card := by
          refine Finset.card_le_card_of_injOn B.partner ?_ ?_
          · intro y hy
            simp only [Finset.mem_coe, Itrue, Ifalse, I, mem_filter, mem_univ, true_and,
              mem_erase] at hy ⊢
            have hyB : leadingWord B y = true := hAB ▸ hy.2
            have hpy_lt_y : B.partner y < y := (leadingWord_eq_true_iff B y).mp hyB
            have hya : a < y := by
              rcases lt_or_eq_of_le hy.1.1 with h1 | h2
              · exact h1
              · rw [← h2, haA] at hy; exact absurd hy.2 Bool.false_ne_true
            have hyBa : y < B.partner a := lt_of_le_of_lt hy.1.2 hlt
            have hnc := B.partner_noncrossing a y hya hyBa
            refine ⟨ne_of_gt hnc.1, ⟨le_of_lt hnc.1, le_trans (le_of_lt hpy_lt_y) hy.1.2⟩, ?_⟩
            rw [hAB, leadingWord_partner, hyB]; rfl
          · intro x _ y _ hxy; exact B.partner_injective hxy
        have herase : (Ifalse.erase a).card < Ifalse.card :=
          Finset.card_erase_lt_of_mem ha_mem
        omega
      omega
    rcases lt_trichotomy (M₁.partner a) (M₂.partner a) with hlt | heq | hgt
    · exact absurd hlt (hlt_imp M₁ M₂ h ha)
    · exact heq
    · exact absurd hgt (hlt_imp M₂ M₁ h.symm (h ▸ ha))
  refine NoncrossingMatching.ext (funext fun i => ?_)
  cases hi : leadingWord M₁ i
  · exact hopen i hi
  · have hpi : leadingWord M₁ (M₁.partner i) = false := by
      rw [leadingWord_partner, hi]; rfl
    have heq := hopen (M₁.partner i) hpi
    rw [M₁.partner_partner] at heq
    exact (M₂.partner_partner (M₁.partner i) ▸ congrArg M₂.partner heq).symm

/-- Sum of indices where a binary word takes the value `true`. -/
def wordWeight {N : ℕ} (w : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, if w i = true then i.val else 0

/-- Any word compatible with `M` has weight at most `wordWeight (leadingWord M)`, with equality
if and only if `w = leadingWord M`. -/
theorem wordWeight_le_leadingWord {m : ℕ} (M : NoncrossingMatching m) {w : Fin (2 * m) → Bool}
    (hw : ∀ i, w (M.partner i) = !(w i)) :
    wordWeight w ≤ wordWeight (leadingWord M) ∧
      (wordWeight w = wordWeight (leadingWord M) ↔ w = leadingWord M) := by
  have hsum : ∀ f : Fin (2 * m) → Bool,
      wordWeight f = ∑ i : Fin m,
        ((if f (evenIdx i) = true then (evenIdx i).val else 0) +
          (if f (M.partner (evenIdx i)) = true then (M.partner (evenIdx i)).val else 0)) := by
    intro f
    unfold wordWeight
    rw [← Equiv.sum_comp M.arcSplitEquiv, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rfl
  have hterm : ∀ i : Fin m,
      (if w (evenIdx i) = true then (evenIdx i).val else 0) +
        (if w (M.partner (evenIdx i)) = true then (M.partner (evenIdx i)).val else 0) ≤
      (if leadingWord M (evenIdx i) = true then (evenIdx i).val else 0) +
        (if leadingWord M (M.partner (evenIdx i)) = true then
          (M.partner (evenIdx i)).val else 0) := by
    intro i
    have hwi := hw (evenIdx i)
    have hli := leadingWord_partner M (evenIdx i)
    cases h1 : w (evenIdx i) <;> cases h2 : leadingWord M (evenIdx i)
    · simp [h1, h2, hwi, hli]
    · have hlt : (M.partner (evenIdx i)).val < 2 * i.val :=
        (leadingWord_eq_true_iff M (evenIdx i)).mp h2
      simp [h1, h2, hwi, hli]; omega
    · have hlt : 2 * i.val < (M.partner (evenIdx i)).val :=
        (leadingWord_eq_false_iff M (evenIdx i)).mp h2
      simp [h1, h2, hwi, hli]; omega
    · simp [h1, h2, hwi, hli]
  have hle : wordWeight w ≤ wordWeight (leadingWord M) := by
    rw [hsum w, hsum (leadingWord M)]
    exact Finset.sum_le_sum fun i _ => hterm i
  refine ⟨hle, ⟨fun heq => ?_, fun heq => heq ▸ rfl⟩⟩
  rw [hsum w, hsum (leadingWord M)] at heq
  have hterm_eq : ∀ i ∈ (univ : Finset (Fin m)),
      (if w (evenIdx i) = true then (evenIdx i).val else 0) +
        (if w (M.partner (evenIdx i)) = true then (M.partner (evenIdx i)).val else 0) =
      (if leadingWord M (evenIdx i) = true then (evenIdx i).val else 0) +
        (if leadingWord M (M.partner (evenIdx i)) = true then (M.partner (evenIdx i)).val else 0) :=
    (Finset.sum_eq_sum_iff_of_le fun i _ => hterm i).mp heq
  have heven_eq : ∀ i : Fin m, w (evenIdx i) = leadingWord M (evenIdx i) := by
    intro i
    have hi := hterm_eq i (mem_univ i)
    have hwi := hw (evenIdx i)
    have hli := leadingWord_partner M (evenIdx i)
    cases h1 : w (evenIdx i) <;> cases h2 : leadingWord M (evenIdx i)
    · rfl
    · have hlt : (M.partner (evenIdx i)).val < 2 * i.val :=
        (leadingWord_eq_true_iff M (evenIdx i)).mp h2
      simp [h1, h2, hwi, hli] at hi; omega
    · have hlt : 2 * i.val < (M.partner (evenIdx i)).val :=
        (leadingWord_eq_false_iff M (evenIdx i)).mp h2
      simp [h1, h2, hwi, hli] at hi; omega
    · rfl
  funext j
  obtain ⟨s, rfl⟩ := M.arcSplitEquiv.surjective j
  cases s with
  | inl i => exact heven_eq i
  | inr i =>
    change w (M.partner (evenIdx i)) = leadingWord M (M.partner (evenIdx i))
    rw [hw, leadingWord_partner, heven_eq i]

end NoncrossingMatchings

end ExoticS4.SchurWeylSL2
