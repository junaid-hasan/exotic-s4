module

public import ExoticS4.Lib.Algebra.SchurWeylSL2.Bending

/-!
# Temperley–Lieb Schur–Weyl duality

Given the standard two-dimensional representation, these are ordinary algebraic
results about its tensor powers. They provide matching and representation-theoretic
calculations relevant to X 1748–1768; no geometric comparison is asserted.
-/

@[expose] public noncomputable section

open Finset ExoticS4.ClebschGordanSL2 ExoticS4.TemperleyLiebAction

namespace ExoticS4.SchurWeylSL2

/-! ### Section 5: Temperley–Lieb Factorization and Schur–Weyl Duality -/

section SchurWeylDuality

open NoncrossingMatching

variable (k : Type*) [CommRing k]

/-- Product of `r` disjoint adjacent Temperley–Lieb cup-cap generators
`e_0 * e_2 * ⋯ * e_{2r - 2}` on `V^{⊗ n}` (`2 * r ≤ n`). -/
def disjointCupCapProd (n : ℕ) : (r : ℕ) → 2 * r ≤ n → Module.End k (TensorPower k n)
  | 0, _ => 1
  | r + 1, hr => cupCapOp k n ⟨2 * r, by omega⟩ * disjointCupCapProd n r (by omega)

theorem disjointCupCapProd_mem_tlSubalgebra (n : ℕ) :
    ∀ (r : ℕ) (hr : 2 * r ≤ n), disjointCupCapProd k n r hr ∈ tlSubalgebra k n
  | 0, _ => one_mem _
  | r + 1, hr =>
    mul_mem (cupCapOp_mem_tlSubalgebra k n ⟨2 * r, by omega⟩)
      (disjointCupCapProd_mem_tlSubalgebra n r (by omega))

/-- Matrix entry of `disjointCupCapProd k n r hr` on standard basis words `(c, d)`. -/
theorem disjointCupCapProd_single (n : ℕ) :
    ∀ (r : ℕ) (hr : 2 * r ≤ n) (c d : Fin n → Bool),
      disjointCupCapProd k n r hr (Pi.single c 1) d =
        (∏ t : Fin r,
          if d ⟨2 * t.val, by omega⟩ = d ⟨2 * t.val + 1, by omega⟩ then (0 : k)
          else if c ⟨2 * t.val, by omega⟩ = d ⟨2 * t.val, by omega⟩ ∧
                  c ⟨2 * t.val + 1, by omega⟩ = d ⟨2 * t.val + 1, by omega⟩ then 1
          else if c ⟨2 * t.val, by omega⟩ = d ⟨2 * t.val + 1, by omega⟩ ∧
                  c ⟨2 * t.val + 1, by omega⟩ = d ⟨2 * t.val, by omega⟩ then -1
          else 0) *
        (if ∀ j : Fin n, 2 * r ≤ j.val → c j = d j then 1 else 0)
  | 0, _, c, d => by
    rw [disjointCupCapProd, one_apply_eq_self, Pi.single_apply,
      Finset.prod_eq_one (fun t _ => Fin.elim0 t), one_mul]
    congr 1
    exact propext ⟨fun h j _ => h ▸ rfl, fun h => funext fun j => (h j (Nat.zero_le _)).symm⟩
  | r + 1, hr, c, d => by
    rw [disjointCupCapProd, mul_apply_eq_comp, cupCapOp_apply,
      disjointCupCapProd_single n r (by omega) c d,
      disjointCupCapProd_single n r (by omega) c (d ∘ adjSwap n ⟨2 * r, by omega⟩)]
    set sw := adjSwap n ⟨2 * r, by omega⟩
    have hsw_lt : ∀ j : Fin n, j.val < 2 * r → sw j = j := fun j hj => by
      have h0 : j ≠ adjIdx₀ (n := n) ⟨2 * r, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have h1 : j ≠ adjIdx₁ (n := n) ⟨2 * r, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      exact Equiv.swap_apply_of_ne_of_ne h0 h1
    have hsw_ge : ∀ j : Fin n, 2 * (r + 1) ≤ j.val → sw j = j := fun j hj => by
      have h0 : j ≠ adjIdx₀ (n := n) ⟨2 * r, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have h1 : j ≠ adjIdx₁ (n := n) ⟨2 * r, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      exact Equiv.swap_apply_of_ne_of_ne h0 h1
    have hsw0 : sw ⟨2 * r, by omega⟩ = ⟨2 * r + 1, by omega⟩ :=
      Equiv.swap_apply_left (adjIdx₀ (n := n) ⟨2 * r, by omega⟩) (adjIdx₁ ⟨2 * r, by omega⟩)
    have hsw1 : sw ⟨2 * r + 1, by omega⟩ = ⟨2 * r, by omega⟩ :=
      Equiv.swap_apply_right (adjIdx₀ (n := n) ⟨2 * r, by omega⟩) (adjIdx₁ ⟨2 * r, by omega⟩)
    have hprod_eq :
        (∏ t : Fin r,
          if (d ∘ sw) ⟨2 * t.val, by omega⟩ = (d ∘ sw) ⟨2 * t.val + 1, by omega⟩ then (0 : k)
          else if c ⟨2 * t.val, by omega⟩ = (d ∘ sw) ⟨2 * t.val, by omega⟩ ∧
                  c ⟨2 * t.val + 1, by omega⟩ = (d ∘ sw) ⟨2 * t.val + 1, by omega⟩ then 1
          else if c ⟨2 * t.val, by omega⟩ = (d ∘ sw) ⟨2 * t.val + 1, by omega⟩ ∧
                  c ⟨2 * t.val + 1, by omega⟩ = (d ∘ sw) ⟨2 * t.val, by omega⟩ then -1
          else 0) =
        (∏ t : Fin r,
          if d ⟨2 * t.val, by omega⟩ = d ⟨2 * t.val + 1, by omega⟩ then (0 : k)
          else if c ⟨2 * t.val, by omega⟩ = d ⟨2 * t.val, by omega⟩ ∧
                  c ⟨2 * t.val + 1, by omega⟩ = d ⟨2 * t.val + 1, by omega⟩ then 1
          else if c ⟨2 * t.val, by omega⟩ = d ⟨2 * t.val + 1, by omega⟩ ∧
                  c ⟨2 * t.val + 1, by omega⟩ = d ⟨2 * t.val, by omega⟩ then -1
          else 0) := by
      refine Finset.prod_congr rfl fun t _ => ?_
      simp only [Function.comp_apply, hsw_lt ⟨2 * t.val, by omega⟩ (by dsimp; omega),
        hsw_lt ⟨2 * t.val + 1, by omega⟩ (by dsimp; omega)]
    rw [hprod_eq, ← mul_sub, Fin.prod_univ_castSucc, mul_assoc]
    congr 1
    have hsplit1 : (∀ j : Fin n, 2 * r ≤ j.val → c j = d j) ↔
        (c ⟨2 * r, by omega⟩ = d ⟨2 * r, by omega⟩ ∧
          c ⟨2 * r + 1, by omega⟩ = d ⟨2 * r + 1, by omega⟩) ∧
        (∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j) := by
      constructor
      · intro h; exact ⟨⟨h _ (by dsimp; omega), h _ (by dsimp; omega)⟩,
          fun j hj => h j (by omega)⟩
      · rintro ⟨⟨h0, h1⟩, htail⟩ j hj
        by_cases hj0 : j.val = 2 * r
        · have : j = ⟨2 * r, by omega⟩ := Fin.ext hj0; rwa [this]
        · by_cases hj1 : j.val = 2 * r + 1
          · have : j = ⟨2 * r + 1, by omega⟩ := Fin.ext hj1; rwa [this]
          · exact htail j (by omega)
    have hsplit2 : (∀ j : Fin n, 2 * r ≤ j.val → c j = (d ∘ sw) j) ↔
        (c ⟨2 * r, by omega⟩ = d ⟨2 * r + 1, by omega⟩ ∧
          c ⟨2 * r + 1, by omega⟩ = d ⟨2 * r, by omega⟩) ∧
        (∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j) := by
      constructor
      · intro h
        refine ⟨⟨by simpa [Function.comp_apply, hsw0] using h ⟨2 * r, by omega⟩ (by dsimp; omega),
          by simpa [Function.comp_apply, hsw1] using h ⟨2 * r + 1, by omega⟩ (by dsimp; omega)⟩,
          fun j hj => by simpa [Function.comp_apply, hsw_ge j hj] using h j (by omega)⟩
      · rintro ⟨⟨h0, h1⟩, htail⟩ j hj
        by_cases hj0 : j.val = 2 * r
        · have : j = ⟨2 * r, by omega⟩ := Fin.ext hj0
          rw [this, Function.comp_apply, hsw0]; exact h0
        · by_cases hj1 : j.val = 2 * r + 1
          · have : j = ⟨2 * r + 1, by omega⟩ := Fin.ext hj1
            rw [this, Function.comp_apply, hsw1]; exact h1
          · rw [Function.comp_apply, hsw_ge j (by omega)]; exact htail j (by omega)
    have hlast0 : (⟨2 * (Fin.last r).val, by omega⟩ : Fin n) = ⟨2 * r, by omega⟩ := Fin.ext rfl
    have hlast1 : (⟨2 * (Fin.last r).val + 1, by omega⟩ : Fin n) = ⟨2 * r + 1, by omega⟩ :=
      Fin.ext rfl
    have hif1 : (if ∀ j : Fin n, 2 * r ≤ j.val → c j = d j then (1 : k) else 0) =
        if (c ⟨2 * r, by omega⟩ = d ⟨2 * r, by omega⟩ ∧
            c ⟨2 * r + 1, by omega⟩ = d ⟨2 * r + 1, by omega⟩) ∧
          (∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j) then 1 else 0 :=
      if_congr hsplit1 rfl rfl
    have hif2 : (if ∀ j : Fin n, 2 * r ≤ j.val → c j = (d ∘ sw) j then (1 : k) else 0) =
        if (c ⟨2 * r, by omega⟩ = d ⟨2 * r + 1, by omega⟩ ∧
            c ⟨2 * r + 1, by omega⟩ = d ⟨2 * r, by omega⟩) ∧
          (∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j) then 1 else 0 :=
      if_congr hsplit2 rfl rfl
    rw [hlast0, hlast1, hif1, hif2]
    by_cases htail : ∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j
    · have hT : (∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j) ↔ True := iff_true_intro htail
      simp only [hT, and_true, ↓reduceIte, mul_one]
      cases c ⟨2 * r, by omega⟩ <;> cases c ⟨2 * r + 1, by omega⟩ <;>
        cases d ⟨2 * r, by omega⟩ <;> cases d ⟨2 * r + 1, by omega⟩ <;> simp
    · have hF : (∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j) ↔ False := iff_false_intro htail
      simp only [hF, and_false, ↓reduceIte, mul_zero, sub_self]

/-- Orientation sign `1` on even vertices and `-1` on odd vertices in `Fin (2 * m)`. -/
def orientSign {m : ℕ} (x : Fin (2 * m)) : k :=
  if x.val % 2 = 0 then 1 else -1

@[simp]
theorem orientSign_mul_self {m : ℕ} (x : Fin (2 * m)) :
    orientSign k x * orientSign k x = 1 := by
  unfold orientSign; split_ifs <;> simp

/-- The even representative index `Fin m` of the arc `{x, M.partner x}`. -/
def arcEvenIdx {m : ℕ} (M : NoncrossingMatching m) (x : Fin (2 * m)) : Fin m :=
  if x.val % 2 = 0 then ⟨x.val / 2, by omega⟩ else ⟨(M.partner x).val / 2, by omega⟩

theorem arcCoeff_eq_orientSign_mul {m : ℕ} (M : NoncrossingMatching m) (x : Fin (2 * m))
    (w : Fin (2 * m) → Bool) :
    arcCoeff k (w x) (w (M.partner x)) =
      orientSign k x * arcCoeff k (w (evenIdx (arcEvenIdx M x)))
        (w (M.partner (evenIdx (arcEvenIdx M x)))) := by
  unfold orientSign arcEvenIdx
  by_cases h : x.val % 2 = 0
  · simp only [h, ↓reduceIte, one_mul]
    have hx : evenIdx (⟨x.val / 2, by omega⟩ : Fin m) = x := Fin.ext (by simp [evenIdx]; omega)
    rw [hx]
  · simp only [h, ↓reduceIte]
    have hp : (M.partner x).val % 2 = 0 := by have := M.partner_parity x; omega
    have hpx : evenIdx (⟨(M.partner x).val / 2, by omega⟩ : Fin m) = M.partner x :=
      Fin.ext (by simp [evenIdx]; omega)
    rw [hpx, M.partner_partner, arcCoeff_swap, neg_one_mul]

/-- Helper for matching a single cup-cap pair in the `permOp * E_r * permOp` factorization. -/
private theorem cupCap_four_bool (x₀ x₁ y₀ y₁ : Bool) :
    flipSign k x₀ * flipSign k x₁ *
      (if y₀ = y₁ then (0 : k)
        else if (!x₀) = y₀ ∧ (!x₁) = y₁ then 1
        else if (!x₀) = y₁ ∧ (!x₁) = y₀ then -1
        else 0) =
      arcCoeff k x₀ x₁ * arcCoeff k y₀ y₁ := by
  cases x₀ <;> cases x₁ <;> cases y₀ <;> cases y₁ <;> simp [arcCoeff, flipSign]

/-- Helper for matching a single through-strand in the `permOp * E_r * permOp` factorization. -/
private theorem thru_two_bool (x y : Bool) :
    flipSign k x * (if (!x) = y then (1 : k) else 0) = arcCoeff k x y := by
  cases x <;> cases y <;> simp [arcCoeff, flipSign]

private def botCapLo {n : ℕ} (M : NoncrossingMatching n) : Finset (Fin n) :=
  univ.filter fun i => botIdx i < M.partner (botIdx i) ∧ (M.partner (botIdx i)).val < n

private def botThru {n : ℕ} (M : NoncrossingMatching n) : Finset (Fin n) :=
  univ.filter fun i => n ≤ (M.partner (botIdx i)).val

private def topCupLo {n : ℕ} (M : NoncrossingMatching n) : Finset (Fin n) :=
  univ.filter fun j => topIdx j < M.partner (topIdx j)

private theorem matching_cap_cup_cards {n : ℕ} (M : NoncrossingMatching n) :
    2 * (botCapLo M).card ≤ n ∧ (botThru M).card = n - 2 * (botCapLo M).card ∧
      (topCupLo M).card = (botCapLo M).card := by
  let botCapHi : Finset (Fin n) := univ.filter fun i => M.partner (botIdx i) < botIdx i
  let topCupHi : Finset (Fin n) :=
    univ.filter fun j => M.partner (topIdx j) < topIdx j ∧ n ≤ (M.partner (topIdx j)).val
  let topThru : Finset (Fin n) := univ.filter fun j => (M.partner (topIdx j)).val < n
  have hBL_eq_BH : (botCapLo M).card = botCapHi.card := by
    refine Finset.card_bij (fun i _ => ⟨(M.partner (botIdx i)).val, by
        have := (mem_filter.mp (by assumption : i ∈ botCapLo M)).2.2; exact this⟩) ?_ ?_ ?_
    · intro i hi
      simp only [botCapLo, botCapHi, mem_filter, mem_univ, true_and] at hi ⊢
      have heq : botIdx (⟨(M.partner (botIdx i)).val, hi.2⟩ : Fin n) = M.partner (botIdx i) :=
        Fin.ext rfl
      rw [heq, M.partner_partner]; exact hi.1
    · intro a ha b hb hab
      have h1 : (M.partner (botIdx a)).val = (M.partner (botIdx b)).val :=
        congrArg (Fin.val : Fin n → ℕ) hab
      exact botIdx_injective n (M.partner_injective (Fin.ext h1))
    · intro j hj
      simp only [botCapLo, botCapHi, mem_filter, mem_univ, true_and] at hj ⊢
      have hlt : (M.partner (botIdx j)).val < n := lt_trans hj j.isLt
      refine ⟨⟨(M.partner (botIdx j)).val, hlt⟩, ?_, ?_⟩
      · have heq : botIdx (⟨(M.partner (botIdx j)).val, hlt⟩ : Fin n) = M.partner (botIdx j) :=
          Fin.ext rfl
        rw [heq, M.partner_partner]; exact ⟨hj, j.isLt⟩
      · have heq : botIdx (⟨(M.partner (botIdx j)).val, hlt⟩ : Fin n) = M.partner (botIdx j) :=
          Fin.ext rfl
        ext; dsimp; rw [heq, M.partner_partner]; rfl
  have hBT_eq_TT : (botThru M).card = topThru.card := by
    refine Finset.card_bij (fun i _ => ⟨2 * n - 1 - (M.partner (botIdx i)).val, by
        have := (mem_filter.mp (by assumption : i ∈ botThru M)).2; omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [botThru, topThru, mem_filter, mem_univ, true_and] at hi ⊢
      have heq : topIdx (⟨2 * n - 1 - (M.partner (botIdx i)).val, by omega⟩ : Fin n) =
          M.partner (botIdx i) := Fin.ext (by dsimp [topIdx]; omega)
      rw [heq, M.partner_partner]; exact i.isLt
    · intro a ha b hb hab
      have h1 : 2 * n - 1 - (M.partner (botIdx a)).val =
          2 * n - 1 - (M.partner (botIdx b)).val := congrArg Fin.val hab
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      exact botIdx_injective n (M.partner_injective (Fin.ext (by omega)))
    · intro j hj
      simp only [botThru, topThru, mem_filter, mem_univ, true_and] at hj ⊢
      refine ⟨⟨(M.partner (topIdx j)).val, hj⟩, ?_, ?_⟩
      · have heq : botIdx (⟨(M.partner (topIdx j)).val, hj⟩ : Fin n) = M.partner (topIdx j) :=
          Fin.ext rfl
        rw [heq, M.partner_partner]; simp [topIdx]; omega
      · have heq : botIdx (⟨(M.partner (topIdx j)).val, hj⟩ : Fin n) = M.partner (topIdx j) :=
          Fin.ext rfl
        ext; dsimp; rw [heq, M.partner_partner]; simp [topIdx]; omega
  have hTL_eq_TH : (topCupLo M).card = topCupHi.card := by
    refine Finset.card_bij (fun j _ => ⟨2 * n - 1 - (M.partner (topIdx j)).val, by
        have := (mem_filter.mp (by assumption : j ∈ topCupLo M)).2
        have hlt : (topIdx j).val < (M.partner (topIdx j)).val := this
        simp only [topIdx_val] at hlt; omega⟩) ?_ ?_ ?_
    · intro j hj
      simp only [topCupLo, topCupHi, mem_filter, mem_univ, true_and] at hj ⊢
      have hge : n ≤ (M.partner (topIdx j)).val := by
        have hlt : (topIdx j).val < (M.partner (topIdx j)).val := hj
        simp only [topIdx_val] at hlt; omega
      have heq : topIdx (⟨2 * n - 1 - (M.partner (topIdx j)).val, by omega⟩ : Fin n) =
          M.partner (topIdx j) := Fin.ext (by dsimp [topIdx]; omega)
      rw [heq, M.partner_partner]; exact ⟨hj, by simp only [topIdx_val]; omega⟩
    · intro a ha b hb hab
      have h1 : 2 * n - 1 - (M.partner (topIdx a)).val =
          2 * n - 1 - (M.partner (topIdx b)).val := congrArg Fin.val hab
      have ha' := (M.partner (topIdx a)).isLt
      have hb' := (M.partner (topIdx b)).isLt
      exact topIdx_injective n (M.partner_injective (Fin.ext (by omega)))
    · intro j hj
      simp only [topCupLo, topCupHi, mem_filter, mem_univ, true_and] at hj ⊢
      refine ⟨⟨2 * n - 1 - (M.partner (topIdx j)).val, by omega⟩, ?_, ?_⟩
      · have heq : topIdx (⟨2 * n - 1 - (M.partner (topIdx j)).val, by omega⟩ : Fin n) =
            M.partner (topIdx j) := Fin.ext (by dsimp [topIdx]; omega)
        rw [heq, M.partner_partner]; exact hj.1
      · have heq : topIdx (⟨2 * n - 1 - (M.partner (topIdx j)).val, by omega⟩ : Fin n) =
            M.partner (topIdx j) := Fin.ext (by dsimp [topIdx]; omega)
        ext; dsimp; rw [heq, M.partner_partner]; simp [topIdx]; omega
  have hbot_sum : (botCapLo M).card + botCapHi.card + (botThru M).card = n := by
    have hd1 : Disjoint (botCapLo M) botCapHi := by
      unfold botCapLo; rw [Finset.disjoint_filter]; intro i _ h1 h2; exact lt_asymm h1.1 h2
    have hd2 : Disjoint (botCapLo M ∪ botCapHi) (botThru M) := by
      rw [Finset.disjoint_left]
      intro i hi hT
      simp only [botCapLo, botCapHi, botThru, mem_union, mem_filter, mem_univ, true_and] at hi hT
      rcases hi with ⟨_, hlt⟩ | hlt
      · omega
      · have : (M.partner (botIdx i)).val < i.val := hlt; omega
    have hu : (botCapLo M ∪ botCapHi) ∪ botThru M = univ := by
      ext i
      simp only [botCapLo, botCapHi, botThru, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : n ≤ (M.partner (botIdx i)).val
      · exact Or.inr h
      · left
        rcases lt_trichotomy (botIdx i) (M.partner (botIdx i)) with hlt | heq | hgt
        · exact Or.inl ⟨hlt, by omega⟩
        · exact absurd heq.symm (M.no_fixed (botIdx i))
        · exact Or.inr hgt
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hu,
      card_univ, Fintype.card_fin]
  have htop_sum : (topCupLo M).card + topCupHi.card + topThru.card = n := by
    have hd1 : Disjoint (topCupLo M) topCupHi := by
      unfold topCupLo; rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2.1
    have hd2 : Disjoint (topCupLo M ∪ topCupHi) topThru := by
      rw [Finset.disjoint_left]
      intro j hj hT
      simp only [topCupLo, topCupHi, topThru, mem_union, mem_filter, mem_univ, true_and] at hj hT
      rcases hj with hlt | ⟨_, hge⟩
      · have hlt' : (topIdx j).val < (M.partner (topIdx j)).val := hlt
        simp only [topIdx_val] at hlt'; omega
      · omega
    have hu : (topCupLo M ∪ topCupHi) ∪ topThru = univ := by
      ext j
      simp only [topCupLo, topCupHi, topThru, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : (M.partner (topIdx j)).val < n
      · exact Or.inr h
      · left
        rcases lt_trichotomy (topIdx j) (M.partner (topIdx j)) with hlt | heq | hgt
        · exact Or.inl hlt
        · exact absurd heq.symm (M.no_fixed (topIdx j))
        · exact Or.inr ⟨hgt, by omega⟩
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hu,
      card_univ, Fintype.card_fin]
  exact ⟨by omega, by omega, by omega⟩

private theorem exists_bot_perm {n : ℕ} (M : NoncrossingMatching n) :
    ∃ (hr : 2 * (botCapLo M).card ≤ n) (eBT : Fin (n - 2 * (botCapLo M).card) ≃ botThru M)
      (τInv : Equiv.Perm (Fin n)),
      (∀ t : Fin (botCapLo M).card, M.partner (botIdx (τInv ⟨2 * t.val, by omega⟩)) =
        botIdx (τInv ⟨2 * t.val + 1, by omega⟩)) ∧
      (∀ s : Fin (n - 2 * (botCapLo M).card),
        τInv ⟨2 * (botCapLo M).card + s.val, by omega⟩ = (eBT s).val) := by
  let botCapHi : Finset (Fin n) := univ.filter fun i => M.partner (botIdx i) < botIdx i
  obtain ⟨hr, hBT_card, _⟩ := matching_cap_cup_cards M
  set r := (botCapLo M).card
  let eBL : Fin r ≃ botCapLo M := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let eBT : Fin (n - 2 * r) ≃ botThru M := (Fintype.equivFinOfCardEq (by simp [hBT_card])).symm
  have hBL_partner_lt : ∀ t : Fin r, (M.partner (botIdx (eBL t).val)).val < n := fun t =>
    (mem_filter.mp (eBL t).property).2.2
  let τInvFun : Fin n → Fin n := fun j =>
    if hj : j.val < 2 * r then
      if j.val % 2 = 0 then (eBL ⟨j.val / 2, by omega⟩).val
      else ⟨(M.partner (botIdx (eBL ⟨j.val / 2, by omega⟩).val)).val,
        hBL_partner_lt ⟨j.val / 2, by omega⟩⟩
    else (eBT ⟨j.val - 2 * r, by omega⟩).val
  have hτInv_inj : Function.Injective τInvFun := by
    have hmem_even : ∀ (t : Fin r), (eBL t).val ∈ botCapLo M := fun t => (eBL t).property
    have hmem_odd : ∀ (t : Fin r),
        (⟨(M.partner (botIdx (eBL t).val)).val, hBL_partner_lt t⟩ : Fin n) ∈ botCapHi := fun t => by
      have hprop := (mem_filter.mp (eBL t).property).2
      simp only [botCapHi, mem_filter, mem_univ, true_and]
      have heq : botIdx (⟨(M.partner (botIdx (eBL t).val)).val, hBL_partner_lt t⟩ : Fin n) =
          M.partner (botIdx (eBL t).val) := Fin.ext rfl
      rw [heq, M.partner_partner]; exact hprop.1
    have hmem_thru : ∀ (s : Fin (n - 2 * r)), (eBT s).val ∈ botThru M := fun s => (eBT s).property
    intro a b hab
    dsimp only [τInvFun] at hab
    by_cases ha : a.val < 2 * r <;> by_cases hb : b.val < 2 * r
    · simp only [ha, hb, ↓reduceDIte] at hab
      by_cases ha2 : a.val % 2 = 0 <;> by_cases hb2 : b.val % 2 = 0
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have := eBL.injective (Subtype.ext hab)
        have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have h1 := (mem_filter.mp (hmem_even ⟨a.val / 2, by omega⟩)).2.1
        have h2 := (mem_filter.mp (hmem_odd ⟨b.val / 2, by omega⟩)).2
        rw [hab] at h1; exact absurd h1 (lt_asymm h2)
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have h1 := (mem_filter.mp (hmem_odd ⟨a.val / 2, by omega⟩)).2
        have h2 := (mem_filter.mp (hmem_even ⟨b.val / 2, by omega⟩)).2.1
        rw [hab] at h1; exact absurd h1 (lt_asymm h2)
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have h1 : (M.partner (botIdx (eBL ⟨a.val / 2, by omega⟩).val)).val =
            (M.partner (botIdx (eBL ⟨b.val / 2, by omega⟩).val)).val :=
          congrArg (Fin.val : Fin n → ℕ) hab
        have h2 := eBL.injective
          (Subtype.ext (botIdx_injective n (M.partner_injective (Fin.ext h1))))
        have hv := congrArg Fin.val h2; dsimp at hv; exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hB := (mem_filter.mp (hmem_thru ⟨b.val - 2 * r, by omega⟩)).2
      by_cases ha2 : a.val % 2 = 0
      · simp only [ha2, ↓reduceIte] at hab
        have hA := (mem_filter.mp (hmem_even ⟨a.val / 2, by omega⟩)).2.2
        rw [hab] at hA; omega
      · simp only [ha2, ↓reduceIte] at hab
        have hA := (mem_filter.mp (hmem_odd ⟨a.val / 2, by omega⟩)).2
        rw [hab] at hA
        have hlt : (M.partner (botIdx (eBT ⟨b.val - 2 * r, by omega⟩).val)).val <
            (eBT ⟨b.val - 2 * r, by omega⟩).val := hA
        omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hA := (mem_filter.mp (hmem_thru ⟨a.val - 2 * r, by omega⟩)).2
      by_cases hb2 : b.val % 2 = 0
      · simp only [hb2, ↓reduceIte] at hab
        have hB := (mem_filter.mp (hmem_even ⟨b.val / 2, by omega⟩)).2.2
        rw [← hab] at hB; omega
      · simp only [hb2, ↓reduceIte] at hab
        have hB := (mem_filter.mp (hmem_odd ⟨b.val / 2, by omega⟩)).2
        rw [← hab] at hB
        have hlt : (M.partner (botIdx (eBT ⟨a.val - 2 * r, by omega⟩).val)).val <
            (eBT ⟨a.val - 2 * r, by omega⟩).val := hB
        omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := eBT.injective (Subtype.ext hab)
      have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
  let τInv : Equiv.Perm (Fin n) :=
    Equiv.ofBijective τInvFun (Finite.injective_iff_bijective.mp hτInv_inj)
  refine ⟨hr, eBT, τInv, ?_, ?_⟩
  · intro t
    have h0 : 2 * t.val < 2 * r := by omega
    have h1 : 2 * t.val + 1 < 2 * r := by omega
    have he0 : (2 * t.val) % 2 = 0 := by omega
    have ho1 : (2 * t.val + 1) % 2 ≠ 0 := by omega
    have hd0 : (⟨2 * t.val / 2, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * t.val + 1) / 2, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
    ext
    change (M.partner (botIdx (τInvFun ⟨2 * t.val, by omega⟩))).val =
      (botIdx (τInvFun ⟨2 * t.val + 1, by omega⟩)).val
    simp only [τInvFun, h0, h1, he0, ho1, ↓reduceDIte, ↓reduceIte, hd0, hd1, botIdx_val]
  · intro s
    have hge : ¬ (2 * r + s.val < 2 * r) := by omega
    have hsub : (⟨2 * r + s.val - 2 * r, by omega⟩ : Fin (n - 2 * r)) = s :=
      Fin.ext (by dsimp; omega)
    change τInvFun ⟨2 * r + s.val, by omega⟩ = (eBT s).val
    simp only [τInvFun, hge, ↓reduceDIte, hsub]

private theorem exists_top_perm {n : ℕ} (M : NoncrossingMatching n)
    (eBT : Fin (n - 2 * (botCapLo M).card) ≃ botThru M) :
    ∃ (hr : 2 * (botCapLo M).card ≤ n) (σ : Equiv.Perm (Fin n)),
      (∀ t : Fin (botCapLo M).card, M.partner (topIdx (σ ⟨2 * t.val, by omega⟩)) =
        topIdx (σ ⟨2 * t.val + 1, by omega⟩)) ∧
      (∀ s : Fin (n - 2 * (botCapLo M).card), M.partner (botIdx (eBT s).val) =
        topIdx (σ ⟨2 * (botCapLo M).card + s.val, by omega⟩)) := by
  let topCupHi : Finset (Fin n) :=
    univ.filter fun j => M.partner (topIdx j) < topIdx j ∧ n ≤ (M.partner (topIdx j)).val
  let topThru : Finset (Fin n) := univ.filter fun j => (M.partner (topIdx j)).val < n
  obtain ⟨hr, _, hTL_card⟩ := matching_cap_cup_cards M
  let r := (botCapLo M).card
  let eTL : Fin r ≃ topCupLo M := (Fintype.equivFinOfCardEq (by simp [r, hTL_card])).symm
  have hTL_partner_ge : ∀ t : Fin r, n ≤ (M.partner (topIdx (eTL t).val)).val := fun t => by
    have hlt : (topIdx (eTL t).val).val < (M.partner (topIdx (eTL t).val)).val :=
      (mem_filter.mp (eTL t).property).2
    simp only [topIdx_val] at hlt; omega
  have hBT_partner_ge : ∀ s : Fin (n - 2 * r), n ≤ (M.partner (botIdx (eBT s).val)).val := fun s =>
    (mem_filter.mp (eBT s).property).2
  let σFun : Fin n → Fin n := fun j =>
    if hj : j.val < 2 * r then
      if j.val % 2 = 0 then (eTL ⟨j.val / 2, by omega⟩).val
      else ⟨2 * n - 1 - (M.partner (topIdx (eTL ⟨j.val / 2, by omega⟩).val)).val,
        by have := hTL_partner_ge ⟨j.val / 2, by omega⟩; omega⟩
    else ⟨2 * n - 1 - (M.partner (botIdx (eBT ⟨j.val - 2 * r, by omega⟩).val)).val,
      by have := hBT_partner_ge ⟨j.val - 2 * r, by omega⟩; omega⟩
  have hσ_inj : Function.Injective σFun := by
    have hmem_even : ∀ (t : Fin r), (eTL t).val ∈ topCupLo M := fun t => (eTL t).property
    have hmem_odd : ∀ (t : Fin r),
        (⟨2 * n - 1 - (M.partner (topIdx (eTL t).val)).val,
          by have := hTL_partner_ge t; omega⟩ : Fin n) ∈ topCupHi := fun t => by
      have hprop := (mem_filter.mp (eTL t).property).2
      have hge := hTL_partner_ge t
      simp only [topCupHi, mem_filter, mem_univ, true_and]
      have heq : topIdx (⟨2 * n - 1 - (M.partner (topIdx (eTL t).val)).val, by omega⟩ : Fin n) =
          M.partner (topIdx (eTL t).val) := Fin.ext (by dsimp [topIdx]; omega)
      rw [heq, M.partner_partner]; exact ⟨hprop, by simp [topIdx]; omega⟩
    have hmem_thru : ∀ (s : Fin (n - 2 * r)),
        (⟨2 * n - 1 - (M.partner (botIdx (eBT s).val)).val,
          by have := hBT_partner_ge s; omega⟩ : Fin n) ∈ topThru := fun s => by
      have hge := hBT_partner_ge s
      simp only [topThru, mem_filter, mem_univ, true_and]
      have heq : topIdx (⟨2 * n - 1 - (M.partner (botIdx (eBT s).val)).val, by omega⟩ : Fin n) =
          M.partner (botIdx (eBT s).val) := Fin.ext (by dsimp [topIdx]; omega)
      rw [heq, M.partner_partner]; exact (eBT s).val.isLt
    intro a b hab
    dsimp only [σFun] at hab
    by_cases ha : a.val < 2 * r <;> by_cases hb : b.val < 2 * r
    · simp only [ha, hb, ↓reduceDIte] at hab
      by_cases ha2 : a.val % 2 = 0 <;> by_cases hb2 : b.val % 2 = 0
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have := eTL.injective (Subtype.ext hab)
        have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have h1 := (mem_filter.mp (hmem_even ⟨a.val / 2, by omega⟩)).2
        have h2 := (mem_filter.mp (hmem_odd ⟨b.val / 2, by omega⟩)).2.1
        rw [hab] at h1; exact absurd h1 (lt_asymm h2)
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have h1 := (mem_filter.mp (hmem_odd ⟨a.val / 2, by omega⟩)).2.1
        have h2 := (mem_filter.mp (hmem_even ⟨b.val / 2, by omega⟩)).2
        rw [hab] at h1; exact absurd h1 (lt_asymm h2)
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have h1 : 2 * n - 1 - (M.partner (topIdx (eTL ⟨a.val / 2, by omega⟩).val)).val =
            2 * n - 1 - (M.partner (topIdx (eTL ⟨b.val / 2, by omega⟩).val)).val :=
          congrArg (Fin.val : Fin n → ℕ) hab
        have hpa := (M.partner (topIdx (eTL ⟨a.val / 2, by omega⟩).val)).isLt
        have hpb := (M.partner (topIdx (eTL ⟨b.val / 2, by omega⟩).val)).isLt
        have hsub : (M.partner (topIdx (eTL ⟨a.val / 2, by omega⟩).val)).val =
            (M.partner (topIdx (eTL ⟨b.val / 2, by omega⟩).val)).val := by omega
        have h2 := eTL.injective
          (Subtype.ext (topIdx_injective n (M.partner_injective (Fin.ext hsub))))
        have hv : a.val / 2 = b.val / 2 := congrArg Fin.val h2
        exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hB := (mem_filter.mp (hmem_thru ⟨b.val - 2 * r, by omega⟩)).2
      by_cases ha2 : a.val % 2 = 0
      · simp only [ha2, ↓reduceIte] at hab
        have hA := (mem_filter.mp (hmem_even ⟨a.val / 2, by omega⟩)).2
        rw [hab] at hA
        have hlt : (topIdx _).val < (M.partner (topIdx _)).val := hA
        have hge : n ≤ (topIdx
            (⟨2 * n - 1 - (M.partner (botIdx (eBT ⟨b.val - 2 * r, by omega⟩).val)).val,
              by have := hBT_partner_ge ⟨b.val - 2 * r, by omega⟩; omega⟩ : Fin n)).val := by
          have hltp := (M.partner (botIdx (eBT ⟨b.val - 2 * r, by omega⟩).val)).isLt
          have hgep := hBT_partner_ge ⟨b.val - 2 * r, by omega⟩
          simp only [topIdx_val]; omega
        omega
      · simp only [ha2, ↓reduceIte] at hab
        have hA := (mem_filter.mp (hmem_odd ⟨a.val / 2, by omega⟩)).2.2
        rw [hab] at hA; omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hA := (mem_filter.mp (hmem_thru ⟨a.val - 2 * r, by omega⟩)).2
      by_cases hb2 : b.val % 2 = 0
      · simp only [hb2, ↓reduceIte] at hab
        have hB := (mem_filter.mp (hmem_even ⟨b.val / 2, by omega⟩)).2
        rw [← hab] at hB
        have hlt : (topIdx _).val < (M.partner (topIdx _)).val := hB
        have hge : n ≤ (topIdx
            (⟨2 * n - 1 - (M.partner (botIdx (eBT ⟨a.val - 2 * r, by omega⟩).val)).val,
              by have := hBT_partner_ge ⟨a.val - 2 * r, by omega⟩; omega⟩ : Fin n)).val := by
          have hltp := (M.partner (botIdx (eBT ⟨a.val - 2 * r, by omega⟩).val)).isLt
          have hgep := hBT_partner_ge ⟨a.val - 2 * r, by omega⟩
          simp only [topIdx_val]; omega
        omega
      · simp only [hb2, ↓reduceIte] at hab
        have hB := (mem_filter.mp (hmem_odd ⟨b.val / 2, by omega⟩)).2.2
        rw [← hab] at hB; omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have h1 : 2 * n - 1 - (M.partner (botIdx (eBT ⟨a.val - 2 * r, by omega⟩).val)).val =
          2 * n - 1 - (M.partner (botIdx (eBT ⟨b.val - 2 * r, by omega⟩).val)).val :=
        congrArg (Fin.val : Fin n → ℕ) hab
      have hpa := (M.partner (botIdx (eBT ⟨a.val - 2 * r, by omega⟩).val)).isLt
      have hpb := (M.partner (botIdx (eBT ⟨b.val - 2 * r, by omega⟩).val)).isLt
      have hsub : (M.partner (botIdx (eBT ⟨a.val - 2 * r, by omega⟩).val)).val =
          (M.partner (botIdx (eBT ⟨b.val - 2 * r, by omega⟩).val)).val := by omega
      have h2 := eBT.injective
        (Subtype.ext (botIdx_injective n (M.partner_injective (Fin.ext hsub))))
      have hv : a.val - 2 * r = b.val - 2 * r := congrArg Fin.val h2
      exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨hr, σ, ?_, ?_⟩
  · intro t
    have h0 : 2 * t.val < 2 * r := by omega
    have h1 : 2 * t.val + 1 < 2 * r := by omega
    have he0 : (2 * t.val) % 2 = 0 := by omega
    have ho1 : (2 * t.val + 1) % 2 ≠ 0 := by omega
    have hd0 : (⟨2 * t.val / 2, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * t.val + 1) / 2, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
    have hge := hTL_partner_ge t
    ext
    change (M.partner (topIdx (σFun ⟨2 * t.val, by omega⟩))).val =
      (topIdx (σFun ⟨2 * t.val + 1, by omega⟩)).val
    simp only [σFun, h0, h1, he0, ho1, ↓reduceDIte, ↓reduceIte, hd0, hd1, topIdx_val]
    have hlt := (M.partner (topIdx (eTL t).val)).isLt
    omega
  · intro s
    have hge : ¬ (2 * r + s.val < 2 * r) := by omega
    have hsub : (⟨2 * r + s.val - 2 * r, by omega⟩ : Fin (n - 2 * r)) = s :=
      Fin.ext (by dsimp; omega)
    have hgep := hBT_partner_ge s
    ext
    change (M.partner (botIdx (eBT s).val)).val = (topIdx (σFun ⟨2 * r + s.val, by omega⟩)).val
    simp only [σFun, hge, ↓reduceDIte, hsub, topIdx_val]
    have hlt := (M.partner (botIdx (eBT s).val)).isLt
    omega

private theorem matching_rep_even_injective {n r : ℕ} (M : NoncrossingMatching n)
    (hr : 2 * r ≤ n) (τInv σ : Equiv.Perm (Fin n))
    (hτ_bot : ∀ t : Fin r,
      M.partner (botIdx (τInv ⟨2 * t.val, by omega⟩)) = botIdx (τInv ⟨2 * t.val + 1, by omega⟩))
    (hσ_top : ∀ t : Fin r,
      M.partner (topIdx (σ ⟨2 * t.val, by omega⟩)) = topIdx (σ ⟨2 * t.val + 1, by omega⟩))
    (hthru : ∀ s : Fin (n - 2 * r),
      M.partner (botIdx (τInv ⟨2 * r + s.val, by omega⟩)) = topIdx (σ ⟨2 * r + s.val, by omega⟩)) :
    let rep : Fin n → Fin (2 * n) := fun j =>
      if h1 : j.val < r then botIdx (τInv ⟨2 * j.val, by omega⟩)
      else if h2 : j.val < 2 * r then topIdx (σ ⟨2 * (j.val - r), by omega⟩)
      else botIdx (τInv j)
    Function.Injective (fun j : Fin n => arcEvenIdx M (rep j)) := by
  intro rep
  have hpair_ne : ∀ a b : Fin n, a ≠ b → rep a ≠ rep b ∧ rep a ≠ M.partner (rep b) := by
    intro a b hab
    have hsame_arc : ∀ x y : Fin n, (rep x = rep y ∨ rep x = M.partner (rep y)) → x = y := by
      intro x y hxy
      by_cases hx1 : x.val < r <;> by_cases hy1 : y.val < r
      · simp only [rep, hx1, hy1, ↓reduceDIte] at hxy
        rcases hxy with h | h
        · have := τInv.injective (botIdx_injective n h)
          have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
        · rw [hτ_bot ⟨y.val, hy1⟩] at h
          have := τInv.injective (botIdx_injective n h)
          have hv := congrArg Fin.val this; dsimp at hv; omega
      · by_cases hy2 : y.val < 2 * r
        · simp only [rep, hx1, hy1, hy2, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · exact absurd h (botIdx_ne_topIdx _ _)
          · rw [hσ_top ⟨y.val - r, by omega⟩] at h
            exact absurd h (botIdx_ne_topIdx _ _)
        · simp only [rep, hx1, hy1, hy2, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · have := τInv.injective (botIdx_injective n h)
            have hv := congrArg Fin.val this; dsimp at hv; omega
          · have hy_eq : y = ⟨2 * r + (y.val - 2 * r), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hy_eq, hthru ⟨y.val - 2 * r, by omega⟩] at h
            exact absurd h (botIdx_ne_topIdx _ _)
      · by_cases hx2 : x.val < 2 * r
        · simp only [rep, hx1, hx2, hy1, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · exact absurd h.symm (botIdx_ne_topIdx _ _)
          · rw [hτ_bot ⟨y.val, hy1⟩] at h
            exact absurd h.symm (botIdx_ne_topIdx _ _)
        · simp only [rep, hx1, hx2, hy1, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · have := τInv.injective (botIdx_injective n h)
            have hv := congrArg Fin.val this; dsimp at hv; omega
          · rw [hτ_bot ⟨y.val, hy1⟩] at h
            have := τInv.injective (botIdx_injective n h)
            have hv := congrArg Fin.val this; dsimp at hv; omega
      · by_cases hx2 : x.val < 2 * r <;> by_cases hy2 : y.val < 2 * r
        · simp only [rep, hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · have := σ.injective (topIdx_injective n h)
            have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
          · rw [hσ_top ⟨y.val - r, by omega⟩] at h
            have := σ.injective (topIdx_injective n h)
            have hv := congrArg Fin.val this; dsimp at hv; omega
        · simp only [rep, hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · exact absurd h.symm (botIdx_ne_topIdx _ _)
          · have hy_eq : y = ⟨2 * r + (y.val - 2 * r), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hy_eq, hthru ⟨y.val - 2 * r, by omega⟩] at h
            have := σ.injective (topIdx_injective n h)
            have hv := congrArg Fin.val this; dsimp at hv; omega
        · simp only [rep, hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · exact absurd h (botIdx_ne_topIdx _ _)
          · rw [hσ_top ⟨y.val - r, by omega⟩] at h
            exact absurd h (botIdx_ne_topIdx _ _)
        · simp only [rep, hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · exact τInv.injective (botIdx_injective n h)
          · have hy_eq : y = ⟨2 * r + (y.val - 2 * r), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hy_eq, hthru ⟨y.val - 2 * r, by omega⟩] at h
            exact absurd h (botIdx_ne_topIdx _ _)
    exact ⟨fun h => hab (hsame_arc a b (Or.inl h)), fun h => hab (hsame_arc a b (Or.inr h))⟩
  intro a b hab
  by_contra hne
  obtain ⟨h1, h2⟩ := hpair_ne a b hne
  have hev : evenIdx (arcEvenIdx M (rep a)) = evenIdx (arcEvenIdx M (rep b)) :=
    congrArg evenIdx hab
  have hcase : ∀ z : Fin (2 * n), evenIdx (arcEvenIdx M z) = z ∨
      evenIdx (arcEvenIdx M z) = M.partner z := fun z => by
    unfold arcEvenIdx
    by_cases h : z.val % 2 = 0
    · left; simp only [h, ↓reduceIte]; exact Fin.ext (by simp [evenIdx]; omega)
    · right; simp only [h, ↓reduceIte]
      have hp : (M.partner z).val % 2 = 0 := by have := M.partner_parity z; omega
      exact Fin.ext (by simp [evenIdx]; omega)
  rcases hcase (rep a) with ha | ha <;> rcases hcase (rep b) with hb | hb
  · rw [ha, hb] at hev; exact h1 hev
  · rw [ha, hb] at hev; exact h2 hev
  · rw [ha, hb] at hev
    exact h2 (by rw [← M.partner_partner (rep a), hev])
  · rw [ha, hb] at hev; exact h1 (M.partner_injective hev)

/-- **Integral Temperley–Lieb Factorization**: over ANY commutative ring `k`, every planar tangle
diagram operator `tangleDiagramOp k M` lies in the Temperley–Lieb subalgebra `tlSubalgebra k n`. -/
theorem tangleDiagramOp_mem_tlSubalgebra {n : ℕ} (M : NoncrossingMatching n) :
    tangleDiagramOp k M ∈ tlSubalgebra k n := by
  obtain ⟨hr, eBT, τInv, hτ_bot, hτ_thru⟩ := exists_bot_perm M
  obtain ⟨_, σ, hσ_top, hσ_thru⟩ := exists_top_perm M eBT
  set r := (botCapLo M).card
  have hthru : ∀ s : Fin (n - 2 * r),
      M.partner (botIdx (τInv ⟨2 * r + s.val, by omega⟩)) =
        topIdx (σ ⟨2 * r + s.val, by omega⟩) := fun s => by
    rw [hτ_thru s, hσ_thru s]
  let τ : Equiv.Perm (Fin n) := τInv.symm
  let rep : Fin n → Fin (2 * n) := fun j =>
    if h1 : j.val < r then botIdx (τInv ⟨2 * j.val, by omega⟩)
    else if h2 : j.val < 2 * r then topIdx (σ ⟨2 * (j.val - r), by omega⟩)
    else botIdx (τInv j)
  have hrep_even_inj : Function.Injective (fun j : Fin n => arcEvenIdx M (rep j)) :=
    matching_rep_even_injective M hr τInv σ hτ_bot hσ_top hthru
  let eRep : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun j => arcEvenIdx M (rep j))
      (Finite.injective_iff_bijective.mp hrep_even_inj)
  set T : Module.End k (TensorPower k n) :=
    permOp k n σ * disjointCupCapProd k n r hr * permOp k n τ
  set ε : k := ∏ j : Fin n, orientSign k (rep j)
  have hε_sq : ε * ε = 1 := by
    dsimp only [ε]; rw [← Finset.prod_mul_distrib]; simp [orientSign_mul_self]
  have hbend : bendEquiv k n T = ε • matchingTensor k M := by
    ext w
    rw [bendEquiv_apply, Pi.smul_apply, smul_eq_mul]
    have hT_apply : T (Pi.single (botWord w) 1) (topWord w) =
        disjointCupCapProd k n r hr (Pi.single (fun j => botWord w (τInv j)) 1)
          (fun j => topWord w (σ j)) := by
      dsimp only [T]
      rw [mul_assoc, mul_apply_eq_comp, permOp_apply, mul_apply_eq_comp, permOp_single]
      rfl
    rw [hT_apply, disjointCupCapProd_single]
    have hflip_split : (∏ i : Fin n, flipSign k (w (botIdx i))) =
        (∏ t : Fin r, flipSign k (w (botIdx (τInv ⟨2 * t.val, by omega⟩))) *
          flipSign k (w (botIdx (τInv ⟨2 * t.val + 1, by omega⟩)))) *
        (∏ s : Fin (n - 2 * r), flipSign k (w (botIdx (τInv ⟨2 * r + s.val, by omega⟩)))) := by
      rw [← Equiv.prod_comp τInv]
      let eIdx : Fin r ⊕ Fin r ⊕ Fin (n - 2 * r) ≃ Fin n :=
        { toFun := fun x => match x with
            | Sum.inl t => ⟨2 * t.val, by omega⟩
            | Sum.inr (Sum.inl t) => ⟨2 * t.val + 1, by omega⟩
            | Sum.inr (Sum.inr s) => ⟨2 * r + s.val, by omega⟩
          invFun := fun j =>
            if h1 : j.val < 2 * r then
              if j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩
              else Sum.inr (Sum.inl ⟨j.val / 2, by omega⟩)
            else Sum.inr (Sum.inr ⟨j.val - 2 * r, by omega⟩)
          left_inv := fun x => by
            rcases x with t | t | s
            · have h1 : 2 * t.val < 2 * r := by omega
              have h2 : (2 * t.val) % 2 = 0 := by omega
              simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; congr 1; ext; dsimp; omega
            · have h1 : 2 * t.val + 1 < 2 * r := by omega
              have h2 : (2 * t.val + 1) % 2 ≠ 0 := by omega
              simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; congr 2; ext; dsimp; omega
            · have h1 : ¬ (2 * r + s.val < 2 * r) := by omega
              simp only [h1, ↓reduceDIte]; congr 2; ext; dsimp; omega
          right_inv := fun j => by
            by_cases h1 : j.val < 2 * r
            · by_cases h2 : j.val % 2 = 0
              · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; ext; dsimp; omega
              · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; ext; dsimp; omega
            · simp only [h1, ↓reduceDIte]; ext; dsimp; omega }
      rw [← Equiv.prod_comp eIdx, Fintype.prod_sum_type, Fintype.prod_sum_type,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      rfl
    have htail_prod : (if ∀ j : Fin n, 2 * r ≤ j.val →
          botWord w (τInv j) = topWord w (σ j) then (1 : k) else 0) =
        ∏ s : Fin (n - 2 * r),
          if botWord w (τInv ⟨2 * r + s.val, by omega⟩) =
            topWord w (σ ⟨2 * r + s.val, by omega⟩) then (1 : k) else 0 := by
      split_ifs with hall
      · symm
        refine Finset.prod_eq_one fun s _ => ?_
        have hs := hall ⟨2 * r + s.val, by omega⟩ (by dsimp; omega)
        simp only [hs, ↓reduceIte]
      · push Not at hall
        rcases hall with ⟨j, hj, hne⟩
        symm
        refine Finset.prod_eq_zero (mem_univ (⟨j.val - 2 * r, by omega⟩ : Fin (n - 2 * r))) ?_
        have hjeq : (⟨2 * r + (j.val - 2 * r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        rw [hjeq, ite_eq_right_iff]; exact fun h => absurd h hne
    rw [hflip_split, htail_prod]
    have hLHS :
        ((∏ t : Fin r, flipSign k (w (botIdx (τInv ⟨2 * t.val, by omega⟩))) *
            flipSign k (w (botIdx (τInv ⟨2 * t.val + 1, by omega⟩)))) *
          (∏ s : Fin (n - 2 * r),
            flipSign k (w (botIdx (τInv ⟨2 * r + s.val, by omega⟩))))) *
        ((∏ t : Fin r,
          if topWord w (σ ⟨2 * t.val, by omega⟩) =
              topWord w (σ ⟨2 * t.val + 1, by omega⟩) then (0 : k)
          else if botWord w (τInv ⟨2 * t.val, by omega⟩) =
                topWord w (σ ⟨2 * t.val, by omega⟩) ∧
              botWord w (τInv ⟨2 * t.val + 1, by omega⟩) =
                topWord w (σ ⟨2 * t.val + 1, by omega⟩) then 1
          else if botWord w (τInv ⟨2 * t.val, by omega⟩) =
                topWord w (σ ⟨2 * t.val + 1, by omega⟩) ∧
              botWord w (τInv ⟨2 * t.val + 1, by omega⟩) =
                topWord w (σ ⟨2 * t.val, by omega⟩) then -1
          else 0) *
        (∏ s : Fin (n - 2 * r),
          if botWord w (τInv ⟨2 * r + s.val, by omega⟩) =
            topWord w (σ ⟨2 * r + s.val, by omega⟩) then (1 : k) else 0)) =
        (∏ t : Fin r,
          arcCoeff k (w (botIdx (τInv ⟨2 * t.val, by omega⟩)))
            (w (botIdx (τInv ⟨2 * t.val + 1, by omega⟩))) *
          arcCoeff k (w (topIdx (σ ⟨2 * t.val, by omega⟩)))
            (w (topIdx (σ ⟨2 * t.val + 1, by omega⟩)))) *
        (∏ s : Fin (n - 2 * r),
          arcCoeff k (w (botIdx (τInv ⟨2 * r + s.val, by omega⟩)))
            (w (topIdx (σ ⟨2 * r + s.val, by omega⟩)))) := by
      rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        exact cupCap_four_bool k _ _ _ _
      · refine Finset.prod_congr rfl fun s _ => ?_
        exact thru_two_bool k _ _
    rw [hLHS, Finset.prod_mul_distrib]
    have hrep_prod :
        (∏ j : Fin n, arcCoeff k (w (rep j)) (w (M.partner (rep j)))) =
        ((∏ t : Fin r,
          arcCoeff k (w (botIdx (τInv ⟨2 * t.val, by omega⟩)))
            (w (botIdx (τInv ⟨2 * t.val + 1, by omega⟩)))) *
        (∏ t : Fin r,
          arcCoeff k (w (topIdx (σ ⟨2 * t.val, by omega⟩)))
            (w (topIdx (σ ⟨2 * t.val + 1, by omega⟩))))) *
        (∏ s : Fin (n - 2 * r),
          arcCoeff k (w (botIdx (τInv ⟨2 * r + s.val, by omega⟩)))
            (w (topIdx (σ ⟨2 * r + s.val, by omega⟩)))) := by
      let eRepIdx : Fin r ⊕ Fin r ⊕ Fin (n - 2 * r) ≃ Fin n :=
        { toFun := fun x => match x with
            | Sum.inl t => ⟨t.val, by omega⟩
            | Sum.inr (Sum.inl t) => ⟨r + t.val, by omega⟩
            | Sum.inr (Sum.inr s) => ⟨2 * r + s.val, by omega⟩
          invFun := fun j =>
            if h1 : j.val < r then Sum.inl ⟨j.val, h1⟩
            else if h2 : j.val < 2 * r then Sum.inr (Sum.inl ⟨j.val - r, by omega⟩)
            else Sum.inr (Sum.inr ⟨j.val - 2 * r, by omega⟩)
          left_inv := fun x => by
            rcases x with t | t | s
            · simp [t.isLt]
            · have h1 : ¬ (r + t.val < r) := by omega
              have h2 : r + t.val < 2 * r := by omega
              simp only [h1, h2, ↓reduceDIte]; congr 2; ext; dsimp; omega
            · have h1 : ¬ (2 * r + s.val < r) := by omega
              have h2 : ¬ (2 * r + s.val < 2 * r) := by omega
              simp only [h1, h2, ↓reduceDIte]; congr 2; ext; dsimp; omega
          right_inv := fun j => by
            by_cases h1 : j.val < r
            · simp [h1]
            · by_cases h2 : j.val < 2 * r
              · simp only [h1, h2, ↓reduceDIte]; ext; dsimp; omega
              · simp only [h1, h2, ↓reduceDIte]; ext; dsimp; omega }
      rw [← Equiv.prod_comp eRepIdx, Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun t _ => ?_
          have h1 : t.val < r := t.isLt
          change arcCoeff k (w (rep ⟨t.val, by omega⟩))
            (w (M.partner (rep ⟨t.val, by omega⟩))) = _
          simp only [rep, h1, ↓reduceDIte, hτ_bot t]
        · refine Finset.prod_congr rfl fun t _ => ?_
          have h1 : ¬ (r + t.val < r) := by omega
          have h2 : r + t.val < 2 * r := by omega
          have hsub : r + t.val - r = t.val := by omega
          change arcCoeff k (w (rep ⟨r + t.val, by omega⟩))
            (w (M.partner (rep ⟨r + t.val, by omega⟩))) = _
          simp only [rep, h1, h2, ↓reduceDIte, hsub, hσ_top t]
      · refine Finset.prod_congr rfl fun s _ => ?_
        have h1 : ¬ (2 * r + s.val < r) := by omega
        have h2 : ¬ (2 * r + s.val < 2 * r) := by omega
        change arcCoeff k (w (rep ⟨2 * r + s.val, by omega⟩))
          (w (M.partner (rep ⟨2 * r + s.val, by omega⟩))) = _
        simp only [rep, h1, h2, ↓reduceDIte, hthru s]
    rw [← hrep_prod]
    calc
      (∏ j : Fin n, arcCoeff k (w (rep j)) (w (M.partner (rep j))))
          = ∏ j : Fin n,
              (orientSign k (rep j) *
                arcCoeff k (w (evenIdx (arcEvenIdx M (rep j))))
                  (w (M.partner (evenIdx (arcEvenIdx M (rep j)))))) :=
            Finset.prod_congr rfl fun j _ => arcCoeff_eq_orientSign_mul k M (rep j) w
      _ = ε * ∏ j : Fin n,
            arcCoeff k (w (evenIdx (eRep j))) (w (M.partner (evenIdx (eRep j)))) := by
            rw [Finset.prod_mul_distrib]; rfl
      _ = ε * matchingTensor k M w := by
            rw [Equiv.prod_comp eRep
              (fun i => arcCoeff k (w (evenIdx i)) (w (M.partner (evenIdx i))))]
            rfl
  have htangle : tangleDiagramOp k M = ε • T := by
    apply (bendEquiv k n).injective
    rw [bendEquiv_tangleDiagramOp, map_smul, hbend, smul_smul, hε_sq, one_smul]
  rw [htangle]
  exact Subalgebra.smul_mem _ (mul_mem (mul_mem (permOp_mem_tlSubalgebra k n σ)
    (disjointCupCapProd_mem_tlSubalgebra k n r hr)) (permOp_mem_tlSubalgebra k n τ)) ε

/-- **Temperley–Lieb Schur–Weyl Duality for `sl₂`**: over any characteristic-zero field `K`, the
Temperley–Lieb subalgebra `tlSubalgebra K n` coincides with the full `sl₂`-commutant
`sl2EndSubalgebra K n`. -/
theorem tlSubalgebra_eq_sl2EndSubalgebra {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    tlSubalgebra K n = sl2EndSubalgebra K n := by
  refine le_antisymm (tlSubalgebra_le_sl2EndSubalgebra K n) ?_
  intro T hT
  set b := sl2EndBasisTangleDiagramOp (K := K) n
  have hrep : (⟨T, hT⟩ : sl2EndSubalgebra K n) = ∑ M : NoncrossingMatching n,
      (b.repr ⟨T, hT⟩ M) • b M := (b.sum_repr ⟨T, hT⟩).symm
  have hT_eq : T = ∑ M : NoncrossingMatching n, (b.repr ⟨T, hT⟩ M) • tangleDiagramOp K M := by
    have hval := congrArg (sl2EndSubalgebra K n).val hrep
    rw [map_sum] at hval
    simp only [map_smul, Subalgebra.coe_val, b, sl2EndBasisTangleDiagramOp_apply] at hval
    exact hval
  rw [hT_eq]
  exact sum_mem fun M _ =>
    Subalgebra.smul_mem _ (tangleDiagramOp_mem_tlSubalgebra K M) _

/-- Over any characteristic-zero field `K`, `dim_K tlSubalgebra K n = catalan n`. -/
theorem finrank_tlSubalgebra {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    Module.finrank K (tlSubalgebra K n) = catalan n := by
  rw [tlSubalgebra_eq_sl2EndSubalgebra, finrank_sl2EndSubalgebra]

end SchurWeylDuality

end ExoticS4.SchurWeylSL2
