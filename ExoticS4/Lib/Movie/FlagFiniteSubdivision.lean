module

public import ExoticS4.Lib.Movie.FlagSubinterval
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Infinite

/-! # Finite subdivision away from the exceptional times (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {s : ℝ} {k : ℕ}

/-- A cut between two different events can be chosen away from every event
in the family (F l.599–601). -/
theorem cut_between (hg : FlagGeneric A) {a b : ℝ}
    (h : ¬∀ p q : ExceptionalPoint A, p.parameter ∈ Ioo a b → q.parameter ∈ Ioo a b → p = q) :
    ∃ t ∈ Ioo a b, A.IsNonexceptional t ∧
      (∃ p : ExceptionalPoint A, p.parameter ∈ Ioo a t) ∧
      (∃ q : ExceptionalPoint A, q.parameter ∈ Ioo t b) := by
  have step (p q : ExceptionalPoint A) (hp : p.parameter ∈ Ioo a b)
      (hq : q.parameter ∈ Ioo a b) (hne : p.parameter < q.parameter) :
      ∃ t ∈ Ioo a b, A.IsNonexceptional t ∧
        (∃ p : ExceptionalPoint A, p.parameter ∈ Ioo a t) ∧
        (∃ q : ExceptionalPoint A, q.parameter ∈ Ioo t b) := by
    have hf := hg.finite_exceptional.image (fun r : ExceptionalPoint A => r.parameter)
    obtain ⟨t, ht, hn⟩ := not_subset.mp (fun hs => Ioo_infinite hne (hf.subset hs))
    exact ⟨t, ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩, fun r e => hn ⟨r, mem_univ _, e⟩,
      ⟨p, hp.1, ht.1⟩, ⟨q, ht.2, hq.2⟩⟩
  by_contra hn
  apply h
  intro p q hp hq
  rcases lt_trichotomy p.parameter q.parameter with h | h | h
  · exact (hn (step p q hp hq h)).elim
  · exact hg.separated_exceptional_times h
  · exact (hn (step q p hq hp h)).elim

/-- A transitive comparison proved for subintervals containing at most
one exceptional point holds for the full generic family. The induction
counts actual exceptional points, so no bound on the number of ordinary
events in a slice is needed (F l.599–601). -/
theorem subdivide (hg : FlagGeneric A) (P : ℝ → ℝ → Prop)
    (step : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → A.IsNonexceptional a → A.IsNonexceptional b →
      (∀ p q : ExceptionalPoint A, p.parameter ∈ Ioo a b → q.parameter ∈ Ioo a b → p = q) → P a b)
    (join : ∀ a t b, 0 ≤ a → a < t → t < b → b ≤ 1 → A.IsNonexceptional t →
      P a t → P t b → P a b) : P 0 1 := by
  let E (a b : ℝ) := {q : ExceptionalPoint A | q.parameter ∈ Ioo a b}
  have aux (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
      (h₀ : A.IsNonexceptional a) (h₁ : A.IsNonexceptional b) (he : (E a b).ncard = n) :
      P a b := by
    induction n using Nat.strong_induction_on generalizing a b with
    | ind n ih =>
      by_cases hu : ∀ p q : ExceptionalPoint A, p.parameter ∈ Ioo a b →
          q.parameter ∈ Ioo a b → p = q
      · exact step _ _ ha hab hb h₀ h₁ hu
      obtain ⟨t, ht, hne, ⟨p, hp⟩, q, hq⟩ := cut_between hg hu
      have hf : (E a b).Finite := hg.finite_exceptional.subset (subset_univ _)
      have hl : E a t ⊂ E a b := by
        apply (Set.ssubset_iff_of_subset (s := E a t) (t := E a b)
          (fun _ h => ⟨h.1, h.2.trans ht.2⟩)).mpr
        exact ⟨q, ⟨ht.1.trans hq.1, hq.2⟩, fun h => hq.1.not_gt h.2⟩
      have hr : E t b ⊂ E a b := by
        apply (Set.ssubset_iff_of_subset (s := E t b) (t := E a b)
          (fun _ h => ⟨ht.1.trans h.1, h.2⟩)).mpr
        exact ⟨p, ⟨hp.1, hp.2.trans ht.2⟩, fun h => hp.2.not_gt h.1⟩
      exact join _ _ _ ha ht.1 ht.2 hb hne
        (ih _ ((ncard_lt_ncard hl hf).trans_eq he) a t ha ht.1 (ht.2.le.trans hb) h₀ hne rfl)
        (ih _ ((ncard_lt_ncard hr hf).trans_eq he) t b (ha.trans ht.1.le) ht.2 hb hne h₁ rfl)
  exact aux _ 0 1 le_rfl zero_lt_one le_rfl (fun p => p.active.1.ne')
    (fun p => p.active.2.ne) rfl

end ExoticS4.Movie.FlagFamily
