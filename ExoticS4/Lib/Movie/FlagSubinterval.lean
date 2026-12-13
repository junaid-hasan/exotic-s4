module

public import ExoticS4.Lib.Movie.FlagAffineGeneric
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Infinite

/-! # Generic subintervals and finite subdivision (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Restriction to a single geometric movie move -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {s : ℝ} {k : ℕ}

/-- Affine time on a subinterval (F l.599–601). -/
def elapsed (a b t : ℝ) := a + (b - a) * t

theorem elapsed_zero (a b : ℝ) : elapsed a b 0 = a := by simp [elapsed]
theorem elapsed_one (a b : ℝ) : elapsed a b 1 = b := by unfold elapsed; ring

theorem elapsed_strict {a b : ℝ} (h : a < b) : StrictMono (elapsed a b) :=
  fun _ _ h' => add_lt_add_right (mul_lt_mul_of_pos_left h' (sub_pos.mpr h)) _

theorem elapsed_mem {a b : ℝ} (h : a < b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    elapsed a b t ∈ Icc a b :=
  ⟨(elapsed_zero a b).symm.trans_le ((elapsed_strict h).monotone ht.1),
   ((elapsed_strict h).monotone ht.2).trans_eq (elapsed_one _ _)⟩

theorem elapsed_open {a b : ℝ} (h : a < b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    elapsed a b t ∈ Ioo a b :=
  ⟨(elapsed_zero a b).symm.trans_lt (elapsed_strict h ht.1),
   (elapsed_strict h ht.2).trans_eq (elapsed_one _ _)⟩

/-- Restrict the family to a subinterval, retaining the smooth continuation
on the whole real line (F l.587–601). -/
def subinterval (A : FlagFamily M) (a b : ℝ) : FlagFamily M where
  embed t := A.embed (elapsed a b t)
  smooth := A.smooth.comp
    (((show ContDiff ℝ ∞ (elapsed a b) by unfold elapsed; fun_prop).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)
  embedding _ := A.embedding _
  immersion _ := A.immersion _
  core := A.core
  compact_core := A.compact_core

variable {a b : ℝ}

/-- The increasing affine identification of the continued parameters (F l.599–601). -/
def includeInterval (A : FlagFamily M) (h : a < b) :
    AffineTime (A.subinterval a b) A where
  time :=
    { toFun := elapsed a b
      invFun := fun t => (t - a) / (b - a)
      left_inv := fun t => by simp [elapsed, mul_div_cancel_left₀ _ (sub_pos.mpr h).ne']
      right_inv := fun t => by simp [elapsed, mul_div_cancel₀ _ (sub_pos.mpr h).ne'] }
  slope := b - a
  pos := sub_pos.mpr h
  add := fun s t => by change elapsed a b _ = elapsed a b _ + _; unfold elapsed; ring
  embed _ := rfl
  core := rfl

theorem openInterval (A : FlagFamily M) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1) :
    MapsTo (A.includeInterval h).time (Ioo 0 1) (Ioo 0 1) :=
  fun _ ht => ⟨ha.trans_lt (elapsed_open h ht).1, (elapsed_open h ht).2.trans_le hb⟩

theorem generic_subinterval (hg : FlagGeneric A) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1)
    (h₀ : A.IsNonexceptional a) (h₁ : A.IsNonexceptional b) :
    FlagGeneric (A.subinterval a b) := by
  apply (A.includeInterval h).restrict_generic hg _ (A.openInterval ha h hb)
  · change A.IsNonexceptional (elapsed a b 0)
    rwa [elapsed_zero]
  · change A.IsNonexceptional (elapsed a b 1)
    rwa [elapsed_one]
  · exact fun _ ht => ⟨ha.trans (elapsed_mem h ht).1, (elapsed_mem h ht).2.trans hb⟩

/-- If the subinterval contains at most one event, its restriction is elementary
in the sense of CRS Theorem 3.3.3 (F l.599–601). -/
theorem one_event (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1)
    (hu : ∀ p q : ExceptionalPoint A, p.parameter ∈ Ioo a b → q.parameter ∈ Ioo a b → p = q)
    (p q : ExceptionalPoint (A.subinterval a b)) : p = q :=
  ((A.includeInterval h).events (A.openInterval ha h hb)).injective
    (hu _ _ (elapsed_open h p.active) (elapsed_open h q.active))

end ExoticS4.Movie.FlagFamily

/-! ## Finite subdivision away from the exceptional times -/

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
