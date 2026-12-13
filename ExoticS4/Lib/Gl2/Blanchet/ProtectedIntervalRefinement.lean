module

public import ExoticS4.Lib.Gl2.Blanchet.IntervalCommonRefinement

/-!
# Suppressing additional marks inside selected closed intervals

The common endpoint set can contain redundant marks inside an interval
selected by the other presentation. Remove just such interior marks.
For pairwise disjoint selected closed intervals, every selected endpoint
survives and every selected interval is an actual single piece of the
resulting subdivision (BHPW (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalCommonRefinement

variable {α I : Type} [LinearOrder α]

open Classical in
/-- Suppress only marks strictly inside the specified closed intervals
(BHPW (2.19), l.616–620). -/
def suppress (s : Finset α) (ι : I → α × α) : Finset α :=
  s.filter (fun c => ∀ i, ¬ ((ι i).1 < c ∧ c < (ι i).2))

open Classical in
/-- A mark is retained precisely when it is outside every selected
interior (BHPW (2.19), l.616–620). -/
@[simp] theorem mem_suppress (s : Finset α) (ι : I → α × α) (c : α) :
    c ∈ suppress s ι ↔ c ∈ s ∧ ∀ i, ¬ ((ι i).1 < c ∧ c < (ι i).2) :=
  Finset.mem_filter

/-- Disjoint closed intervals retain their initial endpoints during
suppression (BHPW (2.19), l.616–620). -/
theorem initial_not_interior (ι : I → α × α)
    (hdisj : ∀ i j, i ≠ j → (ι i).2 < (ι j).1 ∨ (ι j).2 < (ι i).1) (i j : I)
    (hi : (ι i).1 < (ι i).2) :
    ¬ ((ι j).1 < (ι i).1 ∧ (ι i).1 < (ι j).2) := by
  by_cases hij : i = j
  · simp only [hij, lt_self_iff_false, false_and, not_false_eq_true]
  · have hd := hdisj i j hij
    exact fun hp => hd.elim (fun h => lt_asymm (hi.trans h) hp.1)
      (fun h => lt_asymm h hp.2)

/-- Disjoint closed intervals retain their terminal endpoints as well
(BHPW (2.19), l.616–620). -/
theorem terminal_not_interior (ι : I → α × α)
    (hdisj : ∀ i j, i ≠ j → (ι i).2 < (ι j).1 ∨ (ι j).2 < (ι i).1) (i j : I)
    (hi : (ι i).1 < (ι i).2) :
    ¬ ((ι j).1 < (ι i).2 ∧ (ι i).2 < (ι j).2) := by
  by_cases hij : i = j
  · simp only [hij, lt_self_iff_false, and_false, not_false_eq_true]
  · have hd := hdisj i j hij
    exact fun hp => hd.elim (fun h => lt_asymm h hp.1)
      (fun h => lt_asymm (h.trans hi) hp.2)

/-- Suppression constructs one actual piece for each disjoint selected
closed interval, even when either input placed extra marks inside it
(BHPW (2.19), l.616–620). -/
theorem consecutive_suppress (s : Finset α) (ι : I → α × α)
    (hmem : ∀ i, (ι i).1 ∈ s ∧ (ι i).2 ∈ s)
    (hlt : ∀ i, (ι i).1 < (ι i).2)
    (hdisj : ∀ i j, i ≠ j → (ι i).2 < (ι j).1 ∨ (ι j).2 < (ι i).1) (i : I) :
    Consecutive (suppress s ι) (ι i).1 (ι i).2 :=
  ⟨(mem_suppress s ι _).mpr ⟨(hmem i).1, fun j => initial_not_interior ι hdisj i j (hlt i)⟩,
    (mem_suppress s ι _).mpr ⟨(hmem i).2, fun j => terminal_not_interior ι hdisj i j (hlt i)⟩,
    hlt i, fun c hc => ((mem_suppress s ι c).mp hc).2 i⟩

/-- The induced selection is an embedding of the original closed
intervals, with neither endpoint changed (BHPW l.616–620). -/
def suppressedSelection (s : Finset α) (ι : I ↪ α × α)
    (hmem : ∀ i, (ι i).1 ∈ s ∧ (ι i).2 ∈ s)
    (hlt : ∀ i, (ι i).1 < (ι i).2)
    (hdisj : ∀ i j, i ≠ j → (ι i).2 < (ι j).1 ∨ (ι j).2 < (ι i).1) :
    I ↪ Piece (suppress s ι) where
  toFun i := ⟨ι i, consecutive_suppress s ι hmem hlt hdisj i⟩
  inj' := fun _ _ he => ι.injective (congrArg (fun x : Piece (suppress s ι) => x.val) he)

/-- Every selected closed interval retains its entire endpoint pair
(BHPW (2.19), l.616–620). -/
@[simp] theorem suppressedSelection_endpoints (s : Finset α) (ι : I ↪ α × α)
    (hmem : ∀ i, (ι i).1 ∈ s ∧ (ι i).2 ∈ s)
    (hlt : ∀ i, (ι i).1 < (ι i).2)
    (hdisj : ∀ i j, i ≠ j → (ι i).2 < (ι j).1 ∨ (ι j).2 < (ι i).1) (i : I) :
    (suppressedSelection s ι hmem hlt hdisj i).val = ι i := rfl

/-- Every old mark outside all selected interiors is retained, so
suppression removes no selected endpoint or exterior mark
(BHPW (2.19), l.616–620). -/
theorem retained_mark {s : Finset α} {ι : I → α × α} {c : α}
    (hc : c ∈ s) (h : ∀ i, ¬ ((ι i).1 < c ∧ c < (ι i).2)) :
    c ∈ suppress s ι := (mem_suppress s ι c).mpr ⟨hc, h⟩

/-- Pairwise disjoint nondegenerate closed intervals have distinct
endpoint pairs (BHPW (2.19), l.616–620). -/
theorem intervals_injective (ι : I → α × α) (hlt : ∀ i, (ι i).1 < (ι i).2)
    (hdisj : ∀ i j, i ≠ j → (ι i).2 < (ι j).1 ∨ (ι j).2 < (ι i).1) :
    Function.Injective ι :=
  fun a b he => Classical.byContradiction (fun hn => (hdisj a b hn).elim
    (fun h => lt_asymm (hlt b) (by simpa only [he] using h))
    (fun h => lt_asymm (hlt b) (by simpa only [he] using h)))

/-- The joint original endpoint pairs of two selected families
(BHPW (2.19), l.616–620). -/
def joint {J : Type} {s t : Finset α} (ι : I ↪ Piece s) (κ : J ↪ Piece t) :
    I ⊕ J → α × α := Sum.elim (fun i => (ι i).val) (fun j => (κ j).val)

/-- Every joint interval is nondegenerate (BHPW l.616–620). -/
theorem joint_lt {J : Type} {s t : Finset α} (ι : I ↪ Piece s) (κ : J ↪ Piece t)
    (x : I ⊕ J) : (joint ι κ x).1 < (joint ι κ x).2 :=
  match x with
  | .inl i => (ι i).property.2.2.1
  | .inr j => (κ j).property.2.2.1

/-- All joint endpoints belong to the actual common endpoint set
(BHPW (2.19), l.616–620). -/
theorem joint_mem {J : Type} {s t : Finset α} (ι : I ↪ Piece s) (κ : J ↪ Piece t)
    (x : I ⊕ J) : (joint ι κ x).1 ∈ common s t ∧ (joint ι κ x).2 ∈ common s t :=
  match x with
  | .inl i => ⟨subset_common_left s t (ι i).property.1,
      subset_common_left s t (ι i).property.2.1⟩
  | .inr j => ⟨subset_common_right s t (κ j).property.1,
      subset_common_right s t (κ j).property.2.1⟩

/-- The common subdivision with extra selected-interior marks suppressed
(BHPW (2.19), l.616–620). -/
def commonSuppressed {J : Type} {s t : Finset α} (ι : I ↪ Piece s) (κ : J ↪ Piece t) :
    Finset α := suppress (common s t) (joint ι κ)

/-- Construct both selections simultaneously as actual single closed
pieces. The only compatibility condition is disjointness of the original
closed intervals, before taking a common subdivision
(BHPW (2.19), l.616–620). -/
def commonSelection {J : Type} {s t : Finset α} (ι : I ↪ Piece s) (κ : J ↪ Piece t)
    (hdisj : ∀ i j, i ≠ j →
      (joint ι κ i).2 < (joint ι κ j).1 ∨ (joint ι κ j).2 < (joint ι κ i).1) :
    I ⊕ J ↪ Piece (commonSuppressed ι κ) :=
  suppressedSelection (common s t)
    ⟨joint ι κ, intervals_injective (joint ι κ) (joint_lt ι κ) hdisj⟩
    (joint_mem ι κ) (joint_lt ι κ) hdisj

open Classical in
/-- Distinct disjoint closed intervals have no shared terminal and
initial endpoint; a single nondegenerate interval does not either
(BHPW (2.19), l.616–620). -/
theorem intervals_endpoints_ne (ι : I → α × α) (hlt : ∀ i, (ι i).1 < (ι i).2)
    (hdisj : ∀ i j, i ≠ j → (ι i).2 < (ι j).1 ∨ (ι j).2 < (ι i).1) (i j : I) :
    (ι i).2 ≠ (ι j).1 :=
  if hij : i = j then by simpa only [hij] using (ne_of_lt (hlt j)).symm
  else (hdisj i j hij).elim ne_of_lt
    (fun h => (ne_of_lt ((hlt j).trans (h.trans (hlt i)))).symm)

/-- The constructed joint common selection satisfies closed-endpoint
separation (BHPW (2.19), l.616–620). -/
theorem commonSelection_separated {J : Type} {s t : Finset α} (ι : I ↪ Piece s) (κ : J ↪ Piece t)
    (hdisj : ∀ i j, i ≠ j →
      (joint ι κ i).2 < (joint ι κ j).1 ∨ (joint ι κ j).2 < (joint ι κ i).1) (a b : I ⊕ J) :
    (commonSelection ι κ hdisj a).val.2 ≠ (commonSelection ι κ hdisj b).val.1 :=
  intervals_endpoints_ne (joint ι κ) (joint_lt ι κ) hdisj a b

end ExoticS4.Gl2.Blanchet.IntervalCommonRefinement
