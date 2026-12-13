module

public import ExoticS4.Lib.Gl2.Blanchet.OrderedIntervalPieces

/-!
# Endpoints retained by protected common subdivisions

Suppressing redundant interior marks preserves both extremes of every
original regular component. Thus first and last marked pieces still meet
the same original trivalent flags (BHPW (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalCommonRefinement

variable {α I : Type} [LinearOrder α]

/-- The specified endpoints bound the entire subdivision, and are distinct
(BHPW (2.19), l.616–620). -/
def Extremes (s : Finset α) (a b : α) : Prop :=
  a ∈ s ∧ b ∈ s ∧ a < b ∧ ∀ c ∈ s, a ≤ c ∧ c ≤ b

/-- Suppression removes neither extreme, regardless of how many marks
lie inside the original selected intervals (BHPW l.616–620). -/
theorem extremes_suppress {s : Finset α} {a b : α} (h : Extremes s a b)
    (ι : I → α × α) (hm : ∀ i, (ι i).1 ∈ s ∧ (ι i).2 ∈ s) :
    Extremes (suppress s ι) a b :=
  ⟨(mem_suppress s ι a).mpr ⟨h.1, fun i hp =>
      (not_lt_of_ge ((h.2.2.2 _ (hm i).1).1)) hp.1⟩,
    (mem_suppress s ι b).mpr ⟨h.2.1, fun i hp =>
      (not_lt_of_ge ((h.2.2.2 _ (hm i).2).2)) hp.2⟩,
    h.2.2.1, fun c hc => h.2.2.2 c ((mem_suppress s ι c).mp hc).1⟩

/-- Shared original extremes survive the union of independent endpoint
sets (BHPW (2.19), l.616–620). -/
theorem extremes_common {s t : Finset α} {a b : α}
    (hs : Extremes s a b) (ht : Extremes t a b) : Extremes (common s t) a b :=
  ⟨subset_common_left s t hs.1, subset_common_left s t hs.2.1,
    hs.2.2.1, fun c hc => (Finset.mem_union.mp hc).elim (hs.2.2.2 c) (ht.2.2.2 c)⟩

/-- Every component of the protected common subdivision has at least two
endpoints, so its marked count is constructed (BHPW l.616–620). -/
theorem extremes_card {s : Finset α} {a b : α} (h : Extremes s a b) : 2 ≤ s.card :=
  (Finset.one_lt_card.mpr ⟨a, h.1, b, h.2.1, ne_of_lt h.2.2.1⟩)

/-- The first enumerated endpoint is the original initial endpoint
(BHPW (2.19), l.616–620). -/
theorem firstEndpoint_eq {s : Finset α} {a b : α} (h : Extremes s a b)
    (n : ℕ) (hn : s.card = n + 2) : s.orderEmbOfFin hn 0 = a := by
  apply le_antisymm
  · exact show s.orderIsoOfFin hn 0 ≤ (⟨a, h.1⟩ : s) from
      (s.orderIsoOfFin hn).le_symm_apply.mp (Fin.zero_le _)
  · exact (h.2.2.2 _ (s.orderEmbOfFin_mem hn 0)).1

/-- The last enumerated endpoint is the original terminal endpoint
(BHPW (2.19), l.616–620). -/
theorem lastEndpoint_eq {s : Finset α} {a b : α} (h : Extremes s a b)
    (n : ℕ) (hn : s.card = n + 2) : s.orderEmbOfFin hn (Fin.last (n + 1)) = b := by
  apply le_antisymm
  · exact (h.2.2.2 _ (s.orderEmbOfFin_mem hn _)).2
  · exact show (⟨b, h.2.1⟩ : s) ≤ s.orderIsoOfFin hn (Fin.last (n + 1)) from
      (s.orderIsoOfFin hn).symm_apply_le.mp (Fin.le_last _)

end ExoticS4.Gl2.Blanchet.IntervalCommonRefinement
