module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedIntervalRefinement

/-!
# Original endpoint detection after finite endpoint coarsening

The first and last pieces of an ordered endpoint subdivision detect the
two original edge ends. This retains original trivalent endpoints and
regular ports when internal complementary marks are suppressed
(BHPW Figure 1, l.478–487, (2.19), l.616–620, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalCommonRefinement

variable (s : Finset ℕ)

/-- Zero has the first finite position whenever it is retained
(BHPW l.616–620, 774). -/
theorem position_zero (hzero : 0 ∈ s) : (position s ⟨0, hzero⟩).val = 0 := by
  have hp : 0 < s.card := Finset.card_pos.mpr ⟨0, hzero⟩
  have hle := (position s).monotone (show
    (⟨0, hzero⟩ : s) ≤ (position s).symm ⟨0, hp⟩ from Nat.zero_le _)
  exact Nat.le_zero.mp (by simpa only [OrderIso.apply_symm_apply, Fin.le_def] using hle)

/-- The first finite position detects the actual initial endpoint
(BHPW l.616–620, 774). -/
theorem position_zero_iff (hzero : 0 ∈ s) (x : s) :
    (position s x).val = 0 ↔ x.val = 0 :=
  ⟨fun hx => congrArg Subtype.val ((position s).injective
    (Fin.ext (hx.trans (position_zero s hzero).symm))), fun hx =>
      (congrArg (fun y => (position s y).val) (Subtype.ext hx)).trans (position_zero s hzero)⟩

/-- The retained maximum has the final finite endpoint position
(BHPW l.616–620, 774). -/
theorem position_max (N : ℕ) (hN : N ∈ s) (hbound : ∀ x ∈ s, x ≤ N) :
    (position s ⟨N, hN⟩).val + 1 = s.card := by
  by_contra hn
  let j : Fin s.card := ⟨(position s ⟨N, hN⟩).val + 1, by
    have hi := (position s ⟨N, hN⟩).isLt
    omega⟩
  have hj : (position s ⟨N, hN⟩) < j := Nat.lt_succ_self _
  exact (not_lt_of_ge (hbound _ ((position s).symm j).property))
    ((position s).lt_iff_lt.mp ((OrderIso.apply_symm_apply (position s) j).symm ▸ hj))

/-- The final finite endpoint position detects the actual retained
maximum (BHPW l.616–620, 774). -/
theorem position_max_iff (N : ℕ) (hN : N ∈ s) (hbound : ∀ x ∈ s, x ≤ N) (x : s) :
    (position s x).val + 1 = s.card ↔ x.val = N :=
  ⟨fun hx => congrArg Subtype.val ((position s).injective (Fin.ext
    (Nat.add_right_cancel (hx.trans (position_max s N hN hbound).symm)))), fun hx =>
      (congrArg (fun y => (position s y).val + 1) (Subtype.ext hx)).trans
        (position_max s N hN hbound)⟩

/-- An actual coarsened piece starts at the original initial endpoint
exactly when its marked-piece index is zero (BHPW l.478–487, 616–620, 774). -/
theorem pieceIndex_val_zero_iff (m : ℕ) (hm : s.card = m + 2) (hzero : 0 ∈ s) (x : Piece s) :
    (pieceIndex s m hm x).val = 0 ↔ x.val.1 = 0 :=
  position_zero_iff s hzero ⟨x.val.1, x.property.1⟩

/-- An actual coarsened piece ends at the original terminal endpoint
exactly when its marked-piece index is last (BHPW l.478–487, 616–620, 774). -/
theorem pieceIndex_val_last_iff (m : ℕ) (hm : s.card = m + 2) (N : ℕ) (hN : N ∈ s)
    (hbound : ∀ x ∈ s, x ≤ N) (x : Piece s) :
    (pieceIndex s m hm x).val = m ↔ x.val.2 = N := by
  have hp := position_succ x.property
  have hmax := position_max_iff s N hN hbound ⟨x.val.2, x.property.2.1⟩
  change (position s ⟨x.val.1, x.property.1⟩).val = m ↔ x.val.2 = N
  rw [← hmax]
  omega

end ExoticS4.Gl2.Blanchet.IntervalCommonRefinement
