module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedIntervalRefinement

/-!
# All consecutive pieces of an ordered endpoint set

Every finite position is realized by its two consecutive endpoint values.
This gives the inverse to the piece index used for marked open sewing
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalCommonRefinement

variable {α : Type} [LinearOrder α]

/-- Consecutive finite endpoint positions give a single closed piece
(BHPW (2.19), l.616–620). -/
theorem consecutive_at (s : Finset α) (n : ℕ) (hn : s.card = n + 2)
    (i : Fin (n + 1)) :
    Consecutive s (s.orderEmbOfFin hn i.castSucc) (s.orderEmbOfFin hn i.succ) := by
  refine ⟨s.orderEmbOfFin_mem hn _, s.orderEmbOfFin_mem hn _,
    (s.orderEmbOfFin hn).strictMono (by simp), ?_⟩
  intro c hc h
  have hp := (s.orderIsoOfFin hn).lt_symm_apply.mpr (show
    s.orderIsoOfFin hn i.castSucc < ⟨c, hc⟩ from h.1)
  have hq := (s.orderIsoOfFin hn).symm_apply_lt.mpr (show
    (⟨c, hc⟩ : s) < s.orderIsoOfFin hn i.succ from h.2)
  exact (show ¬ (i.val < ((s.orderIsoOfFin hn).symm ⟨c, hc⟩).val ∧
    ((s.orderIsoOfFin hn).symm ⟨c, hc⟩).val < i.val + 1) by omega) ⟨hp, hq⟩

/-- The consecutive closed interval at a specified finite position
(BHPW (2.19), l.616–620). -/
def pieceAt (s : Finset α) (n : ℕ) (hn : s.card = n + 2)
    (i : Fin (n + 1)) : Piece s :=
  ⟨(s.orderEmbOfFin hn i.castSucc, s.orderEmbOfFin hn i.succ), consecutive_at s n hn i⟩

/-- Endpoint enumeration and the endpoint position are inverse, including
when the cardinality is expressed by an independent natural number
(BHPW (2.19), l.616–620). -/
theorem position_orderEmb (s : Finset α) {k : ℕ} (hk : s.card = k) (i : Fin k) :
    (position s ⟨s.orderEmbOfFin hk i, s.orderEmbOfFin_mem hk i⟩).val = i.val := by
  apply (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := s) (h := rfl) (h' := hk)).mp
  exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply _)

/-- The piece at position `i` has exactly that marked position
(BHPW (2.19), l.616–620). -/
@[simp] theorem pieceIndex_pieceAt (s : Finset α) (n : ℕ) (hn : s.card = n + 2)
    (i : Fin (n + 1)) : pieceIndex s n hn (pieceAt s n hn i) = i :=
  Fin.ext (position_orderEmb s hn i.castSucc)

/-- Every marked finite position corresponds to exactly one actual closed
interval of the ordered endpoint set (BHPW (2.19), l.616–620). -/
def pieceEquiv (s : Finset α) (n : ℕ) (hn : s.card = n + 2) : Piece s ≃ Fin (n + 1) where
  toFun := pieceIndex s n hn
  invFun := pieceAt s n hn
  left_inv _ := (pieceIndex s n hn).injective (pieceIndex_pieceAt s n hn _)
  right_inv := pieceIndex_pieceAt s n hn

/-- Recover both actual endpoint values from the marked finite position
(BHPW (2.19), l.616–620). -/
theorem pieceAt_pieceIndex (s : Finset α) (n : ℕ) (hn : s.card = n + 2) (x : Piece s) :
    pieceAt s n hn (pieceIndex s n hn x) = x := (pieceEquiv s n hn).symm_apply_apply x

/-- A piece is initial precisely when its initial endpoint is the first
endpoint of the subdivision (BHPW (2.19), l.616–620). -/
theorem pieceIndex_zero_iff (s : Finset α) (n : ℕ) (hn : s.card = n + 2) (x : Piece s) :
    pieceIndex s n hn x = 0 ↔ x.val.1 = s.orderEmbOfFin hn 0 := by
  rw [← pieceIndex_pieceAt s n hn 0, (pieceIndex s n hn).injective.eq_iff]
  exact (piece_fst_injective s).eq_iff.symm

/-- The terminal endpoint also determines a whole closed piece
(BHPW (2.19), l.616–620). -/
theorem piece_snd_injective (s : Finset α) :
    Function.Injective (fun x : Piece s => x.val.2) := by
  rintro ⟨⟨a, b⟩, ha⟩ ⟨⟨c, d⟩, hb⟩ he
  grind [Consecutive, Subtype.ext_iff, Prod.ext_iff]

/-- A piece is terminal precisely when its terminal endpoint is the last
endpoint of the subdivision (BHPW (2.19), l.616–620). -/
theorem pieceIndex_last_iff (s : Finset α) (n : ℕ) (hn : s.card = n + 2) (x : Piece s) :
    pieceIndex s n hn x = Fin.last n ↔ x.val.2 = s.orderEmbOfFin hn (Fin.last (n + 1)) := by
  rw [← pieceIndex_pieceAt s n hn (Fin.last n), (pieceIndex s n hn).injective.eq_iff]
  exact (piece_snd_injective s).eq_iff.symm

end ExoticS4.Gl2.Blanchet.IntervalCommonRefinement
