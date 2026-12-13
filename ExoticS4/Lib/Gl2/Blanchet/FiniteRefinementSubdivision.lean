module

public import ExoticS4.Lib.Gl2.Blanchet.SubdivisionFlattenPositions

/-!
# Subdivision counts from an ordered endpoint embedding

The gaps of an endpoint embedding determine nonnegative extra marking
counts. Their oriented concatenation recovers the endpoint embedding
exactly (BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FiniteRefinementSubdivision

variable {n m : ℕ} (e : Fin (n + 2) ↪o Fin (m + 2))

/-- The extra interior marks on an original piece are the gap between
its endpoint positions, minus one (BHPW (2.19), l.616–620). -/
def extra (i : Fin (n + 1)) : ℕ := (e i.succ).val - (e i.castSucc).val - 1

/-- Every endpoint gap is positive, so its extra count loses no pieces
through truncated subtraction (BHPW (2.19), l.616–620). -/
theorem extra_add_one (i : Fin (n + 1)) :
    extra e i + 1 = (e i.succ).val - (e i.castSucc).val := by
  have h := e.strictMono (show i.castSucc < i.succ by simp)
  simp only [extra]
  omega

/-- The sum of all preceding piece counts is the actual endpoint
position. This is a telescoping sum of the ordered gaps
(BHPW (2.19), l.616–620). -/
theorem sum_gaps (hfirst : e 0 = 0) (k : ℕ) (hk : k ≤ n + 1) :
    (∑ j : Fin k, (extra e (Fin.castLE hk j) + 1)) =
      (e ⟨k, by omega⟩).val := by
  induction k with
  | zero => simpa using congrArg Fin.val hfirst.symm
  | succ k ih =>
    have hkle : k ≤ n + 1 := by omega
    rw [Fin.sum_univ_castSucc]
    have hsum : (∑ j : Fin k, (extra e (Fin.castLE hk j.castSucc) + 1)) =
        ∑ j : Fin k, (extra e (Fin.castLE hkle j) + 1) := by rfl
    rw [hsum, ih hkle, extra_add_one]
    have h := e.strictMono (show (⟨k, by omega⟩ : Fin (n + 2)) <
        ⟨k + 1, by omega⟩ by simp)
    change (e ⟨k, by omega⟩).val +
      ((e ⟨k + 1, by omega⟩).val - (e ⟨k, by omega⟩).val) = _
    omega

/-- The actual marking count obtained by concatenating the gaps is the
independently specified refined count (BHPW (2.19), l.616–620). -/
theorem flattenCount (hfirst : e 0 = 0)
    (hlast : e (Fin.last (n + 1)) = Fin.last (m + 1)) :
    RegularSubdivision.flattenCount (fun _ : Unit => n) (fun x => extra e x.2) () = m := by
  have hp := sum_gaps e hfirst (n + 1) le_rfl
  have hc := RegularSubdivision.flattenCount_add_one
    (fun _ : Unit => n) (fun x => extra e x.2) ()
  change _ + 1 = ∑ j : Fin (n + 1), (extra e j + 1) at hc
  have hl := congrArg Fin.val hlast
  simp only [Fin.val_last] at hl
  simp only [Fin.castLE_refl] at hp
  change (∑ j : Fin (n + 1), (extra e j + 1)) =
    (e (Fin.last (n + 1))).val at hp
  omega

/-- Each concatenated position is the original endpoint's refined
index plus the position inside that piece (BHPW l.616–620). -/
theorem flattenPosition (hfirst : e 0 = 0) (i : Fin (n + 1))
    (j : Fin (extra e i + 1)) :
    (RegularSubdivision.flattenPosition (fun _ : Unit => n)
      (fun x => extra e x.2) () ⟨i, j⟩).val = (e i.castSucc).val + j.val := by
  rw [RegularSubdivision.flattenPosition_val, sum_gaps e hfirst]
  rfl

/-- A selected closed interval receives no extra mark exactly when
its retained endpoint positions remain consecutive (BHPW l.616–620). -/
theorem extra_zero_iff (i : Fin (n + 1)) :
    extra e i = 0 ↔ (e i.succ).val = (e i.castSucc).val + 1 := by
  have h := e.strictMono (show i.castSucc < i.succ by simp)
  simp only [extra]
  omega

end ExoticS4.Gl2.Blanchet.FiniteRefinementSubdivision
