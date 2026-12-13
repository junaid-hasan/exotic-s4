module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRegularContinuation

/-!
# Local regular continuation at marked boundary points

At an ordinary marked point, consecutive cut-boundary pieces are regular.
At an original trivalent vertex they meet a binding side. This separates
the common regular boundary points from the common trivalent flags before
assembling the composite web (BHPW Figure 1, l.458–487,
(2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace RegularSubdivision

variable {A : Type} [Fintype A] (p : Equiv.Perm A) (n : A → ℕ)

/-- Immediately before an original first piece is the last piece of its
original predecessor (BHPW (2.19), l.616–620). -/
@[simp] theorem prev_first (a : A) :
    (next p n).symm ⟨a, 0⟩ = ⟨p.symm a, Fin.last (n (p.symm a))⟩ :=
  (Equiv.symm_apply_eq _).mpr
    (by simpa only [Equiv.apply_symm_apply, first_apply] using
      (next_last p n (p.symm a)).symm)

/-- Before any noninitial piece, regular continuation remains in its
original segment (BHPW (2.19), l.616–620). -/
theorem prev_of_pos (a : A) (i : Fin (n a + 1)) (hi : 0 < i.val) :
    (next p n).symm ⟨a, i⟩ = ⟨a, ⟨i.val - 1, by omega⟩⟩ := by
  apply (Equiv.symm_apply_eq _).mpr
  rw [next_of_lt p n a (⟨i.val - 1, by omega⟩ : Fin (n a + 1)) (by dsimp; omega)]
  exact congrArg (fun j : Fin (n a + 1) => (⟨a, j⟩ : Segment n))
    (Fin.ext (by dsimp; omega))

end RegularSubdivision

namespace WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} [Fintype C] (circle : C ↪ W.CircleOf red)
  (n : Regular red circle → ℕ)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.458–487). -/
local instance : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- Finite regular circles (BHPW l.430–432). -/
local instance : Fintype (UnselectedCircle red circle) := Fintype.ofFinite _

omit [Fintype C] in
/-- At the terminal end of an original regular edge, its successor is
an ordered binding side (BHPW Figure 1, l.458–487). -/
theorem not_regular_next_edge (e : {e : W.Edge // W.redEdge e = red}) :
    ¬ IsRegular F red circle n
      (RegularSubdivision.first (count F red circle n) (.inl ((F.corners red).next (.inr e)))) := by
  have h := (F.corners red).next_alternates (.inr e)
  cases hn : (F.corners red).next (.inr e) <;> simp_all [IsRegular, RegularSubdivision.first_apply]

omit [Fintype C] in
/-- At the initial end of an original regular edge, its predecessor is
an ordered binding side (BHPW Figure 1, l.458–487). -/
theorem not_regular_prev_edge (e : {e : W.Edge // W.redEdge e = red}) :
    ¬ IsRegular F red circle n
      ⟨.inl ((F.corners red).next.symm (.inr e)),
        Fin.last (count F red circle n (.inl ((F.corners red).next.symm (.inr e))))⟩ := by
  have h := (F.corners red).next_alternates ((F.corners red).next.symm (.inr e))
  rw [Equiv.apply_symm_apply] at h
  cases hn : (F.corners red).next.symm (.inr e) <;> simp_all [IsRegular]

omit [Fintype C] in
/-- The next marked piece is regular exactly when its terminal endpoint
is an ordinary marked point rather than an original trivalent vertex
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem next_regular_iff (x : RegularPiece F red circle n) :
    IsRegular F red circle n (next F red circle n x.val) ↔
      endpoint F red circle n x true = none := by
  rcases x with ⟨⟨((s | e) | c), i⟩, hx⟩
  · exact False.elim hx
  · by_cases hi : i.val < n (.inl e)
    · rw [show next F red circle n ⟨.inl (.inr e), i⟩ =
        ⟨.inl (.inr e), ⟨i.val + 1, by dsimp [count]; omega⟩⟩ from
          RegularSubdivision.next_of_lt (baseNext F red circle) (count F red circle n) _ i hi]
      simp [IsRegular, endpoint, Nat.ne_of_lt hi]
    · have he : i = Fin.last (n (.inl e)) := Fin.ext (by dsimp [count] at *; omega)
      subst i
      rw [show next F red circle n ⟨.inl (.inr e), Fin.last (n (.inl e))⟩ =
        RegularSubdivision.first (count F red circle n) (.inl ((F.corners red).next (.inr e))) from
          RegularSubdivision.next_last (baseNext F red circle)
            (count F red circle n) (.inl (.inr e))]
      simpa only [endpoint, Fin.val_last, ↓reduceIte, reduceCtorEq, iff_false] using
        not_regular_next_edge F red circle n e
  · by_cases hi : i.val < n (.inr c)
    · rw [show next F red circle n ⟨.inr c, i⟩ =
        ⟨.inr c, ⟨i.val + 1, by dsimp [count]; omega⟩⟩ from
          RegularSubdivision.next_of_lt (baseNext F red circle) (count F red circle n) _ i hi]
      simp [IsRegular, endpoint]
    · have he : i = Fin.last (n (.inr c)) := Fin.ext (by dsimp [count] at *; omega)
      subst i
      rw [show next F red circle n ⟨.inr c, Fin.last (n (.inr c))⟩ =
        RegularSubdivision.first (count F red circle n) (.inr c) from
          RegularSubdivision.next_last (baseNext F red circle) (count F red circle n) (.inr c)]
      simp [IsRegular, endpoint, RegularSubdivision.first_apply]

omit [Fintype C] in
/-- The preceding marked piece is regular exactly when the initial
endpoint is an ordinary marked point rather than an original trivalent
vertex (BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem prev_regular_iff (x : RegularPiece F red circle n) :
    IsRegular F red circle n ((next F red circle n).symm x.val) ↔
      endpoint F red circle n x false = none := by
  rcases x with ⟨⟨((s | e) | c), i⟩, hx⟩
  · exact False.elim hx
  · by_cases hi : 0 < i.val
    · rw [show (next F red circle n).symm ⟨.inl (.inr e), i⟩ =
        ⟨.inl (.inr e), ⟨i.val - 1, by dsimp [count] at *; omega⟩⟩ from
          RegularSubdivision.prev_of_pos (baseNext F red circle) (count F red circle n) _ i hi]
      simp [IsRegular, endpoint, Nat.ne_of_gt hi]
    · have he : i = 0 := Fin.ext (by dsimp; omega)
      subst i
      rw [show (next F red circle n).symm ⟨.inl (.inr e), 0⟩ =
        ⟨.inl ((F.corners red).next.symm (.inr e)),
          Fin.last (count F red circle n (.inl ((F.corners red).next.symm (.inr e))))⟩ from by
        apply (Equiv.symm_apply_eq _).mpr
        simpa only [baseNext, Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply,
          RegularSubdivision.first_apply] using
          (RegularSubdivision.next_last (baseNext F red circle) (count F red circle n)
            (.inl ((F.corners red).next.symm (.inr e)))).symm]
      simpa only [endpoint, Fin.val_zero, ↓reduceIte, reduceCtorEq, iff_false] using
        not_regular_prev_edge F red circle n e
  · by_cases hi : 0 < i.val
    · rw [show (next F red circle n).symm ⟨.inr c, i⟩ =
        ⟨.inr c, ⟨i.val - 1, by dsimp [count] at *; omega⟩⟩ from
          RegularSubdivision.prev_of_pos (baseNext F red circle) (count F red circle n) _ i hi]
      simp [IsRegular, endpoint]
    · have he : i = 0 := Fin.ext (by dsimp; omega)
      subst i
      rw [show (next F red circle n).symm ⟨.inr c, 0⟩ =
        ⟨.inr c, Fin.last (n (.inr c))⟩ from by
        apply (Equiv.symm_apply_eq _).mpr
        simpa only [count, next, baseNext, Equiv.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply,
          RegularSubdivision.first_apply] using
          (RegularSubdivision.next_last (baseNext F red circle)
            (count F red circle n) (.inr c)).symm]
      simp [IsRegular, endpoint]

end WebPrefoam.MarkedBoundary

end ExoticS4.Gl2.Blanchet
