module

public import ExoticS4.Lib.Gl2.Blanchet.RegularSubdivision

/-!
# Selected occurrences in a subdivided boundary

If selected sewing intervals receive no extra interior marks, their
subdivided occurrences are exactly the pieces over the original selected
occurrences. The complement is the actual subdivision of the original
complement (BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularSubdivision

variable {X I : Type} (s : I ↪ X) (n : X → ℕ)
  (hn : ∀ i, n (s i) = 0)

include hn in
/-- A new piece lies over a selected occurrence exactly when it is the
unique selected piece there (BHPW l.616–620). -/
theorem selected_iff (x : Segment n) :
    x ∈ Set.range (s.trans (first n)) ↔ x.1 ∈ Set.range s := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, Sigma.ext hi ?_⟩
    apply (Fin.heq_ext_iff (congrArg (fun a => n a + 1) hi)).mpr
    have hz : n x.1 = 0 := hi ▸ hn i
    have hx : x.2.val < 1 := by simpa only [hz] using x.2.isLt
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)).symm

/-- The retained subdivided pieces are exactly the subdivision of
the original retained pieces (BHPW l.616–620). -/
def unselectedEquiv :
    Segment (fun x : {a : X // a ∉ Set.range s} => n x.val) ≃
      {x : Segment n // x ∉ Set.range (s.trans (first n))} where
  toFun x := ⟨⟨x.1.val, x.2⟩,
    fun h => x.1.property ((selected_iff s n hn _).mp h)⟩
  invFun x := ⟨⟨x.val.1, fun h => x.property ((selected_iff s n hn _).mpr h)⟩, x.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ExoticS4.Gl2.Blanchet.RegularSubdivision
