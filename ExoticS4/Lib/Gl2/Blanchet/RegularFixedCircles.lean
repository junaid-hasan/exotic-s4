module

public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentTransport

/-!
# Regular adjacency with restored fixed circles

A comparison on the original regular pieces extends over a disjoint
family of fixed whole circles, retaining the complete actual piece
bijections (BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {A C X Y : Type} (p : Equiv.Perm X) (q : Equiv.Perm Y)
  (R : X → Prop) (S : Y → Prop)
  (e : A ⊕ C ≃ Piece R) (f : A ⊕ C ≃ Piece S)
  (ha : ∀ a b, p (e (.inl a)).val = (e (.inl b)).val ↔
    q (f (.inl a)).val = (f (.inl b)).val)
  (he : ∀ c, p (e (.inr c)).val = (e (.inr c)).val)
  (hf : ∀ c, q (f (.inr c)).val = (f (.inr c)).val)

include ha he hf in
/-- The complete comparison preserves and reflects every regular
adjacency, including all restored original whole circles
(BHPW l.430–432, 616–627, 774). -/
theorem adjacency_sum_fixed (x y : A ⊕ C) :
    p (e x).val = (e y).val ↔ q (f x).val = (f y).val := by
  rcases x with a | c <;> rcases y with b | d
  · exact ha a b
  · exact iff_of_false
      (fun h => Sum.inl_ne_inr (e.injective (Subtype.ext (p.injective (h.trans (he d).symm)))))
      (fun h => Sum.inl_ne_inr (f.injective (Subtype.ext (q.injective (h.trans (hf d).symm)))))
  · exact iff_of_false
      (fun h => Sum.inr_ne_inl (e.injective (Subtype.ext ((he c).symm.trans h))))
      (fun h => Sum.inr_ne_inl (f.injective (Subtype.ext ((hf c).symm.trans h))))
  · rw [he, hf]
    exact Subtype.ext_iff.symm.trans
      (e.injective.eq_iff.trans (f.injective.eq_iff.symm.trans Subtype.ext_iff))

end ExoticS4.Gl2.Blanchet.RegularContinuation
