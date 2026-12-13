module

public import ExoticS4.Lib.Gl2.Blanchet.RegularSubdivision

/-!
# Separating subdivisions on the two input boundaries

Subdivision of a disjoint union is the disjoint union of the actual
subdivisions, with its oriented successor (BHPW (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularSubdivision

variable {A B : Type} (n : A ⊕ B → ℕ)

/-- Separate the actual subdivided occurrences of the two boundaries
(BHPW (2.19), l.616–620). -/
def sumEquiv : Segment n ≃ Segment (n ∘ Sum.inl) ⊕ Segment (n ∘ Sum.inr) where
  toFun x := match x with
    | ⟨.inl a, i⟩ => .inl ⟨a, i⟩
    | ⟨.inr b, i⟩ => .inr ⟨b, i⟩
  invFun x := match x with
    | .inl ⟨a, i⟩ => ⟨.inl a, i⟩
    | .inr ⟨b, i⟩ => ⟨.inr b, i⟩
  left_inv x := by rcases x with ⟨a | b, i⟩ <;> rfl
  right_inv x := by rcases x with ⟨a, i⟩ | ⟨b, i⟩ <;> rfl

variable [Fintype A] [Fintype B] (p : Equiv.Perm A) (q : Equiv.Perm B)

/-- Separating the inputs retains every actual boundary step
(BHPW (2.19), l.616–620). -/
theorem sumEquiv_next (x : Segment n) :
    sumEquiv n (next (Equiv.sumCongr p q) n x) =
      (Equiv.sumCongr (next p (n ∘ Sum.inl)) (next q (n ∘ Sum.inr))) (sumEquiv n x) := by
  rcases x with ⟨a | b, i⟩
  · by_cases hi : i.val < n (.inl a)
    · exact (congrArg (sumEquiv n) (next_of_lt (Equiv.sumCongr p q) n _ i hi)).trans
        (congrArg Sum.inl (next_of_lt p (n ∘ Sum.inl) a i hi).symm)
    · have he : i = Fin.last _ := Fin.ext (show i.val = n (.inl a) from by omega)
      subst i
      simp only [next_last, first_apply, sumEquiv, Equiv.coe_fn_mk,
        Equiv.sumCongr_apply, Sum.map_inl]
      exact congrArg Sum.inl (next_last p (n ∘ Sum.inl) a).symm
  · by_cases hi : i.val < n (.inr b)
    · exact (congrArg (sumEquiv n) (next_of_lt (Equiv.sumCongr p q) n _ i hi)).trans
        (congrArg Sum.inr (next_of_lt q (n ∘ Sum.inr) b i hi).symm)
    · have he : i = Fin.last _ := Fin.ext (show i.val = n (.inr b) from by omega)
      subst i
      simp only [next_last, first_apply, sumEquiv, Equiv.coe_fn_mk,
        Equiv.sumCongr_apply, Sum.map_inr]
      exact congrArg Sum.inr (next_last q (n ∘ Sum.inr) b).symm

end ExoticS4.Gl2.Blanchet.RegularSubdivision
