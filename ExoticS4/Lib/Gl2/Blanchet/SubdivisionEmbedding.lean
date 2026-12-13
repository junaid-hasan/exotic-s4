module

public import ExoticS4.Lib.Gl2.Blanchet.RegularSubdivision

/-!
# Inclusions of subdivided boundary permutations

An inclusion commuting with boundary successors induces an inclusion
of the marked pieces. This retains each oriented position and the actual
boundary circles (BHPW (2.19), l.616–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularSubdivision

variable {A B : Type} [Fintype A] [Fintype B]
  (p : Equiv.Perm A) (q : Equiv.Perm B) (ι : A ↪ B) (n : B → ℕ)

/-- Include subdivided pieces at the same oriented position, restricting
the number of marked points along the given inclusion
(BHPW (2.19), l.616–620). -/
def embedding : Segment (n ∘ ι) ↪ Segment n where
  toFun x := ⟨ι x.1, x.2⟩
  inj' := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    obtain rfl := ι.injective (congrArg Sigma.fst h)
    exact congrArg (Sigma.mk a) (by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h)

/-- Subdivision preserves a commuting inclusion of oriented boundary
permutations, including the last-to-first step on circles
(BHPW (2.19), l.616–620). -/
theorem embedding_next (hι : ∀ a, q (ι a) = ι (p a)) (x : Segment (n ∘ ι)) :
    next q n (embedding ι n x) = embedding ι n (next p (n ∘ ι) x) := by
  rcases x with ⟨a, i⟩
  by_cases hi : i.val < n (ι a)
  · rw [next_of_lt p (n ∘ ι) a i hi, show embedding ι n ⟨a, i⟩ = ⟨ι a, i⟩ from rfl,
      next_of_lt q n (ι a) i hi]
    rfl
  · have he : i = Fin.last ((n ∘ ι) a) := Fin.ext (by
      simp only [Fin.val_last, Function.comp_apply]
      have hi' := i.isLt
      dsimp only [Function.comp_apply] at hi'
      omega)
    subst i
    rw [next_last p (n ∘ ι) a]
    change next q n ⟨ι a, Fin.last (n (ι a))⟩ = ⟨ι (p a), 0⟩
    rw [next_last, hι]
    rfl

end ExoticS4.Gl2.Blanchet.RegularSubdivision
