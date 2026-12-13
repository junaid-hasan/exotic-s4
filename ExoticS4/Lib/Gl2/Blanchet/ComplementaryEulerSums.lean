module

public import ExoticS4.Lib.Gl2.Blanchet.ClosedCompositionEuler

/-!
# Euler sums for complementary closure

Sum the original Euler characteristics and subtract the three pairwise
sets of sewing intervals, each exactly once
(BHPW (2.18), l.597–613, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FiberSum

/-- Relabeling the summation domain retains the decoration on every
actual component (BHPW l.458–464, 597–613). -/
theorem reindex {A B C M : Type} [Fintype A] [Fintype B] [AddCommMonoid M]
    (e : A ≃ B) (p : B → C) (f : B → M) (c : C) :
    value p f c = value (p ∘ e) (f ∘ e) c := by
  classical
  exact (Fintype.sum_equiv
    (Equiv.subtypeEquiv e (p := fun a => p (e a) = c) (q := fun b => p b = c)
      (fun _ => Iff.rfl)) (fun x => f (e x.val)) (fun x => f x.val) (fun _ => rfl)).symm

/-- A constant contribution separates over both sets of sewing
intervals (BHPW (2.18), l.597–613). -/
theorem sum_const {A B C M : Type} [Fintype A] [Fintype B] [AddCommMonoid M]
    (p : A ⊕ B → C) (m : M) (c : C) :
    value p (fun _ => m) c =
      value (p ∘ Sum.inl) (fun _ => m) c + value (p ∘ Sum.inr) (fun _ => m) c :=
  (congrArg (fun f => value p f c)
    (show (fun _ : A ⊕ B => m) = Sum.elim (fun _ => m) (fun _ => m) from
      funext (fun x => by cases x <;> rfl))).trans (sum p (fun _ => m) (fun _ => m) c)

/-- The original facet Euler contributions and all three interval
corrections agree under complementary recutting
(BHPW (2.18), l.597–613, 728–774). -/
theorem recut_euler {A B C E D J Q S L T : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype D] [Fintype J]
    [Fintype Q] [Fintype S]
    (p : A ⊕ B → Q) (q : Q ⊕ C → L) (r : B ⊕ C → S) (s : A ⊕ S → T)
    (u : L ≃ T)
    (ha : ∀ a, u (q (.inl (p (.inl a)))) = s (.inl a))
    (hb : ∀ b, u (q (.inl (p (.inr b)))) = s (.inr (r (.inl b))))
    (hc : ∀ c, u (q (.inr c)) = s (.inr (r (.inr c))))
    (f : A → ℤ) (g : B → ℤ) (h : C → ℤ)
    (a : E → A) (b : D → A) (c : J → B) (l : L) :
    value q (Sum.elim (fun k => value p (Sum.elim f g) k -
        value (fun x => p (.inl (a x))) (fun _ => 1) k) h) l -
      (value (fun x => q (.inl (p (.inl (b x))))) (fun _ => 1) l +
        value (fun x => q (.inl (p (.inr (c x))))) (fun _ => 1) l) =
    value s (Sum.elim f (fun k => value r (Sum.elim g h) k -
        value (fun x => r (.inl (c x))) (fun _ => 1) k)) (u l) -
      (value (fun x => s (.inl (a x))) (fun _ => 1) (u l) +
        value (fun x => s (.inl (b x))) (fun _ => 1) (u l)) := by
  simp_rw [sum, sub, add, comp]
  rw [equiv _ f u l, equiv _ g u l, equiv _ h u l,
    equiv _ (fun _ : E => (1 : ℤ)) u l, equiv _ (fun _ : D => (1 : ℤ)) u l,
    equiv _ (fun _ : J => (1 : ℤ)) u l]
  simp only [Function.comp_def, ha, hb, hc]
  omega

end ExoticS4.Gl2.Blanchet.FiberSum
