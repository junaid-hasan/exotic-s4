module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryWeb
public import ExoticS4.Lib.Gl2.Blanchet.InducedClosedFacets

/-!
# Regular sewing components of selected and complementary webs

Partition regular intervals and circles of each color, preserving their
original labels (BHPW l.458–487, 597–627, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BicoloredWeb

/-- A partition into selected and unselected labels restricts to each
color (BHPW l.458–487, 597–627). -/
def coloredPartition {A B : Type} (f : A ↪ B) (r : A → Bool) (s : B → Bool)
    (h : ∀ a, s (f a) = r a) (red : Bool) :
    {a // r a = red} ⊕ {b : {b : B // b ∉ Set.range f} // s b.val = red} ≃
      {b // s b = red} :=
  (Equiv.subtypeSum (p := fun x => Sum.elim r (s ∘ Subtype.val) x = red)).symm.trans
    (Equiv.subtypeEquiv (ComplementaryWeb.partition f)
      (p := fun x => Sum.elim r (s ∘ Subtype.val) x = red) (q := fun b => s b = red)
      (fun x => match x with
        | .inl a => (congrArg (· = red) (h a).symm).to_iff
        | .inr _ => Iff.rfl))

/-- Every original regular component is selected or lies in the
complement, with its color unchanged (BHPW l.458–487, 597–627). -/
def Embedding.regularPartition {W V : BicoloredWeb} (ι : W.Embedding V) (red : Bool) :
    W.Regular red ⊕ ι.complementWeb.Regular red ≃ V.Regular red :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (coloredPartition ι.edge W.redEdge V.redEdge ι.red_edge red)
      (coloredPartition ι.circle W.redCircle V.redCircle ι.red_circle red))

/-- Selected regular components retain their original inclusion
(BHPW l.458–487, 597–627). -/
@[simp] theorem Embedding.regularPartition_inl {W V : BicoloredWeb}
    (ι : W.Embedding V) (red : Bool) (a : W.Regular red) :
    ι.regularPartition red (.inl a) = ι.regular red a := by
  cases a <;> rfl

/-- Complementary regular components retain their original inclusion
(BHPW l.458–487, 597–627). -/
@[simp] theorem Embedding.regularPartition_inr {W V : BicoloredWeb}
    (ι : W.Embedding V) (red : Bool) (a : ι.complementWeb.Regular red) :
    ι.regularPartition red (.inr a) = ι.complement.regular red a := by
  cases a <;> rfl

/-- Regular components of a disjoint union are the disjoint union of
the original regular components (BHPW l.458–487, 597–627). -/
def regularSum (W V : BicoloredWeb) (red : Bool) :
    W.Regular red ⊕ V.Regular red ≃ (W.sum V).Regular red :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr
      (Equiv.subtypeSum (p := fun x => (W.sum V).redEdge x = red)).symm
      (Equiv.subtypeSum (p := fun x => (W.sum V).redCircle x = red)).symm)

/-- The regular-component partition retains the first inclusion
(BHPW l.458–487, 597–627). -/
@[simp] theorem regularSum_inl (W V : BicoloredWeb) (red : Bool) (a : W.Regular red) :
    regularSum W V red (.inl a) = (inl W V).regular red a := by
  cases a <;> rfl

/-- The regular-component partition retains the second inclusion
(BHPW l.458–487, 597–627). -/
@[simp] theorem regularSum_inr (W V : BicoloredWeb) (red : Bool) (a : V.Regular red) :
    regularSum W V red (.inr a) = (inr W V).regular red a := by
  cases a <;> rfl

end ExoticS4.Gl2.Blanchet.BicoloredWeb
