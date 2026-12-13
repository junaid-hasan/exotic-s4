module

public import ExoticS4.Lib.Gl2.Blanchet.PartialSewingRelabeling
public import ExoticS4.Lib.Gl2.Blanchet.MarkedCutSurface

/-!
# Restoring untouched whole circles beside a partial sewing

Adding fixed boundary labels to the first input adds precisely those
fixed circles to the sewn boundary. Every original interval label and
both original successors are retained (BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialSewing

variable {X Y X' Y' E : Type} [Fintype E]
  (i : E ↪ X) (j : E ↪ Y) (a : X ↪ X') (b : Y ↪ Y')

/-- Inclusions retaining both selected occurrences commute with
exchange at every original piece (BHPW l.616–627, 774). -/
theorem exchange_embedding (x : X ⊕ Y) :
    (a.sumMap b) (exchange i j x) =
      exchange (i.trans a) (j.trans b) ((a.sumMap b) x) := by
  classical
  by_cases hx : x ∈ Set.range (i.sumMap j)
  · obtain ⟨e | e, rfl⟩ := hx
    · exact (congrArg (a.sumMap b) (exchange_left i j e)).trans
        (exchange_left (i.trans a) (j.trans b) e).symm
    · exact (congrArg (a.sumMap b) (exchange_right i j e)).trans
        (exchange_right (i.trans a) (j.trans b) e).symm
  · have hn : (a.sumMap b) x ∉ Set.range ((i.trans a).sumMap (j.trans b)) :=
      fun ⟨e, he⟩ => hx ⟨e, (a.sumMap b).injective (by cases e <;> exact he)⟩
    simp only [exchange, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hx,
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hn]

/-- Exchange fixes every original piece outside the selected
interval occurrences (BHPW l.616–627, 774). -/
theorem exchange_of_notMem (x : X ⊕ Y) (hx : x ∉ Set.range (i.sumMap j)) :
    exchange i j x = x :=
  @Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    (E ⊕ E) (X ⊕ Y) inferInstance
    (@instDecidableEqSum _ _ (Classical.decEq _) (Classical.decEq _))
    (Equiv.sumComm E E) (i.sumMap j) x hx

section Fixed

variable {X Y E C : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype C]
  (p : Equiv.Perm X) (q : Equiv.Perm Y) (i : E ↪ X) (j : E ↪ Y)

/-- Original pieces included after adjoining untouched whole circles
to the first input (BHPW l.430–432, 616–627). -/
def fixedLeftInclusion : X ⊕ Y ↪ (X ⊕ C) ⊕ Y :=
  Function.Embedding.sumMap Function.Embedding.inl (Function.Embedding.refl Y)

omit [Fintype X] [Fintype Y] [Fintype C] in
/-- Adjoining fixed whole circles preserves exchange at every original
piece, selected or untouched (BHPW l.616–627, 774). -/
theorem exchange_fixedLeft (z : X ⊕ Y) :
    fixedLeftInclusion (C := C) (exchange i j z) =
      exchange (i.trans Function.Embedding.inl) j (fixedLeftInclusion (C := C) z) :=
  exchange_embedding i j Function.Embedding.inl (Function.Embedding.refl Y) z

omit [Fintype X] [Fintype Y] [Fintype C] in
/-- Every original sewn step is unchanged when untouched fixed whole
circles are adjoined to the first input (BHPW l.616–627, 774). -/
theorem next_fixedLeft_inclusion (z : X ⊕ Y) :
    fixedLeftInclusion (C := C) (next p q i j z) =
      next (Equiv.sumCongr p (Equiv.refl C)) q (i.trans Function.Embedding.inl) j
        (fixedLeftInclusion (C := C) z) := by
  change fixedLeftInclusion ((Equiv.sumCongr p q) (exchange i j z)) =
    (Equiv.sumCongr (Equiv.sumCongr p (Equiv.refl C)) q)
      (exchange (i.trans Function.Embedding.inl) j (fixedLeftInclusion z))
  rw [← exchange_fixedLeft]
  cases exchange i j z <;> rfl

omit [Fintype X] [Fintype Y] [Fintype C] in
/-- An adjoined old whole circle stays fixed through the entire
sewing (BHPW l.430–432, 616–627, 774). -/
theorem next_fixedLeft_circle (c : C) :
    next (Equiv.sumCongr p (Equiv.refl C)) q (i.trans Function.Embedding.inl) j
      (.inl (.inr c)) = .inl (.inr c) := by
  have hn : (Sum.inl (Sum.inr c) : (X ⊕ C) ⊕ Y) ∉
      Set.range ((i.trans Function.Embedding.inl).sumMap j) := by
    rintro ⟨e | e, he⟩ <;> cases he
  change (Equiv.sumCongr (Equiv.sumCongr p (Equiv.refl C)) q)
    (exchange (i.trans Function.Embedding.inl) j (.inl (.inr c))) = _
  rw [exchange_of_notMem _ _ _ hn]
  rfl


/-- Separate all original sewn pieces from the adjoined fixed whole
circles, without changing their labels (BHPW l.430–432, 616–627, 774). -/
def fixedLeftEquiv : (X ⊕ C) ⊕ Y ≃ (X ⊕ Y) ⊕ C where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr c) => .inr c
    | .inr y => .inl (.inr y)
  invFun := Sum.elim fixedLeftInclusion (fun c => .inl (.inr c))
  left_inv z := by rcases z with (x | c) | y <;> rfl
  right_inv z := by rcases z with (x | y) | c <;> rfl

omit [Fintype X] [Fintype Y] [Fintype C] in
/-- Adding untouched whole circles conjugates the entire extended
sewing to the original sewing plus identity traversal on those circles
(BHPW l.430–432, 616–627, 774). -/
theorem fixedLeftEquiv_symm_next (z : (X ⊕ Y) ⊕ C) :
    fixedLeftEquiv.symm ((Equiv.sumCongr (next p q i j) (Equiv.refl C)) z) =
      next (Equiv.sumCongr p (Equiv.refl C)) q (i.trans Function.Embedding.inl) j
        (fixedLeftEquiv.symm z) := by
  cases z with
  | inl z => exact next_fixedLeft_inclusion p q i j z
  | inr c => exact (next_fixedLeft_circle p q i j c).symm

/-- Boundary circles of the original sewing and every adjoined old
whole circle give all extended sewn boundary circles
(BHPW l.430–432, 616–627, 774). -/
def fixedLeftBoundaryEquiv : BoundaryCycles (next p q i j) ⊕ C ≃
    BoundaryCycles (next (Equiv.sumCongr p (Equiv.refl C)) q
      (i.trans Function.Embedding.inl) j) :=
  (Equiv.sumCongr (Equiv.refl _) (BoundaryCycles.identityEquiv C).symm).trans
    ((Equiv.Perm.sameCycleQuotientSumCongrEquiv (next p q i j) (Equiv.refl C)).symm.trans
      (BoundaryCycles.congr _ _ fixedLeftEquiv.symm (fixedLeftEquiv_symm_next p q i j)))

end Fixed

/-- Move untouched whole-circle boundaries from the retained first
input into the cyclic boundary summand. The closing retained empty
summand contributes no boundary (BHPW l.430–432, 616–627, 774). -/
def retainedFixedBoundaryEquiv {A B C Z : Type} :
    ((A ⊕ C) ⊕ (B ⊕ Empty)) ⊕ Z ≃ (A ⊕ B) ⊕ (Z ⊕ C) where
  toFun
    | .inl (.inl (.inl a)) => .inl (.inl a)
    | .inl (.inl (.inr c)) => .inr (.inr c)
    | .inl (.inr (.inl b)) => .inl (.inr b)
    | .inl (.inr (.inr e)) => e.elim
    | .inr z => .inr (.inl z)
  invFun
    | .inl (.inl a) => .inl (.inl (.inl a))
    | .inl (.inr b) => .inl (.inr (.inl b))
    | .inr (.inl z) => .inr z
    | .inr (.inr c) => .inl (.inl (.inr c))
  left_inv x := by rcases x with (((a | c) | (b | e)) | z) <;> first | rfl | exact e.elim
  right_inv x := by rcases x with (a | b) | (z | c) <;> rfl

end ExoticS4.Gl2.Blanchet.PartialSewing
