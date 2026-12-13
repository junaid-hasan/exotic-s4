module

public import ExoticS4.Lib.Gl2.Blanchet.PartialSewingRelabeling

/-!
# Associativity in a simultaneous marking of three cut boundaries

Both common interval families are specified in the same original middle
boundary. Disjointness of their occurrences implies that the two actual
successive sewing permutations are conjugate by reassociation. In particular
this applies to open intervals with regular boundary points; no closed-web
hypothesis or change of circle cut is used (BHPW l.597–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialSewing

variable {X Y Z E D : Type} [Fintype E] [Fintype D]

/-- An unselected first-side occurrence is fixed by the sewing exchange
(BHPW l.597–620). -/
theorem exchange_unselected_left (i : E ↪ X) (j : E ↪ Y) (x : X)
    (hx : x ∉ Set.range i) : exchange i j (.inl x) = .inl x := by
  classical
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨e | e, he⟩
  · exact hx ⟨e, Sum.inl.inj he⟩
  · exact Sum.inr_ne_inl he

/-- An unselected second-side occurrence is fixed by the sewing exchange
(BHPW l.597–620). -/
theorem exchange_unselected_right (i : E ↪ X) (j : E ↪ Y) (y : Y)
    (hy : y ∉ Set.range j) : exchange i j (.inr y) = .inr y := by
  classical
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨e | e, he⟩
  · exact Sum.inl_ne_inr he
  · exact hy ⟨e, Sum.inr.inj he⟩

variable (p : Equiv.Perm X) (q : Equiv.Perm Y) (r : Equiv.Perm Z)
  (i : E ↪ X) (j : E ↪ Y) (k : D ↪ Y) (l : D ↪ Z)

/-- Sew the first pair, then the second pair, retaining the simultaneous
original marked segments (BHPW l.597–620). -/
def leftAssociatedNext : Equiv.Perm ((X ⊕ Y) ⊕ Z) :=
  next (next p q i j) r (k.trans Function.Embedding.inr) l

/-- Sew the second pair first, using precisely the same original middle
marking and selected occurrences (BHPW l.597–620). -/
def rightAssociatedNext : Equiv.Perm (X ⊕ (Y ⊕ Z)) :=
  next p (next q r k l) i (j.trans Function.Embedding.inl)

include p q r i j k l in
/-- The boundary successor for either bracketing has exactly the same
oriented continuation. Disjointness concerns only original middle
occurrences and is consumed when the two exchanges meet that boundary
(BHPW l.597–620; F l.1213–1219, 1272–1283). -/
theorem next_assoc (hd : Disjoint (Set.range j) (Set.range k))
    (a : (X ⊕ Y) ⊕ Z) :
    Equiv.sumAssoc X Y Z (leftAssociatedNext p q r i j k l a) =
      rightAssociatedNext p q r i j k l (Equiv.sumAssoc X Y Z a) := by
  classical
  have hj (e : E) : j e ∉ Set.range k :=
    fun h => Set.disjoint_left.mp hd ⟨e, rfl⟩ h
  have hk (d : D) : k d ∉ Set.range j :=
    fun h => Set.disjoint_left.mp hd h ⟨d, rfl⟩
  have hX (x : X) : Sum.inl x ∉ Set.range (k.trans Function.Embedding.inr) := by
    rintro ⟨d, he⟩
    exact Sum.inr_ne_inl he
  have hZ (z : Z) : Sum.inr z ∉ Set.range (j.trans Function.Embedding.inl) := by
    rintro ⟨e, he⟩
    exact Sum.inl_ne_inr he
  rcases a with ((x | y) | z)
  · by_cases hx : x ∈ Set.range i
    · obtain ⟨e, rfl⟩ := hx
      simp only [leftAssociatedNext, rightAssociatedNext, next, Equiv.trans_apply,
        exchange_unselected_left _ _ _ (hX _), exchange_left, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
        Function.Embedding.trans_apply, Function.Embedding.inl_apply,
        exchange_unselected_left k l _ (hj e)]
    · simp only [leftAssociatedNext, rightAssociatedNext, next, Equiv.trans_apply,
        exchange_unselected_left _ _ _ (hX _), exchange_unselected_left _ _ _ hx,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumAssoc_apply_inl_inl]
  · by_cases hy : y ∈ Set.range j
    · obtain ⟨e, rfl⟩ := hy
      have hn : (Sum.inr (j e) : X ⊕ Y) ∉ Set.range (k.trans Function.Embedding.inr) := by
        rintro ⟨d, he⟩
        exact hj e ⟨d, Sum.inr.inj he⟩
      simp only [leftAssociatedNext, rightAssociatedNext, next, Equiv.trans_apply,
        exchange_unselected_left _ _ _ hn, exchange_right, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr]
      change Sum.inl (p (i e)) = (Equiv.sumCongr p (next q r k l))
        (exchange i (j.trans Function.Embedding.inl)
          (.inr ((j.trans Function.Embedding.inl) e)))
      rw [exchange_right]
      rfl
    · by_cases hy' : y ∈ Set.range k
      · obtain ⟨d, rfl⟩ := hy'
        change Equiv.sumAssoc X Y Z
          ((Equiv.sumCongr (next p q i j) r)
            (exchange (k.trans Function.Embedding.inr) l (.inl (.inr (k d))))) = _
        rw [show Sum.inr (k d) = (k.trans Function.Embedding.inr) d from rfl,
          exchange_left]
        change (Sum.inr (Sum.inr (r (l d))) : X ⊕ (Y ⊕ Z)) =
          rightAssociatedNext p q r i j k l (.inr (.inl (k d)))
        rw [rightAssociatedNext, next, Equiv.trans_apply,
          exchange_unselected_right _ _ _ (by
            rintro ⟨e, he⟩
            exact hy ⟨e, Sum.inl.inj he⟩)]
        change Sum.inr (.inr (r (l d))) = Sum.inr (next q r k l (.inl (k d)))
        simp only [next, Equiv.trans_apply, exchange_left, Equiv.sumCongr_apply, Sum.map_inr]
      · have hn : (Sum.inr y : X ⊕ Y) ∉ Set.range (k.trans Function.Embedding.inr) := by
          rintro ⟨d, he⟩
          exact hy' ⟨d, Sum.inr.inj he⟩
        have hn' : (Sum.inl y : Y ⊕ Z) ∉ Set.range (j.trans Function.Embedding.inl) := by
          rintro ⟨e, he⟩
          exact hy ⟨e, Sum.inl.inj he⟩
        simp only [leftAssociatedNext, rightAssociatedNext, next, Equiv.trans_apply,
          exchange_unselected_left _ _ _ hn, exchange_unselected_right _ _ _ hy,
          exchange_unselected_right _ _ _ hn', exchange_unselected_left _ _ _ hy',
          Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.sumAssoc_apply_inl_inr]
  · by_cases hz : z ∈ Set.range l
    · obtain ⟨d, rfl⟩ := hz
      change Equiv.sumAssoc X Y Z
        ((Equiv.sumCongr (next p q i j) r)
          (exchange (k.trans Function.Embedding.inr) l (.inr (l d)))) = _
      rw [exchange_right]
      change Equiv.sumAssoc X Y Z (.inl (next p q i j (.inr (k d)))) = _
      rw [next, Equiv.trans_apply, exchange_unselected_right _ _ _ (hk d)]
      change (Sum.inr (Sum.inl (q (k d))) : X ⊕ (Y ⊕ Z)) =
        rightAssociatedNext p q r i j k l (.inr (.inr (l d)))
      rw [rightAssociatedNext, next, Equiv.trans_apply,
        exchange_unselected_right _ _ _ (hZ _)]
      change Sum.inr (.inl (q (k d))) = Sum.inr (next q r k l (.inr (l d)))
      simp only [next, Equiv.trans_apply, exchange_right, Equiv.sumCongr_apply, Sum.map_inl]
    · simp only [leftAssociatedNext, rightAssociatedNext, next, Equiv.trans_apply,
        exchange_unselected_right _ _ _ hz, exchange_unselected_right _ _ _ (hZ _),
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumAssoc_apply_inr]

variable [Finite X] [Finite Y] [Finite Z]

/-- The actual oriented cut-boundary circles in the simultaneous marking
are independent of bracketing (BHPW l.597–620). -/
def assocCircleEquiv (hd : Disjoint (Set.range j) (Set.range k)) :
    BoundaryCycles (leftAssociatedNext p q r i j k l) ≃
      BoundaryCycles (rightAssociatedNext p q r i j k l) :=
  BoundaryCycles.congr _ _ (Equiv.sumAssoc X Y Z) (next_assoc p q r i j k l hd)

/-- Reassociation sends every original marked occurrence to its same
actual cut-boundary circle (BHPW l.597–620). -/
@[simp] theorem assocCircleEquiv_mk (hd : Disjoint (Set.range j) (Set.range k))
    (a : (X ⊕ Y) ⊕ Z) :
    assocCircleEquiv p q r i j k l hd ⟦a⟧ = ⟦Equiv.sumAssoc X Y Z a⟧ := rfl

end ExoticS4.Gl2.Blanchet.PartialSewing
