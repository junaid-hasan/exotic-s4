module

public import ExoticS4.Lib.Gl2.Blanchet.PartialGenusBound
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraphRelabeling
public import ExoticS4.Lib.Gl2.Blanchet.FacetSumAssociativity

/-!
# Cut surfaces sewn along marked intervals

This specialization of unconditional partial sewing has no selected whole
circles. All other boundary circles are retained. Its facet quotient is
indexed by the interval labels themselves, so iterating the operation uses
the original facet maps without an extra empty summand (BHPW l.597–620;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalSewing

variable {X Y E B C : Type} [Finite X] [Finite Y] [Fintype E]
  [Fintype B] [Fintype C] {p : Equiv.Perm X} {q : Equiv.Perm Y}
  (i : E ↪ X) (j : E ↪ Y)
  (S : FacetSurface (B ⊕ BoundaryCycles p))
  (T : FacetSurface (C ⊕ BoundaryCycles q))

/-- Finite original first boundary (BHPW l.597–620). -/
local instance intervalLeftFintype : Fintype X := Fintype.ofFinite _
/-- Finite original second boundary (BHPW l.597–620). -/
local instance intervalRightFintype : Fintype Y := Fintype.ofFinite _

/-- Insert the empty family of whole sewing circles into the boundary
index of a cut surface (BHPW l.597–620). -/
def input {A U : Type} [Fintype A] [Finite U] {v : Equiv.Perm U}
    (P : FacetSurface (A ⊕ BoundaryCycles v)) :
    FacetSurface (A ⊕ (Empty ⊕ BoundaryCycles v)) :=
  P.reindexBoundary (Equiv.sumCongr (Equiv.refl _) (Equiv.emptySum _ _))

/-- The original facet containing an actual marked boundary segment
(BHPW l.597–620). -/
def attachment {A U : Type} [Fintype A] [Finite U] {v : Equiv.Perm U}
    (P : FacetSurface (A ⊕ BoundaryCycles v)) (x : U) : P.Component :=
  P.boundary (.inr ⟦x⟧)

/-- Facets joined by the selected intervals, including isolated original
facets (BHPW l.597–620). -/
abbrev Component := FacetGraph.Component (attachment S ∘ i) (attachment T ∘ j)

/-- Finitely many interval-sewn facets (BHPW l.597–620). -/
instance intervalComponentFintype : Fintype (Component i j S T) := Fintype.ofFinite _

/-- The component class of an original facet (BHPW l.597–620). -/
def component : S.Component ⊕ T.Component → Component i j S T :=
  FacetGraph.component _ _

/-- Remove only the empty whole-circle summand in the actual sewn facet
quotient (BHPW l.597–620). -/
def componentEquiv :
    PartialSewing.Component i j (input S) (input T) ≃ Component i j S T :=
  FacetGraph.relabel (Equiv.refl _) (Equiv.refl _) (Equiv.sumEmpty _ _)
    (by
      intro e
      cases e with
      | inl e => rfl
      | inr e => exact Empty.elim e)
    (by
      intro e
      cases e with
      | inl e => rfl
      | inr e => exact Empty.elim e)

omit [Fintype E] in
/-- The quotient normalization fixes every original facet class
(BHPW l.597–620). -/
@[simp] theorem componentEquiv_class (a : S.Component ⊕ T.Component) :
    componentEquiv i j S T (PartialSewing.component i j (input S) (input T) a) =
      component i j S T a := by
  cases a <;> rfl

/-- Boundary attachment after actual interval sewing, expressed on the
interval-indexed quotient (BHPW l.597–620). -/
def boundary : (B ⊕ C) ⊕ BoundaryCycles (PartialSewing.next p q i j) → Component i j S T :=
  componentEquiv i j S T ∘ PartialSewing.boundary i j (input S) (input T)

/-- Unconditional interval sewing with its independently computed
nonnegative genera and actual cut-boundary circles (BHPW l.597–620). -/
abbrev surface : FacetSurface ((B ⊕ C) ⊕ BoundaryCycles (PartialSewing.next p q i j)) where
  Component := Component i j S T
  fintypeComponent := Fintype.ofFinite _
  genus K := (PartialSewing.sew i j (input S) (input T)).genus
    ((componentEquiv i j S T).symm K)
  boundary := boundary i j S T

/-- Every original segment retains its attached sewn facet
(BHPW l.597–620). -/
@[simp] theorem surface_attachment (a : X ⊕ Y) :
    attachment (surface i j S T) a =
      component i j S T (Sum.map (attachment S) (attachment T) a) := by
  cases a <;> rfl

/-- An original first-side external boundary circle keeps its attached
facet (BHPW l.597–620). -/
@[simp] theorem surface_boundary_left (b : B) :
    (surface i j S T).boundary (.inl (.inl b)) =
      component i j S T (.inl (S.boundary (.inl b))) := rfl

/-- The same holds for every original second-side boundary circle
(BHPW l.597–620). -/
@[simp] theorem surface_boundary_right (c : C) :
    (surface i j S T).boundary (.inl (.inr c)) =
      component i j S T (.inr (T.boundary (.inl c))) := rfl

/-- Reindexing the quotient preserves the actual boundary count of each
computed connected surface (BHPW l.597–620). -/
theorem surface_boundaryCount (K : Component i j S T) :
    (surface i j S T).boundaryCount K =
      (PartialSewing.sew i j (input S) (input T)).boundaryCount
        ((componentEquiv i j S T).symm K) := by
  apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
  intro b
  change componentEquiv i j S T (PartialSewing.boundary i j (input S) (input T) b) = K ↔ _
  exact (Equiv.eq_symm_apply _).symm

open Classical in
/-- Sum an original additive decoration over the actual sewn facets
(BHPW l.458–464, 597–620). -/
def sum {M : Type} [AddCommMonoid M] (f : S.Component → M) (g : T.Component → M)
    (K : Component i j S T) : M :=
  FiberSum.value (component i j S T) (Sum.elim f g) K

/-- Each selected interval contributes once to its actual sewn facet
(BHPW l.597–620). -/
def count (K : Component i j S T) : ℕ :=
  Nat.card {e : E // component i j S T (.inl (attachment S (i e))) = K}

/-- The normalized surface satisfies the exact componentwise interval
Euler formula, with no genus hypothesis (BHPW l.597–620). -/
theorem surface_eulerChar (K : Component i j S T) :
    (surface i j S T).toNilPreFoam.eulerChar K =
      sum i j S T S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar K - count i j S T K := by
  classical
  have hc (a : S.Component ⊕ T.Component) :
      component i j S T a = K ↔
        PartialSewing.component i j (input S) (input T) a =
          (componentEquiv i j S T).symm K := by
    rw [← componentEquiv_class i j S T a]
    exact (Equiv.eq_symm_apply _).symm
  have hs := PartialSewing.sew_eulerChar i j (input S) (input T)
    ((componentEquiv i j S T).symm K)
  rw [PartialSewing.eulerChar] at hs
  have he : (surface i j S T).toNilPreFoam.eulerChar K =
      (PartialSewing.sew i j (input S) (input T)).toNilPreFoam.eulerChar
        ((componentEquiv i j S T).symm K) := by
    have h1 := (surface i j S T).toNilPreFoam_eulerChar K
    have h2 := (PartialSewing.sew i j (input S) (input T)).toNilPreFoam_eulerChar
      ((componentEquiv i j S T).symm K)
    rw [surface_boundaryCount] at h1
    exact h1.trans h2.symm
  rw [he, hs]
  congr 1
  · unfold PartialSewing.facetSum sum FiberSum.value
    apply Fintype.sum_equiv (Equiv.subtypeEquivRight (fun a => (hc a).symm))
    intro a
    rcases a with ⟨a, ha⟩
    cases a with
    | inl a =>
      change (input S).toNilPreFoam.eulerChar a = S.toNilPreFoam.eulerChar a
      exact S.reindexBoundary_eulerChar
        (Equiv.sumCongr (Equiv.refl _) (Equiv.emptySum Empty _)) a
    | inr a =>
      change (input T).toNilPreFoam.eulerChar a = T.toNilPreFoam.eulerChar a
      exact T.reindexBoundary_eulerChar
        (Equiv.sumCongr (Equiv.refl _) (Equiv.emptySum Empty _)) a
  · congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun e =>
      (hc (.inl (attachment S (i e)))).symm))

end ExoticS4.Gl2.Blanchet.IntervalSewing
