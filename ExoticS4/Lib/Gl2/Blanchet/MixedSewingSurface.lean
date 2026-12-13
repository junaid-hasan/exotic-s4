module

public import ExoticS4.Lib.Gl2.Blanchet.IntervalSurfaceEulerAssociativity

/-!
# Cut surfaces sewn along intervals and whole circles

The specified circles are removed from the boundary and identify their
incident facets. Only intervals contribute to the Euler correction.
The remaining circles and the actual sewn cut-boundary cycles are retained
(BHPW l.597–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MixedSewing

variable {X Y E B D C : Type} [Fintype X] [Fintype Y] [Fintype E]
  [Fintype B] [Fintype D] [Fintype C]
  {p : Equiv.Perm X} {q : Equiv.Perm Y}
  (i : E ↪ X) (j : E ↪ Y)
  (S : FacetSurface ((B ⊕ C) ⊕ BoundaryCycles p))
  (T : FacetSurface ((D ⊕ C) ⊕ BoundaryCycles q))

/-- Put precisely the selected whole circles next to the cyclic
boundary index for unconditional partial sewing (BHPW l.597–620). -/
abbrev input {A U : Type} [Fintype A] [Fintype U] {v : Equiv.Perm U}
    (P : FacetSurface ((A ⊕ C) ⊕ BoundaryCycles v)) :
    FacetSurface (A ⊕ (C ⊕ BoundaryCycles v)) where
  Component := P.Component
  fintypeComponent := P.fintypeComponent
  genus := P.genus
  boundary b := P.boundary ((Equiv.sumAssoc A C (BoundaryCycles v)).symm b)

/-- The original facet incident to an oriented marked segment
(BHPW l.458–487, 597–620). -/
def attachment {A U : Type} [Fintype A] [Fintype U] {v : Equiv.Perm U}
    (P : FacetSurface (A ⊕ BoundaryCycles v)) (x : U) : P.Component :=
  P.boundary (.inr ⟦x⟧)

/-- Both kinds of prescribed sewing component identify their original
incident facets (BHPW l.597–620). -/
abbrev Component := PartialSewing.Component i j (input S) (input T)

/-- Class of an original facet, including an isolated facet
(BHPW l.597–620). -/
abbrev component := PartialSewing.component i j (input S) (input T)

/-- The actual surface from unconditional mixed sewing, with all its
independently constructed nonnegative genera (BHPW l.597–620). -/
abbrev surface : FacetSurface ((B ⊕ D) ⊕ BoundaryCycles (PartialSewing.next p q i j)) where
  Component := Component i j S T
  fintypeComponent := Fintype.ofFinite _
  genus := (PartialSewing.sew i j (input S) (input T)).genus
  boundary := PartialSewing.boundary i j (input S) (input T)

/-- Each marked segment keeps the class of its original attached facet
(BHPW l.597–620). -/
@[simp] theorem surface_attachment (a : X ⊕ Y) :
    attachment (surface i j S T) a =
      component i j S T (Sum.map (attachment S) (attachment T) a) := by
  cases a <;> rfl

/-- An unsewn first-input circle keeps its actual attached facet
(BHPW l.597–620). -/
@[simp] theorem surface_boundary_left (b : B) :
    (surface i j S T).boundary (.inl (.inl b)) =
      component i j S T (.inl (S.boundary (.inl (.inl b)))) := rfl

/-- An unsewn second-input circle keeps its actual attached facet
(BHPW l.597–620). -/
@[simp] theorem surface_boundary_right (d : D) :
    (surface i j S T).boundary (.inl (.inr d)) =
      component i j S T (.inr (T.boundary (.inl (.inl d)))) := rfl

/-- Add any original component decoration on the actual sewn facets
(BHPW l.458–464, 597–620). -/
abbrev sum {M : Type} [AddCommMonoid M] (f : S.Component → M) (g : T.Component → M)
    (K : Component i j S T) : M :=
  FiberSum.value (component i j S T) (Sum.elim f g) K

/-- Count only the intervals on their actual sewn facets. The selected
whole circles contribute zero (BHPW (2.18), l.597–613). -/
abbrev count (K : Component i j S T) : ℕ :=
  PartialSewing.intervalCount i j (input S) (input T) K

/-- The computed surface has the exact componentwise Euler formula,
with zero correction for every prescribed whole-circle sewing
(BHPW (2.18), l.597–613; F l.1213–1219). -/
theorem surface_eulerChar (K : Component i j S T) :
    (surface i j S T).toNilPreFoam.eulerChar K =
      sum i j S T S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar K - count i j S T K :=
  ((surface i j S T).toNilPreFoam_eulerChar K).trans
    (((PartialSewing.sew i j (input S) (input T)).toNilPreFoam_eulerChar K).symm.trans (by
      simpa only [PartialSewing.eulerChar, PartialSewing.facetSum, sum, FiberSum.value,
        show (input S).toNilPreFoam.eulerChar = S.toNilPreFoam.eulerChar from
          funext (S.reindexBoundary_eulerChar _),
        show (input T).toNilPreFoam.eulerChar = T.toNilPreFoam.eulerChar from
          funext (T.reindexBoundary_eulerChar _)] using
        PartialSewing.sew_eulerChar i j (input S) (input T) K))

end ExoticS4.Gl2.Blanchet.MixedSewing
