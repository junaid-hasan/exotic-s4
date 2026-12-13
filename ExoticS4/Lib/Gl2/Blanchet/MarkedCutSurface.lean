module

public import ExoticS4.Lib.Gl2.Blanchet.RegularSubdivision
public import ExoticS4.Lib.Gl2.Blanchet.CircleGluing
public import ExoticS4.Lib.Gl2.Blanchet.WebPrefoam
public import ExoticS4.Lib.Gl2.Blanchet.PartialGenusBound

/-!
# Marked regular pieces of a web prefoam

The rounded Hom boundary can have several marked points on a regular edge
or circle. Expand these into actual regular pieces before selecting the
common web. Binding sides are not selectable. Common regular circles are
kept separate, since circle sewing has Euler correction zero
(BHPW (2.18)–(2.19), l.597–620; F l.1213–1219, 1272–1283).

This constructs the cut-boundary presentation and its actual sewn surfaces.
Identification of the sewn regular and binding incidence with a specified
output web is a separate assertion.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace BoundaryCycles

/-- A fixed-point boundary permutation represents one boundary circle
per original regular circle (BHPW (2.19), l.616–620). -/
def identityEquiv (A : Type) : BoundaryCycles (1 : Equiv.Perm A) ≃ A where
  toFun := Quotient.lift id (fun _ _ h => Equiv.Perm.sameCycle_one.mp h)
  invFun a := ⟦a⟧
  left_inv c := Quotient.inductionOn c (fun _ => rfl)
  right_inv _ := rfl

/-- A fixed segment represents its own regular circle
(BHPW (2.19), l.616–620). -/
@[simp] theorem identityEquiv_mk {A : Type} (a : A) : identityEquiv A ⟦a⟧ = a := rfl

end BoundaryCycles

namespace WebPrefoam.MarkedBoundary


variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} [Fintype C] (circle : C ↪ W.CircleOf red)

/-- The ordered binding sides are finite (BHPW Figure 1, l.478–487). -/
local instance : Fintype (FacetSide red) := Fintype.ofFinite _
/-- The original corner segments are finite (BHPW l.458–487). -/
local instance : Fintype (F.intervals.Segment red) := Fintype.ofFinite _

/-- Original regular circles not selected for whole-circle sewing.
Marked points may be retained on these circles
(BHPW (2.18)–(2.19), l.597–620). -/
abbrev UnselectedCircle := {c : W.CircleOf red // c ∉ Set.range circle}

/-- The remaining original regular circles are finite (BHPW l.597–620). -/
local instance : Fintype (UnselectedCircle red circle) := Fintype.ofFinite _

open Classical in
/-- Keep whole-circle sewing separate from marked regular intervals
(BHPW (2.18)–(2.19), l.597–620). -/
def circlePartition : C ⊕ UnselectedCircle red circle ≃ W.CircleOf red :=
  (Equiv.sumCongr (Equiv.ofInjective circle circle.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun c => c ∈ Set.range circle))

/-- Original corner segments, with each remaining regular circle
represented by one fixed segment (BHPW (2.19), l.616–620). -/
abbrev BaseSegment := F.intervals.Segment red ⊕ UnselectedCircle red circle

/-- The original boundary successor, including the regular circles
that can contain marked points (BHPW (2.19), l.616–620). -/
abbrev baseNext : Equiv.Perm (BaseSegment F red circle) :=
  Equiv.Perm.sumCongr (F.corners red).next 1

/-- The original circles of this permutation retain both the regular
circles and the corner circles (BHPW (2.19), l.616–620). -/
def baseCircleEquiv : BoundaryCycles (baseNext F red circle) ≃
    UnselectedCircle red circle ⊕ (F.corners red).Circle :=
  (Equiv.Perm.sameCycleQuotientSumCongrEquiv (F.corners red).next 1).trans
    ((Equiv.sumCongr (Equiv.refl _) (BoundaryCycles.identityEquiv _)).trans
      (Equiv.sumComm _ _))

/-- All original boundary circles, with whole-circle sewing components
separated and the remaining circles represented by the actual permutation
(BHPW (2.18)–(2.19), l.597–620). -/
def baseBoundaryEquiv :
    (F.BindingCircle × FacetSide red) ⊕ (C ⊕ BoundaryCycles (baseNext F red circle)) ≃
      (F.corners red).Boundary F.BindingCircle :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (baseCircleEquiv F red circle))).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc _ _ _).symm).trans
        (Equiv.sumCongr (Equiv.refl _)
          (Equiv.sumCongr (circlePartition red circle) (Equiv.refl _))))

/-- Regular edges and unselected circles are the only segments on
which new regular marked points are inserted
(BHPW (2.19), l.616–620). -/
abbrev Regular := {e : W.Edge // W.redEdge e = red} ⊕ UnselectedCircle red circle

/-- Binding sides receive no new marked points. All regular edges
and remaining regular circles allow arbitrary finite subdivisions
(BHPW (2.19), l.616–620). -/
def count (n : Regular red circle → ℕ) : BaseSegment F red circle → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr e) => n (.inl e)
  | .inr c => n (.inr c)

/-- Subdivided cut-boundary segments, before rounding away their
regular marked points (BHPW (2.19), l.616–620). -/
abbrev Segment (n : Regular red circle → ℕ) :=
  RegularSubdivision.Segment (count F red circle n)

/-- Actual successor of the subdivided boundary
(BHPW (2.19), l.616–620). -/
abbrev next (n : Regular red circle → ℕ) : Equiv.Perm (Segment F red circle n) :=
  RegularSubdivision.next (baseNext F red circle) (count F red circle n)

/-- The marked presentation has exactly the original cut-boundary
circles. In particular a regular circle containing marked points is
retained (BHPW (2.18)–(2.19), l.597–620). -/
def boundaryEquiv (n : Regular red circle → ℕ) :
    (F.BindingCircle × FacetSide red) ⊕ (C ⊕ BoundaryCycles (next F red circle n)) ≃
      (F.corners red).Boundary F.BindingCircle :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (RegularSubdivision.circleEquiv (baseNext F red circle) (count F red circle n)))).trans
      (baseBoundaryEquiv F red circle)

/-- The actual input cut surface with its regular marked points
retained. Its connected facets and genera are unchanged
(BHPW (2.18)–(2.19), l.597–620). -/
def surface (n : Regular red circle → ℕ) :
    FacetSurface ((F.BindingCircle × FacetSide red) ⊕
      (C ⊕ BoundaryCycles (next F red circle n))) :=
  (F.surface red).reindexBoundary (boundaryEquiv F red circle n)

/-- Retaining regular marked points changes no original facet genus
(BHPW (2.18)–(2.19), l.597–620). -/
@[simp] theorem surface_genus (n : Regular red circle → ℕ) (K : (F.surface red).Component) :
    (surface F red circle n).genus K = (F.surface red).genus K := rfl

/-- Retaining regular marked points changes no actual facet Euler
characteristic (BHPW (2.18)–(2.19), l.597–620). -/
theorem surface_eulerChar (n : Regular red circle → ℕ) (K : (F.surface red).Component) :
    (surface F red circle n).toNilPreFoam.eulerChar K =
      (F.surface red).toNilPreFoam.eulerChar K :=
  (F.surface red).reindexBoundary_eulerChar (boundaryEquiv F red circle n) K

/-- The number of actual boundary circles on each original facet
is unchanged (BHPW (2.18)–(2.19), l.597–620). -/
theorem surface_boundaryCount (n : Regular red circle → ℕ) (K : (F.surface red).Component) :
    (surface F red circle n).boundaryCount K = (F.surface red).boundaryCount K :=
  (F.surface red).reindexBoundary_boundaryCount (boundaryEquiv F red circle n) K

/-- Every original ordered circular-binding side keeps its actual
facet attachment (BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
@[simp] theorem surface_boundary_binding (n : Regular red circle → ℕ)
    (b : F.BindingCircle) (s : FacetSide red) :
    (surface F red circle n).boundary (.inl (b, s)) =
      (F.surface red).boundary (.inl (b, s)) := rfl

/-- Whole-circle sewing components retain their original attachment
(BHPW (2.18)–(2.19), l.597–620). -/
@[simp] theorem surface_boundary_common_circle (n : Regular red circle → ℕ) (c : C) :
    (surface F red circle n).boundary (.inr (.inl c)) =
      (F.surface red).boundary (.inr (.inl (circle c))) := rfl

/-- A marked piece of an original edge or binding side retains its
actual corner-circle attachment (BHPW (2.19), l.616–620). -/
@[simp] theorem surface_boundary_segment (n : Regular red circle → ℕ)
    (a : F.intervals.Segment red) (i : Fin (count F red circle n (.inl a) + 1)) :
    (surface F red circle n).boundary (.inr (.inr ⟦Sigma.mk (.inl a) i⟧)) =
      (F.surface red).boundary (.inr (.inr ⟦a⟧)) := by
  change (F.surface red).boundary
    (boundaryEquiv F red circle n (.inr (.inr ⟦Sigma.mk (.inl a) i⟧))) = _
  simp [boundaryEquiv, baseBoundaryEquiv, baseCircleEquiv, circlePartition]

/-- A marked regular circle retains its original attachment for
every one of its pieces (BHPW (2.19), l.616–620). -/
@[simp] theorem surface_boundary_circle_piece (n : Regular red circle → ℕ)
    (c : UnselectedCircle red circle) (i : Fin (count F red circle n (.inr c) + 1)) :
    (surface F red circle n).boundary (.inr (.inr ⟦Sigma.mk (.inr c) i⟧)) =
      (F.surface red).boundary (.inr (.inl c.val)) := by
  change (F.surface red).boundary
    (boundaryEquiv F red circle n (.inr (.inr ⟦Sigma.mk (.inr c) i⟧))) = _
  simp [boundaryEquiv, baseBoundaryEquiv, baseCircleEquiv, circlePartition]

/-- Recognize regular pieces, excluding every ordered binding side
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
def IsRegular (n : Regular red circle → ℕ) (x : Segment F red circle n) : Prop :=
  match x.1 with
  | .inl (.inl _) => False
  | _ => True

/-- Selectable regular pieces in the marked rounded Hom boundary
(BHPW (2.19), l.616–620). -/
abbrev RegularPiece (n : Regular red circle → ℕ) :=
  {x : Segment F red circle n // IsRegular F red circle n x}

end WebPrefoam.MarkedBoundary

end ExoticS4.Gl2.Blanchet
