module

public import ExoticS4.Lib.Gl2.Blanchet.IntervalSewingComponents
public import ExoticS4.Lib.Gl2.Blanchet.BindingIntervalStates

/-!
# A circular collar for general interval sewing

Sew the elementary disks along the chosen intervals and circles, remove
one interior disk for each original disk, and attach the original
surfaces along those circular inputs (BHPW l.458–487, 597–627,
728–747; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ThetaPrefoam

/-- Each elementary disk has Euler characteristic one
(BHPW l.458–487, 710–714, 728–747). -/
theorem diskFacets_eulerChar {A : Type} [Fintype A] (a : A) :
    (diskFacets A).toNilPreFoam.eulerChar a = 1 := by
  simp [FacetSurface.toNilPreFoam_eulerChar, diskFacets, FacetSurface.boundaryCount]

end ExoticS4.Gl2.Blanchet.ThetaPrefoam

namespace ExoticS4.Gl2.Blanchet.PartialSewing

variable {X Y E C B D : Type} [Fintype X] [Fintype Y] [Fintype E]
  [Fintype C] [Fintype B] [Fintype D]
  {p : Equiv.Perm X} {q : Equiv.Perm Y} (i : E ↪ X) (j : E ↪ Y)
  (S : FacetSurface (B ⊕ (C ⊕ BoundaryCycles p)))
  (T : FacetSurface (D ⊕ (C ⊕ BoundaryCycles q)))

/-- One elementary disk per original left cut-boundary circle
(BHPW l.458–487, 710–714, 728–747). -/
abbrev leftDisks := ThetaPrefoam.diskFacets (B ⊕ (C ⊕ BoundaryCycles p))

/-- One elementary disk per original right cut-boundary circle
(BHPW l.458–487, 710–714, 728–747). -/
abbrev rightDisks := ThetaPrefoam.diskFacets (D ⊕ (C ⊕ BoundaryCycles q))

/-- The elementary interval sewing has its actual nonnegative genera,
obtained from its componentwise Euler characteristic and boundary count
(BHPW l.458–487, 597–627). -/
def diskSewing : FacetSurface (Boundary (p := p) (q := q) i j (B := B) (D := D)) :=
  sew i j (leftDisks (p := p) (B := B) (C := C))
    (rightDisks (q := q) (D := D) (C := C))

/-- The disjoint union of the original surfaces, with every boundary
circle designated as a circular input (BHPW l.728–747). -/
def originalSurfaces : FacetSurface
    (Empty ⊕ ((B ⊕ (C ⊕ BoundaryCycles p)) ⊕ (D ⊕ (C ⊕ BoundaryCycles q)))) where
  Component := S.Component ⊕ T.Component
  genus := Sum.elim S.genus T.genus
  boundary := Sum.elim Empty.elim (Sum.map S.boundary T.boundary)

/-- Remove an interior disk from each original elementary disk after
interval sewing. These circular holes retain their elementary sewn
component; its genus is unchanged (BHPW l.597–627, 728–747). -/
def circularCollar : FacetSurface
    (Boundary (p := p) (q := q) i j (B := B) (D := D) ⊕
      ((B ⊕ (C ⊕ BoundaryCycles p)) ⊕ (D ⊕ (C ⊕ BoundaryCycles q)))) where
  Component := (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).Component
  genus := (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).genus
  boundary := Sum.elim (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).boundary
    (component i j (leftDisks (p := p)) (rightDisks (q := q)))

/-- Attach every original cut surface to the circular collar by the
existing regular-circle sewing construction (BHPW l.597–627, 728–747). -/
def sewCircularCollar :=
  (originalSurfaces S T).sew (circularCollar (B := B) (D := D) (C := C) i j)

/-- Attaching the original facets to the circular collar recovers the
actual component quotient of general interval sewing
(BHPW l.458–487, 597–627; F l.1213–1219). -/
def circularCollarComponentEquiv :
    (sewCircularCollar i j S T).Component ≃ Component i j S T :=
  (FacetGraph.circleCollarEquiv S.boundary T.boundary
    (leftFacet i (leftDisks (p := p))) (rightFacet j (rightDisks (q := q)))).trans
      (Quot.congrRight (fun _ _ => exists_congr (fun e => by cases e <;> rfl)))

/-- Every original facet has its original sewn component after circular
sewing of the collar (BHPW l.458–487, 597–627). -/
@[simp] theorem circularCollarComponentEquiv_original (v : S.Component ⊕ T.Component) :
    circularCollarComponentEquiv i j S T
      ((originalSurfaces S T).sewnComponent (circularCollar i j) (.inl v)) =
        component i j S T v := rfl

/-- Each original circular input attaches to its prescribed sewn
component after the collar comparison (BHPW l.597–627). -/
@[simp] theorem circularCollarComponentEquiv_input
    (x : (B ⊕ (C ⊕ BoundaryCycles p)) ⊕ (D ⊕ (C ⊕ BoundaryCycles q))) :
    circularCollarComponentEquiv i j S T
      ((originalSurfaces S T).sewnComponent (circularCollar i j)
        (.inr (component i j (leftDisks (p := p)) (rightDisks (q := q)) x))) =
          component i j S T (Sum.map S.boundary T.boundary x) := rfl

/-- All remaining boundary circles have exactly their original interval
sewing attachments after the circular collar is attached
(BHPW l.458–487, 597–627, 728–747). -/
theorem circularCollarComponentEquiv_boundary
    (z : Boundary (p := p) (q := q) i j (B := B) (D := D)) :
    circularCollarComponentEquiv i j S T
      ((sewCircularCollar i j S T).boundary (.inr z)) = boundary i j S T z := by
  rcases z with (b | d) | k
  · rfl
  · rfl
  · induction k using Quotient.inductionOn with
    | h x => cases x <;> rfl

/-- The component of an elementary sewn facet in the original interval
sewing (BHPW l.458–487, 597–627). -/
def diskComponent : (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).Component →
    Component i j S T := fun k => circularCollarComponentEquiv i j S T
      ((originalSurfaces S T).sewnComponent (circularCollar i j) (.inr k))

/-- Every original disk retains its actual original surface attachment
under the component comparison (BHPW l.597–627). -/
@[simp] theorem diskComponent_class
    (x : (B ⊕ (C ⊕ BoundaryCycles p)) ⊕ (D ⊕ (C ⊕ BoundaryCycles q))) :
    diskComponent i j S T (component i j (leftDisks (p := p)) (rightDisks (q := q)) x) =
      component i j S T (Sum.map S.boundary T.boundary x) := rfl

/-- The Euler characteristic of the elementary sewn facet counts its
original disks and subtracts its regular sewing intervals
(BHPW (2.18), l.597–613). -/
theorem diskSewing_eulerChar
    (k : (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).Component) :
    (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).toNilPreFoam.eulerChar k =
      (Nat.card {x // component i j (leftDisks (p := p)) (rightDisks (q := q)) x = k} : ℤ) -
        intervalCount i j (leftDisks (p := p)) (rightDisks (q := q)) k := by
  classical
  change Component i j (leftDisks (p := p)) (rightDisks (q := q)) at k
  change (sew i j _ _).toNilPreFoam.eulerChar k = _
  rw [sew_eulerChar, eulerChar]
  have he : Sum.elim (leftDisks (p := p) (B := B) (C := C)).toNilPreFoam.eulerChar
      (rightDisks (q := q) (D := D) (C := C)).toNilPreFoam.eulerChar = fun _ => (1 : ℤ) :=
    funext (Sum.rec
      (ThetaPrefoam.diskFacets_eulerChar (A := B ⊕ (C ⊕ BoundaryCycles p)))
      (ThetaPrefoam.diskFacets_eulerChar (A := D ⊕ (C ⊕ BoundaryCycles q))))
  dsimp only [facetSum]
  dsimp only [FacetSurface.toNilPreFoam] at he ⊢
  rw [he]
  simp [Nat.card_eq_fintype_card]

/-- Removing one disk for every original cut-boundary circle cancels
all elementary disk contributions to Euler characteristic. Only the
negative regular interval count remains on each elementary sewn facet
(BHPW (2.18), l.597–613). -/
theorem circularCollar_eulerChar
    (k : (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).Component) :
    (circularCollar (B := B) (D := D) (C := C) i j).toNilPreFoam.eulerChar k =
      -(intervalCount i j (leftDisks (p := p)) (rightDisks (q := q)) k : ℤ) := by
  have hb : (circularCollar (B := B) (D := D) (C := C) i j).boundaryCount k =
      (diskSewing (B := B) (D := D) (C := C) i j).boundaryCount k +
        Nat.card {x // component i j (leftDisks (p := p)) (rightDisks (q := q)) x = k} :=
    FiberCounting.card_sum (fun z => (circularCollar (B := B) (D := D) (C := C) i j).boundary z = k)
  have hd := diskSewing_eulerChar i j k
  rw [FacetSurface.toNilPreFoam_eulerChar] at hd
  have hc := FacetSurface.toNilPreFoam_eulerChar
    (circularCollar (p := p) (q := q) (B := B) (D := D) (C := C) i j) k
  change _ = 2 - 2 *
    ((diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).genus k : ℤ) - _ at hc
  omega

/-- Each original facet keeps its original boundary-circle count in
the disjoint union of the circular inputs (BHPW l.458–487, 728–747). -/
theorem originalSurfaces_boundaryCount (v : S.Component ⊕ T.Component) :
    (originalSurfaces S T).boundaryCount v = Sum.elim S.boundaryCount T.boundaryCount v :=
  (Nat.card_congr (Equiv.subtypeEquiv (Equiv.emptySum Empty _) (fun z => by
    cases z with
    | inl e => exact e.elim
    | inr z => rfl))).trans (FiberCounting.card_sumMap S.boundary T.boundary v)

/-- Every original facet retains its Euler characteristic when the two
original surfaces are regarded as circular inputs of the collar
(BHPW l.458–487, 597–627). -/
theorem originalSurfaces_eulerChar (v : S.Component ⊕ T.Component) :
    (originalSurfaces S T).toNilPreFoam.eulerChar v =
      Sum.elim S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar v := by
  have hb := originalSurfaces_boundaryCount S T v
  change (originalSurfaces S T).Component at v
  rw [FacetSurface.toNilPreFoam_eulerChar, hb]
  cases v with
  | inl v => exact (S.toNilPreFoam_eulerChar v).symm
  | inr v => exact (T.toNilPreFoam_eulerChar v).symm

open Classical in
/-- Every regular interval on an original sewn facet belongs to exactly
one elementary collar facet on that same component
(BHPW (2.18), l.597–613). -/
theorem sum_disk_intervalCount (K : Component i j S T) :
    (∑ k : {k // diskComponent i j S T k = K},
      intervalCount i j (leftDisks (p := p)) (rightDisks (q := q)) k.val) =
        intervalCount i j S T K :=
  FiberCounting.sum_card_comp
    (fun e : E => component i j (leftDisks (p := p)) (rightDisks (q := q))
      (.inl (leftFacet i (leftDisks (p := p)) (.inl e))))
    (diskComponent i j S T) K

open Classical in
/-- Summing the punctured elementary facets over one actual component
gives precisely the negative interval correction
(BHPW (2.18), l.597–613). -/
theorem sum_circularCollar_eulerChar (K : Component i j S T) :
    (∑ k : {k // diskComponent i j S T k = K},
      (circularCollar (B := B) (D := D) (C := C) i j).toNilPreFoam.eulerChar k.val) =
        -(intervalCount i j S T K : ℤ) := by
  simp_rw [circularCollar_eulerChar]
  rw [Finset.sum_neg_distrib, ← Nat.cast_sum, sum_disk_intervalCount]

/-- The facets on a circularly sewn component consist of its original
facets and its punctured elementary facets, with their actual interval
sewing components retained (BHPW l.458–487, 597–627). -/
def circularCollarFacetEquiv (K : (sewCircularCollar i j S T).Component) :
    {v // (originalSurfaces S T).sewnComponent (circularCollar i j) v = K} ≃
      ({v // component i j S T v = circularCollarComponentEquiv i j S T K} ⊕
        {k // diskComponent i j S T k = circularCollarComponentEquiv i j S T K}) :=
  (Equiv.subtypeEquivRight
    (fun _ => (circularCollarComponentEquiv i j S T).injective.eq_iff.symm)).trans
    Equiv.subtypeSum

open Classical in
/-- Additive decorations on the circularly sewn component separate
into the original facets and the punctured elementary facets
(BHPW l.458–464, 597–627). -/
theorem sum_circularCollar_facets {M : Type*} [AddCommMonoid M]
    (a : S.Component ⊕ T.Component → M)
    (b : (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).Component → M)
    (K : (sewCircularCollar i j S T).Component) :
    (∑ v : {v // (originalSurfaces S T).sewnComponent (circularCollar i j) v = K},
      Sum.elim a b v.val) =
      (∑ v : {v // component i j S T v = circularCollarComponentEquiv i j S T K}, a v.val) +
        ∑ k : {k // diskComponent i j S T k = circularCollarComponentEquiv i j S T K}, b k.val :=
  ((circularCollarFacetEquiv i j S T K).symm.sum_comp
    (fun v => Sum.elim a b v.val)).symm.trans (Fintype.sum_sum_type _)

open Classical in
/-- Circular sewing of the collar preserves the exact componentwise
Euler characteristic of the original interval sewing
(BHPW (2.18), l.597–613; F l.1213–1219). -/
theorem sewCircularCollar_eulerChar (K : (sewCircularCollar i j S T).Component) :
    (sewCircularCollar i j S T).toNilPreFoam.eulerChar K =
      eulerChar i j S T (circularCollarComponentEquiv i j S T K) := by
  have h := (originalSurfaces S T).sew_eulerChar (circularCollar i j) K
  refine h.trans (((circularCollarFacetEquiv i j S T K).symm.sum_comp
    (fun v => Sum.elim (originalSurfaces S T).toNilPreFoam.eulerChar
      (circularCollar i j).toNilPreFoam.eulerChar v.val)).symm.trans ?_)
  rw [Fintype.sum_sum_type]
  change (∑ v : {v // component i j S T v = circularCollarComponentEquiv i j S T K},
      (originalSurfaces S T).toNilPreFoam.eulerChar v.val) +
    (∑ k : {k // diskComponent i j S T k = circularCollarComponentEquiv i j S T K},
      (circularCollar (B := B) (D := D) (C := C) i j).toNilPreFoam.eulerChar k.val) = _
  simp only [originalSurfaces_eulerChar, sum_circularCollar_eulerChar, eulerChar, facetSum,
    sub_eq_add_neg]
  rfl

/-- The circularly sewn collar has exactly the computed remaining
boundary circles on each original interval-sewing component
(BHPW l.458–487, 597–627, 728–747). -/
theorem sewCircularCollar_boundaryCount (K : (sewCircularCollar i j S T).Component) :
    (sewCircularCollar i j S T).boundaryCount K =
      boundaryCount i j S T (circularCollarComponentEquiv i j S T K) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.emptySum Empty _) ?_)
  intro z
  cases z with
  | inl e => exact e.elim
  | inr z =>
    simpa only [Equiv.emptySum_apply_inr, circularCollarComponentEquiv_boundary] using
      ((circularCollarComponentEquiv i j S T).injective.eq_iff
        (a := (sewCircularCollar i j S T).boundary (.inr z)) (b := K)).symm

/-- Replacing interval sewing by circular sewing of the collar preserves
the genus of every actual sewn facet, for arbitrary original genera
and boundary attachments (BHPW l.458–487, 597–627, 728–747;
F l.1213–1219). -/
theorem sewCircularCollar_genus (K : (sewCircularCollar i j S T).Component) :
    (sewCircularCollar i j S T).genus K =
      (sew i j S T).genus (circularCollarComponentEquiv i j S T K) := by
  have hc := (sewCircularCollar i j S T).toNilPreFoam_eulerChar K
  have hs := (sew i j S T).toNilPreFoam_eulerChar (circularCollarComponentEquiv i j S T K)
  rw [sewCircularCollar_eulerChar, sewCircularCollar_boundaryCount] at hc
  rw [sew_eulerChar] at hs
  change _ = 2 - 2 * ((sew i j S T).genus (circularCollarComponentEquiv i j S T K) : ℤ) -
    boundaryCount i j S T (circularCollarComponentEquiv i j S T K) at hs
  omega

end ExoticS4.Gl2.Blanchet.PartialSewing
