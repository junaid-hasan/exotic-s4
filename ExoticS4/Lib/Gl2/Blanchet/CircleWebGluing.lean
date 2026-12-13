module

public import ExoticS4.Lib.Gl2.Blanchet.BlueFacetAttachments
public import ExoticS4.Lib.Gl2.Blanchet.CircleGluing

/-!
# Gluing prefoams along vertex-free web boundaries

For a boundary consisting of regular circles, the sewing multigraph gives
nonnegative integral genera on the actual glued cut facets. This discharges
the genus parity and upper-bound criterion in the vertex-free case and
constructs the closed composite with its ordered binding attachments and
dots (BHPW l.458–487, 597–627, 728–740; F l.1213–1219).
Binding intervals and partial web gluing with vertices require further work.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

variable {W : BicoloredWeb} [IsEmpty W.Vertex] (F G : WebPrefoam W)

/-- The facet sides of either colour form a finite type. -/
local instance (red : Bool) : Fintype (FacetSide red) :=
  match red with
  | false => inferInstanceAs (Fintype (Fin 2))
  | true => inferInstanceAs (Fintype Unit)

local instance : IsEmpty W.Edge :=
  ⟨fun e => isEmptyElim (W.toClosedWeb.incident (e, false))⟩

local instance (F : WebPrefoam W) : IsEmpty F.intervals.Interval :=
  ⟨fun i => isEmptyElim (F.intervals.endpoint (i, false))⟩

local instance (F : WebPrefoam W) (red : Bool) : IsEmpty (F.intervals.Segment red) :=
  ⟨Sum.elim (fun s => isEmptyElim s.1) (fun e => isEmptyElim e.val)⟩

/-- Without web vertices there are only old circular binding sides and
regular web circles on each cut facet (BHPW §2.5, l.730–740). -/
def circleBoundaryEquiv (red : Bool) :
    (F.BindingCircle × FacetSide red) ⊕ W.CircleOf red ≃
      (F.corners red).Boundary F.BindingCircle :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumEmpty _ _).symm

/-- The original cut surface with its regular sewing circles separated
from the circular binding sides (BHPW §2.5, l.730–740). -/
def circleCutSurface (red : Bool) :
    FacetSurface ((F.BindingCircle × FacetSide red) ⊕ W.CircleOf red) :=
  (F.surface red).reindexBoundary (F.circleBoundaryEquiv red)

/-- The regular-circle sewing components are exactly the existing
whole-web gluing components when the web has no vertices
(BHPW l.458–487, 597–627, 728–740). -/
def circleFacetEquiv (red : Bool) :
    (F.circleCutSurface red).SewnComponent (G.circleCutSurface red) ≃ F.GluedFacet G red :=
  Quot.congrRight (fun x y => by
    constructor
    · rintro ⟨c, rfl, rfl⟩
      exact ⟨.inr c, rfl, rfl⟩
    · rintro ⟨e, rfl, rfl⟩
      cases e with
      | inl e => exact isEmptyElim e.val
      | inr c => exact ⟨c, rfl, rfl⟩)

/-- Both descriptions retain every original facet
(BHPW §2.5, l.730–740). -/
@[simp] theorem circleFacetEquiv_component (red : Bool)
    (v : (F.surface red).Component ⊕ (G.surface red).Component) :
    F.circleFacetEquiv G red
      ((F.circleCutSurface red).sewnComponent (G.circleCutSurface red) v) =
        F.facetClass G red v := rfl

/-- There are no new bindings from intervals on a vertex-free web.
The remaining binding sides are exactly the two sets of old sides
(BHPW §2.5, l.730–740). -/
def circleBindingEquiv (red : Bool) :
    F.GluedBinding G × FacetSide red ≃
      (F.BindingCircle × FacetSide red) ⊕ (G.BindingCircle × FacetSide red) where
  toFun := fun (k, s) => match k with
    | .inl k => .inl (k, s)
    | .inr (.inl k) => .inr (k, s)
    | .inr (.inr c) => isEmptyElim c
  invFun := Sum.elim (fun (k, s) => (.inl k, s)) (fun (k, s) => (.inr (.inl k), s))
  left_inv := by
    rintro ⟨k | (k | c), s⟩ <;> first | rfl | exact isEmptyElim c
  right_inv := by
    rintro (⟨k, s⟩ | ⟨k, s⟩) <;> rfl

/-- The regular-circle surface construction retains all constructed
ordered binding attachments (BHPW l.478–487, 728–740). -/
theorem circleFacetEquiv_boundary (h : F.BlueCornersCompatible G) (red : Bool)
    (b : F.GluedBinding G × FacetSide red) :
    F.circleFacetEquiv G red
      (((F.circleCutSurface red).sew (G.circleCutSurface red)).boundary
        (F.circleBindingEquiv G red b)) = F.gluedBoundary G h red b := by
  rcases b with ⟨k | (k | c), s⟩ <;> cases red <;>
    first | rfl | exact isEmptyElim c

private def circleFacetFiberEquiv (red : Bool) (K : F.GluedFacet G red) :
    {v // (F.circleCutSurface red).sewnComponent (G.circleCutSurface red) v =
      (F.circleFacetEquiv G red).symm K} ≃
        {v // F.facetClass G red v = K} :=
  Equiv.subtypeEquivRight (fun v =>
    ⟨fun hv => (F.circleFacetEquiv_component G red v).symm.trans
        ((congrArg (F.circleFacetEquiv G red) hv).trans
          ((F.circleFacetEquiv G red).apply_symm_apply K)),
      fun hv => (F.circleFacetEquiv G red).injective
        ((F.circleFacetEquiv_component G red v).trans
          (hv.trans ((F.circleFacetEquiv G red).apply_symm_apply K).symm))⟩)

private def circleBoundaryFiberEquiv (h : F.BlueCornersCompatible G)
    (red : Bool) (K : F.GluedFacet G red) :
    {b // F.gluedBoundary G h red b = K} ≃
      {b // ((F.circleCutSurface red).sew (G.circleCutSurface red)).boundary b =
        (F.circleFacetEquiv G red).symm K} :=
  Equiv.subtypeEquiv (F.circleBindingEquiv G red) (fun b =>
    ⟨fun hb => (F.circleFacetEquiv G red).injective
        (((F.circleFacetEquiv_boundary G h red b).trans hb).trans
          ((F.circleFacetEquiv G red).apply_symm_apply K).symm),
      fun hb => (F.circleFacetEquiv_boundary G h red b).symm.trans
        ((congrArg (F.circleFacetEquiv G red) hb).trans
          ((F.circleFacetEquiv G red).apply_symm_apply K))⟩)

private theorem circle_boundaryCount (h : F.BlueCornersCompatible G)
    (red : Bool) (K : F.GluedFacet G red) :
    ((F.circleCutSurface red).sew (G.circleCutSurface red)).boundaryCount
      ((F.circleFacetEquiv G red).symm K) = F.gluedBoundaryCount G h red K :=
  Nat.card_congr (F.circleBoundaryFiberEquiv G h red K).symm

open Classical in
private theorem circle_originalEulerChar (red : Bool) (K : F.GluedFacet G red) :
    (∑ v : {v // (F.circleCutSurface red).sewnComponent (G.circleCutSurface red) v =
      (F.circleFacetEquiv G red).symm K},
        Sum.elim (F.circleCutSurface red).toNilPreFoam.eulerChar
          (G.circleCutSurface red).toNilPreFoam.eulerChar v.val) =
            F.gluedEulerChar G red K := by
  classical
  have hv : ∀ v : (F.surface red).Component ⊕ (G.surface red).Component,
      Sum.elim (F.circleCutSurface red).toNilPreFoam.eulerChar
        (G.circleCutSurface red).toNilPreFoam.eulerChar v =
      Sum.elim (F.surface red).toNilPreFoam.eulerChar
        (G.surface red).toNilPreFoam.eulerChar v :=
    Sum.rec ((F.surface red).reindexBoundary_eulerChar (F.circleBoundaryEquiv red))
      ((G.surface red).reindexBoundary_eulerChar (G.circleBoundaryEquiv red))
  have hs := (F.circleFacetFiberEquiv G red K).sum_comp
    (fun v => Sum.elim (F.surface red).toNilPreFoam.eulerChar
      (G.surface red).toNilPreFoam.eulerChar v.val)
  change (∑ v : {v // (F.circleCutSurface red).sewnComponent (G.circleCutSurface red) v =
    (F.circleFacetEquiv G red).symm K},
      Sum.elim (F.surface red).toNilPreFoam.eulerChar
        (G.surface red).toNilPreFoam.eulerChar v.val) = _ at hs
  refine (Finset.sum_congr rfl (fun v _ => hv v.val)).trans ?_
  refine hs.trans ?_
  simp only [gluedEulerChar, facetSum, gluedEdgeCount, Finset.univ_eq_empty,
    Finset.sum_empty, Nat.cast_zero, sub_zero]
  rfl

private theorem circle_sewnGenus_euler (h : F.BlueCornersCompatible G)
    (red : Bool) (K : F.GluedFacet G red) :
    F.gluedEulerChar G red K =
      2 - 2 * (((F.circleCutSurface red).sew (G.circleCutSurface red)).genus
        ((F.circleFacetEquiv G red).symm K) : ℤ) - F.gluedBoundaryCount G h red K := by
  have hχ := ((F.circleCutSurface red).sew_eulerChar (G.circleCutSurface red)
    ((F.circleFacetEquiv G red).symm K)).trans (F.circle_originalEulerChar G red K)
  exact hχ.symm.trans
    ((((F.circleCutSurface red).sew (G.circleCutSurface red)).toNilPreFoam_eulerChar
      ((F.circleFacetEquiv G red).symm K)).trans
        (congrArg (fun b : ℕ =>
          2 - 2 * (((F.circleCutSurface red).sew (G.circleCutSurface red)).genus
            ((F.circleFacetEquiv G red).symm K) : ℤ) - b)
          (F.circle_boundaryCount G h red K)))

/-- For a vertex-free web the blue corner condition is vacuous
(BHPW l.478–487). -/
theorem blueCornersCompatible_of_isEmptyVertex : F.BlueCornersCompatible G :=
  fun v => isEmptyElim v

/-- The actual Euler integer and constructed boundary count satisfy both
genus conditions on every facet when the common web has no vertices.
No parity, upper-bound or genus hypothesis is supplied
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
theorem gluedGenus_conditions_of_isEmptyVertex (red : Bool) (K : F.GluedFacet G red) :
    F.gluedEulerChar G red K + F.gluedBoundaryCount G
      (F.blueCornersCompatible_of_isEmptyVertex G) red K ≤ 2 ∧
    Even (F.gluedEulerChar G red K + F.gluedBoundaryCount G
      (F.blueCornersCompatible_of_isEmptyVertex G) red K) := by
  have he := F.circle_sewnGenus_euler G (F.blueCornersCompatible_of_isEmptyVertex G) red K
  exact ⟨by omega,
    ⟨1 - (((F.circleCutSurface red).sew (G.circleCutSurface red)).genus
      ((F.circleFacetEquiv G red).symm K) : ℤ), by omega⟩⟩

/-- The glued facets have unique nonnegative integral genera for every
vertex-free common web, with arbitrary original genera and circle
attachments (BHPW §2.5, l.728–740; F l.1213–1219). -/
theorem existsUnique_gluedGenus_of_isEmptyVertex (red : Bool) (K : F.GluedFacet G red) :
    ∃! g : ℕ, F.gluedEulerChar G red K = 2 - 2 * (g : ℤ) -
      F.gluedBoundaryCount G (F.blueCornersCompatible_of_isEmptyVertex G) red K :=
  (F.existsUnique_gluedGenus_iff G (F.blueCornersCompatible_of_isEmptyVertex G) red K).mpr
    (F.gluedGenus_conditions_of_isEmptyVertex G red K)

/-- The bindings of the glued foam form a finite type. -/
local instance : Fintype (F.GluedBinding G) := Fintype.ofFinite _

/-- The complete glued cut surface in either color for a vertex-free
common boundary. It uses the constructed attachments and unique genus
(BHPW §2.5, l.728–740; F l.1213–1219). -/
def circleGluedSurface (red : Bool) : FacetSurface (F.GluedBinding G × FacetSide red) where
  Component := F.GluedFacet G red
  genus K := (F.existsUnique_gluedGenus_of_isEmptyVertex G red K).exists.choose
  boundary := F.gluedBoundary G (F.blueCornersCompatible_of_isEmptyVertex G) red

/-- The constructed surface realizes exactly the Euler characteristic
prescribed by whole-web gluing (BHPW l.597–613, 728–740). -/
theorem circleGluedSurface_eulerChar (red : Bool) (K : F.GluedFacet G red) :
    (F.circleGluedSurface G red).toNilPreFoam.eulerChar K = F.gluedEulerChar G red K := by
  exact ((F.circleGluedSurface G red).toNilPreFoam_eulerChar K).trans
    (F.existsUnique_gluedGenus_of_isEmptyVertex G red K).exists.choose_spec.symm

/-- Glue the complete common vertex-free boundary. All old circular
bindings, their ordered blue sides, connected facet genera and additive
dots are retained. This is a closed abstract prefoam; it does not assert
embedded isotopy invariance or gluing along webs with vertices
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
def closedCircleComposite : ClosedPrefoam where
  Binding := F.GluedBinding G
  blue := F.circleGluedSurface G false
  red := (F.circleGluedSurface G true).reindexBoundary (Equiv.prodPUnit _).symm
  dots := F.gluedDots G

/-- The blue surface of the closed composite satisfies the componentwise
Euler gluing formula (BHPW l.597–613, 728–740; F l.1213–1219). -/
theorem closedCircleComposite_blue_eulerChar (K : F.GluedFacet G false) :
    (F.closedCircleComposite G).blue.toNilPreFoam.eulerChar K =
      F.gluedEulerChar G false K :=
  F.circleGluedSurface_eulerChar G false K

/-- The red surface satisfies the same Euler gluing formula, with one
red boundary circle per binding (BHPW l.478–487, 728–740). -/
theorem closedCircleComposite_red_eulerChar (K : F.GluedFacet G true) :
    (F.closedCircleComposite G).red.toNilPreFoam.eulerChar K =
      F.gluedEulerChar G true K :=
  ((F.circleGluedSurface G true).reindexBoundary_eulerChar (Equiv.prodPUnit _).symm K).trans
    (F.circleGluedSurface_eulerChar G true K)

/-- Total dots in the closed composite equal the sum of the two original
dot counts (BHPW l.458–464, 597–613). -/
theorem closedCircleComposite_sum_dots :
    (∑ K, (F.closedCircleComposite G).dots K) = ∑ a, F.dots a + ∑ b, G.dots b :=
  F.sum_gluedDots G

end ExoticS4.Gl2.Blanchet.WebPrefoam
