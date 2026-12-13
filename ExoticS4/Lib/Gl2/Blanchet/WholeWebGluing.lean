module

public import ExoticS4.Lib.Gl2.Blanchet.PartialWebPrefoam

/-!
# Closing two prefoams along a whole web

The general partial-boundary construction produces a closed prefoam when
all boundary components are selected. This includes distinct pieces and
binding intervals. Its genera come from the proved componentwise interval
Euler formula (BHPW l.458–487, 597–627, 728–747; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace BicoloredWeb

/-- A closed trivalent web without vertices has no regular interval edges
(BHPW l.393–403). -/
instance edgeIsEmpty (W : BicoloredWeb) [IsEmpty W.Vertex] : IsEmpty W.Edge :=
  ⟨fun e => isEmptyElim (W.toClosedWeb.incident (e, false))⟩

namespace Embedding

/-- Selecting a whole web leaves no vertices (BHPW l.597–627). -/
instance complementReflVertexIsEmpty (W : BicoloredWeb) :
    IsEmpty (Embedding.refl W).complementWeb.Vertex :=
  ⟨fun v => v.property ⟨v.val, rfl⟩⟩

/-- Selecting a whole web leaves no vertex-free circles (BHPW l.597–627). -/
instance complementReflCircleIsEmpty (W : BicoloredWeb) :
    IsEmpty (Embedding.refl W).complementWeb.Circle :=
  ⟨fun c => c.property ⟨c.val, rfl⟩⟩

end Embedding
end BicoloredWeb

namespace WebPrefoam

variable {W : BicoloredWeb}

/-- An empty web boundary has no binding intervals (BHPW l.458–487). -/
instance intervalsIsEmpty (F : WebPrefoam W) [IsEmpty W.Vertex] :
    IsEmpty F.intervals.Interval :=
  ⟨fun i => isEmptyElim (F.intervals.endpoint (i, false))⟩

/-- There are no boundary segments when the boundary has no vertices
(BHPW l.458–487). -/
instance segmentsIsEmpty (F : WebPrefoam W) [IsEmpty W.Vertex] (red : Bool) :
    IsEmpty (F.intervals.Segment red) :=
  ⟨Sum.elim (fun s => isEmptyElim s.1) (fun e => isEmptyElim e.val)⟩

/-- Remove an empty external boundary while retaining every circular
binding and cut surface (BHPW (2.23), l.728–747). -/
def emptyBoundaryEquiv (F : WebPrefoam W) [IsEmpty W.Vertex] [IsEmpty W.Circle]
    (red : Bool) :
    (F.corners red).Boundary F.BindingCircle ≃ F.BindingCircle × FacetSide red :=
  Equiv.sumEmpty _ _

/-- A prefoam with empty external boundary determines a closed prefoam,
regardless of the type used for that empty web (BHPW l.458–487, 728–747). -/
def closeEmptyBoundary (F : WebPrefoam W) [IsEmpty W.Vertex] [IsEmpty W.Circle] :
    ClosedPrefoam where
  Binding := F.BindingCircle
  blue := (F.surface false).reindexBoundary (F.emptyBoundaryEquiv false).symm
  red := (F.surface true).reindexBoundary
    ((Equiv.prodPUnit _).symm.trans (F.emptyBoundaryEquiv true).symm)
  dots := F.dots

/-- Removing the empty boundary preserves the blue Euler characteristic
on every actual facet (BHPW l.597–613, 728–747). -/
theorem closeEmptyBoundary_blue_eulerChar (F : WebPrefoam W)
    [IsEmpty W.Vertex] [IsEmpty W.Circle] (K : (F.surface false).Component) :
    F.closeEmptyBoundary.blue.toNilPreFoam.eulerChar K =
      (F.surface false).toNilPreFoam.eulerChar K :=
  (F.surface false).reindexBoundary_eulerChar _ K

/-- Removing the empty boundary preserves the red Euler characteristic
on every actual facet (BHPW l.597–613, 728–747). -/
theorem closeEmptyBoundary_red_eulerChar (F : WebPrefoam W)
    [IsEmpty W.Vertex] [IsEmpty W.Circle] (K : (F.surface true).Component) :
    F.closeEmptyBoundary.red.toNilPreFoam.eulerChar K =
      (F.surface true).toNilPreFoam.eulerChar K :=
  (F.surface true).reindexBoundary_eulerChar _ K

end WebPrefoam

namespace PartialComposition

/-- Whole-boundary sewing has no external vertices (BHPW l.597–627). -/
instance wholeExternalVertexIsEmpty (W : BicoloredWeb) :
    IsEmpty (externalWeb (.refl W) (.refl W.reverse)).Vertex :=
  inferInstanceAs (IsEmpty ((BicoloredWeb.Embedding.refl W).complementWeb.Vertex ⊕
    (BicoloredWeb.Embedding.refl W.reverse).complementWeb.Vertex))

/-- Whole-boundary sewing has no external regular circles (BHPW l.597–627). -/
instance wholeExternalCircleIsEmpty (W : BicoloredWeb) :
    IsEmpty (externalWeb (.refl W) (.refl W.reverse)).Circle :=
  inferInstanceAs (IsEmpty ((BicoloredWeb.Embedding.refl W).complementWeb.Circle ⊕
    (BicoloredWeb.Embedding.refl W.reverse).complementWeb.Circle))

end PartialComposition

namespace WebPrefoam

variable {W : BicoloredWeb} (F G : WebPrefoam W)

/-- Glue distinct prefoams along their whole common web, reflecting the
second piece. All newly closed bindings, ordered sides, facet genera and
dots are those of the actual partial-boundary construction. No genus or
evaluation compatibility is assumed (BHPW l.458–487, 597–627, 728–747). -/
def closedWebComposite (h : F.BlueCornersCompatible G) : ClosedPrefoam :=
  (PartialComposition.webPrefoam F G.reverse (.refl W) (.refl W.reverse)
    ((PartialComposition.compatible_whole_iff F G).mpr h)).closeEmptyBoundary

/-- The closed composite satisfies the actual interval Euler formula
on every blue facet (BHPW (2.18), l.597–613). -/
theorem closedWebComposite_blue_eulerChar (h : F.BlueCornersCompatible G)
    (K : PartialComposition.Facet F G.reverse (.refl W) (.refl W.reverse) false) :
    (F.closedWebComposite G h).blue.toNilPreFoam.eulerChar K =
      PartialComposition.eulerChar F G.reverse (.refl W) (.refl W.reverse) false K :=
  (closeEmptyBoundary_blue_eulerChar (PartialComposition.webPrefoam F G.reverse (.refl W)
    (.refl W.reverse)
    ((PartialComposition.compatible_whole_iff F G).mpr h)) K).trans
    (PartialComposition.webPrefoam_eulerChar F G.reverse (.refl W) (.refl W.reverse) _ false K)

/-- The closed composite satisfies the actual interval Euler formula
on every red facet (BHPW (2.18), l.597–613). -/
theorem closedWebComposite_red_eulerChar (h : F.BlueCornersCompatible G)
    (K : PartialComposition.Facet F G.reverse (.refl W) (.refl W.reverse) true) :
    (F.closedWebComposite G h).red.toNilPreFoam.eulerChar K =
      PartialComposition.eulerChar F G.reverse (.refl W) (.refl W.reverse) true K :=
  (closeEmptyBoundary_red_eulerChar (PartialComposition.webPrefoam F G.reverse (.refl W)
    (.refl W.reverse)
    ((PartialComposition.compatible_whole_iff F G).mpr h)) K).trans
    (PartialComposition.webPrefoam_eulerChar F G.reverse (.refl W) (.refl W.reverse) _ true K)

/-- All blue dots survive whole-web sewing on their actual facets
(BHPW l.458–464, 597–613). -/
theorem closedWebComposite_dots (h : F.BlueCornersCompatible G)
    (K : PartialComposition.Facet F G.reverse (.refl W) (.refl W.reverse) false) :
    (F.closedWebComposite G h).dots K =
      PartialComposition.dots F G.reverse (.refl W) (.refl W.reverse) K := rfl

end WebPrefoam
end ExoticS4.Gl2.Blanchet
