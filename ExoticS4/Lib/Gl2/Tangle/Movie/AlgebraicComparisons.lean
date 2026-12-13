/- Reference movie comparisons with exterior and framing transport (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.TypeICertificates
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM5Certificate
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Value
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Certificate
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM8Clip
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9Clip
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Value
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM11Certificate
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM12Certificate
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM13
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM14Compression
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Clip

/-!
# Algebraic representatives of the fifteen movie moves

F l.1272–1283 requires signed comparisons before taking homology. This finite
family records the actual maps proved in the individual movie-move modules,
with exact diagram endpoints. It includes both time directions of the invertible
comparisons, both R2 alignments where provided, and the Morse comparisons.

MM7 uses the displayed red completion. The decorated MM12 right map carries its
explicit minus sign. MM8 uses the reversed-regular grouped presentation, whose
comparison has phase +1; it does not identify this with the differently oriented
alternating presentation. MM13 uses the T1-normalized shaded maps.

The theorem below concerns these specified algebraic representatives. Matching
all oriented, mirrored and framed geometric event templates with them remains
separate. No statement about geometric completeness is made here.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.AlgebraicComparisons
open CategoryTheory

/-- The proved local representatives; a `reverse` flag selects the actual inverse
maps for MM6–MM10, and the separately constructed Morse clips for MM11–MM14. -/
inductive Case
  | typeI (c : TypeI.Case)
  | mm5Uniform (left positive : Bool)
  | mm5Mixed (left p q : Bool)
  | mm6 (reverse : Bool)
  | mm7 (reverse : Bool)
  | mm8 (reverse : Bool)
  | mm9 (reverse : Bool)
  | mm10 (reverse : Bool)
  | mm11 (reverse : Bool)
  | mm12 (reverse : Bool)
  | mm12Decorated
  | mm13 (reverse : Bool)
  | mm14 (parallel reverse : Bool)
  | mm15 (negativeFirst : Bool)
  deriving DecidableEq, Fintype

/-- Boundary cuts retained by each algebraic representative. -/
def Case.boundary : Case → Type
  | .typeI c => c.boundary
  | .mm5Uniform .. | .mm5Mixed .. | .mm6 .. | .mm15 .. => Fin 3
  | .mm7 .. | .mm11 .. | .mm14 .. => Unit
  | .mm8 .. | .mm9 .. | .mm13 .. => Bool
  | .mm10 .. => Fin 4
  | .mm12 .. | .mm12Decorated => Empty

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Exact source diagram of a reference comparison (F l.1282). -/
def source : (c : Case) → Diagram P k c.boundary
  | .typeI c => TypeI.endpoint c
  | .mm5Uniform true p => ReidemeisterThree.left p
  | .mm5Uniform false p => ReidemeisterThree.right p
  | .mm5Mixed l p q => MM5.Mixed.endpoint l p q
  | .mm6 false => MM6.sourceDiagram true
  | .mm6 true => MM6.survivingPair
  | .mm7 _ => ReidemeisterDiagram.positiveStrand
  | .mm8 false => MovieTool.MM8Recut.directContext.plug ReidemeisterDiagram.negativeStrand
  | .mm8 true => MovieTool.MM8Recut.directContext.plug ReidemeisterDiagram.negativeCurl
  | .mm9 false => ExoticS4.Movie.MM9Endpoints.Site.left.contracted
  | .mm9 true => ExoticS4.Movie.MM9Endpoints.Site.right.contracted
  | .mm10 false => MM10.stillWord true 0
  | .mm10 true => MM10.stillWord true 4
  | .mm11 false => .flat FoamCat.curlCore
  | .mm11 true => .flat (FoamCat.curlCore.subdivide ())
  | .mm12 false => .flat MovieMove.MM12.birthSource
  | .mm12 true => MovieMove.MM12.negativeCurl
  | .mm12Decorated => .flat MovieMove.MM12Decorated.source
  | .mm13 false => .flat (FoamCat.twoArcs.shiftBy (-1))
  | .mm13 true => .negative FoamCat.twoArcs false true Bool.false_ne_true
  | .mm14 _ false => .flat MovieMove.MM14.birthSource
  | .mm14 p true => MovieMove.MM14.bigon p false
  | .mm15 n => MovieMove.MM15.throughDiagram n false

/-- Exact target diagram; the MM11 subdivision and all quantum offsets are retained. -/
def target : (c : Case) → Diagram P k c.boundary
  | .typeI c => TypeI.endpoint c
  | .mm5Uniform true p => ReidemeisterThree.left p
  | .mm5Uniform false p => ReidemeisterThree.right p
  | .mm5Mixed l p q => MM5.Mixed.endpoint l p q
  | .mm6 false => MM6.survivingPair
  | .mm6 true => MM6.sourceDiagram true
  | .mm7 _ => ReidemeisterDiagram.positiveStrand
  | .mm8 false => MovieTool.MM8Recut.directContext.plug ReidemeisterDiagram.negativeCurl
  | .mm8 true => MovieTool.MM8Recut.directContext.plug ReidemeisterDiagram.negativeStrand
  | .mm9 false => ExoticS4.Movie.MM9Endpoints.Site.right.contracted
  | .mm9 true => ExoticS4.Movie.MM9Endpoints.Site.left.contracted
  | .mm10 false => MM10.stillWord true 4
  | .mm10 true => MM10.stillWord true 0
  | .mm11 false => .flat (MovieMove.MM11.target FoamCat.curlCore ())
  | .mm11 true => .flat FoamCat.curlCore
  | .mm12 false => MovieMove.MM12.positiveCurl
  | .mm12 true => .flat MovieMove.MM12.empty
  | .mm12Decorated => MovieMove.MM12.negativeCurl
  | .mm13 false => .negative (FoamCat.twoArcs.shiftBy 1) false true Bool.false_ne_true
  | .mm13 true => .flat FoamCat.twoArcs
  | .mm14 p false => MovieMove.MM14.bigon p true
  | .mm14 _ true => .flat MovieMove.MM14.deathTarget
  | .mm15 n => MovieMove.MM15.turnbackDiagram n true

/-- First map of each comparison, assembled from the original event maps and recuts. -/
def leftMap : (c : Case) → (source (P := P) (k := k) c).complex ⟶ (target c).complex
  | .typeI c => (TypeI.moving c).map ReidemeisterEvent.map
  | .mm5Uniform true p => (MM5.leftClip p).map (MM5.uniformEventMap p)
  | .mm5Uniform false p => (MM5.rightClip p).map (MM5.uniformEventMap p)
  | .mm5Mixed l p q => (MM5.Mixed.clip l p q).map (MM5.Mixed.eventMap p q)
  | .mm6 false => MM6.uniformEquivalence.hom
  | .mm6 true => MM6.uniformEquivalence.inv
  | .mm7 false => MovieMove.MM7.signedEquiv.hom
  | .mm7 true => MovieMove.MM7.signedEquiv.inv
  | .mm8 false => MovieMove.MM8.directFromStrand.hom
  | .mm8 true => MovieMove.MM8.directFromStrand.inv
  | .mm9 false => MovieMove.MM9.movingEquiv.hom
  | .mm9 true => MovieMove.MM9.movingEquiv.inv
  | .mm10 false => MM10.positiveSide.hom
  | .mm10 true => MM10.positiveSide.inv
  | .mm11 false => (MovieMove.MM11.left FoamCat.curlCore ()).map MovieMove.MM11.Event.map
  | .mm11 true => (MovieMove.MM11.reverseLeft FoamCat.curlCore ()).map MovieMove.MM11.Event.map
  | .mm12 false => MovieMove.MM12.left.map MovieMove.MM12.Event.map
  | .mm12 true => MovieMove.MM12.reverseLeft.map MovieMove.MM12.Event.map
  | .mm12Decorated => MovieMove.MM12Decorated.left.map MovieMove.MM12Decorated.Event.map
  | .mm13 false => MovieMove.R10.downComparisonChain FoamCat.twoArcs Bool.false_ne_true false
  | .mm13 true => MovieMove.R10.upComparisonChain FoamCat.twoArcs Bool.false_ne_true false
  | .mm14 p false => (MovieMove.MM14.down p false).map MovieMove.MM14.Event.map ≫
      (MovieMove.MM14.planarCutIso p).hom
  | .mm14 p true => (MovieMove.MM14.planarCutIso p).hom ≫
      (MovieMove.MM14.up p true).map MovieMove.MM14.Event.map
  | .mm15 n => MovieMove.MM15.beforeClip n

/-- Second map, retaining the completed MM7 convention and the explicit decorated
MM12 correction by minus one. These signs are never erased by projectivization. -/
def rightMap : (c : Case) → (source (P := P) (k := k) c).complex ⟶ (target c).complex
  | .typeI c => (TypeI.stationary c).map ReidemeisterEvent.map
  | .mm5Uniform true _ => 𝟙 _
  | .mm5Uniform false _ => 𝟙 _
  | .mm5Mixed _ _ _ => 𝟙 _
  | .mm6 false => MM6.mixedEquivalence.hom
  | .mm6 true => MM6.mixedEquivalence.inv
  | .mm7 _ => 𝟙 _
  | .mm8 false => MovieMove.MM8.tripleFromStrand.hom
  | .mm8 true => MovieMove.MM8.tripleFromStrand.inv
  | .mm9 false => MovieMove.MM9.stationaryIso.hom
  | .mm9 true => MovieMove.MM9.stationaryIso.inv
  | .mm10 false => MM10.negativeSide.hom
  | .mm10 true => MM10.negativeSide.inv
  | .mm11 false => (MovieMove.MM11.right FoamCat.curlCore ()).map MovieMove.MM11.Event.map
  | .mm11 true => (MovieMove.MM11.reverseRight FoamCat.curlCore ()).map MovieMove.MM11.Event.map
  | .mm12 false => MovieMove.MM12.right.map MovieMove.MM12.Event.map
  | .mm12 true => MovieMove.MM12.reverseRight.map MovieMove.MM12.Event.map
  | .mm12Decorated => Cx.smulMap (-1 : k)
      (MovieMove.MM12Decorated.right.map MovieMove.MM12Decorated.Event.map)
  | .mm13 false => MovieMove.R10.downComparisonChain FoamCat.twoArcs Bool.false_ne_true true
  | .mm13 true => MovieMove.R10.upComparisonChain FoamCat.twoArcs Bool.false_ne_true true
  | .mm14 p false => (MovieMove.MM14.down p true).map MovieMove.MM14.Event.map
  | .mm14 p true => (MovieMove.MM14.up p false).map MovieMove.MM14.Event.map
  | .mm15 n => MovieMove.MM15.afterClip n

/-- Every listed representative induces homotopic maps, with the signs displayed
above (F l.1272–1283). Injectivity is used by the MM6 and MM10 Hom-line arguments. -/
theorem comparison (hinj : Function.Injective (algebraMap k R)) (c : Case) :
    Cx.Homotopic (leftMap (P := P) (k := k) c) (rightMap c) :=
  match c with
  | .typeI c => TypeI.comparison c
  | .mm5Uniform true p => (MM5.uniformComparison p).1
  | .mm5Uniform false p => (MM5.uniformComparison p).2
  | .mm5Mixed l p q => MM5.Mixed.comparison l p q
  | .mm6 false => MM6.comparison hinj
  | .mm6 true => MM6.uniformEquivalence.inv_homotopic _ (MM6.comparison hinj)
  | .mm7 false => MovieMove.MM7.comparison.1
  | .mm7 true => MovieMove.MM7.comparison.2
  | .mm8 false => .of_eq MovieMove.MM8.tripleFromStrand_eq_direct.symm
  | .mm8 true => MovieMove.MM8.directFromStrand.inv_homotopic _
      (.of_eq MovieMove.MM8.tripleFromStrand_eq_direct.symm)
  | .mm9 false => .of_eq MovieMove.MM9.moving_eq_stationary
  | .mm9 true => MovieMove.MM9.moving_reverse_comparison
  | .mm10 false => MM10.comparison hinj
  | .mm10 true => MM10.positiveSide.inv_homotopic _ (MM10.comparison hinj)
  | .mm11 false => MovieMove.MM11.homotopic FoamCat.curlCore ()
  | .mm11 true => MovieMove.MM11.reverseHomotopic FoamCat.curlCore ()
  | .mm12 false => .of_eq MovieMove.MM12.map_left_eq_right
  | .mm12 true => .of_eq MovieMove.MM12.map_reverseLeft_eq_reverseRight
  | .mm12Decorated => .of_eq MovieMove.MM12Decorated.map_left_eq_corrected_right
  | .mm13 false => .of_eq (MovieMove.R10.downComparisonChain_eq _ Bool.false_ne_true)
  | .mm13 true => .of_eq (MovieMove.R10.upComparisonChain_eq _ Bool.false_ne_true)
  | .mm14 p false => (MovieMove.MM14.planarCut_eventComparison p).1
  | .mm14 p true => (MovieMove.MM14.planarCut_eventComparison p).2
  | .mm15 n => MovieMove.MM15.mm15_homotopic n

/-- The first reference map in a presented exterior and a common quantum shift. -/
def placedLeft (c : Case) {C : Type} (H : DiagramContext P k c.boundary C) (q : ℤ) :
    (FoamCat.shiftCx q).obj (H.plug (source c)).complex ⟶
      (FoamCat.shiftCx q).obj (H.plug (target c)).complex :=
  (FoamCat.shiftCx q).map (H.map (leftMap c))

/-- The second reference map in the same exterior and quantum shift. -/
def placedRight (c : Case) {C : Type} (H : DiagramContext P k c.boundary C) (q : ℤ) :
    (FoamCat.shiftCx q).obj (H.plug (source c)).complex ⟶
      (FoamCat.shiftCx q).obj (H.plug (target c)).complex :=
  (FoamCat.shiftCx q).map (H.map (rightMap c))

/-- Exterior insertion and a common framing offset retain the comparison, including
its sign (F l.1274–1275, 1282–1283). -/
theorem placed_comparison (hinj : Function.Injective (algebraMap k R))
    (c : Case) {C : Type} (H : DiagramContext P k c.boundary C) (q : ℤ) :
    Cx.Homotopic (placedLeft c H q) (placedRight c H q) :=
  (H.map_homotopic (comparison hinj c)).map (FoamCat.shiftFunctor P k C q)

/-- The congruence generated by the specified reference comparisons in presented
exteriors, with common quantum shifts. Composition permits unchanged movie maps
and constructed endpoint recuts on either side of any replacement. -/
inductive Replacement {C : Type} :
    {K L : Cx (FoamCat P k C)} → (K ⟶ L) → (K ⟶ L) → Prop
  | reference (c : Case) (H : DiagramContext P k c.boundary C) (q : ℤ) :
      Replacement (placedLeft c H q) (placedRight c H q)
  | refl {K L : Cx (FoamCat P k C)} (f : K ⟶ L) : Replacement f f
  | symm {K L : Cx (FoamCat P k C)} {f g : K ⟶ L} :
      Replacement f g → Replacement g f
  | trans {K L : Cx (FoamCat P k C)} {f g h : K ⟶ L} :
      Replacement f g → Replacement g h → Replacement f h
  | comp {K L N : Cx (FoamCat P k C)} {f g : K ⟶ L} {h i : L ⟶ N} :
      Replacement f g → Replacement h i → Replacement (f ≫ h) (g ≫ i)

/-- A finite sequence of the specified algebraic movie replacements gives an honest
chain homotopy. The relation itself records the replacements; no geometric
exhaustiveness hypothesis or conclusion occurs (F l.1272–1283). -/
theorem Replacement.homotopic (hinj : Function.Injective (algebraMap k R))
    {C : Type} {K L : Cx (FoamCat P k C)} {f g : K ⟶ L}
    (h : Replacement f g) : Cx.Homotopic f g :=
  match h with
  | .reference c H q => placed_comparison hinj c H q
  | .refl f => .refl f
  | .symm h => (h.homotopic hinj).symm
  | .trans h h' => (h.homotopic hinj).trans (h'.homotopic hinj)
  | .comp h h' => ((h.homotopic hinj).comp_left _).trans ((h'.homotopic hinj).comp_right _)

/-- The resulting maps on reduced Hom homology out of any fixed complex agree.
Taking an empty boundary and the vacuum gives the link-homology comparison
used in F l.1287–1302. -/
theorem Replacement.mapFrom_eq (hinj : Function.Injective (algebraMap k R))
    {C : Type} {K L : Cx (FoamCat P k C)} {f g : K ⟶ L}
    (h : Replacement f g) (vacuum : Cx (FoamCat P k C)) :
    FoamCat.Reduced.mapFrom vacuum f = FoamCat.Reduced.mapFrom vacuum g :=
  FoamCat.Reduced.mapFrom_homotopic vacuum (h.homotopic hinj)

end ExoticS4.Gl2.Tangle.Movie.AlgebraicComparisons
