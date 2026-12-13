# Smooth Carter–Saito completeness

[`carterSaito_smoothMovie_complete`](../ExoticS4/External/DiffTopCarterSaito.lean)
proves the relative geometric implication used in F 599–605 and 1272–1302.
If two smooth diagram movies of the same source are ambient isotopic relative
to the physical end collars, a finite sequence of analytic movie changes
connects them. [`BranchEnd.framedComplete`](../ExoticS4/Lib/Movie/Completeness/Framed.lean)
proves the corresponding statement with a prescribed normal defining
equation at both ends.

The [movie](../ExoticS4/Lib/Movie/SmoothDiagramMovies.lean) comes from an
embedded surface with a compact height band and a smooth continuation across
its two boundary levels. Projection forgets the depth `z` in `((x,(y,t)),z)`.
Here `t` is movie height and `s` is isotopy time. The stills with depth
recover the surface by `liftPoint_eq` and `carrier_eq_trace`. Distinct lifts
at a double point have distinct depths by `depth_ne_of_double`. Compactness
and isolation give `finite_heightCritical`.

Each step has a jointly smooth family with fixed end collars satisfying
[`FlagGeneric`](../ExoticS4/Lib/Movie/FlagGeneric.lean).
It has at most one exceptional configuration, among the fifteen local types
and the distant exchange of two levels. A deformation with no exceptional
configuration also gives a step.

## How the comparison works

Start with the last two lemmas in
[Endpoints/Deformation](../ExoticS4/Lib/Movie/Completeness/Endpoints/Deformation.lean).
They combine a local theorem on plane curves with an induction on branch
points. [`Resolvable.complete`](../ExoticS4/Lib/Movie/Completeness/Endpoints/Resolution.lean)
first normalizes each of the two movies by ordinary steps. It compares the
normalized movies by relative general position and then reverses the steps
at the second movie. The distinction between the ends of the isotopy
(`s = 0, 1`) and the physical collars (near `t = 0, 1`) matters throughout.

### Why the endpoint branches need a proof

The [frozen branch example](spikes/GM3-existence.md) has stationary slice
`(t,y) ↦ (y⁴, y(t−y²), t, y)`. Its signed double curve passes the ordinary
branch test, but the spatial derivative of the two branch equations has
rank one at the origin. Perturbing only away from the ends of the isotopy
would leave that derivative unchanged. The proof only normalizes branches
with **interior** movie height. At physical end levels the whole germ stays
fixed. [Endpoints/GeneralPosition](../ExoticS4/Lib/Movie/Completeness/Endpoints/GeneralPosition.lean)
chooses the collar boundaries away from the finitely many branch heights.

1. [Endpoints/Branch](../ExoticS4/Lib/Movie/Completeness/Endpoints/Branch.lean)
   uses height and depth as local source coordinates. After normalization the
   two distinct preimages of a double point are exactly `(v²,v)` and `(v²,−v)`.
   For the planar part `f(t,y)`, the Whitney condition is injectivity of
   the derivative of `∂f/∂y` at the origin.
   [Endpoints/Whitney](../ExoticS4/Lib/Movie/Completeness/Endpoints/Whitney.lean)
   proves that this suffices for the spatial projection rank test.
2. [Planar/LocalModel](../ExoticS4/Lib/Movie/Completeness/Planar/LocalModel.lean)
   specifies a smooth displacement preserving this exact pairing, the
   singular point and transversality at all distinct double points. The
   [model](../ExoticS4/Lib/Movie/Completeness/Replacement/Model.lean) near
   the origin is `(y²−t, y(y²−t))`. It agrees with fixed outer arcs after
   introducing a cutoff. The [relative isotopy of arcs](../ExoticS4/Lib/Movie/Completeness/Arcs/Isotopy.lean)
   uses smooth parametrizations of the disks bounded by closing the arcs.
   The [singular level](../ExoticS4/Lib/Movie/Completeness/Arcs/SingularLevel.lean)
   and the [loop at a positive level](../ExoticS4/Lib/Movie/Completeness/Arcs/PositiveLevel.lean)
   require different closing arcs. Changing depth together with height
   [keeps the double points at the prescribed depths](../ExoticS4/Lib/Movie/Completeness/Replacement/TimeChange.lean)
   when joining the model to the given family.
3. [Planar/Contraction](../ExoticS4/Lib/Movie/Completeness/Planar/Contraction.lean)
   shrinks this replacement by `(t,y) ↦ (λ²t, λy)`, which respects the
   parabola. A flow follows the original curves on the outer part.
   [Conformal coordinates on both sides](../ExoticS4/Lib/Movie/Completeness/Planar/BoundaryValues.lean)
   give a [common function decreasing along the flow](../ExoticS4/Lib/Movie/Completeness/Planar/Control.lean),
   ensuring uniform contraction. The family is initially only continuous at
   the shrinking point. [Planar/Smoothing](../ExoticS4/Lib/Movie/Completeness/Planar/Smoothing.lean)
   applies a smooth radial change in each projection plane that is flat
   at that point and injective on each plane. This gives
   [`Smoothing.planarResolution`](../ExoticS4/Lib/Movie/Completeness/Replacement/Resolution.lean)
   with arbitrarily small displacement and support.
4. The ambient motion changes only the planar coordinates and is supported
   away from the other sheets and both physical end levels. Each application
   removes one failure of the Whitney condition and preserves the other
   branch germs. This proves termination of the normalization.

### One generic motion between the normalized movies

[`Transverse.comparison`](../ExoticS4/Lib/Movie/Completeness/Endpoints/GeneralPosition.lean)
starts from the relative ambient isotopy. Equality of the endpoint images
suffices. Local inverses of the embeddings compare parametrizations where
the source points need not agree. The isotopy is constant on its first and
last quarters after a smooth change of parameter.

* [Transversality/Projection](../ExoticS4/Lib/Movie/Completeness/Transversality/Projection.lean)
  constructs a supported displacement from polynomial coefficients and a
  smooth cutoff. Coincident projected sheets have equal height, so the
  whole tuple is moving or the whole tuple is protected. For moving sheets,
  the position and derivative equations on distinct sources give the rank
  and dimension bounds. [Branches/Charts](../ExoticS4/Lib/Movie/Completeness/Branches/Charts.lean)
  extends the double locus to the diagonal by signed separation.
  [Branches/Passage](../ExoticS4/Lib/Movie/Completeness/Branches/Passage.lean)
  treats a branch meeting a separate sheet and assembles the local tests.
* [Events/Separation](../ExoticS4/Lib/Movie/Completeness/Events/Separation.lean)
  proves that an exceptional time determines the participating sources
  and the kind of event. [Limits/Parameters](../ExoticS4/Lib/Movie/Completeness/Limits/Parameters.lean)
  combines these conditions with the rank tests needed at limits in the
  same coefficient space. Degree 71 suffices for the simultaneous tests.
* Distinct event times could in principle accumulate as source points
  coalesce. [`EventLimits.finite_exceptional`](../ExoticS4/Lib/Movie/Completeness/Limits/Finiteness.lean)
  takes a common limit in the compact band. The cases in `Approach.no_kind`
  rule out each event kind, including exchanges with colliding sources.
  This supplies finiteness for the same perturbation.
* [Subdivision/Restriction](../ExoticS4/Lib/Movie/Completeness/Subdivision/Restriction.lean)
  restricts the family by increasing affine changes of time.
  [Subdivision/Stationary](../ExoticS4/Lib/Movie/Completeness/Subdivision/Stationary.lean)
  makes each regular cut a movie. [`Motion.eqvGen`](../ExoticS4/Lib/Movie/Completeness/Subdivision/Motion.lean)
  subdivides until each interval has at most one event.

## Framing and the remaining translation

[`Motion.framedEqvGen`](../ExoticS4/Lib/Movie/Completeness/Subdivision/Framing.lean)
pulls the initial normal equation back by the inverse ambient motion at
each cut. The motion from one cut to the next starts by undoing the first
cut's diffeomorphism. The perturbation preserves the final diffeomorphism.
The local branch resolutions also carry the entire equation, giving the
required equality of germs near the full carrier.

[`SphericalMovieData.ofSmooth`](../ExoticS4/Lib/Movie/SmoothSphericalDescent.lean)
uses this framed proof to construct the completeness field of
[`SphericalMovieGeometry`](../ExoticS4/Lib/Movie/SphericalEvaluation.lean#L136).
It still requires presentation existence and a `SphericalSmoothComparison`
translating each analytic step into finite decorated moves.
The [signed spherical evaluator](../ExoticS4/Lib/Movie/SphericalEvaluation.lean)
also needs signed local homotopies and the sweep comparison. F 582–605
uses generic slicing, continued collars, frame alignment and geometric
substitution. F 1272–1302 additionally uses the grading comparison and
independence of the ball marking. In [gluing](../ExoticS4/Lib/Gluing/Theory.lean#L454)
the evaluator enters `ClosedDiskMovies`, `DiskTurnBallReadings` and
`SignedBallMarking`. Constructing the disk theory, coherent disk algebra,
lasagna theory and marking together remains the content of
[`exists_derivedGluingTheory`](../ExoticS4/Lib/Gluing/Theory.lean#L600).

The geometric references are Carter–Saito, *Knotted Surfaces and Their
Diagrams*, [Theorem 2.10, p. 44](https://books.google.com/books?id=zN7xBwAAQBAJ&pg=PA44),
and Carter–Rieger–Saito, [Definition 3.3.1 and Theorem 3.3.3, p. 16](https://www2.mathematik.uni-halle.de/rieger/advances.pdf#page=16),
Figures 12–14. Their Theorem 3.4.6 adds a height on the stills, and
Theorem 3.5.5 treats sentences. Here there is only one movie height.

[Morrison–Walker–Wedrich, Definition 2.3](https://arxiv.org/pdf/1907.12194#page=7)
uses framed oriented links with blackboard-framed diagrams and ordered
crossings. For the decorated comparison one must still relate the full normal germs
of [spherical isotopy](../ExoticS4/Lib/Movie/SphericalCobordism.lean)
to the normal-vector framing of [Queffelec–Walker, Theorems 4.1–4.2](https://ems.press/content/serial-article-files/53108#page=63),
including pure framing moves, fixed endpoints and compensating R1 changes.
See [PI-d-carter-saito-smooth](paper-issues.md).
