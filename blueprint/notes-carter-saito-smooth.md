# Smooth Carter–Saito completeness

The coordinates in `SmoothDiagramMovies.lean` are `((x,(y,t)),z)`. The projection retains `(x,y,t)` and forgets depth `z`; `t` is the only movie height. A `SmoothMovieSurface` is an actual smooth embedded boundaryless continuation with compact height band `[0,1]` and regular boundary levels. A `SmoothDiagramMovie` requires the existing `RegularFlagSlice` incidence tests on that entire band. Its stills and their depth functions are defined from the embedding. `carrier_eq_trace`, `liftPoint_eq` and `depth_ne_of_double` prove exact reconstruction and actual over/under separation. `finite_heightCritical` proves finiteness of surface-height critical points from compactness, closedness and isolation. Inversion and composition of the actual compactly supported ambient motions prove symmetry and transitivity of isotopy relative to the end collars. The syntax realization relation is this relative isotopy, so an interior generic perturbation can represent the original surface. These are proved parts of T; existence of a generic projection and construction of the finite decorated word are not consequences of reconstruction.

The geometric generating relation is `SmoothDiagramMovie.Step`. It requires an actual jointly smooth embedded `FlagFamily`, a compact saturated height band, fixed end collars, `FlagGeneric`, and at most one exceptional configuration. `FlagConfiguration.IsExceptional` gives analytic tests for the fifteen types and distant exchanges; the relation is independent of endpoint ambient isotopy. Ordinary families with no exceptional configuration supply deformations of the movie between singular changes. Classification of these analytic configurations by the usual local pictures, with their oriented/decorated placements, belongs to T. No bare move number is treated as a realized local template.

The checked citations are Carter–Saito, *Knotted Surfaces and Their Diagrams*, Mathematical Surveys and Monographs 55 (AMS, 1998), **Theorem 2.10, p.44**, and Carter–Rieger–Saito, *A combinatorial description of knotted surfaces and their isotopies*, *Advances in Mathematics* 127 (1997), **Definition 3.3.1 and Theorem 3.3.3, p.16**, with Figures 12–14. The theorem includes distant critical-level interchanges. The book statement and number were checked against its publisher-supplied Google Books preview on p.44, including the search snippets for “THEOREM” and “movies”; [book page](https://books.google.com/books?id=zN7xBwAAQBAJ&pg=PA44). The [1997 author-hosted paper](https://www2.mathematik.uni-halle.de/rieger/advances.pdf#page=16) gives the same geometric statement. Its **Theorem 3.4.6** adds a height on every still, and **Theorem 3.5.5** is the finer sentence presentation. Neither is the fifteen-move theorem. The relative use fixes already generic end collars; supported perturbations and subdivision must preserve them. The separate `External/DiffTopCarterSaito.lean` PR proposes only the unframed smooth geometric admission, not a Khovanov assertion or an existence theorem for arbitrary `Syntax`.

The framed consumer is stronger. `SphericalCobordism.Isotopic` retains an actual ambient diffeotopy in the shell, fixed on both full end collars, all input data, and equality of the transported normal defining equation near the entire surface ([`SphericalCobordism.Isotopic`, lines 35–47](../ExoticS4/Lib/Movie/SphericalCobordism.lean#L35)). `FramedSmoothDiagramMovie` uses the corresponding regular defining equation; its relation retains actual ambient transport of that germ through the analytic comparison. Forgetting it gives only the unframed relation. Morrison–Walker–Wedrich, *Invariants of 4-manifolds from Khovanov–Rozansky link homology*, Definition 2.3, use framed oriented link objects and oriented link cobordisms; later their lasagna fillings have framed oriented surfaces. This does not identify a full defining germ with a blackboard correction automatically. A relevant published framed theorem exists: Queffelec–Walker, *Movie moves for framed foams from multijet transversality*, Quantum Topology 17 (2026), 535–613, **Theorems 4.1 and 4.2**, §§4.8–4.10, [published text](https://ems.press/content/serial-article-files/53108). It includes pure framing moves, in addition to the framed classical moves. Its normal-vector framing must still be compared with this project's full defining germs, fixed spherical endpoints and compensating R1 corrections. No framed theorem is admitted here. `FramedSmoothCompleteness` is an explicit, consumed hypothesis; see PI-d-carter-saito-smooth.

Paper F 582–586 uses slicing into isotopy intervals, Morse events and input balls. F 587–598 requires generic sheet heights, local straightening, continued label collars, pole avoidance and alignment of frames. F 599–605 uses one-parameter changes in a ball, exterior isotopy, distant exchanges and geometric substitution. F 1272–1283 requires the signed mirrored framed evaluator and the writhe/normal-push-off grading comparison. F 1287–1302 identifies rounded closed-link evaluation with the ordinary ball evaluation and claims independence of input presentations. These are distinct uses; Carter–Saito alone supplies neither signed maps nor the ball marking.

In Lean, [`SphericalMovieData`, line 102](../ExoticS4/Lib/Movie/SphericalEvaluation.lean#L102) retains the previous presentation/film/realization/local-clip fields; [`SphericalMovieGeometry`, lines 136–145](../ExoticS4/Lib/Movie/SphericalEvaluation.lean#L136) adds presentation existence and completeness. `SphericalSmoothComparison` and `SphericalMovieData.ofSmooth` prove the following conditional assembly: presentation existence plus the framed G hypothesis plus T for each relative comparison give the original spherical completeness field. `SignedSphericalMovies.evaluate_eq_of_isotopic` then applies A, including the sweep comparison. The algebraic comparisons in #1887 remain separate. [`Gluing/Theory.lean`](../ExoticS4/Lib/Gluing/Theory.lean) uses this evaluator in `ClosedDiskMovies` (line 453), `DiskTurnBallReadings` (line 492) and `SignedBallMarking` (line 540); `DerivedGluingTheory` (line 586) stores the resulting marking, and `exists_derivedGluingTheory` (line 599) still requires the coherent disks, ordinary lasagna laws, split-ball realization, framing/degree comparisons and the signed ball marking. Its statement and `Main.lean` are unchanged.

## From relative general position to movie moves

For F 587–601 and CRS Theorem 3.3.3, the sufficient condition
[`RelativeMovieGeneralPosition`](../ExoticS4/Lib/Movie/SmoothMovieFramedSubdivision.lean)
asks for a small smooth space-time perturbation of a given relative isotopy.
The isotopy is constant on the first and last quarters after reparametrization.
The perturbation fixes both parameter ends and neighborhoods of the two physical
end levels. The remaining problem is to obtain `FlagGeneric` for the displaced
family. The ordinary slices at the ends need not have raw Whitney rank, as
[the frozen branch example](spikes/GM3-existence.md) shows.

[`FlagFamily.generic_subinterval`](../ExoticS4/Lib/Movie/FlagSubinterval.lean)
transports all fifteen exceptional kinds and distant exchanges under an
increasing affine change of outer time. Regular endpoints matter because
exceptional points are counted only at interior times.
[`FlagFamily.regular_freeze`](../ExoticS4/Lib/Movie/FlagStationaryRegular.lean)
turns each ordinary cut into a stationary movie. At a branch, first invert
time at fixed squared separation. The signed double chart then shows that the
diagonal point is a limit of actual double points at this fixed time. At a
double extremum use the extremum on the physical fiber to compare the two
height derivatives. This also preserves the separation of ordinary heights.

[`Motion.eqvGen`](../ExoticS4/Lib/Movie/SmoothMovieSubdivision.lean)
subdivides a generic motion by induction on the finite number of exceptional
points. For the framed relation,
[`Motion.framedEqvGen`](../ExoticS4/Lib/Movie/SmoothMovieFramedSubdivision.lean)
uses the same cuts and pulls the initial defining equation back along the
inverse ambient motion at each cut. On a subinterval from a to b the motion
is the original motion at the rescaled time composed with the inverse at a.
Thus the full endpoint germ is retained. The relative perturbation preserves
the final ambient diffeomorphism, so general position suffices for both
analytic relations. Translation to finite decorated words, including the
framing generators, remains separate (F 596–605, 1272–1302).

## Relative transversality for distinct sheets

[`Motion.exists_transverseMultiples`](../ExoticS4/Lib/Movie/SmoothMovieRankProjection.lean)
starts with any relative isotopy between the two admitted movies. It constructs
one ambient displacement satisfying seven fields of `FlagGeneric` on the
entire band. These are `double_charts`, `triple_charts`, `regular_multiple`,
`quadruple_triple_regular`, `quadruple_still_transverse`, `no_quintuple` and
`triple_fold_pairs`. The almost-everywhere statement
`Window.ae_transverseMultiples` allows further simultaneous tests at any
polynomial degree at least seven.

* The cutoff is flat off the active region. At a projection coincidence all
  heights coincide, so the whole tuple is active or the whole tuple is
  protected. In the latter case the ordinary end or the fixed physical
  collar supplies fixed-time rank. At the final end the original isotopy
  specifies an image equality. A smooth local inverse of the embedding
  recovers the tangent planes there without assuming a source identification.
* In the active region, the projected position differences have full rank,
  including in the standard charts centered at the sources. With one
  common time and k distinct sources, the dimension left is 4 − k.
  This gives immersed double and triple strata on the continuation and
  excludes quintuple points.
* At four sheets, a common direction of three tangent planes would give
  six more linear equations on six source velocity coordinates. A common
  horizontal direction of two planes gives four on four. A nonzero solution
  would give a line by rescaling, contrary to regularity in dimension zero.
* At three sheets, the same count excludes a common horizontal direction.
  A common nonzero normal of two sheets would satisfy four equations on
  three covector coordinates along a one-dimensional triple locus. Rescaling
  again rules this out. Thus at a fold of triple time the nonzero common
  tangent has nonzero height velocity and every pair crosses transversely
  in the still (MM5).

These arguments leave the branch and higher derivative tests, ordinary
slice conditions, and finiteness and separation of exceptional configurations
in [GM.3](spikes/GM3-existence.md) open.
