# Annular cut construction: partial prerequisite

Worker `annular`, plan rows III.2c / III.2f; paper X, lines 3980–4067.

## Constructed, without new sorry or axioms

- `Hochschild/Words.lean`: actual homogeneous arrows of a `DGCat`, positive composable
  paths, and cyclic words. Only arrows of homological degree zero are used. Composition
  is the input category's composition, with its quantum grading and associativity.
- `Hochschild/Boundary.lean`: the cyclic Hochschild boundary on formal sums in every bar
  length. The initial face moves the base object; the last face multiplies the cyclic
  coefficient on the other side. Length one gives `gf - fg`.
- `Hochschild/Chains.lean`: the quotient by tensor multilinearity in the coefficient and
  every bar position, its universal property, and the induced homogeneous submodules.
  No trace relation is imposed on this chain module. Actual words have `h = -length`
  and `q = coefficient.weight + sum(letter.weight)`; the quotient has no chains in
  `h > 0` or `h + q < 0`.
- `Hochschild/Identities.lean`: the three length-two faces and their concrete cancellation.
- `Hochschild/Differential.lean`: square-zero of the raw boundary in **all** bar lengths,
  using categorical associativity before any tensor quotient. The internal/last-face map
  squares to zero and the cyclic first-face map satisfies `F² = FT + TF`.
- `Hochschild/Descent.lean`: every face preserves tensor multilinearity, in the coefficient
  and at every positive bar position. The induced `Hochschild.boundary` on `Chains` has
  square zero in every length.
- `Hochschild/Grading.lean`: tensor relations are homogeneous, the quotient degrees form
  an internal direct sum, and the parity operator is defined from this decomposition.
- `Hochschild/Complex.lean`: every face has bidegree `(1,0)`; the actual quotient,
  internal grading, parity, and square-zero boundary assemble into `Hochschild.complex`.
- `Normalization.lean`: degree-zero dotted arrows are undotted and diagonal; degree-zero
  endomorphisms are scalar identities and off-diagonal degree-zero Homs vanish. The map
  from matchings to arc objects is injective. The quotient of the full arrow module by
  its degree-zero part is linearly equivalent to its positive-weight submodule
  (`reducedHomEquivPositive`), identifying the relative bar-letter module.
- `ArcChains.lean`: restrict `Arc₀.dgCat` to noncrossing matching objects, and specialize
  the cyclic tensor `GComplex` to that category, with proved chain support. Also proves nonnegativity of all dotted
  basis degrees and vanishing of negative-degree arc Homs.

- `Hochschild/Unreduced.lean`: cyclic tensor chains permitting zero-weight bar letters,
  their actual multilinearity quotient, and the degenerate tensor submodule.
- `Hochschild/Normalization.lean`: projection to positive words respects every tensor
  relation. Inclusion and projection split; the normalization endomorphism is idempotent,
  and its kernel is exactly the degenerate submodule. `normalizationEquiv` identifies
  the quotient by degenerates with the positive cyclic tensors.
- `GComplexTransport.lean`, `Hochschild/RelativeComplex.lean`: the proved linear
  equivalence puts the actual positive cyclic differential, internal grading and parity
  on the relative quotient itself. The maps in both directions are inverse chain maps,
  and the differential on surviving words uses the already proved cyclic faces.
- `RelativeChains.lean`: specializes this quotient `GComplex` and its inverse chain maps
  to matching objects, proves that matching identities in any suspended bar position
  are degenerate, and proves both chain support bounds. The degree-zero identity theorem
  above identifies the removed arrow module with the matching-idempotent part.

- `Hochschild/LengthZero.lean`: diagonal coefficient functionals descend through all
  tensor multilinearity relations, and split the inclusion of named object identities.
- `IdentitySector.lean`: specializes those functionals to actual undotted disk coordinates,
  proves independence of the matching identity tensors, proves that they span precisely
  bidegree `(0,0)`, and constructs free-module equivalences for both positive and relative
  normalized chains. The equivalence has its named-generator formula proved.
- `Paper/PlanarHom/AnnularIdentityRank.lean`: the existing crossingless-matching count gives
  `catalan m` for both chain sectors and both `H^{0,0}` sectors. The elementary cohomology
  argument in `AnnularBound.lean` is factored as
  `GComplex.finrank_Hdeg_zero_of_adjacent`, independent of a cut-model instance or the
  Brundan–Stroppel input.

No existing file under `Lib/Gl2/` was edited. These constructions use the already proved
arc multiplication; they do not assume a replacement multiplication or a cut model.

## Cut-presentation operations and unreduced differential

- `PlanarStack.lean` explicitly exchanges the two copies of the middle boundary in
  `(A ⊕ B) ⊕ (B ⊕ D)` and closes them, retaining `A ⊕ D`. The actual FoamCat
  morphisms satisfy identity, composition/interchange and biadditivity; both middle
  successor formulas are proved. Complex stacking uses the existing signed planar
  tensor and preserves chain homotopy equivalences.
- `OrientedCore.lean` retains the cut and a componentwise tangle direction as
  `SeamedWeb`. `core P` is the straight-interval presentation of parallel oriented
  cores, with its direction, successor and signed seam-crossing formulas proved.
  `cutDGCat` uses PR #165's actual all-quantum-degree FoamCat Hom complexes.
  `closeDisk` is the existing sewing functor on actual foams; it is explicitly a
  disk shadow, not an annular category or a geometric comparison.
- `Hochschild/UnreducedBoundary.lean`, `UnreducedDifferential.lean` and
  `UnreducedDescent.lean` construct the unreduced cyclic differential, prove all-length
  square-zero before multilinearity, and descend it through every tensor relation.
  This differential is independent of the transported normalized differential.
- `Hochschild/UnreducedInclusion.lean` proves that the existing inclusion of positive
  cyclic tensors commutes with that independently constructed differential in every
  length. This is an actual chain embedding; no cyclic normalization
  quasi-isomorphism is inferred from it.
- `Hochschild/UnreducedUnits.lean` proves actual source/target unit laws for
  homogeneous arrows and the identity-insertion contraction of the **open** raw
  internal/last-face bar complex, in every length. This does not contract the
  cyclic degenerate subcomplex.
- `Hochschild/UnreducedGrading.lean` establishes the internal direct-sum bigrading,
  parity, and bidegree `(1,0)` differential on `Unreduced.Chains`, assembling the
  full unreduced cyclic Hochschild `GComplex` `Unreduced.complex` and the chain
  inclusion `Unreduced.insertHom`.
- `Hochschild/CyclicContraction.lean` constructs the explicit cyclic degenerate
  contracting homotopy `Unreduced.homotopy` under `ScalarWeightZero C` (inserting
  `Arrow.unit` immediately before the first weight-zero bar letter with alternating
  sign) and proves the global strong deformation retraction
  `boundary ∘ₗ homotopy + homotopy ∘ₗ boundary = id - normalize` over any commutative
  ring `k`. From `boundary_sq` this yields preservation and acyclicity of
  `degenerates C`, chain-map compatibility of `Unreduced.project` and `(degenerates C).mkQ`,
  and `GComplex.Hom.QuasiIso` for `insertHom`, `projectHom`, and `mkQHom`.
- `UnreducedChains.lean` instantiates `ScalarWeightZero` for `Arc₀.dgCat` and
  `matchingDisk hT r` and exports `unreducedComplex`, `unreducedHomotopy`,
  `unreduced_contraction`, and the `QuasiIso` equivalences with `complex` and
  `normalizedComplex`.
- `CutCoherence.lean` proves reassociation of three cut-stacked webs (`web_assoc`)
  and constructs the natural degree-zero relabelling isomorphism `objAssocIso`
  (`objAssocIso_natural`) on `FoamCat` stacking, together with the parallel seam unit
  `seamUnit`.
- `IdentityBandCut.lean` proves the coend comparison of X l.1752–1756 in the strict
  self-gluing model. The coefficient `Hom(1ₚ ⋆ a, b ⋆ 1_q)` is isomorphic to the diagonal
  disk bimodule by the horizontal unit laws, naturally for both actions. The induced
  isomorphism of bigraded complexes takes the length-zero closure to its disk coefficient
  and sends the collared identity to the disk identity. This applies to any supplied
  `DGBicat`. The current `FoamCat` stacking associator is a relabelling isomorphism.
  Supplying the horizontal dg actions and strict unit and associativity laws for a disk
  model requires additional comparison and coherence proofs.
- `CyclicRecut.lean` gives the two-sided closure of planar foam generators and morphisms.
  `closeWeb_stack` and `closeSeam_map_stack` compare sewing both boundary sides with stacking at one
  side and sewing the other. `rotate` is a natural degree-zero foam isomorphism for moving
  the cut to the opposite side, with inverse given by recutting again. The arc-level
  crossing counts at the two seams differ by a telescoping boundary term, so
  `winding_rotate` preserves the signed winding of each closed component.
- `Hochschild/Functoriality.lean` transports the positive chain complex and the relative
  quotient along dg functors. Transport respects the cyclic differential in every length,
  both degrees, and the length-zero identity from the unit test. Inverse dg functors induce
  quasi-isomorphisms.
- `MatchingFoamCut.lean` applies the inverse reduced foam and `Arc₀` matching dg functors
  of #357 on the noncrossing matching family. It transfers the scalar-identity property
  to the actual foam Hom complexes and gives a quasi-isomorphism from their unreduced
  cyclic complex to the normalized arc complex. `MatchingFoamCutModel.lean` packages this
  as an `AnnularCutModel` for the algebraic matching foam cut. The S7b calculation in
  `AnnularUnit.lean` now identifies the image of the empty foam identity with the scalar
  generator of the zero-foot arc cut.

- `ReducedBand.lean` descends the actual planar stacking pairing to
  `FoamCat₀`. The maps carry a degree-four parameter relation in either input
  to the corresponding relation in the glued Hom. The pairing is linear in each
  variable, acts on finite complexes by the signed `Pairing.tensor` construction,
  and carries the natural reassociation foam to the reduced category.

- `TraceSpecialization.lean` specializes the entire normalized diagonal bar of any
  small family of finite foam complexes. The dg functor applies the reduction to
  both the cyclic coefficient and every bar letter, retaining the length-zero insertion.
  Its external product commutes with the normalized cyclic shuffle.
- `ReducedRecut.lean` descends sewing through `T = 0`, transports the signed port
  potential, and compares the two cut-side orders by natural inverse cylinders on
  actual reduced foam morphisms.
- `Paper/AnnularShadow.lean` proves that the two directional one-core objects
  cannot both factor through the reduced planar closure. Their planar closures
  agree, while winding separation and the nonzero weight-zero identity force
  distinct annular objects.

- `MeridionalCut.lean` constructs the quotient map from the cut disk slab to
  the solid torus and identifies its fibers, so sewing and cutting invert each
  other on closed supports with matched boundary sides. Both operations commute with
  transverse placement. For a string of oriented cut arcs the signed boundary-side
  count is the degree of its actual sewn longitudinal loop and survives free
  homotopy and placement. The two single-core orientations realize the same
  support with degrees (+1) and (-1), and `core_winding_eq_longitude` identifies
  the combinatorial core winding with the sum of those geometric degrees.

## Remaining construction and later external input

1. Construct the geometric annular dg category / Hom complex from cut presentations.
   `PlanarStack` and `CutCoherence` supply planar stacking and its natural
   associativity isomorphism, and `core P` retains orientations and the seam.
   Natural unit cylinder isomorphisms, naturality and the triangle identity are constructed in
   `Band{Subdivision,Units,UnitNaturality,UnitTriangle}.lean`; `ReducedBandUnits.lean` descends
   them through T=0, and `BandComplexUnits.lean` supplies units for the existing signed finite
   complexes. The geometric bending and transverse-braiding comparisons and strictification
   remain to connect to `Strict.Trace.complex`. Sewing to `FoamCat ... Empty` discards the
   seam and supplies only a disk category, so that operation cannot be substituted
   for the annular category.
2. Construct the chain comparison from `Ann.Hom (core P) (core Q)` to normalized
   matching chains and prove it is a quasi-isomorphism (X l.3980–3993). The comparison
   of the reduced matching FoamCat and Arc₀ dg categories is merged in #357, and
   `matchingFoamCutModel` gives the comparison on their cyclic cut complexes. Connecting
   the geometric Hom to the matching foam cut still requires geometric cut invariance,
   the passage from the strict disk trace to the matching generators, and identification
   of the full normalized tensor bar with the homogeneous cyclic presentation.
3. For the later `δ = 0` concentration theorem, supply the Brundan–Stroppel corner
   embedding and maximal-length cycle bound, X l.3996–4012. They remain external;
   this additional input is not a field or prerequisite of `AnnularCutModel`.

III.2c's general spine/vertex actions and III.2e's Alexander–Whitney/Eilenberg–Zilber
comparison (X l.4035–4067, 4115–4127) are also open. The new code neither adds an
assumed comparison nor moves a missing proof into a new structure field.
`SeamedWeb.direction_next` only specifies compatible orientation of the input
presentation; it does not assert an embedding, an isotopy theorem, or a cut formula.

The mixed-color comparison of X l.4406–4418 and the equivariant realization adjunction of
X l.3890–3896 remain open. S7 verifies bead functionals and S7b verifies the empty matching
sector. The two-sided recut handles the planar sewing and winding needed in a geometric
comparison, which still requires the ambient isotopy and categorical gluing arguments.
No contradiction was found in these passages or in X l.3980–3993 and 4035–4067.
