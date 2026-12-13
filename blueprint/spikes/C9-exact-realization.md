# Exactness of bounded annular realization

Paper X 4316–4329 extends the inclusion of the annular heart to an exact
realization, retaining the internal grading. Its bounded finite rational tests
are used in X 4330–4353. Paper F 237–266 supplies the geometric category and
its gluing comparison; those constructions are not supplied by the results here.

`GradedArcCoordinates.boundedFinite` is the intersection of the bounded
subcategory of the rational derived category with the objects having
finite-dimensional cohomology in every degree. Finite rational representations
are closed under kernels, cokernels and extensions, since the underlying
vector-space functor is exact. Tau Ceti's long exact cohomology sequence then
proves that this intersection is a triangulated subcategory. Thus
`GradedArcCoordinates.Compact` has its canonical triangles, and
`compactToBounded` is exact.

Previously, `BoundedHeartRealizationCompat.E` was an arbitrary functor into the
bounded derived category of the proposed heart, with an isomorphism for the
shift by one. That did not assert preservation of triangles. The interface now
requires `E.CommShift ℤ` and `E.IsTriangulated`. The shift-by-one comparison is
derived from the coherent shift structure, rather than separately assumed.
The flag-duality and Tannakian constructors for this interface require the same
exact comparison. The rational-representation constructor uses the proved
exactness of `compactToBounded`.

For a supplied bounded realization, `ExactRealization.lean` transports the
coherent shift structure from `E ⋙ boundedDescend G kill` to the specified
`D.L` along `factor`. It proves that this same isomorphism commutes with shifts,
that the shift comparison used by graded realization is this same coherent
shift (`graded_shiftOne`), and that `D.L` carries each full distinguished
triangle, including its third arrow, to a distinguished triangle. The new
exactness requirement is consumed by this theorem. Internal-character compatibility is still obtained by
`toGradedRealizationCompat` from the specified twist comparison.

This is a result about a supplied bounded realization. It does not construct
an enhanced braided realization of the geometric heart or identify that heart
with finite rational representations. The base `DefectRealization` interface
and the separate dg-induction interface are not asserted to be exact by this
change. PI-072 remains open for the geometric realization and the
bounded-below atlas and rational-cochain comparisons (X 4345–4353,
4673–4717, 4923–4929). PI-074a and the geometric radial inputs of #1923
are unchanged. No new discrepancy in either paper was found.
