# C7 knot-bar genus parameter

The model now has genus `27 + n` for arbitrary `n : ℕ`. Its vertices, edges and
triangles have cardinalities `28 + n`, `78 + 3*n` and `52 + 2*n`. The added
vertices arise by successive stellar subdivisions of the companion-zone
triangle `(20,16,18)`. Every previous vertex is retained injectively, the new
centre is distinct from all previous vertices, every other triangle is
unchanged, and the selected triangle is replaced by its three stellar
subtriangles. The initial simple cyclic vertex links and the full sequence
of stellar steps have explicit certificates. Triangle incidence, exactly two
faces per edge, paths to the reference vertex, constituent zones, the two
separating cycles, the collar third-vertex condition and reserved-vertex
separation are proved for every `n`.

X 1489–1496 gives genus as the number of sphere vertices minus one. X
1500–1504 allows finer triangulations and sufficiently many stabilization
handles. The numerical threshold for this explicit family is `g₀ = 27`,
coming from its original 28-vertex triangulation; this is not asserted to be
the smallest triangulation satisfying the paper's conditions. X states no
numerical minimum. For an initial splitting of genus `h`, the exact smallest
compatible target in this family is `max 27 (h + 7)`: Lean proves
`(∃ n k, 27+n=g ∧ h+k=g ∧ card BarGenerator ≤ k) ↔ max 27 (h+7) ≤ g`.
The seven are the two free-pair, three link and two companion generators at
X 1505–1508. Thus the previous upper restriction `h ≤ 20` is removed.

There are `20 + n` unreserved nonreference positions and seven reserved
positions. The fourteen original interior words and all `n` added companion
words are arbitrary. Both successive free-basis changes, every vertex image
and every cuff difference are proved for these enlarged types. The old
finite incidence and role certificates are retained only where the generic
construction uses them; unused genus-27 word, basis-word and count lemmas
are removed.

After merging main's #2039, `KnotBarPantsZoned.lean` packages every refinement
as a `ZonedTriangulation`, and `KnotBarPantsIndependence.lean` extracts all
its canonical independent words. Their pointwise equality with the word
prescription is proved for every added vertex as well as every original
vertex. The C7 realization constructor accepts a separate `n` for each knot
bar and preserves main's discharge of eigenvalue-ratio independence.
`DetectionKnotBarPants.lean` contains these convenience constructors, keeping
`Detection.lean` below 1,000 lines. The general geometric input in
`Detection.lean` continues to accept arbitrary zoned triangulations.

No new contradiction to X was found. The initial smooth splitting,
stabilization, inclusion epimorphism and trivial new-generator images,
smooth realization of basis changes, and compatibility with the surgery
ribbons and their surface framings remain geometric work at X 976–978,
1445–1455 and 1513–1522 (PI-040). The parameterized adapter preserves the
full-component independence result of #2039 (PI-042); it does not assert the
geometric realization exists. Neither #2043 nor #2045 is imported. No new
admission, `sorry`, `axiom` or `native_decide` is added. `ExoticS4/Main.lean`
and `PLAN.md` are unchanged.

Validation: `python3 scripts/generate-lint-imports.py` was run immediately
before the final full local `lake build` (34,955 jobs), which passed, and
again immediately before the final full local `lake lint`, which passed.
Kernel axiom audits of the subdivision certificate, exact stabilization
threshold, indexed triangle/two-face incidence, arbitrary-genus zoned
triangulation, prescribed cuff images, canonical-word comparison and C7
constructors report only `propext`, `Classical.choice` and `Quot.sound`,
with no `sorryAx`.
