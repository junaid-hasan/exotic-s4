# Internal binding factorization for C3

Worker `p32-c3-binding-factorization-bhpw` continues merged
[#2067](https://github.com/kim-em/exotic-s4/pull/2067) in
[#2070](https://github.com/kim-em/exotic-s4/pull/2070).
Partial-boundary composition and associativity belong to p31 and are excluded.

## Proved

`FacetDisjointUnion.lean` proves multiplicativity of both independently
assigned Frobenius surface states under disjoint union, including closed
components and empty surfaces.

`DiskSewingIsolation.lean` separates the components of arbitrary elementary
interval and regular circle sewing into the old unsewn disks and the
reduced sewn components. It proves preservation of every original disk,
boundary attachment, additive decoration, Euler characteristic and genus.
In particular, every old disk has genus zero and one boundary component.
Both surface-state decompositions follow from these actual quotient and
genus comparisons. No connectedness or nonempty sewing assumption is used.

`ElementaryWebSewingStates.lean` transports the decomposition through the
actual whole-web boundary equivalences, retaining the order on every old
and newly closed binding. The blue state factors into the tensor delta
on the old disks and the actual external elementary blue state. The red
state is unchanged by removing the old red disks, whose state is one.

`BindingMatrixFactorization.lean` proves exactly the matrix identity left
open in #2067:

```lean
((B.elementary a).closedWebComposite (C.elementary b)
  (compatible_elementary h a b)).eval R =
    B.bindingWeight R a * C.bindingWeight R b *
      ((B.external.elementary (B.externalIndex a)).closedWebComposite
        (C.external.elementary (C.externalIndex b))
        (compatible_elementary
          ((compatible_external_iff B C).mpr h)
          (B.externalIndex a) (C.externalIndex b))).eval R
```

Its name is `WebCutBoundary.elementary_eval_bindingWeight`. The proof
splits the actual ordered seam product, reindexes the finite state sum,
and contracts the isolated disk indices. Bilinear extension gives
`WebCutBoundary.pairing_eq_contractCircularBindings` on arbitrary states.
Combining this with #2067 proves #2063's exact next boundary-state theorem:

```lean
WebPrefoam.closedWebComposite_eval_boundaryStatePairing
    (R : Type*) [CommRing R] (F G : WebPrefoam W)
    (h : F.BlueCornersCompatible G) :
  (F.closedWebComposite G h).eval R =
    boundaryStatePairing R F G h (boundaryState R F) (boundaryState R G)
```

This is general whole-web sewing, with every original genus and dot,
interval matching and corner cycle retained. There is no new evaluation
hypothesis, admission or restriction to vertex-free webs.

## Remaining signed saddle comparison

BHPW (2.10), l.514–520, and the preservation exercise at l.774 remain
unproved. I inspected the actual two signed saddle-detachment diagrams
on PDF page 11, not just their text extraction. They change the local
binding pairing; they are not a relabeling of the fixed cut-boundary
incidence in the theorem above. The existing separate state spaces for
interval matchings and corner permutations do not identify them.

The next construction must specify, with the ordered positive and
negative blue sides, the actual four local prefoams in the two displayed
relations. For their common boundary web W, write these as S₊, T₊ and
S₋, T₋. For every closing prefoam G with the required corner
compatibilities, the necessary evaluation comparisons are

```text
eval(S₊ closedWebComposite G) = eval(T₊ closedWebComposite G)
eval(S₋ closedWebComposite G) = -eval(T₋ closedWebComposite G).
```

Here S and T must be constructed from the displayed saddle before
stating these as theorems; the equations must not be structure fields
or hypotheses. The closed component quotient, genus and decoration
comparison for this local change of binding pairing is not proved here.
The current proof only removes old circular bindings with their actual
disk facets. It does not prove this saddle change or present Foam(W).
`exists_derivedGluingTheory` retains its existing sorry, and the signed
spatial disk action and ball marking remain further C3 obligations.

## Paper check

No discrepancy was established in BHPW l.458–487, 514–520, 597–627,
710–714, 728–774 or F l.1213–1220, 1272–1283. BHPW explicitly leaves
preservation of (2.10) as an exercise at l.774. The outstanding local
saddle comparison is a formalization obligation, not a paper error.
PI-013 records the proved scope and remaining comparisons.

## Validation

The final full local `nice -n 10 lake build` passed (35,097 jobs), and the
final full local `nice -n 10 lake lint` passed. The generated
`ExoticS4/CILint.lean` was regenerated immediately before each and
confirmed to import all four new modules. Kernel dependency audits of the
disjoint blue-state formula, component equivalence, genus comparison,
blue-state decomposition, elementary blue-state splitting, exact matrix
factorization, bilinear contraction factorization and exact boundary-state
theorem report only `propext`, `Classical.choice` and `Quot.sound`, without
`sorryAx`. No new sorry, axiom, `native_decide` or admission is added.
The four Lean files have 69, 348, 265 and 194 lines. `Main.lean` and
`PLAN.md` match main. Active paper-issue IDs are unique, and
`git diff --check` passed. No GitHub comments were posted.
