# C3 whole-circle and regular-port transport

Worker p49-c3-open-induced-sewings continues the construction in
[#2087](https://github.com/kim-em/exotic-s4/pull/2087), now merged. This is
partial progress on task (1) of the open associativity request: simultaneous
whole-circle and interval transport and preservation of regular ports.
It does not construct full induced marked sewings or an open associator.

[`RegularCircleEmbedding`](../ExoticS4/Lib/Gl2/Blanchet/RegularCircleEmbedding.lean)
embeds any finite oriented subpermutation of actual regular pieces into the
actual regular-circle quotient. Finiteness proves that those pieces lie in
the closed regular part. The circle map is injective, preserves every
invariant boundary attachment, and accounts for every piece on an embedded
circle. No closed-cycle or attachment comparison is assumed.

[`MarkedCirclePieces`](../ExoticS4/Lib/Gl2/Blanchet/MarkedCirclePieces.lean)
constructs the original marked pieces of any original circle family, with
one oriented cycle per circle. [`MarkedUntouchedCircles`](../ExoticS4/Lib/Gl2/Blanchet/MarkedUntouchedCircles.lean)
defines an untouched original circle by the absence of selected intervals
on it. Both original families embed jointly into the actual retained
regular circles, so no two untouched input circles become identified.
[`MarkedUntouchedAttachments`](../ExoticS4/Lib/Gl2/Blanchet/MarkedUntouchedAttachments.lean)
proves their original cut-facet attachments in the actual sewn facet quotient.
The hypotheses asserting interval disjointness are checked on the original
marked input, not on a proposed output embedding.

[`MarkedCircleRestriction`](../ExoticS4/Lib/Gl2/Blanchet/MarkedCircleRestriction.lean)
and [`MarkedRestrictedSelections`](../ExoticS4/Lib/Gl2/Blanchet/MarkedRestrictedSelections.lean)
remove additional selected whole circles from an existing marking. They
include every surviving marked piece at its original finite position,
commute with the actual boundary successor, and preserve endpoints and
cut-facet attachments. `restrictedPieceEquiv` identifies the surviving pieces
with exactly the original pieces avoiding the removed circles. Disjoint
separated interval selections restrict to separated actual selections.

[`MarkedOutputCircles`](../ExoticS4/Lib/Gl2/Blanchet/MarkedOutputCircles.lean)
constructs the actual output whole-circle selection and restricted output
marking for any specified subfamily of untouched circles. The support
criterion `AvoidsUntouched` says precisely that a retained piece does not
belong to any original selected circle. The closed-circle support theorem
proves that this original criterion suffices in the output marking.
[`MarkedResidualCircleDisjointness`](../ExoticS4/Lib/Gl2/Blanchet/MarkedResidualCircleDisjointness.lean)
derives it directly from original-input disjointness; opposite-input circle
families are automatically disjoint. [`MarkedOutputResidualSelections`](../ExoticS4/Lib/Gl2/Blanchet/MarkedOutputResidualSelections.lean)
then transports interval selections and whole-circle selections together,
retaining separation and actual facet attachments. No output separation or
candidate output interval embedding is an added hypothesis.

[`MarkedResidualRegularity`](../ExoticS4/Lib/Gl2/Blanchet/MarkedResidualRegularity.lean)
proves that each original retained piece has a regular predecessor or
successor after sewing exactly when it had one originally. At a selected
interval this consumes the original common trivalent/port matching, rather
than treating both colors independently. [`MarkedTransportRegularity`](../ExoticS4/Lib/Gl2/Blanchet/MarkedTransportRegularity.lean)
and [`MarkedTransportPorts`](../ExoticS4/Lib/Gl2/Blanchet/MarkedTransportPorts.lean)
identify the corresponding actual output endpoints. Finally,
[`MarkedOriginalOutputSelections`](../ExoticS4/Lib/Gl2/Blanchet/MarkedOriginalOutputSelections.lean)
constructs `outputLeftSelection` and `outputRightSelection`, with original
separation and exact equivalence of regular-port incidence, including after
removing the selected whole circles. A port stays a regular marked point;
no new trivalent vertex is introduced there.

The precise next steps are still a common subdivision carrying both
middle-boundary selections and the comparison of their transported ordered
trivalent flags. The present interval transport requires selections in the
first sewing's existing original subdivision. Independent `marksLeft` and
`marksRight` counts are not silently identified: inserting arbitrary marked
points into a selected interval splits it into multiple pieces, whereas
`MarkedSewing` selects individual pieces and excludes adjacent selected
pieces because its closed sewing intervals are disjoint. A common refinement
must therefore carry the actual selected closed intervals and preserve their
endpoints, with a proved reindexing or suppression of any additional internal
marks. No impossibility of such a construction is asserted; neither a bare
maximum of the counts nor an assumed output selection supplies that proof.

After that construction, the full retained trivalent flags must be compared
in their original cyclic order, both induced `MarkedWebSewing` instances
assembled, and their ordered blue-side compatibility derived. The regular-port
classification proved here does not substitute for those flag equalities.
Only then can the open prefoam associator, rounded `TauCeti.WebWithBoundary`
Hom adapter, units and associator coherence, and planar interchange follow.
The closed-common-web associator is unchanged. Evaluation, saddle relations
and radicals remain outside this work; `exists_derivedGluingTheory` is unchanged
and still admitted.

Paper check: no new false assertion is established in BHPW (2.19), l.616–620,
or the F passages cited by the original brief, l.1213–1219 and 1272–1283.
These remaining constructions are formalization obligations. PI-013 retains
the existing convention issue and records only this precise new scope.
No new sorry, axiom, native_decide, external admission, structure field or
unused mathematical obligation is added. Main.lean and PLAN.md are unchanged.

Validation after merging main at `0e3a7087d`: regenerated
`ExoticS4/CILint.lean` immediately before the full local `nice -n 10 lake build`
(35,227 jobs), then regenerated it again immediately before the full local
`nice -n 10 lake lint`. Both passed. All 14 new modules are included; each
has fewer than 200 lines. Twenty-two kernel dependency audits of the joint
circle embedding, complete circle support, actual facet attachments,
marking restriction, surviving-piece equivalence, both original selections,
separation and regular-port incidence report only `propext`,
`Classical.choice` and `Quot.sound`, without `sorryAx`. `git diff --check`
passed; active paper-issue IDs are unique. One lake process at a time,
prepared shared packages and cached artifacts only. Worktree build output
is removed after the final push. No GitHub comments were posted.
