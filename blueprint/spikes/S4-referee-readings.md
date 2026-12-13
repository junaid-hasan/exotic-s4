# Independent referee assessments of the detection argument

Source: `~/spc4-work/decisions/ref-readings-summary.md` (12 December 2026).
Report paths in the table are relative to `~/spc4-work/sprint4/`, except the
Section 11 logs under `~/spc4-work/agy-logs/`. The nine assessments were made
independently from the paper text. The Section 11 verdict is reported by the
summary from two Neon runs; it is not an additional report supplied for this
consolidation. These are mathematical assessments at their stated scope,
not completed Lean proofs of the cited inputs.

| Reading | Verdict | Report |
|---|---|---|
| Section 4 (X 1730-1969) | no failure, given the F results it cites | r-read-section-4.md |
| Theorem 5.A, Proposition 5.4, Theorem 6.8 (X 1984-3792) | sound, given F and Sections 2-4 | l-read-sections-5-6.md |
| Section 7: Theorem 7.1, Propositions 7.2, 7.3 (X 3858-4926) | sound; dependencies only at interfaces with F and X Section 4 | j-read-section-7.md |
| Corollary 8.4, Theorem 8.5(1), Proposition 9.3 | check out, given earlier results | t-read-sections-8-9.md |
| Lemma 10.1, Theorem 10.6 first part | no new gap | s-read-section-10.md |
| Dependency of Theorem 1.2 on Theorem 10.6 second part | not used (only for [M]) | check-10-6-2.md |
| Section 11 (Theorem 11.1), all steps of X 6731-7586 | no error (two Neon Lean runs) | agy-logs/g-c11-page-estimate.log, i-c11-sweep-placements.log |
| Theorem 13.1 and the proof of Theorem 1.2 | check out, given earlier results | q-read-thm-13-1.md |
| F Theorem 1.1, the gluing theorem (F Sections 1-2) | sound in all essential steps, given the cited literature | k-read-F-gluing.md |

The dependency report `check-10-6-2.md` is by `o-check-10-6-2`. Its conclusion
needs the following precision: X 7597, 7613 and 8127 do cite the second
assertion group of Theorem 10.6 (X 6384–6394), in Sections 12 and 13 as well
as the later profile arguments. Theorem 1.2 uses only the first assertion
group (X 6380–6383), including its scalar positive-sector conclusion and
torus-insertion identification (X 8146–8155, 8171–8180). The dependency
report finds no defect in the paper itself. The summary's phrase “only for
[M]” describes the purpose of the horizontal-profile calculation, rather
than an exhaustive list of later citations.

What remains unverified across these reports:

- The coherent signed gluing, transport and cap constructions of F 237–283,
  including the sign comparisons at F 1213–1219, 1272–1302 (PI-013,
  PI-015), and their marked uses at X 1752–1760, 1846–1847, 1915–1922
  (PI-043, PI-048). The F referee supplies mathematical explanations
  conditional on the cited literature; this does not independently supply
  all geometric comparisons left open in the issue file.
- The common integral enhanced theory over Z[1/b₀] at F 1547–1575 and the
  common integral representatives at X 8121–8125 (PI-002, PI-097).
  These are needed for the good-odd-characteristic extensions, rather than
  the characteristic-zero proof of Theorem 1.2. No numerical good prime
  was certified by these assessments.
- The cited literature, including Cerf theory, π₀ Diff⁺(S³) = 0,
  factorization-homology excision, and pseudocharacter realization.

The [paper issues](../paper-issues.md) retain the reports as evidence in
existing rows, with ten additional IMPLICIT or QUALIFICATION rows
`PI-read-*` for previously unrecorded details. In particular, PI-054
records the omitted insertion compatibility in Theorem 6.8's statement
and its explanation from the unchanged polygon-cap factors; PI-027
records the supplied shifted-telescope extension for first-jet fractions
at X 6053–6063, 6440–6441. PI-095 records that square-zero ideals alone do
not guarantee central-idempotent lifts at X 8086–8087; that translation
assertion is not used by Theorems 13.1 or 1.2. No row was added merely
because a cited theorem was outside a referee's scope, and no new row
asserts a failure of the characteristic-zero detection argument.
