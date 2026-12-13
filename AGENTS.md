# Guidance for agents working on this repository

These rules apply to every agent (and every human-directed AI session) contributing here.

## Language

Every name, docstring, note, ledger row, PR body and report uses the standard vocabulary of the
field, as an expert in Khovanov homology and skein lasagna modules would use it, or the paper's own
terms with a line reference. Do not invent metaphors or private jargon ("reading", "chart",
"reads characters", "bank", "envelope" and the like). Say what the mathematical statement is:
"the Hom space from L to R vanishes", "this map is injective", "this class is nonzero". If a short
name is needed, define it once in plain mathematical terms.

## Statements

- Never change the statements or docstrings of the headline theorems in `ExoticS4/Main.lean`.
  Removing a `sorry` by adding hypotheses to a headline theorem is not progress.
- Never add Lean obligations (structure fields, hypotheses) that no theorem consumes, and state each
  obligation as the mathematical fact that is actually used (a vanishing, not "an injection into a
  space that is zero"). Remove unused obligations once you have checked that nothing is lost.
- No `axiom` and no `native_decide`. Definitions (data) are never `sorry`. Standard differential
  topology may be admitted only in `ExoticS4/External/DiffTop*` (see `blueprint/admissions.md`).
- Statements must be faithful to the papers. Docstrings cite paper labels and line numbers.

## The plan

`PLAN.md` is the fixed plan of the formalization. Do not edit it in a pull request, and do not use
it to claim work or report progress: claim work by opening a draft pull request, and record status
in the pull request description and in notes under `blueprint/`. When you merge `main` into a
branch, take `main`'s `PLAN.md`.

## Paper issues

Anything in the papers that does not check out goes in `blueprint/paper-issues.md`, plainly, with
line numbers. After merging `main`, merge duplicate ledger rows: the file uses `merge=union`, which
silently duplicates rows.

## Pull requests

Title `<type>: <subject>`; the body starts "This PR ..." and has no headings. Build (`lake build`)
and lint (`lake lint`) before opening. Never edit `.github/`.
