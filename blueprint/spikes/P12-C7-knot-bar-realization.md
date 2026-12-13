# Knot-bar geometric realization: standard topology and prescribed words

This construction concerns X 976–978, 1445–1455 and 1489–1522, after
[#2040](https://github.com/kim-em/exotic-s4/pull/2040). It proves the two
successive changes of free basis and the choice of exact basing paths.
It does not construct the full knot-bar geometric realization.

## Standard three-manifold topology

* Relative Heegaard existence is T. Kobayashi, *Structures of full Haken
  manifolds*, Osaka J. Math. 24 (1987), 173–215,
  [Theorem 2.1, p.175](https://ir.library.osaka-u.ac.jp/repo/ouka/all/10175/ojm24_01_12.pdf#page=4).
  The preliminary theorem has no Haken hypothesis. Its PL construction can
  start from a smooth triangulation: B. Martelli, *An Introduction to
  Geometric Topology*, [Theorem 1.7.14, p.42](https://people.dm.unipi.it/martelli/Geometric_topology.pdf#page=50).
  With connected negative boundary, co-cores cut the compression body to
  the boundary times an interval and the handlebody to a ball. Thus all
  individual disk boundaries are nonseparating. The precise Lean proposition
  is `∃ g : ℕ, 2 ≤ g ∧ Nonempty (BarHeegaardSplitting H g)` for
  `H : CollaredGenusTwoEnd`. This is the sole admission proposed, separately
  in [#2043](https://github.com/kim-em/exotic-s4/pull/2043), in
  `ExoticS4/External/DiffTopKnotBar.lean`, marked standard, to be discharged.
  It gives no upper genus bound and prescribes no pants or surgery curves.
* Extension over a boundary one-handle is described by M. Culler,
  J. DeBlois and P. B. Shalen, *Incompressible surfaces, hyperbolic volume,
  Heegaard genus and homology*, Comm. Anal. Geom. 17 (2009), 155–184,
  [Lemma 2.2, pp.159–160](https://marc-culler.info/static/home/papers/HeegaardGenus.pdf#page=5).
  Its proof moves the two attaching feet through the negative compression
  body. It gives genus at most the initial genus plus one; it does not
  identify the particular compact satellite factor with the placed bar.
* Handlebody handle slides and their products are explicit in S. Suzuki,
  *On homeomorphisms of a 3-dimensional handlebody*, Canad. J. Math. 29
  (1977), 111–124, [Lemma 3.7, constructions 3.8, and Corollary 3.11](https://doi.org/10.4153/CJM-1977-011-1).
  These are PL statements. Their realization on the smooth positive
  handlebody, with its actual inclusion and planar-graph pants, remains
  unformalized here; no such placement is admitted.
* A given framed link can be placed on a Heegaard surface with its surface
  framing: N. Bridges and S. X. Cui, *Invariants from involutory Hopf algebras
  of 3-manifolds with embedded framed links*, Comm. Math. Phys. 407, 161
  (2026), [Lemma 3.4](https://doi.org/10.1007/s00220-026-05683-5).
  The stated theorem concerns a closed three-manifold. Applying its local
  construction to the compact exterior while retaining the required negative
  boundary is still a relative construction to verify. This closed theorem
  is not admitted as an assertion about X's actual surgery ribbons.
* Smooth ambient extension of a supplied isotopy is M. W. Hirsch,
  *Differential Topology*, [Chapter 8, Theorem 1.3, p.180](https://virtualmath1.stanford.edu/~ralph/math215b/Hirsch.pdf#page=190).
  The isotopy, including its framing data and the regions to be fixed, must
  first be constructed. Isotopy extension cannot supply that data itself.

Only the first item is an external Lean admission, in its own draft PR.
The other references identify standard ingredients; their specializations
have not been asserted as admitted Lean theorems.

## The knot-bar word prescription

[StabilizedFreeBasis.lean](../../ExoticS4/Topology/Pi1/StabilizedFreeBasis.lean)
constructs two free-group automorphisms with explicit inverses. First fix the
old generators and multiply each reserved generator by an old word. Then
fix the reserved generators and multiply each old generator by a reserved
word. `exists_prescribed_images` proves X 1513–1522 under precisely these
hypotheses: the old generator images initially generate, the reserved images
initially equal one, and the target reserved images generate. No bound on
word lengths is imposed. This theorem is valid for any group and any old
and reserved generator types.

[KnotBarPantsBasis.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsBasis.lean)
specializes this to both actual marked knot-bar groups. The labels are
`Fin 20 ⊕ Satellite.BarGenerator`; their associated vertices are exactly
vertices 1–27 of the finite pants model. Vertex zero has free word one.
The existing seven constituent generators discharge the target-generation
hypothesis. One automorphism simultaneously realizes every assigned vertex
word and all 78 oriented edge differences, for every choice of the fourteen
interior words. The initial twenty images must generate and the reserved
seven must initially be trivial. No theorem here identifies those labels
with an actual stabilized handlebody basis.

[BarPantsBasing.lean](../../ExoticS4/Paper/Manifold/BarPantsBasing.lean)
proves that conjugacy of the actual oriented cuff classes suffices for exact
based equations. Represent each conjugator by a loop at the marked bar
basepoint and prepend that loop to the corresponding tail. In the paper's
path-order convention, the new class is the conjugator times the old class
times the inverse conjugator. Every circle map, annulus, complementary
chart, leg parameter and orientation is unchanged. In particular this step
requires no isotopy extension or new differential-topology admission.

[KnotBarPantsRealization.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsRealization.lean)
now has `ofConjugateCuffs`, which constructs the exact based realization
from the oriented geometric conjugacy classes. Its theorem
`nonempty_of_basisRealizations` consumes both the new word prescription
and this actual basing construction. The remaining geometric hypothesis
asks that each free-group automorphism be realized by pants on the given
splitting, with the stated conjugacy classes under the actual bar-group
comparison. That is a conditional theorem, not a construction of that
geometric hypothesis. The resulting realization is accepted by the existing
`ReducedDetectionPin.ofKnotPantsRealizations` without changing Detection.lean.

## Remaining geometry and paper check

The standard existence theorem gives an unspecified genus. It does not
prove that the genus-27 model has twenty old handles and seven available
nullhomotopic stabilization handles. X 1500–1504 allows increasing the
triangulation and the stabilization together; extending the fixed finite
model or proving a sufficient initial genus bound remains necessary.

The planar dual graph must still be realized on the actual positive
handlebody. Its smooth pants and annuli must be parametrized, oriented and
compared with its free basis. The inclusion of that handlebody must give the
initial epimorphism and the trivial stabilization images. The resulting
change of curves must be implemented on this common surface. Finally, the
two specific surgery circles at X 976–978 and 1445–1455 must be supplied
as actual disjoint framed ribbons and compared with the surface framing.
The current `KnotBarPantsRealization` record does not express that surgery
compatibility; no unused framing field is added.

No contradiction to X is established. PI-040 remains open for those
geometric comparisons at X 976–978, 1445–1455 and 1489–1522. The algebraic
basis prescription at X 1513–1522 and exact basing after oriented placement
at X 1493–1496 are now proved. PI-042 remains open for matching the finite
specialization tests at X 1595–1618 to the geometrically realized words.
The independence condition, Main.lean and PLAN.md are unchanged.
