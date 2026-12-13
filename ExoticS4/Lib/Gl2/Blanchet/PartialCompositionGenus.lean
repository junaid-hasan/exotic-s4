module

public import ExoticS4.Lib.Gl2.Blanchet.PartialComposition
public import ExoticS4.Lib.Gl2.Blanchet.PartialGenusBound

/-!
# General partial cut-surface composition

The computed boundary permutations and the connected incidence graph
prove both genus conditions. This constructs the partial cut surfaces
without supplying genus, parity or Euler-bound hypotheses (BHPW l.458–487, 597–627, 728–740;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)

/-- Original segments are finite (BHPW l.458–487). -/
local instance segmentFintype {A : BicoloredWeb} (P : WebPrefoam A) (red : Bool) :
    Fintype (P.intervals.Segment red) := Fintype.ofFinite _
/-- The retained circles are finite (BHPW l.458–487). -/
local instance unsewnFintype {A Z : BicoloredWeb} (P : WebPrefoam A)
    (e : Z.Embedding A) (red : Bool) : Fintype (P.UnsewnCircle e red) := Fintype.ofFinite _

/-- The computed Euler characteristic and boundary count have even sum
on every actual facet. The input prefoams, their genera and unsewn
boundaries are arbitrary (BHPW l.458–487, 597–627, 728–740). -/
theorem even_eulerChar_add_boundaryCount (red : Bool) (K : Facet F G ι κ red) :
    Even (eulerChar F G ι κ red K + boundaryCount F G ι κ red K) :=
  PartialSewing.even_eulerChar_add_boundaryCount
    (F.partialEdge ι red) (G.partialEdge κ red)
    (F.partialCutSurface ι red) (G.partialCutSurface κ red) K

/-- For arbitrary partial composition, genus integrality is automatic.
The Euler upper bound alone is also a sufficient numerical criterion
(BHPW l.458–487, 597–627, 728–740). -/
theorem genusConditions_iff_euler_bound : GenusConditions F G ι κ ↔
    ∀ red K, eulerChar F G ι κ red K + boundaryCount F G ι κ red K ≤ 2 :=
  ⟨fun h red K => (h red K).1,
    fun h red K => ⟨h red K, even_eulerChar_add_boundaryCount F G ι κ red K⟩⟩

/-- The general cut composite exists exactly when the Euler
upper bound holds. Both sides of this criterion are proved below
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
theorem nonempty_cutComposite_iff_euler_bound : Nonempty (CutComposite F G ι κ) ↔
    ∀ red K, eulerChar F G ι κ red K + boundaryCount F G ι κ red K ≤ 2 :=
  (nonempty_cutComposite_iff F G ι κ).trans (genusConditions_iff_euler_bound F G ι κ)

/-- The general Euler upper bound on each actual facet follows from
the connected incidence graph, without any condition on the prefoams
(BHPW l.458–487, 597–627, 728–740). -/
theorem eulerChar_add_boundaryCount_le_two (red : Bool) (K : Facet F G ι κ red) :
    eulerChar F G ι κ red K + boundaryCount F G ι κ red K ≤ 2 :=
  PartialSewing.eulerChar_add_boundaryCount_le_two
    (F.partialEdge ι red) (G.partialEdge κ red)
    (F.partialCutSurface ι red) (G.partialCutSurface κ red) K

/-- Both genus conditions hold for arbitrary partial composition of
distinct prefoams along a common web (BHPW l.458–487, 597–627, 728–740). -/
theorem genusConditions : GenusConditions F G ι κ := fun red K =>
  ⟨eulerChar_add_boundaryCount_le_two F G ι κ red K,
    even_eulerChar_add_boundaryCount F G ι κ red K⟩

/-- Unconditional general partial composition of cut surfaces. The
computed attachments, original genera, circles and dots are retained
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
def compose : CutComposite F G ι κ :=
  composeOfGenusConditions F G ι κ (genusConditions F G ι κ)

/-- The general cut composite always exists
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
theorem nonempty_cutComposite : Nonempty (CutComposite F G ι κ) := ⟨compose F G ι κ⟩

/-- The unconditional cut surface of each color under general partial
composition (BHPW l.458–487, 597–627, 728–740). -/
def surface (red : Bool) : FacetSurface (Boundary F G ι κ red) :=
  CutComposite.surface F G ι κ (compose F G ι κ) red

/-- The unconditional composite preserves the exact componentwise
Euler formula, including every original genus
(BHPW (2.18), l.597–613; F l.1213–1219). -/
theorem surface_eulerChar (red : Bool) (K : Facet F G ι κ red) :
    (surface F G ι κ red).toNilPreFoam.eulerChar K = eulerChar F G ι κ red K :=
  CutComposite.surface_eulerChar F G ι κ (compose F G ι κ) red K

end ExoticS4.Gl2.Blanchet.PartialComposition
