module

public import ExoticS4.Lib.Gl2.Blanchet.PartialComposition
public import ExoticS4.Lib.Gl2.Blanchet.PartialGenusParity

/-!
# Genus integrality for partial foam composition

The parity condition in the cut-composite constructor follows from the
computed boundary permutations. Only the componentwise Euler upper bound
remains to obtain nonnegative genera (BHPW l.458–487, 597–627, 728–740;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.Embedding U)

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
The remaining genus condition is precisely the Euler upper bound
(BHPW l.458–487, 597–627, 728–740). -/
theorem genusConditions_iff_euler_bound : GenusConditions F G ι κ ↔
    ∀ red K, eulerChar F G ι κ red K + boundaryCount F G ι κ red K ≤ 2 :=
  ⟨fun h red K => (h red K).1,
    fun h red K => ⟨h red K, even_eulerChar_add_boundaryCount F G ι κ red K⟩⟩

/-- The general cut composite exists exactly when the remaining Euler
upper bound holds. No parity condition needs to be supplied
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
theorem nonempty_cutComposite_iff_euler_bound : Nonempty (CutComposite F G ι κ) ↔
    ∀ red K, eulerChar F G ι κ red K + boundaryCount F G ι κ red K ≤ 2 :=
  (nonempty_cutComposite_iff F G ι κ).trans (genusConditions_iff_euler_bound F G ι κ)

end ExoticS4.Gl2.Blanchet.PartialComposition
