module

public import ExoticS4.Paper.MatchedPin

/-!
# The based loops used by the pin test

X l.1998–2024 tests every page representative of the designated conjugacy classes
and uses all loops on the product bar. The fixed basing paths determine their readings.
-/

@[expose] public noncomputable section

namespace ExoticS4

variable {k : Type} [Field k] [CharZero k] {B : BarGroups} {pin : MatchedPin k B}

/-- Basing the Heegaard surfaces inside the marked bars (X l.1991–2004). -/
structure BasedPageLoops (pin : MatchedPin k B) where
  /-- The basepoint on each of the three embedded Heegaard surfaces. -/
  base : ∀ i, (pin.marking i).splitting.surface.carrier
  /-- A path in the marked bar from its basepoint to the chosen page basepoint. -/
  tail : ∀ i, Path (pin.marking i).bar.space.basepoint
    ((pin.marking i).splitting.surface.incl (base i))

/-- Choose page basepoints and basing paths using connectedness of the Heegaard surfaces
and path connectedness of the marked bars (X l.1991–2004). -/
def BasedPageLoops.ofMatchedPin (pin : MatchedPin k B) : BasedPageLoops pin where
  base := fun _i => Classical.arbitrary _
  tail := fun i =>
    letI : LocallyPathConnectedSpace (pin.marking i).bar.space.carrier :=
      ChartedSpace.locallyPathConnectedSpace (ℂ × ℝ) _
    letI : PathConnectedSpace (pin.marking i).bar.space.carrier :=
      pathConnectedSpace_iff_connectedSpace.mpr inferInstance
    PathConnectedSpace.somePath _ _

/-- Include a page loop and transport it by the specified basing path. -/
def BasedPageLoops.read (D : BasedPageLoops pin) (i : Fin 3) (p : Path (D.base i) (D.base i)) :
    B.H i :=
  (pin.marking i).bar.groupEquiv (KnotBar.pathClass (((D.tail i).trans
    (p.map (pin.marking i).splitting.surface.incl.continuous)).trans (D.tail i).symm))

/-- The entire family of external representatives, including every path on page 45. -/
abbrev BasedPageLoops.Words (D : BasedPageLoops pin) :=
  Σ i : Fin 3, {p : Path (D.base i) (D.base i) // i = 2 ∨ ∃ w : B.H i,
    ((∃ j, w ∈ (B.incl i j).range) ∨ w = B.ext i ∨ w = (B.ext i)⁻¹) ∧ IsConj (D.read i p) w}

/-- The order-zero coefficient tests at the pinned squared trace (X l.2003–2024). -/
def BasedPageLoops.atPin (D : BasedPageLoops pin) (w : D.Words) : k :=
  (pin.ρ w.1 (D.read w.1 w.2.val)).val.trace ^ 2

end ExoticS4
