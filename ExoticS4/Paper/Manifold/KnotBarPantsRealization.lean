module

public import ExoticS4.Paper.Manifold.KnotBarPantsWords
public import ExoticS4.Paper.Manifold.KnotBarPantsLinks

/-! # Geometric realization of the knot-bar pants words

X l.976–978 and 1445–1455 starts with a relative splitting carrying the framed
surgery curves. X l.1513–1522 then realizes the prescribed generators by handle
slides after stabilization. The finite construction in `KnotBar.Pants` supplies
word and incidence data, but does not prove that the actual knot-bar compact
factor has such a splitting. This module states exactly the remaining surface,
disk-system and based-cuff realization using the existing bar interfaces.

In particular, genus 27 is a possible target of a future geometric construction,
not a bound proved here from the four-plat presentation. The general C7 input
continues to allow arbitrary stabilized genus. No standard differential-topology
admission supplies the paper-specific based placement.
-/

@[expose] public section

namespace ExoticS4.KnotBar

variable {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}

/-- Remaining geometric realization of the explicit knot-bar word assignment
(X l.1445–1455, 1489–1522). The splitting includes both complete disk systems;
the pants include the actual smooth annuli, complementary charts and based cuffs.
No finite incidence, generating or narrowness assertion is requested here. -/
structure KnotBarPantsRealization
    (e : BarGroups.MarkedEquiv (Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
    {i : Fin 2} (bar : MarkedBarSpace B i.castSucc) where
  /-- The fourteen still variable interior vertex words (X l.1505–1594). -/
  words : BarGroups.MarkedEquiv.KnotPantsWords (B := B) i
  /-- The relative splitting of this very compact knot-bar factor, with its
  complete positive and negative disk systems (X l.1445–1461). -/
  splitting : BarHeegaardSplitting bar.space Pants.genus
  /-- Smooth pants on the common splitting surface (X l.1489–1496). -/
  embeddedPants : BarPantsDecomposition splitting.surface Pants.pants
  /-- The actual based oriented cuffs have the prescribed difference words
  (X l.1493–1496, 1513–1522). -/
  cuffClass_eq : ∀ r, bar.groupEquiv (embeddedPants.cuffClass r) =
    e.knotPantsWord words (Pants.edge r).1 * (e.knotPantsWord words (Pants.edge r).2)⁻¹

end ExoticS4.KnotBar
