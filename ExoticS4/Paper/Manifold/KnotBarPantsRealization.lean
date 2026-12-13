module

public import ExoticS4.Paper.Manifold.KnotBarPantsWords
public import ExoticS4.Paper.Manifold.KnotBarPantsLinks
public import ExoticS4.Paper.Manifold.KnotBarPantsBasis
public import ExoticS4.Paper.Manifold.BarPantsBasing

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

/-- Once the actual oriented pants curves have the prescribed conjugacy
classes, choose their basing paths to obtain the exact realization equations
(X l.1493–1496). The splitting, circle maps and every geometric pants chart
are inherited from the supplied placement. -/
noncomputable def KnotBarPantsRealization.ofConjugateCuffs
    (e : BarGroups.MarkedEquiv (Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
    {i : Fin 2} (bar : MarkedBarSpace B i.castSucc)
    (w : BarGroups.MarkedEquiv.KnotPantsWords (B := B) i)
    (s : BarHeegaardSplitting bar.space Pants.genus)
    (D : BarPantsDecomposition s.surface Pants.pants)
    (h : ∀ r, IsConj (bar.groupEquiv (D.cuffClass r))
      (e.knotPantsWord w (Pants.edge r).1 * (e.knotPantsWord w (Pants.edge r).2)⁻¹)) :
    KnotBarPantsRealization e bar :=
  let ht := D.exists_tails_of_isConj bar.groupEquiv _ h
  { words := w
    splitting := s
    embeddedPants := D.prependTails (Classical.choose ht)
    cuffClass_eq := Classical.choose_spec ht }

/-- Reduce geometric realization to a marked initial stabilized handlebody
and geometric realization of its free-group automorphisms on the oriented
pants curves. The two-stage word prescription and the exact basing paths are
proved here (X l.1493–1496, 1513–1522).

The last hypothesis is still a geometric obligation: it must be established
from the inclusion of the positive handlebody and its planar-graph pants.
It is not an assertion about arbitrary homomorphisms to the bar group. -/
theorem KnotBarPantsRealization.nonempty_of_basisRealizations
    (e : BarGroups.MarkedEquiv (Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
    {i : Fin 2} (bar : MarkedBarSpace B i.castSucc)
    (w : BarGroups.MarkedEquiv.KnotPantsWords (B := B) i)
    (s : BarHeegaardSplitting bar.space Pants.genus)
    (φ : FreeGroup Pants.BasisLabel →* B.H i.castSucc)
    (old_surjective : Function.Surjective
      (FreeGroup.lift (fun a : Fin 20 => φ (FreeGroup.of (.inl a)))))
    (reserved_trivial : ∀ b, φ (FreeGroup.of (.inr b)) = 1)
    (realize : ∀ A : FreeGroup Pants.BasisLabel ≃* FreeGroup Pants.BasisLabel,
      ∃ D : BarPantsDecomposition s.surface Pants.pants,
        ∀ r, IsConj (bar.groupEquiv (D.cuffClass r)) (φ (A (Pants.cuffWord r)))) :
    Nonempty (KnotBarPantsRealization e bar) := by
  obtain ⟨A, hA⟩ := e.exists_knotPants_cuff_images w φ old_surjective reserved_trivial
  obtain ⟨D, hD⟩ := realize A
  exact ⟨ofConjugateCuffs e bar w s D (fun r => (hA r) ▸ hD r)⟩

end ExoticS4.KnotBar
