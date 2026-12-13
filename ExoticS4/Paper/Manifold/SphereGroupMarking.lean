module

public import ExoticS4.Paper.Manifold.SatelliteBarGroups
public import ExoticS4.Paper.Manifold.PathGroup
public import TauCeti.Topology.Circle.Degree

/-!
# Based groups of the knot-bar sphere

The cap exterior, marked bar-group comparisons and based meridian free basis
are the C6 data of Theorem 2.2 (X l.658–715, 815–888, 926–963).
They do not depend on a vacuum sewing or a page category.
-/

@[expose] public section

namespace ExoticS4

variable {p₁ p₂ : ℕ}

/-- The exterior in Theorem 2.2, using precisely the four framed caps of this sphere
(X l.815–856). -/
abbrev KnotBarSphere.capExterior (K : KnotBarSphere p₁ p₂) :=
  ↥(⋃ j, (K.cap j).closedDisk)ᶜ

/-- Identify the based groups used by the pin with the marked satellite presentations.
The comparisons retain the three constituent inclusions and the peripheral words
(X l.857–888, 926–963). -/
structure BarGroups.MarkedEquiv (A B : BarGroups) where
  /-- The comparison of the full bar groups in each of the three bars. -/
  group : ∀ i, A.H i ≃* B.H i
  /-- The comparisons on the individual link, companion and free-pair groups. -/
  piece : ∀ i j, A.piece i j ≃* B.piece i j
  incl_eq : ∀ i j g, group i (A.incl i j g) = B.incl i j (piece i j g)
  selfA_eq : ∀ i, group i (A.selfA i) = B.selfA i
  selfB_eq : ∀ i, group i (A.selfB i) = B.selfB i
  external_eq : ∀ i, group i (A.ext i) = B.ext i
  longitude_eq : ∀ i, group i (A.long i) = B.long i
  meridian_eq : ∀ i : Fin 2, group i.castSucc (A.gluingMeridian i) = B.gluingMeridian i

/-- Mark the actual product-framed meridians of the four caps as the free basis
of this exterior. A tail transports each normal circle to the common basepoint
(X l.658–715, 815–856). -/
structure SphereGroupMarking (K : KnotBarSphere p₁ p₂) where
  odd₁ : Odd p₁
  odd₂ : Odd p₂
  /-- The peripheral-preserving comparison from the satellite presentation. -/
  bars : BarGroups.MarkedEquiv
    (KnotBar.Satellite.satelliteBarGroups p₁ p₂ odd₁ odd₂) K.bars
  /-- The common basepoint in the cap exterior. -/
  base : K.capExterior
  /-- The basepoints on the four normal circles. -/
  foot : Fin 4 → K.capExterior
  /-- Transport paths from the common basepoint to the normal circles. -/
  tail : ∀ i, Path base (foot i)
  /-- The four positive framed normal circles, before transport. -/
  loop : ∀ i, Path (foot i) (foot i)
  /-- The point in the torus factor under each normal circle. -/
  torusPoint : Fin 4 → Circle × Circle
  /-- The normal coordinate radius at which each exterior meridian runs. -/
  radius : Fin 4 → ℝ
  outside : ∀ i, 1 < radius i
  normal_circle : ∀ i t, (loop i t).val = (K.cap i).ι (torusPoint i,
    WithLp.toLp 2 ![radius i * (Circle.expLoop t : ℂ).re, radius i * (Circle.expLoop t : ℂ).im])
  /-- Read based meridians as the generators of the rank-four free group. -/
  basis : KnotBar.PathGroup K.capExterior base ≃* FreeGroup (Fin 4)
  basis_eq : ∀ i, basis (KnotBar.pathClass (((tail i).trans (loop i)).trans (tail i).symm)) =
    FreeGroup.of i

end ExoticS4
