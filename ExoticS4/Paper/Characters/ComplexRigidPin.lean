module

public import ExoticS4.Paper.Characters.ComplexPinData
public import ExoticS4.Paper.Characters.DetectionPinAssembly

/-!
# Direct C7 `DetectionPin` wiring over `ℂ`

This module combines the unconditional complex rigid two-prime pins of `ComplexPinData` with
`DetectionPinAssembly` to assemble `DetectionPin (k := ℂ) m` directly on any `DetectionManifold m`
(Paper X, lines 1103–1116, Proposition 3.2(1)–(3), Proposition 3.4, lines 1998–2024, 2130–2219).
-/

@[expose] public section

namespace ExoticS4

open Matrix

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-! ### 4. Direct C7 wiring over `ℂ` (`DetectionPin.ofComplexTwoPrimePin`) -/

section ComplexDetectionPinWiring

/-- `DetectionPin.ofComplexTwoPrimePin` satisfies `pin_bar` definitionally. -/
noncomputable def DetectionPin.ofComplexTwoPrimePin (m : DetectionManifold)
    (pinData : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.Rigid)
    (marking : ∀ i, PlacedBarNarrowMarking (k := ℂ) m i
      ((pinData.transport m.groups.bars.symm).ρ i))
    (base : ∀ i, (marking i).splitting.surface.carrier)
    (tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
      ((marking i).splitting.surface.incl (base i))) :
    DetectionPin (k := ℂ) m :=
  DetectionPin.ofSatellitePinDataPlaced m pinData hrigid.affineRigid marking base tail

/-- `DetectionPin.ofComplexTwoPrimePin` satisfies `pin_bar` definitionally. -/
noncomputable def DetectionPin.ofComplexTwoPrimePinOfLoops (m : DetectionManifold)
    (pinData : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.Rigid)
    (marking : ∀ i, PlacedBarNarrowMarking (k := ℂ) m i
      ((pinData.transport m.groups.bars.symm).ρ i))
    (loops : BasedPageLoops
      { toMatchedPinData := pinData.transport m.groups.bars.symm
        affineRigid := hrigid.affineRigid.transport m.groups.bars.symm
        marking := fun i => (marking i).toNarrowMarking }) :
    DetectionPin (k := ℂ) m :=
  DetectionPin.ofComplexTwoPrimePin m pinData hrigid marking loops.base loops.tail

/-- `DetectionPin.ofComplexTwoPrimePin` satisfies `pin_bar` definitionally. -/
theorem DetectionPin.ofComplexTwoPrimePin_pin_bar (m : DetectionManifold)
    (pinData : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.Rigid)
    (marking : ∀ i, PlacedBarNarrowMarking (k := ℂ) m i
      ((pinData.transport m.groups.bars.symm).ρ i))
    (base : ∀ i, (marking i).splitting.surface.carrier)
    (tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
      ((marking i).splitting.surface.incl (base i)))
    (i : Fin 3) :
    ((DetectionPin.ofComplexTwoPrimePin m pinData hrigid marking base tail).pin.marking i).bar =
      (m.sphere.placedBar i).marked :=
  rfl

namespace Characters

open SL2 KnotBar.Satellite SweepAlgebra MatchedPoint MatchedCoordinateRing
open scoped PowerSeries LaurentSeries


/-- **C7 complex reduction theorem:** for every `N : ℕ` and nonzero rational peripheral polynomial
`P`, there exist distinct odd primes `N ≤ p₁ < p₂` (`5 ≤ p₁`) and a rigid complex pin
`pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)` avoiding `P` such that given any
`KnotBarSphere p₁ p₂` with `SphereGroupMarking S` (forming a `DetectionManifold m`), constructing
`DetectionPin (k := ℂ) m` (together with rigidity, realizability, and page-loop finite pole
exclusion) reduces to supplying `PlacedBarNarrowMarking` and `BasedPageLoops` (`base`, `tail`) on
`m` without a field-embedding parameter. -/
theorem exists_two_prime_complex_detectionPin_reduction (N : ℕ)
    (P : MvPolynomial (Fin 4) ℚ) (hP : P ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (hp₁_p : p₁.Prime) (hp₂_p : p₂.Prime) (hp₁5 : 5 ≤ p₁) (hp12 : p₁ < p₂)
      (pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      N ≤ p₁ ∧ pin₀.Rigid ∧ pin₀.AffineRigid ∧ pin₀.Realizable ∧
      MvPolynomial.aeval ![pin₀.c, pin₀.C, pin₀.h, pin₀.H'] P ≠ 0 ∧
      ∀ (S : KnotBarSphere p₁ p₂) (G : SphereGroupMarking S),
        let m : DetectionManifold :=
          { p₁ := p₁
            p₂ := p₂
            prime₁ := hp₁_p
            prime₂ := hp₂_p
            distinct := Nat.ne_of_lt hp12
            five_le₁ := hp₁5
            five_le₂ := le_trans hp₁5 (le_of_lt hp12)
            sphere := S
            groups := G }
        let pinS : MatchedPinData ℂ m.sphere.bars := pin₀.transport G.bars.symm
        ∀ (marking : ∀ i, PlacedBarNarrowMarking (k := ℂ) m i (pinS.ρ i))
          (base : ∀ i, (marking i).splitting.surface.carrier),
          (∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
            ((marking i).splitting.surface.incl (base i))) →
          ∃ D : DetectionPin (k := ℂ) m,
            D.pin.toMatchedPinData = pinS ∧
            D.pin.toMatchedPinData.Rigid ∧
            D.pin.toMatchedPinData.Realizable := by
  obtain ⟨p₁, p₂, hp₁, hp₂, pin₀, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff, hreal, hP_pin⟩ :=
    exists_two_prime_rigid_matchedPin_complex_rat N P hP
  refine ⟨p₁, p₂, hp₁, hp₂, hp₁_p, hp₂_p, hp₁5, hp12, pin₀, hN, hrigid, haff, hreal, hP_pin,
    fun S G marking base tail => ?_⟩
  let m : DetectionManifold :=
    { p₁ := p₁
      p₂ := p₂
      prime₁ := hp₁_p
      prime₂ := hp₂_p
      distinct := Nat.ne_of_lt hp12
      five_le₁ := hp₁5
      five_le₂ := le_trans hp₁5 (le_of_lt hp12)
      sphere := S
      groups := G }
  exact ⟨DetectionPin.ofComplexTwoPrimePin m pin₀ hrigid marking base tail, rfl,
    hrigid.transport G.bars.symm, hreal.transport G.bars.symm⟩

end Characters

end ComplexDetectionPinWiring

end ExoticS4
