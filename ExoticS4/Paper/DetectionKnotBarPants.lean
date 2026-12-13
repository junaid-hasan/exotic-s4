module

public import ExoticS4.Paper.Detection

/-! # C7 constructors for arbitrary knot-bar pants genus

The refinements of X 1500–1504 and the free-basis prescription of X 1513–1522
supply the combinatorial and word fields. The independent words of X 1595–1618
are matched to the geometric realization for each genus separately.
-/

@[expose] public section

namespace ExoticS4

variable {k : Type*} [Field k]

/-- Construct the knot-bar marking from just the geometric realization of the
explicit three-zone pants words. Genus, reference word, triangle incidence,
two-face incidence, narrowness and reserved generator values are constructed
(X l.1489–1522). This does not assert existence of the realization. -/
noncomputable def KnotBar.KnotBarPantsRealization.toPlacedBarPantsMarking
    {m : DetectionManifold} {i : Fin 2} {n : ℕ}
    (R : KnotBar.KnotBarPantsRealization n m.groups.bars (m.sphere.placedBar i.castSucc).marked) :
    PlacedBarPantsMarking m i.castSucc where
  genus := KnotBar.Pants.genus n
  two_le_genus := by dsimp [KnotBar.Pants.genus]; omega
  word := fun v => m.groups.bars.knotPantsWord R.words ((KnotBar.Pants.vertexEquiv n).symm v)
  word_zero := by simpa using m.groups.bars.knotPantsWord_zero R.words
  edge := KnotBar.Pants.indexedEdge n
  pants := KnotBar.Pants.indexedPants n
  triangle := KnotBar.Pants.indexed_triangle n
  two_faces := KnotBar.Pants.indexed_two_faces n
  splitting := R.splitting
  embeddedPants := R.embeddedPants
  cuffClass_eq := fun r => by
    simpa only [KnotBar.Pants.indexedEdge, Equiv.symm_apply_apply] using R.cuffClass_eq r
  narrow := fun r => by
    simpa only [KnotBar.Pants.indexedEdge, Equiv.symm_apply_apply] using
      m.groups.bars.knotPantsWord_narrow R.words ((KnotBar.Pants.edgeEquiv n).symm r)

/-- A geometric realization of a refined knot-bar triangulation carrying the canonical
independent words `Characters.independentKnotPantsWords` produces a `PlacedKnotBarGeometricMarking`,
discharging generation, narrowness, and eigenvalue-ratio independence on all pants faces
(X l.1489–1618). -/
noncomputable def KnotBar.KnotBarPantsRealization.toPlacedKnotBarGeometricMarking
    {m : DetectionManifold} {i : Fin 2} {n : ℕ}
    {pin₀ : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)}
    {hmer : Characters.SatellitePinMeridianTranscendental pin₀}
    (R : KnotBar.KnotBarPantsRealization n m.groups.bars (m.sphere.placedBar i.castSucc).marked)
    (hwords : R.words = Characters.independentKnotPantsWords m.groups.bars pin₀ hmer n i) :
    PlacedKnotBarGeometricMarking m i (Characters.knotBarMarkingWord pin₀ hmer i) where
  triangulation := KnotBar.Pants.zonedTriangulation n
  splitting := R.splitting
  embeddedPants := R.embeddedPants
  cuffClass_eq e := by
    have h1 := R.cuffClass_eq e
    rw [hwords, Characters.independentKnotPantsWords_eq_markingWord,
      Characters.independentKnotPantsWords_eq_markingWord, ← map_inv, ← map_mul] at h1
    exact h1

/-- A reduced C7 constructor for every refined knot-bar pants genus. The knot arguments
are only the remaining geometric realizations carrying `Characters.independentKnotPantsWords`;
generation, narrowness, and eigenvalue-ratio independence on all faces are discharged
automatically (X l.1445–1618). The general input still allows arbitrary stabilized genus. -/
noncomputable def ReducedDetectionPin.ofKnotPantsRealizations {m : DetectionManifold}
    {pin₀ : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)}
    {hmer : Characters.SatellitePinMeridianTranscendental pin₀}
    {hmodel : (m.sphere.placedBar 2).marked.space =
      KnotBar.ProductBar.roundedCollaredGenusTwoEnd}
    {n : Fin 2 → ℕ}
    (R : ∀ i : Fin 2,
      KnotBar.KnotBarPantsRealization (n i) m.groups.bars (m.sphere.placedBar i.castSucc).marked)
    (hwords : ∀ i : Fin 2,
      (R i).words = Characters.independentKnotPantsWords m.groups.bars pin₀ hmer (n i) i) :=
  @ReducedDetectionPin.mk m pin₀ hmer hmodel
    (fun i => (R i).toPlacedKnotBarGeometricMarking (hwords i))

end ExoticS4
