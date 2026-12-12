import ExoticS4.Paper.Manifold.FourPlatExteriorRetract
import ExoticS4.Paper.Manifold.FourPlatPeripheral

/-!
# The longitude in the compact four-plat exterior

The based deformation retraction and the preferred torus marking identify the
slope on the compact exterior with the word read at the upper annular base
(X l.947–961, l.1034–1037).
-/

open TauCeti Topology

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

/-- The preferred longitude at the attaching point of the compact exterior
(X l.953–958). -/
def exteriorCrossingLongitude : Path (boundaryMap 1 (1, 1)) (boundaryMap 1 (1, 1)) :=
  (torusCurve (-crossingFramingNumber) 1).map (boundaryMap 1).continuous

/-- Inclusion takes the compact exterior longitude to the preferred boundary loop
in the link complement (X, lines 953–958). -/
theorem exteriorCrossingLongitude_map :
    exteriorCrossingLongitude.map exteriorInComplement.continuous = crossingPreferredLoop :=
  Path.map_map _ _ _

/-- Read the compact exterior group at the upper cap base. The source uses
Mathlib's composition order and the target uses path order (X l.947–961). -/
def capExteriorRead
    (q : Path capTwistBase (exteriorInComplement (boundaryMap 1 (1, 1)))) :
    FundamentalGroup Exterior (boundaryMap 1 (1, 1)) ≃* PathGroup LinkComplement capTwistBase :=
  ((MulEquiv.ofBijective (FundamentalGroup.map exteriorInComplement (boundaryMap 1 (1, 1)))
    (exterior_inclusion_pi1_bijective _)).trans pathGroupEquiv.symm).trans (PathGroup.conjPath q)

/-- Under `capExteriorRead`, an included exterior path maps to the inverse of its
conjugated path class to account for the two multiplication conventions (X, lines 947–961). -/
theorem capExteriorRead_path
    (q : Path capTwistBase (exteriorInComplement (boundaryMap 1 (1, 1))))
    (p : Path (boundaryMap 1 (1, 1)) (boundaryMap 1 (1, 1))) :
    capExteriorRead q (FundamentalGroup.fromPath (.mk p)) =
      (PathGroup.conjPath q (pathClass (p.map exteriorInComplement.continuous)))⁻¹ := by
  have hp : pathGroupEquiv (pathClass ((p.map exteriorInComplement.continuous).symm)) =
      FundamentalGroup.fromPath (.mk (p.map exteriorInComplement.continuous)) := by
    rw [pathGroupEquiv_pathClass, Path.symm_symm]
  change PathGroup.conjPath q
    (pathGroupEquiv.symm
      (FundamentalGroup.map exteriorInComplement (boundaryMap 1 (1, 1))
        (FundamentalGroup.fromPath (.mk p)))) = _
  rw [TauCeti.FundamentalGroup.map_fromPath, ← hp, MulEquiv.symm_apply_apply, pathClass_symm,
    map_inv]

/-- The positive preferred longitude in the compact exterior reads as the inverse of
the disk-parallel word on changing from composition order to path order
(X l.953–958, l.1034–1037). -/
theorem capExteriorRead_longitude :
    ∃ q : Path crossingParallelBase (exteriorInComplement (boundaryMap 1 (1, 1))),
      capExteriorRead (twistToCrossingParallel.trans q)
        (FundamentalGroup.fromPath (.mk exteriorCrossingLongitude)) =
          (pathClass upperMeridian₁ * upperTwistWord⁻¹ *
            (pathClass upperMeridian₁)⁻¹ * upperTwistWord)⁻¹ := by
  obtain ⟨q, hq⟩ := crossingDiskParallel_preferredLongitude
  refine ⟨q, ?_⟩
  rw [capExteriorRead_path, exteriorCrossingLongitude_map, PathGroup.conjPath_trans,
    conjPath_eq_of_homotopic hq, crossingParallel_word]

end

end ExoticS4.KnotBar.Satellite.FourPlat
