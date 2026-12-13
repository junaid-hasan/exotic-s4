module

public import ExoticS4.Paper.Handles.CleavedPolygonAssembly
public import ExoticS4.Lib.Homological.DGCat.SectorVolume

/-!
# The volume representative in the cleaved polygon module

The sector decomposition supplies a closed degree-zero representative of
`(+id,-id)`. The geometric seam-cylinder comparison must still identify it
with (10.1); see `SeamVolume.CylinderMarking.volume_eq` (X 6370–6379, 6498–6523).
-/

@[expose] public noncomputable section

namespace ExoticS4.CleavedPolygonPackage

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
  {S : VacuumSewing G K pin}

/-- Assemble the polygon sector data with the volume representative determined
by its splitting (X 6370–6379, 8081–8086). No geometric identification is inferred. -/
def withSectors (P : CleavedPolygonPackage S)
    (sectors : DGCat.SectorSplitting P.Rf P.Nf P.Kf) : PolygonSectorData S :=
  P.toPolygonSectorData sectors sectors.volume sectors.volume_closed sectors.volume_degree
    sectors.volume_proj

end ExoticS4.CleavedPolygonPackage
