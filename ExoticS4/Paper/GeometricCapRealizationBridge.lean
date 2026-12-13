/-
C8 / C10 / C11 geometric cap-lift, framed-slide, horizontal cylinder-cut, and integral
good-reduction assembly into `SeamVolume.GeometricModules`, `DetectionInputs`, and
`FullDetectionPackage`.
-/
import ExoticS4.Paper.FullDetectionBridge
import ExoticS4.Paper.Heart.FinalInputs
import ExoticS4.Paper.SeamIntegralTransport

/-!
# Geometric Cap-Lift, Framed-Slide, Cylinder-Cut, and Integral Good-Reduction Assembly (C8/C10/C11)

This module connects the geometric cap-lift, framed-slide, horizontal disk-cut, and integral
good-reduction constructions across C8, C10, and C11 into `SeamVolume.GeometricModules`,
`DetectionInputs`, `DetectionSetup`, and `FullDetectionPackage`. Every detection theorem here is
**conditional** on the supplied input structure (`FramedCapDetectionInputs` or
`FramedCapFullDetectionPackage`):

1. **Geometric cap-lift and framed-slide realization (`FramedCapRealizationData` →
   `SeamVolume.GeometricModules`)**: packages `CapLift.ofPolygonPairs` (`DetectionCapLift`),
   `CapLift.exterior_empty` (`DetectionPageSewing`), `CapSlide.Collar03` (`radial`,
   `transported_germ`, `at_mouth`, `mouth_off_disks`, `component_toSlot` in `FramedCapSlide`),
   `DiskCut` horizontal-cut expansions (`signed_eq_ordinary`, `chart_coefficient`, `chart_simplex`,
   `chart_through`, `SheetCuts`, `HorizontalPage` in `SeamCylinderCuts`), `CapPasting`, and
   `FinalCapMaps` (`DetectionComparison`, `Heart/FinalInputs`) to assemble
   `SeamVolume.CylinderMarking D` and `SeamVolume.GeometricModules D`, deducing:
   - both positive volume signs (`SeamVolume.CylinderMarking.sign`, X l.6522–6523, 8126–8127);
   - negative-sector vanishing on both modules (`SeamVolume.CylinderMarking.negative`);
   - the page cycle primitive (`SeamVolume.CylinderMarking.page_boundary`);
   - the source cap-to-slot move (`SeamVolume.CapSlotMove`);
   - all cap powers (`SeamVolume.cap_powers`, `SeamVolume.sewn_cap_powers`,
     `SeamVolume.GeometricModules.cap_powers`, and `SeamVolume.final_cap_powers_of_capMaps`).
2. **Integral cylinder good-reduction lemma (`IntegralCylinderReduction`)**: connects
   `SeamVolume.IntegralSheetData` and `SeamVolume.ClearedPair` (`SeamIntegralTransport`) to
   `SeamVolume.CylinderMarking`, proving that rational equality of the two fixed integral
   page-cylinder stacks produces a clearing integer `d > 0` such that localization away
   from `d`, specialization to any ring where `d` is a unit, and reduction modulo every prime
   `p ∉ d.primeFactors` (in particular every prime `p > d`) inherit the marked sheet-volume
   identity (X l.8121–8125).
3. **Conditional `DetectionInputs` and `FullDetectionPackage` assembly (`FramedCapDetectionInputs`,
   `FramedCapFullDetectionPackage`)**: feeds `FramedCapRealizationData` into
   `DetectionInputs.c10Markings` and `FullDetectionPackage`, deriving
   `DetectionSetup.localized_pair`, `DetectionSetup.toFin_torusClass`,
   `DetectionSetup.torus_detection`, `DetectionPageSewing.marked_pair`, and the conditional
   negation of Mathlib's 4-dimensional smooth Poincaré statement given those input structures.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4

open CategoryTheory
open scoped TensorProduct Manifold ContDiff Topology Simplicial

/-! ### Section 1: Geometric cap-lift and framed-slide realization (`FramedCapRealizationData`) -/

section GeometricCapRealization

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
  {S : VacuumSewing G K pin}

/-! #### Supported cap lifts (`CapLift.ofPolygonPairs` & `CapLift.exterior_empty`) -/

/-- The canonical cap-0 supported integral lift at multiplicity `j` on `S.eval`
(X l.8164–8169). -/
abbrev supportedCapLift (S : VacuumSewing G K pin) (j : ℕ) : CapLift S.eval j :=
  CapLift.ofPolygonPairs S.eval j

/-- The exterior cut `Y` misses cap 0, so the pulled-back collapse tube is empty and the integral
nullhomotopy is constant on `Y` for every multiplicity `j` (X l.8164–8169). -/
theorem supportedCapLift_exterior_empty (S : VacuumSewing G K pin) (j : ℕ) :
    (CutTangle.ofFilling (supportedCapLift S j).transverse
        (supportedCapLift S j).lift).lift.tube = ∅ ∧
      ∀ t x, (CutTangle.ofFilling (supportedCapLift S j).transverse
        (supportedCapLift S j).lift).lift.path (t, x) = S.eval.thom.zero :=
  CapLift.exterior_empty (supportedCapLift S j)

/-- On the four-cap exterior, the supported cap lift has empty collapse tube and constant lifted
path (X l.429–434, 8164–8169). -/
theorem supportedCapLift_off_capExterior (S : VacuumSewing G K pin) (j : ℕ)
    (x : (K.polygonPairs G.lasagna j).Exterior)
    (hx : x.val ∈ (⋃ i, (K.cap i).closedDisk)ᶜ) :
    x ∉ (supportedCapLift S j).lift.tube ∧
      ∀ t, (supportedCapLift S j).lift.path (t, x) = S.eval.thom.zero :=
  (supportedCapLift S j).off_on_capExterior x hx

/-- The negative-side restriction of `supportedCapLift S j` agrees with the exterior vacuum
cycle. -/
theorem supportedCapLift_markNeg_eq_emptyNeg (S : VacuumSewing G K pin) (j : ℕ) :
    HEq (S.eval.caps.markNeg
          (CutTangle.ofFilling (supportedCapLift S j).transverse (supportedCapLift S j).lift)
          ((K.polygonPairs G.lasagna j).restrictBank (supportedCapLift S j).transverse .neg)
          ((K.polygonPairs G.lasagna j).restrictBankLift (supportedCapLift S j).transverse
            S.eval.thom (supportedCapLift S j).lift .neg)
          (Filling.BankRestriction.restrict_matches (supportedCapLift S j).transverse
            (supportedCapLift S j).lift .neg))
      ((S.eval.capNeg.obj S.eval.face.vacObj).cls S.eval.emptyNeg S.eval.emptyNeg_closed) :=
  (supportedCapLift S j).markNeg_eq_emptyNeg

/-- The positive-side restriction of `supportedCapLift S j` agrees with the positive torus
cycle. -/
theorem supportedCapLift_markPos_eq_torusPos (S : VacuumSewing G K pin) (j : ℕ) :
    HEq (S.eval.caps.markPos
          (CutTangle.ofFilling (supportedCapLift S j).transverse (supportedCapLift S j).lift)
          ((K.polygonPairs G.lasagna j).restrictBank (supportedCapLift S j).transverse .pos)
          ((K.polygonPairs G.lasagna j).restrictBankLift (supportedCapLift S j).transverse
            S.eval.thom (supportedCapLift S j).lift .pos)
          (Filling.BankRestriction.restrict_matches (supportedCapLift S j).transverse
            (supportedCapLift S j).lift .pos))
      ((S.eval.capPos.obj S.eval.face.vacObj).cls (S.eval.torusPos (K.cap 0) (K.cap_pos 0) j)
        (S.eval.torusPos_closed (K.cap 0) (K.cap_pos 0) j)) :=
  (supportedCapLift S j).markPos_eq_torusPos

/-- The ordinary pairing of `supportedCapLift S j` equals the length-zero bar class of
`(torusPos, emptyNeg)` (X l.8164–8170, F l.275–280). -/
theorem supportedCapLift_pair_eq_barClass (S : VacuumSewing G K pin) (j : ℕ) :
    S.eval.caps.pair (K.polygonPairs G.lasagna j) (supportedCapLift S j).transverse
        (supportedCapLift S j).lift =
      DGCat.barClass S.eval.capPos S.eval.capNeg S.eval.face.vacObj
        (S.eval.torusPos (K.cap 0) (K.cap_pos 0) j) S.eval.emptyNeg
        (S.eval.torusPos_closed (K.cap 0) (K.cap_pos 0) j)
        S.eval.emptyNeg_closed S.eval.emptyNeg_deg :=
  (supportedCapLift S j).pair_eq_barClass

/-- The supported cap lift realizes `S.eval.torusClass (K.cap 0) j` (X l.8164–8169). -/
theorem supportedCapLift_pair_eq_torusClass (S : VacuumSewing G K pin) (j : ℕ) :
    S.eval.caps.pair (K.polygonPairs G.lasagna j) (supportedCapLift S j).transverse
        (supportedCapLift S j).lift =
      S.eval.torusClass (K.cap 0) j :=
  (supportedCapLift S j).pair_eq

/-- Bundled C8 / C10 / C11 geometric cap-lift, framed-slide, and horizontal cylinder-cut
realization inputs over `D : PolygonSectorData S` (X l.486–490, 6498–6523, 8096–8127, 8160–8173).

Assembles `SeamVolume.CylinderMarking D` and `SeamVolume.GeometricModules D` without supplying
either module sign, negative-sector projection vanishing, the page vacuum boundary, or the
cap-slide intertwining square as inputs. -/
structure FramedCapRealizationData (D : PolygonSectorData S) where
  /-- Horizontal disk cuts at the eight cores and eleven slots (X l.6498–6507, 8096–8106). -/
  cuts : SeamVolume.SheetCuts D.toPolygonData
  /-- Ordinary squared-trace values on the handle faces, cable ends, and slots. -/
  ordinary : SeamVolume.PolygonPlacement (cuts.sheets false)
  /-- Attachment of the horizontal cuts to the original page and its marked vacuum. -/
  page : SeamVolume.HorizontalPage cuts
  /-- The normalized seam volume at the marked object equals the localized sheet fraction. -/
  volumeEq : D.volumeClass D.ptf =
    SeamVolume.mulAt (M := D.toPolygonData) ordinary.inverse (cuts.sheets false).num
  /-- Framed collar transition joining cap 0 to the pushed-in exchanged A-end slot 0|3. -/
  collar : SeamVolume.CapSlide.Collar03 K
  /-- Exterior coefficient evaluation at both ends of the framed positive-side slide. -/
  pasting : SeamVolume.CapPasting (s := cuts.sheets true) collar
  /-- Pointed left and right cap module comparisons over the final localization. -/
  caps : FinalCapMaps D.toPolygonData
  /-- Empty cap normalization under the pointed right-module comparison. -/
  emptyCap : SeamVolume.capImage (cuts.sheets true) caps.right (S.polygonCap.cls 0) =
    D.toPolygonData.scal 1

namespace FramedCapRealizationData

variable {D : PolygonSectorData S}

/-- Construct `FramedCapRealizationData D` from an existing `SeamVolume.GeometricModules D`. -/
def ofGeometricModules (M : SeamVolume.GeometricModules D) : FramedCapRealizationData D where
  cuts := M.cylinders.cuts
  ordinary := M.cylinders.ordinary
  page := M.cylinders.page
  volumeEq := M.cylinders.volume_eq
  collar := M.collar
  pasting := M.pasting
  caps := M.caps
  emptyCap := M.empty

/-- Construct `FramedCapRealizationData D` with its framed collar overlap built from the four-cap
gluing via `SeamVolume.CapSlide.Collar03.ofAttachment` (X l.486–490, 701–712, 8164–8171). -/
def ofAttachment (cuts : SeamVolume.SheetCuts D.toPolygonData)
    (ordinary : SeamVolume.PolygonPlacement (cuts.sheets false))
    (page : SeamVolume.HorizontalPage cuts)
    (volumeEq : D.volumeClass D.ptf =
      SeamVolume.mulAt (M := D.toPolygonData) ordinary.inverse (cuts.sheets false).num)
    (block : SeamVolume.CapSlide.SlotBlock03 K)
    {W : Type} [TopologicalSpace W] [Nonempty W]
    (collars : Fin 4 → KnotBar.PolygonCap.Collar W)
    (place : C(KnotBar.PolygonCap.AttachedFour collars, K.X))
    (cap : ∀ p : SeamVolume.CapSlide.Tube,
      (K.cap 0).ι (p.1, SeamVolume.CapSlide.affine block.capMouth 1 (torusPairsDisk p.2)) =
        place (KnotBar.PolygonCap.includeCap collars 0
          (SeamVolume.CapSlide.mouthPoint block.capMouth block.cap_radius p)))
    (slot : ∀ p : SeamVolume.CapSlide.Tube,
      block.slot.ι (p.1, SeamVolume.CapSlide.affine block.slotMouth 1 (torusPairsDisk p.2)) =
        place (KnotBar.PolygonCap.includeExterior collars
          ((collars 0).chart.symm
            (SeamVolume.CapSlide.mouthPoint block.capMouth block.cap_radius p))))
    (pasting : SeamVolume.CapPasting (s := cuts.sheets true)
      (SeamVolume.CapSlide.Collar03.ofAttachment block collars place cap slot))
    (caps : FinalCapMaps D.toPolygonData)
    (emptyCap : SeamVolume.capImage (cuts.sheets true) caps.right (S.polygonCap.cls 0) =
      D.toPolygonData.scal 1) :
    FramedCapRealizationData D where
  cuts := cuts
  ordinary := ordinary
  page := page
  volumeEq := volumeEq
  collar := SeamVolume.CapSlide.Collar03.ofAttachment block collars place cap slot
  pasting := pasting
  caps := caps
  emptyCap := emptyCap

/-- Construct `FramedCapRealizationData D` with its framed collar overlap read separately in the
cap chart and exterior strip via `SeamVolume.CapSlide.Collar03.ofExteriorChart`
(X l.486–490, 701–712, 8164–8171). -/
def ofExteriorChart (cuts : SeamVolume.SheetCuts D.toPolygonData)
    (ordinary : SeamVolume.PolygonPlacement (cuts.sheets false))
    (page : SeamVolume.HorizontalPage cuts)
    (volumeEq : D.volumeClass D.ptf =
      SeamVolume.mulAt (M := D.toPolygonData) ordinary.inverse (cuts.sheets false).num)
    (block : SeamVolume.CapSlide.SlotBlock03 K)
    {W : Type} [TopologicalSpace W] [Nonempty W]
    (collars : Fin 4 → KnotBar.PolygonCap.Collar W)
    (place : KnotBar.PolygonCap.AttachedFour collars ≃ₜ K.X)
    (capChart : ∀ (q : SeamVolume.CapSlide.Tube) (hq : ‖q.2‖ < 2),
      (K.cap 0).ι q = place (KnotBar.PolygonCap.includeCap collars 0
        (SeamVolume.CapSlide.capCoordinate q hq)))
    (strip : SeamVolume.CapSlide.Tube → W)
    (inside : ∀ p, strip p ∈ (collars 0).chart.source)
    (coordinates : ∀ p, (collars 0).chart (strip p) =
      SeamVolume.CapSlide.mouthPoint block.capMouth block.cap_radius p)
    (placed : ∀ p, block.push ⟨SeamVolume.CapSlide.atSlot 1 (block.mouthParameter p),
      KnotBar.slotZeroThreeChart.map_target
        (SeamVolume.CapSlide.slotPolar_mem 1 (block.mouthParameter p))⟩ =
      place (KnotBar.PolygonCap.includeExterior collars (strip p)))
    (pasting : SeamVolume.CapPasting (s := cuts.sheets true)
      (SeamVolume.CapSlide.Collar03.ofExteriorChart block collars place capChart strip inside
        coordinates placed))
    (caps : FinalCapMaps D.toPolygonData)
    (emptyCap : SeamVolume.capImage (cuts.sheets true) caps.right (S.polygonCap.cls 0) =
      D.toPolygonData.scal 1) :
    FramedCapRealizationData D where
  cuts := cuts
  ordinary := ordinary
  page := page
  volumeEq := volumeEq
  collar := SeamVolume.CapSlide.Collar03.ofExteriorChart block collars place capChart strip inside
    coordinates placed
  pasting := pasting
  caps := caps
  emptyCap := emptyCap

variable (R : FramedCapRealizationData D)

/-- Assemble `SeamVolume.CylinderMarking D` from the horizontal cuts, ordinary placement, and
unlocalized page attachment. -/
def toCylinderMarking : SeamVolume.CylinderMarking D where
  cuts := R.cuts
  ordinary := R.ordinary
  page := R.page
  volume_eq := R.volumeEq

/-- Assemble `SeamVolume.GeometricModules D` directly from `R`. -/
def toGeometricModules : SeamVolume.GeometricModules D where
  cylinders := R.toCylinderMarking
  collar := R.collar
  pasting := R.pasting
  caps := R.caps
  empty := R.emptyCap

/-- Round-trip recovery of `SeamVolume.GeometricModules D` via `ofGeometricModules`. -/
theorem ofGeometricModules_toGeometricModules (M : SeamVolume.GeometricModules D) :
    (ofGeometricModules M).toGeometricModules = M :=
  rfl

/-- The signed movie sheets obtained from the horizontal disk cuts. -/
abbrev signedSheets : SeamVolume.Sheets D.toPolygonData :=
  R.cuts.sheets true

/-- The ordinary labelled ball sheets obtained from the same horizontal disk cuts. -/
abbrev ordinarySheets : SeamVolume.Sheets D.toPolygonData :=
  R.cuts.sheets false

/-- The assembled `SeamVolume.Placement` on both module sides. -/
abbrev placement : SeamVolume.Placement R.signedSheets :=
  R.toCylinderMarking.placement

/-- The assembled C10 `PolygonModule S` (X l.6498–6523, 8169–8173). -/
abbrev polygon : PolygonModule S :=
  R.toGeometricModules.polygon

/-- Attach the automatically derived page vacuum-sign boundary to any `PageEstimateData`. -/
def pageEstimate (P : PageEstimateData R.polygon) : PageEstimate R.polygon :=
  R.toGeometricModules.page P

/-- Assemble `FinalSewingComparison` from the same pointed cap maps (X l.8160–8173). -/
def finalComparison (P : PageEstimateData R.polygon) :
    FinalSewingComparison (R.pageEstimate P) :=
  R.toGeometricModules.finalComparison P

/-! #### Framed-slide geometry (`CapSlide.Collar03`: `radial`, `transported_germ`, `at_mouth`) -/

/-- The radial framed isotopy of the compressed cap-0 tube toward the attaching mouth
(X l.701–712, 8169–8171). -/
def capRadialPath :
    Path (SeamVolume.CapSlide.tube (K.cap 0))
      (SeamVolume.CapSlide.tube
        (SeamVolume.CapSlide.movingCap (K.cap 0) R.collar.capMouth 1)) :=
  SeamVolume.CapSlide.radial (K.cap 0) R.collar.capMouth

/-- Along the radial cap slide, the pulled-back signed normal germ stays identical to the original
germ at every time `s ∈ unitInterval` and every tube point `p` (X l.8164–8171). -/
theorem capRadial_transported_germ (s : unitInterval) (p : SeamVolume.CapSlide.Tube) :
    (torusSurface (R.capRadialPath s).val 1).f ((R.capRadialPath s).val p) =
      (torusSurface (SeamVolume.CapSlide.tube (K.cap 0)).val 1).f
        ((SeamVolume.CapSlide.tube (K.cap 0)).val p) :=
  SeamVolume.CapSlide.transported_germ (K.cap 0) R.collar.capMouth s p

/-- Along the return radial slot slide, the pulled-back signed normal germ stays identical to the
slot tube germ at every time `s ∈ unitInterval` and every tube point `p`. -/
theorem slotRadial_transported_germ (s : unitInterval) (p : SeamVolume.CapSlide.Tube) :
    (torusSurface (SeamVolume.CapSlide.radial R.collar.slot R.collar.slotMouth s).val 1).f
        ((SeamVolume.CapSlide.radial R.collar.slot R.collar.slotMouth s).val p) =
      (torusSurface (SeamVolume.CapSlide.tube R.collar.slot).val 1).f
        ((SeamVolume.CapSlide.tube R.collar.slot).val p) :=
  SeamVolume.CapSlide.transported_germ R.collar.slot R.collar.slotMouth s p

/-- The terminal normal disk of the cap slide lies strictly inside the physical attaching annulus
`1 < ‖·‖ < 2` (X l.665–666, 692–712). -/
theorem capMouth_in_annulus (z : E2) :
    1 < ‖SeamVolume.CapSlide.affine R.collar.capMouth 1 (torusPairsDisk z)‖ ∧
      ‖SeamVolume.CapSlide.affine R.collar.capMouth 1 (torusPairsDisk z)‖ < 2 :=
  SeamVolume.CapSlide.at_mouth R.collar.capMouth z R.collar.cap_radius

/-- The entire mouth disk at the end of the cap slide misses all four deleted closed caps
(X l.429–434, 701–712). -/
theorem capMouth_off_disks (p : SeamVolume.CapSlide.Tube) :
    (K.cap 0).ι (p.1, SeamVolume.CapSlide.affine R.collar.capMouth 1 (torusPairsDisk p.2)) ∉
      ⋃ j, (K.cap j).closedDisk :=
  SeamVolume.CapSlide.mouth_off_disks K R.collar.capMouth R.collar.cap_radius p

/-- The pushed-in slot tube lies strictly on the positive side of `K.cutY` (X l.8164–8171). -/
theorem collar_slot_pos (p : SeamVolume.CapSlide.Tube) :
    0 < K.cutY.f ((SeamVolume.CapSlide.tube R.collar.slot).val p) :=
  R.collar.slot_pos p

/-- The positive-side slide places cap 0 and the pushed-in slot 0|3 in the same jointly smooth
component (X l.8169–8171). -/
theorem collar_component_toSlot :
    Quot.mk SeamVolume.CapSlide.SmoothMotion
        (SeamVolume.CapSlide.positive K.cutY (K.cap 0) (fun _ => K.cap_pos 0 _)) =
      Quot.mk SeamVolume.CapSlide.SmoothMotion
        (SeamVolume.CapSlide.positive K.cutY R.collar.slot R.collar.slot_pos) :=
  SeamVolume.CapSlide.component_toSlot R.collar

/-- On the original cut face, the two sheet centers of slot 0|3 straddle the seam with the
prescribed signs (X l.8106–8113). -/
theorem collar_signed_banks (u : KnotBar.PolygonCap.Torus) :
    0 < R.collar.seam.g (R.collar.track 0 (u, !₂[1, 0])) ∧
      R.collar.seam.g (R.collar.track 0 (u, !₂[2, 0])) < 0 :=
  R.collar.signed_banks u

/-! #### Horizontal disk-cut expansions (`DiskCut`: `signed_eq_ordinary`, `chart_through`) -/

/-- Every horizontal core disk cut has equal signed-cylinder and ordinary-ball evaluations
(X l.6498–6519). -/
theorem core_cuts_signed_eq_ordinary (i : Fin 8) :
    ∀ d ∈ R.cuts.cores i, d.signed = d.ordinary :=
  fun d _ => d.signed_eq_ordinary

/-- Every horizontal slot disk cut has equal signed-cylinder and ordinary-ball evaluations
(X l.6498–6519). -/
theorem slot_cuts_signed_eq_ordinary (e : Fin 11) :
    ∀ d ∈ R.cuts.slots e, d.signed = d.ordinary :=
  fun d _ => d.signed_eq_ordinary

/-- The finite horizontal cut expansions for all eight cores and eleven slots agree between signed
and ordinary evaluation (X l.6498–6523, 8121–8123). -/
theorem signedSheets_eq_ordinarySheets : R.signedSheets = R.ordinarySheets :=
  R.cuts.signed_eq

open Annular.MeridionalCut in
/-- Exterior chart change on any core horizontal disk cut acts on homogeneous foam simplices by
its normalized signed cylinder action (F l.354–368, X l.6503–6507, 8121–8123). -/
theorem core_cuts_chart_coefficient (i : Fin 8) {W W' : TopCat.{0}} (u : W ⟶ W')
    {n : ℕ} {h q : ℤ} (s : (TopCat.toSSet.obj W) _⦋n⦌) :
    ∀ d ∈ R.cuts.cores i, ∀ (v : d.split.deg h q),
      (((placeFoamChains u d.action q).f n).f h).hom (foamSimplex s v) =
        foamSimplex ((TopCat.toSSet.map u).app _ s)
          ⟨d.action.f v.val, d.action.deg_le h q v.property⟩ :=
  fun d _ v => d.chart_coefficient u s v

open Annular.MeridionalCut in
/-- Exterior chart change on any slot horizontal disk cut acts on homogeneous foam simplices by
its normalized signed cylinder action. -/
theorem slot_cuts_chart_coefficient (e : Fin 11) {W W' : TopCat.{0}} (u : W ⟶ W')
    {n : ℕ} {h q : ℤ} (s : (TopCat.toSSet.obj W) _⦋n⦌) :
    ∀ d ∈ R.cuts.slots e, ∀ (v : d.split.deg h q),
      (((placeFoamChains u d.action q).f n).f h).hom (foamSimplex s v) =
        foamSimplex ((TopCat.toSSet.map u).app _ s)
          ⟨d.action.f v.val, d.action.deg_le h q v.property⟩ :=
  fun d _ v => d.chart_coefficient u s v

open Annular.MeridionalCut in
/-- Recutting any core horizontal disk cut through an intermediate moving aperture chart agrees
with the direct recut on every patch simplex (F l.354–368, X l.6503–6507, 8121–8123). -/
theorem core_cuts_chart_through (i : Fin 8) {P W : Type} [TopologicalSpace P] [CompactSpace P]
    [T2Space P] [TopologicalSpace W] [T2Space W] (T : ThomModel)
    (E F J : MovingCover P W) (q : ℤ) {n : ℕ} (s : (patchFamilies T E.track) _⦋n⦌) :
    ∀ d ∈ R.cuts.cores i,
      (patchFamilies T E.track).ιChainComplex s ≫ (E.chartAction T J d.action q).f n =
        d.action.quantumCochains q ≫ (patchFamilies T J.track).ιChainComplex
          ((F.chartIso T J).hom.app _ ((E.chartIso T F).hom.app _ s)) :=
  fun d _ => d.chart_through T E F J q s

open Annular.MeridionalCut in
/-- Recutting any slot horizontal disk cut through an intermediate moving aperture chart agrees
with the direct recut on every patch simplex. -/
theorem slot_cuts_chart_through (e : Fin 11) {P W : Type} [TopologicalSpace P] [CompactSpace P]
    [T2Space P] [TopologicalSpace W] [T2Space W] (T : ThomModel)
    (E F J : MovingCover P W) (q : ℤ) {n : ℕ} (s : (patchFamilies T E.track) _⦋n⦌) :
    ∀ d ∈ R.cuts.slots e,
      (patchFamilies T E.track).ιChainComplex s ≫ (E.chartAction T J d.action q).f n =
        d.action.quantumCochains q ≫ (patchFamilies T J.track).ιChainComplex
          ((F.chartIso T J).hom.app _ ((E.chartIso T F).hom.app _ s)) :=
  fun d _ => d.chart_through T E F J q s

/-- Base change carries both unlocalized face stacks to the localized numerator and denominator
sheet stacks (X l.8121–8127). -/
theorem page_map_stacks (b : Bool) :
    SeamVolume.endMap R.page.base R.page.point (R.cuts.faceStack b) =
      if b then R.signedSheets.num else R.signedSheets.den :=
  R.page.map_stacks b

/-- Before slot or jet localization, the numerator and denominator face stacks act identically on
the original empty filling (X l.8121–8125). -/
theorem page_raw_eq :
    SeamVolume.onEmpty (R.cuts.faceStack true) = SeamVolume.onEmpty (R.cuts.faceStack false) :=
  R.page.cut.raw_eq

/-! #### Automatic positive volume signs, negative-sector vanishing, `CapSlotMove`, cap powers -/

include R in
/-- Both module signs are automatically `+1`: the normalized seam volume fixes every polygon
scalar copy and the marked page vacuum (X l.6522–6523, 8126–8127). -/
theorem volume_sign (a : D.toPolygonData.Af) :
    SeamVolume.rightAct (M := D.toPolygonData) (D.toPolygonData.scal a) (D.volumeClass D.ptf) =
      D.toPolygonData.scal a ∧
    SeamVolume.leftAct (M := D.toPolygonData) (D.volumeClass D.ptf)
        (SeamVolume.vacuum D.toPolygonData) =
      SeamVolume.vacuum D.toPolygonData :=
  R.toCylinderMarking.sign a

include R in
/-- Automatic vanishing of both negative-sector projections of C10 and C11 (X l.8126–8127). -/
theorem negative_vanishing (a : D.toPolygonData.Af) :
    ((D.sectors.toRight false).app D.ptf).mapH (D.toPolygonData.scal a) = 0 ∧
      ((D.sectors.toLeft false).app D.ptf).mapH (SeamVolume.vacuum D.toPolygonData) = 0 :=
  R.toCylinderMarking.negative a

include R in
/-- Automatic existence of the page cycle primitive required by the C11 page constructor
(X l.8126–8127). -/
theorem page_boundary :
    ∃ v, (D.Kf.obj D.ptf).d v = D.Kf.actL D.ptf D.ptf (D.volume D.ptf) D.kOf - D.kOf :=
  R.toCylinderMarking.page_boundary

/-- Source operator slide identity `CapSlotMove` from the framed positive-side collar
(X l.486–490, 8169–8172). -/
theorem capSlotMove : SeamVolume.CapSlotMove R.signedSheets :=
  R.pasting.move

/-- Every cap power evaluates under the localized right-module comparison to the corresponding
power of `t 0` (`SeamVolume.cap_powers`, X l.8169–8173). -/
theorem capImage_powers (j : ℕ) :
    SeamVolume.capImage R.signedSheets R.caps.right (S.polygonCap.cls j) =
      D.toPolygonData.scal (D.toPolygonData.t 0 ^ j) :=
  SeamVolume.cap_powers R.placement R.caps.right R.capSlotMove R.emptyCap j

/-- Under the bar pushforward of the pointed cap maps, every torus class sews to `t 0 ^ j` paired
with the positive vacuum (`SeamVolume.sewn_cap_powers`, X l.8162–8173). -/
theorem sewn_cap_powers (j : ℕ) :
    (D.vacuumToFinal.pushBarTensor R.caps.right R.caps.left).mapH
        (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (DGCat.barPair D.Nf D.Kf D.ptf).mapH₂
        (D.toPolygonData.scal (D.toPolygonData.t 0 ^ j))
        (SeamVolume.vacuum D.toPolygonData) :=
  SeamVolume.sewn_cap_powers R.placement R.caps.right R.caps.left R.capSlotMove R.emptyCap
    R.toGeometricModules.page_empty j

include R in
/-- On the assembled `SeamVolume.GeometricModules D`, every torus class pushes forward under
`D.fin` to `t 0 ^ j` paired with the marked vacuum (`GeometricModules.cap_powers`,
X l.8162–8173). -/
theorem fin_cap_powers (j : ℕ) :
    D.fin.mapH (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (DGCat.barPair D.Nf D.Kf D.ptf).mapH₂
        (D.toPolygonData.scal (D.toPolygonData.t 0 ^ j))
        (SeamVolume.vacuum D.toPolygonData) :=
  R.toGeometricModules.cap_powers j

/-- The same cap-power calculation routed explicitly through
`SeamVolume.final_cap_powers_of_capMaps` (`Paper/Heart/FinalInputs.lean`, X l.8162–8173). -/
theorem final_cap_powers_via_capMaps (j : ℕ) :
    R.polygon.fin.mapH (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (DGCat.barPair R.polygon.Nf R.polygon.Kf R.polygon.ptf).mapH₂
        (R.polygon.toPolygonData.scal (R.polygon.toPolygonData.t 0 ^ j))
        (SeamVolume.vacuum R.polygon.toPolygonData) :=
  SeamVolume.final_cap_powers_of_capMaps (H := R.polygon) R.caps
    (SeamVolume.atHom_heq D.Nf.obj R.caps.point (R.caps.right.app S.pt))
    R.placement R.capSlotMove j

/-- Unified geometric cap-realization certificate assembling both volume signs, negative-sector
vanishing, the page boundary primitive, `CapSlotMove`, all cap powers, cap-lift exterior
emptiness, and framed-slide mouth disjointness from `R`. -/
theorem realization_certificate :
    (∀ a, SeamVolume.rightAct (M := D.toPolygonData) (D.toPolygonData.scal a)
        (D.volumeClass D.ptf) = D.toPolygonData.scal a ∧
      SeamVolume.leftAct (M := D.toPolygonData) (D.volumeClass D.ptf)
        (SeamVolume.vacuum D.toPolygonData) = SeamVolume.vacuum D.toPolygonData) ∧
    (∀ a, ((D.sectors.toRight false).app D.ptf).mapH (D.toPolygonData.scal a) = 0 ∧
      ((D.sectors.toLeft false).app D.ptf).mapH (SeamVolume.vacuum D.toPolygonData) = 0) ∧
    (∃ v, (D.Kf.obj D.ptf).d v = D.Kf.actL D.ptf D.ptf (D.volume D.ptf) D.kOf - D.kOf) ∧
    SeamVolume.CapSlotMove R.signedSheets ∧
    (∀ j, D.fin.mapH (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (DGCat.barPair D.Nf D.Kf D.ptf).mapH₂
        (D.toPolygonData.scal (D.toPolygonData.t 0 ^ j))
        (SeamVolume.vacuum D.toPolygonData)) ∧
    (∀ j, (CutTangle.ofFilling (supportedCapLift S j).transverse
        (supportedCapLift S j).lift).lift.tube = ∅ ∧
      ∀ t x, (CutTangle.ofFilling (supportedCapLift S j).transverse
        (supportedCapLift S j).lift).lift.path (t, x) = S.eval.thom.zero) ∧
    (∀ p : SeamVolume.CapSlide.Tube,
      (K.cap 0).ι (p.1, SeamVolume.CapSlide.affine R.collar.capMouth 1 (torusPairsDisk p.2)) ∉
        ⋃ j, (K.cap j).closedDisk) :=
  ⟨R.volume_sign, R.negative_vanishing, R.page_boundary, R.capSlotMove, R.fin_cap_powers,
    supportedCapLift_exterior_empty S, R.capMouth_off_disks⟩

end FramedCapRealizationData

end GeometricCapRealization

/-! ### Section 2: Integral cylinder good-reduction certificate (`IntegralCylinderReduction`) -/

section IntegralCylinderGoodReduction

/-- Additive group structure on the rationalization of integral page cohomology. -/
local instance rationalPageGroupAdd (A : Type) [AddCommGroup A] :
    AddCommGroup (SeamVolume.RationalPageGroup A) :=
  inferInstanceAs (AddCommGroup (LocalizedModule (nonZeroDivisors ℤ) A))

/-- Rational vector space structure on localized integral page cohomology. -/
local instance rationalPageGroupModule (A : Type) [AddCommGroup A] :
    Module ℚ (SeamVolume.RationalPageGroup A) :=
  LocalizedModule.moduleOfIsLocalization (S := nonZeroDivisors ℤ) (M := A) (T := ℚ)

/-- Rational equality of the two fixed integral page-cylinder stack actions on any
`SeamVolume.IntegralSheetData` produces an explicit clearing integer `d > 0` such that
localization away from `d`, specialization to any module where `d` is invertible, and reduction
modulo every prime `p ∉ d.primeFactors` inherit the equality (X l.8121–8125). -/
theorem good_reduction_of_integralSheetData_rational_eq (z : SeamVolume.IntegralSheetData)
    (hrat : SeamVolume.toRationalPage (z.pageData.value true) =
      SeamVolume.toRationalPage (z.pageData.value false)) :
    ∃ d : ℕ, 0 < d ∧
      d • (z.pageData.value true - z.pageData.value false) = 0 ∧
      (LocalizedModule.mkLinearMap (Submonoid.powers (d : ℤ))
          (z.page.obj z.pt).H (z.pageData.value true) =
        LocalizedModule.mkLinearMap (Submonoid.powers (d : ℤ))
          (z.page.obj z.pt).H (z.pageData.value false)) ∧
      (∀ (R W : Type) [CommRing R] [AddCommGroup W] [Module R W],
        IsUnit (d : R) → ∀ f : (z.page.obj z.pt).H →+ W,
          f (z.pageData.value true) = f (z.pageData.value false)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∉ d.primeFactors →
        ∀ (W : Type) [AddCommGroup W] [Module (ZMod p) W]
          (f : (z.page.obj z.pt).H →+ W),
          f (z.pageData.value true) = f (z.pageData.value false)) := by
  obtain ⟨c⟩ := SeamVolume.exists_cleared hrat
  exact ⟨c.denominator, c.positive, c.kills, c.away,
    fun R W _ _ _ hu f => c.specialize hu f,
    fun p _ hgood W _ _ f => c.reduce p hgood f⟩

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
  {S : VacuumSewing G K pin} {D : PolygonSectorData S}

/-- Integral good-reduction realization connecting `SeamVolume.IntegralSheetData` to a marked
characteristic-zero horizontal cylinder marking `g : SeamVolume.CylinderMarking D`
(X l.8121–8125).

Provides the integral sheet-stack comparison and scalar extension over `ℚ`, deriving rational
equality of the two fixed integral page-cylinder stacks, an explicit positive clearing integer `d`,
localization away from `d`, specialization whenever `d` is a unit, and good reduction modulo every
prime `p ∉ d.primeFactors`. -/
structure IntegralCylinderReduction (g : SeamVolume.CylinderMarking D) where
  /-- Integral eight-core and eleven-slot sheet data on the unlocalized horizontal face. -/
  sheets : SeamVolume.IntegralSheetData
  /-- Comparison map sending integral face endomorphisms into the characteristic-zero face. -/
  read : (sheets.face.Hom sheets.pt sheets.pt).H → SeamVolume.FaceEnd S
  /-- Preservation of the marked vacuum identity endomorphism. -/
  readId : read (sheets.face.cohomologyCategory.id sheets.pt) =
    S.eval.face.C.cohomologyCategory.id S.eval.face.vacObj
  /-- Preservation of endomorphism composition on the unlocalized face. -/
  readComp : ∀ x y,
    read (sheets.face.cohomologyCategory.compL sheets.pt sheets.pt sheets.pt x y) =
      S.eval.face.C.cohomologyCategory.compL _ _ _ (read x) (read y)
  /-- Each integral core sheet specializes to the signed horizontal core disk cut. -/
  coreRead : ∀ i, read (sheets.core i) = g.cuts.faceCore i
  /-- Each integral slot sheet specializes to the signed horizontal slot disk cut. -/
  slotRead : ∀ e, read (sheets.slot e) = g.cuts.faceSlot e
  /-- Scalar extension isomorphism from rationalized integral page cohomology to the
  characteristic-zero unlocalized page cohomology. -/
  scalarExt : (k ⊗[ℚ] SeamVolume.RationalPageGroup (sheets.page.obj sheets.pt).H) ≃ₗ[k]
    (S.eval.capNeg.obj S.eval.face.vacObj).H
  /-- Compatibility of scalar extension with the left action of face endomorphisms on the
  unlocalized empty filling. -/
  actionEq : ∀ a,
    scalarExt (1 ⊗ₜ[ℚ] SeamVolume.toRationalPage
      ((sheets.page.act sheets.pt sheets.pt).mapH₂ a sheets.empty)) =
      SeamVolume.onEmpty (read a)

namespace IntegralCylinderReduction

variable {g : SeamVolume.CylinderMarking D} (r : IntegralCylinderReduction g)

/-- Assemble the `SeamVolume.IntegralPage g.page.cut` marking from individual sheet comparisons
and scalar extension (`SeamVolume.IntegralPage.ofSheetScalarExtension`, X l.8121–8125). -/
def toIntegralPage : SeamVolume.IntegralPage g.page.cut :=
  SeamVolume.IntegralPage.ofSheetScalarExtension g.page r.sheets r.read r.readId r.readComp
    r.coreRead r.slotRead r.scalarExt r.actionEq

/-- The integral numerator page-cylinder stack acting on the integral empty filling. -/
def numValue : (r.sheets.page.obj r.sheets.pt).H :=
  r.sheets.pageData.value true

/-- The integral denominator page-cylinder stack acting on the integral empty filling. -/
def denValue : (r.sheets.page.obj r.sheets.pt).H :=
  r.sheets.pageData.value false

/-- Evaluating the integral sheet words recovers both unlocalized characteristic-zero face
stacks. -/
theorem stack_read (b : Bool) :
    r.read (r.sheets.pageData.raw b) = g.cuts.faceStack b :=
  SeamVolume.map_sheetWord r.read r.readId r.readComp r.sheets.core r.sheets.slot
    g.cuts.faceCore g.cuts.faceSlot r.coreRead r.slotRead b

/-- The two characteristic-zero unlocalized face stacks act identically on the empty filling
(X l.8121–8125). -/
theorem raw_stack_eq :
    SeamVolume.onEmpty (g.cuts.faceStack true) = SeamVolume.onEmpty (g.cuts.faceStack false) :=
  g.page.cut.raw_eq

/-- Rational equality of the two fixed integral page-cylinder stack actions on the original page
(X l.8121–8125). -/
theorem rational_eq :
    SeamVolume.toRationalPage r.numValue = SeamVolume.toRationalPage r.denValue :=
  r.toIntegralPage.faithful
    ((r.toIntegralPage.marked true).trans
      (g.page.cut.raw_eq.trans (r.toIntegralPage.marked false).symm))

/-- Nonemptiness of an integer clearing the difference of the two integral page-cylinder stacks
(`SeamVolume.IntegralPage.good_reduction`, X l.8121–8125). -/
theorem exists_clearedPair :
    Nonempty (SeamVolume.ClearedPair r.numValue r.denValue) :=
  r.toIntegralPage.good_reduction

/-- Chosen `SeamVolume.ClearedPair` annihilating `r.numValue - r.denValue` (X l.8121–8125). -/
def clearedPair : SeamVolume.ClearedPair r.numValue r.denValue :=
  Classical.choice r.exists_clearedPair

/-- Explicit positive clearing integer `d > 0` for the two fixed integral page-cylinder stacks. -/
def clearingInt : ℕ :=
  r.clearedPair.denominator

/-- Positivity of the clearing integer `d > 0`. -/
theorem clearingInt_pos : 0 < r.clearingInt :=
  r.clearedPair.positive

/-- The clearing integer annihilates the integral difference `r.numValue - r.denValue`. -/
theorem clearingInt_kills : r.clearingInt • (r.numValue - r.denValue) = 0 :=
  r.clearedPair.kills

/-- Localization away from `r.clearingInt` identifies the two integral page-cylinder stacks
(`ClearedPair.away`, X l.8121–8124). -/
theorem localized_away :
    LocalizedModule.mkLinearMap (Submonoid.powers (r.clearingInt : ℤ))
        (r.sheets.page.obj r.sheets.pt).H r.numValue =
      LocalizedModule.mkLinearMap (Submonoid.powers (r.clearingInt : ℤ))
        (r.sheets.page.obj r.sheets.pt).H r.denValue :=
  r.clearedPair.away

/-- Any additive specialization into a module where `r.clearingInt` is invertible inherits the
sheet-volume identity (`ClearedPair.specialize`, X l.8123–8125). -/
theorem specialize {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (hu : IsUnit (r.clearingInt : R)) (f : (r.sheets.page.obj r.sheets.pt).H →+ W) :
    f r.numValue = f r.denValue :=
  r.clearedPair.specialize hu f

/-- Reduction modulo any prime `p ∉ r.clearingInt.primeFactors` inherits the marked sheet-volume
identity (`ClearedPair.reduce`, X l.8123–8125). -/
theorem reduce_mod_prime (p : ℕ) [Fact p.Prime] (hgood : p ∉ r.clearingInt.primeFactors)
    {W : Type} [AddCommGroup W] [Module (ZMod p) W]
    (f : (r.sheets.page.obj r.sheets.pt).H →+ W) :
    f r.numValue = f r.denValue :=
  r.clearedPair.reduce p hgood f

/-- Every prime `p > r.clearingInt` is automatically a good prime whose mod-`p` reduction inherits
the sheet-volume identity (X l.8123–8125). -/
theorem reduce_mod_large_prime (p : ℕ) [Fact p.Prime] (hlarge : r.clearingInt < p)
    {W : Type} [AddCommGroup W] [Module (ZMod p) W]
    (f : (r.sheets.page.obj r.sheets.pt).H →+ W) :
    f r.numValue = f r.denValue := by
  refine r.reduce_mod_prime p ?_ f
  intro hmem
  have hdvd : p ∣ r.clearingInt := (Nat.mem_primeFactors.mp hmem).2.1
  exact hlarge.not_ge (Nat.le_of_dvd r.clearingInt_pos hdvd)

/-- **Master integral good-reduction and sheet-volume certificate** (X l.8121–8127): exhibits an
explicit clearing integer `d > 0` such that localization away from `d`, specialization whenever
`d` is invertible, and reduction modulo every prime `p ∉ d.primeFactors` inherit the marked
integral stack identity, simultaneously with the characteristic-zero marked sheet-volume identity
(`page_raw`, positive `sign`, vanishing `negative`, and `page_boundary`) on `g`. -/
theorem good_reduction_certificate :
    ∃ d : ℕ, 0 < d ∧
      d • (r.numValue - r.denValue) = 0 ∧
      (LocalizedModule.mkLinearMap (Submonoid.powers (d : ℤ))
          (r.sheets.page.obj r.sheets.pt).H r.numValue =
        LocalizedModule.mkLinearMap (Submonoid.powers (d : ℤ))
          (r.sheets.page.obj r.sheets.pt).H r.denValue) ∧
      (∀ (R W : Type) [CommRing R] [AddCommGroup W] [Module R W],
        IsUnit (d : R) → ∀ f : (r.sheets.page.obj r.sheets.pt).H →+ W,
          f r.numValue = f r.denValue) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∉ d.primeFactors →
        ∀ (W : Type) [AddCommGroup W] [Module (ZMod p) W]
          (f : (r.sheets.page.obj r.sheets.pt).H →+ W),
          f r.numValue = f r.denValue) ∧
      SeamVolume.leftAct (M := D.toPolygonData) (g.cuts.sheets true).num
          (SeamVolume.vacuum D.toPolygonData) =
        SeamVolume.leftAct (M := D.toPolygonData) (g.cuts.sheets true).den
          (SeamVolume.vacuum D.toPolygonData) ∧
      (∀ a, SeamVolume.rightAct (M := D.toPolygonData) (D.toPolygonData.scal a)
          (D.volumeClass D.ptf) = D.toPolygonData.scal a ∧
        SeamVolume.leftAct (M := D.toPolygonData) (D.volumeClass D.ptf)
          (SeamVolume.vacuum D.toPolygonData) = SeamVolume.vacuum D.toPolygonData) ∧
      (∀ a, ((D.sectors.toRight false).app D.ptf).mapH (D.toPolygonData.scal a) = 0 ∧
        ((D.sectors.toLeft false).app D.ptf).mapH (SeamVolume.vacuum D.toPolygonData) = 0) ∧
      (∃ v, (D.Kf.obj D.ptf).d v = D.Kf.actL D.ptf D.ptf (D.volume D.ptf) D.kOf - D.kOf) :=
  ⟨r.clearingInt, r.clearingInt_pos, r.clearingInt_kills, r.localized_away,
    fun _ _ _ _ _ hu f => r.specialize hu f,
    fun p _ hgood _ _ _ f => r.reduce_mod_prime p hgood f,
    g.placement.page_raw, g.sign, g.negative, g.page_boundary⟩

end IntegralCylinderReduction

/-- Integral good-reduction certificate attached directly to a `FramedCapRealizationData D`. -/
abbrev FramedCapRealizationData.IntegralReduction (R : FramedCapRealizationData D) :=
  IntegralCylinderReduction R.toCylinderMarking

/-- Extract the explicit clearing integer `d > 0`, localization away from `d`, good-prime mod-`p`
reduction, and marked sheet-volume identities directly from `R : FramedCapRealizationData D` and
`r : R.IntegralReduction`. -/
theorem FramedCapRealizationData.integral_good_reduction (R : FramedCapRealizationData D)
    (r : R.IntegralReduction) :
    ∃ d : ℕ, 0 < d ∧
      d • (r.numValue - r.denValue) = 0 ∧
      (LocalizedModule.mkLinearMap (Submonoid.powers (d : ℤ))
          (r.sheets.page.obj r.sheets.pt).H r.numValue =
        LocalizedModule.mkLinearMap (Submonoid.powers (d : ℤ))
          (r.sheets.page.obj r.sheets.pt).H r.denValue) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∉ d.primeFactors →
        ∀ (W : Type) [AddCommGroup W] [Module (ZMod p) W]
          (f : (r.sheets.page.obj r.sheets.pt).H →+ W),
          f r.numValue = f r.denValue) :=
  ⟨r.clearingInt, r.clearingInt_pos, r.clearingInt_kills, r.localized_away,
    fun p _ hgood _ _ _ f => r.reduce_mod_prime p hgood f⟩

end IntegralCylinderGoodReduction

/-! ### Section 3: `FramedCapRealizationData` in `DetectionInputs` and `FullDetectionPackage` -/

section DetectionAndFullBridgeWiring

/-- Detection construction inputs on `G : DerivedGluingTheory ℂ` with `DetectionInputs.c10Markings`
supplied directly by `FramedCapRealizationData` (C8 / C10 / C11). -/
structure FramedCapDetectionInputs (G : DerivedGluingTheory ℂ) where
  /-- C6: the knot-bar sphere and its based exterior marking (X l.815–963). -/
  c6 : DetectionManifold
  /-- C7: the matched pin and based page loops on these bars (X l.1330–1468, 1998–2004). -/
  c7 : DetectionPin (k := ℂ) c6
  /-- C8: ordinary comparison, vacuum sewing, and three-page refinement (X l.1991–2028). -/
  c8 : DetectionVacuum G c6 c7
  /-- C9: the meridional annular theory (X l.1752–1760). -/
  c9 : AnnularTheory ℂ
  /-- C9: comparison with the meridional trace of `G.gl2` (X l.1752–1760). -/
  c9Comparison : AnnularComparison G.gl2 c9
  /-- C10: the polygon sector data (X l.6498–6523). -/
  c10Sector : PolygonSectorData c8.sewing
  /-- C10 uses the chosen C9 annular theory. -/
  c10Annular : c10Sector.annular = c9
  /-- C10 uses the same C9 annular comparison. -/
  c10Comparison : (c10Annular ▸ c10Sector.annularTie) = c9Comparison
  /-- C10: geometric cap-lift, framed-slide, and horizontal cylinder-cut realization inputs. -/
  c10CapRealization : FramedCapRealizationData c10Sector
  /-- C11: page estimates prior to the vacuum-sign boundary (X l.6741–7632). -/
  c11Estimates : PageEstimateData c10CapRealization.polygon

namespace FramedCapDetectionInputs

variable {G : DerivedGluingTheory ℂ} (inp : FramedCapDetectionInputs G)

/-- Feed `inp.c10CapRealization.toGeometricModules` directly into `DetectionInputs.c10Markings`. -/
def toDetectionInputs : DetectionInputs G where
  c6 := inp.c6
  c7 := inp.c7
  c8 := inp.c8
  c9 := inp.c9
  c9Comparison := inp.c9Comparison
  c10Sector := inp.c10Sector
  c10Annular := inp.c10Annular
  c10Comparison := inp.c10Comparison
  c10Markings := inp.c10CapRealization.toGeometricModules
  c11Estimates := inp.c11Estimates

/-- Assemble `DetectionSetup G` directly from `FramedCapDetectionInputs G`. -/
def toSetup : DetectionSetup G :=
  inp.toDetectionInputs.toSetup

/-- Definitional identification of `c10Markings` in `inp.toDetectionInputs`. -/
theorem toDetectionInputs_c10Markings :
    inp.toDetectionInputs.c10Markings = inp.c10CapRealization.toGeometricModules :=
  rfl

/-- Definitional identification of `inp.toSetup.polygon` with `inp.c10CapRealization.polygon`. -/
theorem toSetup_polygon : inp.toSetup.polygon = inp.c10CapRealization.polygon :=
  rfl

/-- C8: the localized three-page bar carries every supported cap lift to the marked width-zero
torus class (`DetectionPageSewing.marked_pair`, X l.8164–8169). -/
theorem pageSewing_marked_pair (j : ℕ) :
    ((inp.toSetup.pageSewing.loc.pushBarTensor inp.toSetup.pageSewing.posMap
        inp.toSetup.pageSewing.negMap).comp inp.toSetup.pageSewing.refineCut).mapH
      (inp.toSetup.sewing.eval.caps.pair _ (inp.toSetup.lifts j).transverse
        (inp.toSetup.lifts j).lift) =
      inp.toSetup.sewing.zeroIncl.mapH (inp.toSetup.sewing.torusZero j) :=
  inp.toSetup.pageSewing.marked_pair j

/-- **Node G.1 (`DetectionSetup.toFin_torusClass`)**: `c_j` and `t 0 ^ j` share the same image
in `H W^fin` (X l.8160–8173). -/
theorem toFin_torusClass (j : ℕ) :
    inp.toSetup.toFin (inp.toSetup.torusClass j) =
      inp.toSetup.polygon.scalFin (inp.toSetup.polygon.t 0 ^ j) :=
  inp.toSetup.toFin_torusClass j

/-- **Localized supported cap pairing (`DetectionSetup.localized_pair`)**: following the supported
cap lift through both pointed cap module maps yields `scalFin (t 0 ^ j)` (X l.8160–8173). -/
theorem localized_pair (j : ℕ) :
    (inp.toSetup.polygon.vacuumToFinal.pushBarTensor inp.toSetup.finalComparison.right
        inp.toSetup.finalComparison.left).mapH
      (inp.toSetup.sewing.toClv (inp.toSetup.sewing.eval.caps.pair _
        (inp.toSetup.lifts j).transverse (inp.toSetup.lifts j).lift)) =
      inp.toSetup.polygon.scalFin (inp.toSetup.polygon.t 0 ^ j) :=
  inp.toSetup.localized_pair j

/-- **Theorem X:1.2 (`DetectionSetup.torus_detection`)**: linear independence of the torus
classes `c_j` over `ℂ`. -/
theorem torus_detection : LinearIndependent ℂ inp.toSetup.torusClass :=
  inp.toSetup.torus_detection

/-- **Theorem X:1.1(1)** over `ℂ` from `FramedCapDetectionInputs`. -/
theorem torusPairs_linearIndependent :
    LinearIndependent ℂ
      (G.lasagna.torusPairs inp.toSetup.sphere.X inp.toSetup.sphere.o
        (inp.toSetup.sphere.cap 0)) :=
  inp.toSetup.torusPairs_linearIndependent

/-- **Theorem X:1.1(1)** rational descent over `ℚ` from `FramedCapDetectionInputs`. -/
theorem rational_torusPairs_linearIndependent :
    LinearIndependent ℚ
      (inp.toSetup.ordinary.rational.torusPairs inp.toSetup.sphere.X inp.toSetup.sphere.o
        (inp.toSetup.sphere.cap 0)) :=
  inp.toSetup.rational_torusPairs_linearIndependent

/-- **Theorem X:1.1(2)**: `inp.toSetup.sphere.X` is not diffeomorphic to `standardS4`. -/
theorem isEmpty_diffeo : IsEmpty (inp.toSetup.sphere.X.Diffeo standardS4) :=
  inp.toSetup.isEmpty_diffeo

include inp in
/-- Conditional negation of Mathlib's 4-dimensional smooth Poincaré statement given
`inp : FramedCapDetectionInputs G`. Does not construct an inhabitant of
`FramedCapDetectionInputs G`. -/
theorem smooth_poincare_dimension_four_false :
    ¬ ∀ (M : Type) [TopologicalSpace M] [T2Space M],
      ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4 := by
  intro H
  obtain ⟨e⟩ := inp.toSetup.sphere.homotopyEquiv_sphere
  exact inp.isEmpty_diffeo.false
    (H inp.toSetup.sphere.X.carrier inp.toSetup.sphere.X.charted
      inp.toSetup.sphere.X.smooth e).some

end FramedCapDetectionInputs

/-- Feed `FramedCapRealizationData` directly into `FullDetectionPackage` without requiring an
integral reduction witness. -/
def FullDetectionPackage.ofFramedCapRealization
    (c3 : C3GluingSource ℂ)
    (c6 : EulerCoveredDetectionManifold)
    (c7 : SatellitePinData ℂ c6.toDetectionManifold)
    (c8 : DetectionVacuum c3.toDerivedGluingTheory c6.toDetectionManifold c7.toDetectionPin)
    (c8WidthReg : WidthRegularizationWitness c8.sewing)
    (c9 : AnnularHeartPackage.{u, v} ℂ)
    (c9Disk : c9.disk = c3.toDerivedGluingTheory)
    (c9Vanish : c9.VanishingWitness)
    (c10 : CleavedPolygonPackage c8.sewing)
    (c10Annular : c10.annular = c9.toAnnularTheory c9Vanish)
    (c10Comparison : (c10Annular ▸ c10.annularTie) =
      (congrArg DerivedGluingTheory.gl2 c9Disk ▸ c9.toAnnularComparison c9Vanish))
    (c10SectorData : CleavedSectorData c10)
    (c10CapRealization : FramedCapRealizationData c10SectorData.toPolygonSectorData)
    (c11CubeEstimates : CubePageEstimateData c10CapRealization.polygon) :
    FullDetectionPackage.{u, v} where
  c3 := c3
  c6 := c6
  c7 := c7
  c8 := c8
  c8WidthReg := c8WidthReg
  c9 := c9
  c9Disk := c9Disk
  c9Vanish := c9Vanish
  c10 := c10
  c10Annular := c10Annular
  c10Comparison := c10Comparison
  c10SectorData := c10SectorData
  c10Markings := c10CapRealization.toGeometricModules
  c11CubeEstimates := c11CubeEstimates

/-- Combined conditional detection input structure replacing `FullDetectionPackage.c10Markings`
with `FramedCapRealizationData` and attaching an `IntegralCylinderReduction` good-reduction
witness (C3, C4/C8, C6, C7, C9, C10, C11). -/
structure FramedCapFullDetectionPackage.{u, v} where
  /-- C3: geometric split-movie or arc-disk gluing source assembling `DerivedGluingTheory ℂ`. -/
  c3 : C3GluingSource ℂ
  /-- C6: Euler-covered knot-bar four-manifold and based exterior marking. -/
  c6 : EulerCoveredDetectionManifold
  /-- C7: affine-rigid satellite pin and placed-bar narrow Heegaard markings on `c6`. -/
  c7 : SatellitePinData ℂ c6.toDetectionManifold
  /-- C8: ordinary comparison, vacuum sewing, and three-page refinement on `c3`, `c6`, `c7`. -/
  c8 : DetectionVacuum c3.toDerivedGluingTheory c6.toDetectionManifold c7.toDetectionPin
  /-- C4/C8: width-regularization witness independently discharging Theorem 5.A. -/
  c8WidthReg : WidthRegularizationWitness c8.sewing
  /-- C9: unified annular heart, Proposition 7.2, cocenter trace, and wire-jet package. -/
  c9 : AnnularHeartPackage.{u, v} ℂ
  /-- Identification of C9's disk theory with C3's assembled `DerivedGluingTheory ℂ`. -/
  c9Disk : c9.disk = c3.toDerivedGluingTheory
  /-- Degree-two character-lift vanishing witness discharging Theorem 7.1 invariants. -/
  c9Vanish : c9.VanishingWitness
  /-- C10: cleaved polygon Koszul assembly package on `c8.sewing`. -/
  c10 : CleavedPolygonPackage c8.sewing
  /-- C10 uses the C9-assembled `AnnularTheory ℂ`. -/
  c10Annular : c10.annular = c9.toAnnularTheory c9Vanish
  /-- C10 uses the C9-assembled `AnnularComparison`. -/
  c10Comparison : (c10Annular ▸ c10.annularTie) =
    (congrArg DerivedGluingTheory.gl2 c9Disk ▸ c9.toAnnularComparison c9Vanish)
  /-- C10: sector splitting and normalized seam-volume data extending `c10`. -/
  c10SectorData : CleavedSectorData c10
  /-- C8 / C10 / C11: geometric cap-lift, framed-slide, and horizontal cylinder-cut realization
  assembling `SeamVolume.GeometricModules`. -/
  c10CapRealization : FramedCapRealizationData c10SectorData.toPolygonSectorData
  /-- C10: integral cylinder good-reduction witness over `ℤ` (X l.8121–8125). -/
  c10IntegralReduction : c10CapRealization.IntegralReduction
  /-- C11: surgery-cube page estimates, cell resolutions, and marked localization. -/
  c11CubeEstimates : CubePageEstimateData c10CapRealization.polygon

namespace FramedCapFullDetectionPackage

variable (P : FramedCapFullDetectionPackage.{u, v})

/-- Assemble `FullDetectionPackage.{u, v}` directly from `P`. -/
def toFullDetectionPackage : FullDetectionPackage.{u, v} :=
  FullDetectionPackage.ofFramedCapRealization P.c3 P.c6 P.c7 P.c8 P.c8WidthReg P.c9 P.c9Disk
    P.c9Vanish P.c10 P.c10Annular P.c10Comparison P.c10SectorData P.c10CapRealization
    P.c11CubeEstimates

/-- Assemble `FramedCapDetectionInputs` from `P`. -/
def toFramedCapDetectionInputs :
    FramedCapDetectionInputs P.c3.toDerivedGluingTheory where
  c6 := P.c6.toDetectionManifold
  c7 := P.c7.toDetectionPin
  c8 := P.c8
  c9 := P.c9.toAnnularTheory P.c9Vanish
  c9Comparison := congrArg DerivedGluingTheory.gl2 P.c9Disk ▸ P.c9.toAnnularComparison P.c9Vanish
  c10Sector := P.c10SectorData.toPolygonSectorData
  c10Annular := P.c10Annular
  c10Comparison := P.c10Comparison
  c10CapRealization := P.c10CapRealization
  c11Estimates := P.c11CubeEstimates.toPageEstimateData

/-- Assemble `DetectionInputs` directly from `P`. -/
def toDetectionInputs : DetectionInputs P.c3.toDerivedGluingTheory :=
  P.toFullDetectionPackage.toDetectionInputs

/-- Assemble `DetectionSetup` directly from `P`. -/
def toSetup : DetectionSetup P.c3.toDerivedGluingTheory :=
  P.toFullDetectionPackage.toSetup

/-- Definitional identification of `P.toDetectionInputs` via `toFramedCapDetectionInputs` and
`toFullDetectionPackage`. -/
theorem toDetectionInputs_eq :
    P.toDetectionInputs = P.toFramedCapDetectionInputs.toDetectionInputs :=
  rfl

/-- Definitional identification of `P.toSetup` via `toFramedCapDetectionInputs` and
`toFullDetectionPackage`. -/
theorem toSetup_eq : P.toSetup = P.toFramedCapDetectionInputs.toSetup :=
  rfl

/-- **Node G.1 (`DetectionSetup.toFin_torusClass`)** on `P.toSetup`. -/
theorem toFin_torusClass (j : ℕ) :
    P.toSetup.toFin (P.toSetup.torusClass j) =
      P.toSetup.polygon.scalFin (P.toSetup.polygon.t 0 ^ j) :=
  P.toSetup.toFin_torusClass j

/-- **Localized supported cap pairing (`DetectionSetup.localized_pair`)** on `P.toSetup`. -/
theorem localized_pair (j : ℕ) :
    (P.toSetup.polygon.vacuumToFinal.pushBarTensor P.toSetup.finalComparison.right
        P.toSetup.finalComparison.left).mapH
      (P.toSetup.sewing.toClv (P.toSetup.sewing.eval.caps.pair _
        (P.toSetup.lifts j).transverse (P.toSetup.lifts j).lift)) =
      P.toSetup.polygon.scalFin (P.toSetup.polygon.t 0 ^ j) :=
  P.toSetup.localized_pair j

/-- **Theorem X:1.2 (`DetectionSetup.torus_detection`)** on `P.toSetup`. -/
theorem torus_detection : LinearIndependent ℂ P.toSetup.torusClass :=
  P.toFullDetectionPackage.torus_detection

/-- Explicit integral good-reduction clearing integer `d > 0` for `P` (X l.8121–8125). -/
def clearingInt : ℕ :=
  P.c10IntegralReduction.clearingInt

/-- **Integral cylinder good-reduction certificate** on `P` (X l.8121–8125). -/
theorem integral_good_reduction :
    0 < P.clearingInt ∧
      P.clearingInt • (P.c10IntegralReduction.numValue - P.c10IntegralReduction.denValue) = 0 ∧
      (LocalizedModule.mkLinearMap (Submonoid.powers (P.clearingInt : ℤ))
          (P.c10IntegralReduction.sheets.page.obj P.c10IntegralReduction.sheets.pt).H
          P.c10IntegralReduction.numValue =
        LocalizedModule.mkLinearMap (Submonoid.powers (P.clearingInt : ℤ))
          (P.c10IntegralReduction.sheets.page.obj P.c10IntegralReduction.sheets.pt).H
          P.c10IntegralReduction.denValue) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∉ P.clearingInt.primeFactors →
        ∀ (W : Type) [AddCommGroup W] [Module (ZMod p) W]
          (f : (P.c10IntegralReduction.sheets.page.obj P.c10IntegralReduction.sheets.pt).H →+ W),
          f P.c10IntegralReduction.numValue = f P.c10IntegralReduction.denValue) :=
  ⟨P.c10IntegralReduction.clearingInt_pos, P.c10IntegralReduction.clearingInt_kills,
    P.c10IntegralReduction.localized_away,
    fun p _ hgood _ _ _ f => P.c10IntegralReduction.reduce_mod_prime p hgood f⟩

include P in
/-- **Unified geometric cap-lift, framed-slide, integral good-reduction, and exotic `S⁴` detection
theorem** from `FramedCapFullDetectionPackage`, certifying simultaneously:

* cap-lift exterior emptiness (`CapLift.exterior_empty`);
* framed-slide mouth disjointness (`CapSlide.mouth_off_disks`) and `CapSlotMove`;
* both positive volume signs, negative-sector vanishing, and page cycle primitive;
* integral good-reduction clearing integer `d > 0` with localization away from `d` and reduction
  modulo every good prime `p ∉ d.primeFactors` (X l.8121–8125);
* `DetectionSetup.localized_pair`, `DetectionSetup.toFin_torusClass`,
  `DetectionSetup.torus_detection`, and `DetectionPageSewing.marked_pair`;
* `Theorem X:1.1(1)` over `ℂ` and `ℚ`, homotopy equivalence `X ≃ₕ S⁴`, and `Theorem X:1.1(2)`
  (`IsEmpty (X.Diffeo standardS4)`). -/
theorem exists_geometric_cap_exotic_s4 :
    ∃ (G : DerivedGluingTheory ℂ) (D : DetectionSetup G),
      (∀ j, (CutTangle.ofFilling (D.lifts j).transverse (D.lifts j).lift).lift.tube = ∅ ∧
        ∀ t x, (CutTangle.ofFilling (D.lifts j).transverse (D.lifts j).lift).lift.path (t, x) =
          D.sewing.eval.thom.zero) ∧
      (∀ j, ((D.pageSewing.loc.pushBarTensor D.pageSewing.posMap
          D.pageSewing.negMap).comp D.pageSewing.refineCut).mapH
        (D.sewing.eval.caps.pair _ (D.lifts j).transverse (D.lifts j).lift) =
          D.sewing.zeroIncl.mapH (D.sewing.torusZero j)) ∧
      (∀ j, (D.polygon.vacuumToFinal.pushBarTensor D.finalComparison.right
          D.finalComparison.left).mapH
        (D.sewing.toClv (D.sewing.eval.caps.pair _ (D.lifts j).transverse (D.lifts j).lift)) =
          D.polygon.scalFin (D.polygon.t 0 ^ j)) ∧
      (∀ j, D.toFin (D.torusClass j) = D.polygon.scalFin (D.polygon.t 0 ^ j)) ∧
      LinearIndependent ℂ D.torusClass ∧
      LinearIndependent ℂ (G.lasagna.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0)) ∧
      LinearIndependent ℚ
        (D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv D.sphere.X S4) ∧
      IsEmpty (D.sphere.X.Diffeo standardS4) :=
  ⟨P.c3.toDerivedGluingTheory, P.toSetup,
    supportedCapLift_exterior_empty P.c8.sewing,
    P.toFramedCapDetectionInputs.pageSewing_marked_pair,
    P.localized_pair,
    P.toFin_torusClass,
    P.torus_detection,
    P.toFullDetectionPackage.torusPairs_linearIndependent,
    P.toFullDetectionPackage.rational_torusPairs_linearIndependent,
    P.toFullDetectionPackage.homotopyEquiv_sphere,
    P.toFullDetectionPackage.isEmpty_diffeo⟩

end FramedCapFullDetectionPackage

/-- Conditional negation of Mathlib's 4-dimensional smooth Poincaré statement
(`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere`), given
`P : FramedCapFullDetectionPackage`. Does not construct an inhabitant of
`FramedCapFullDetectionPackage`. -/
theorem smooth_poincare_dimension_four_false_of_framedCapFullPackage
    (P : FramedCapFullDetectionPackage.{u, v}) :
    ¬ ∀ (M : Type) [TopologicalSpace M] [T2Space M],
      ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4 :=
  smooth_poincare_dimension_four_false_of_fullPackage P.toFullDetectionPackage

/-- Conditional negation of Mathlib's 4-dimensional smooth Poincaré statement
(`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere`), given
`inp : FramedCapDetectionInputs G`. Does not construct an inhabitant of
`FramedCapDetectionInputs G`. -/
theorem smooth_poincare_dimension_four_false_of_framedCapInputs
    {G : DerivedGluingTheory ℂ} (inp : FramedCapDetectionInputs G) :
    ¬ ∀ (M : Type) [TopologicalSpace M] [T2Space M],
      ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4 :=
  inp.smooth_poincare_dimension_four_false

end DetectionAndFullBridgeWiring

end ExoticS4
