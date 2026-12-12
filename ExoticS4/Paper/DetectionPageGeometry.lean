module

public import ExoticS4.Paper.DetectionCapLift
import ExoticS4.Lib.Gluing.PositiveBank

/-!
# Supported polygon fillings on page cuts

X l.8164–8169 uses the same cap-supported integral lift at every cut. A cut
whose face misses the closed polygon cap has the exact empty surface, empty
collapse tube and constant Thom path. The statement retains the defining map
of the empty surface, rather than only its carrier (F l.220–228, 692–701).
-/

@[expose] public noncomputable section

namespace ExoticS4

open Set

variable {k : Type} [Field k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {L : LasagnaTheory k}

/-- A face missing the closed polygon cap is transverse to every multiplicity
of the actual polygon filling. There are no labelled balls to clear
(X l.8164–8169, F l.692–701). -/
theorem KnotBarSphere.polygonPairs_transverseAt (K : KnotBarSphere p₁ p₂)
    (L : LasagnaTheory k) (cut : Cut K.X)
    (clear : ∀ x : cut.Face, x.val ∉ (K.cap 0).closedDisk) (j : ℕ) :
    (K.polygonPairs L j).TransverseAt cut :=
  ⟨fun i => Fin.elim0 i, fun x hx hz =>
    False.elim (clear ⟨x, hz⟩ (K.polygonPairs_carrier_subset_closedDisk L j hx))⟩

/-- The defining map as well as the carrier of a supported polygon filling
restricts to zero on a face missing its cap (X l.8164–8169). -/
theorem KnotBarSphere.polygonPairs_surface_pullback_of_clear (K : KnotBarSphere p₁ p₂)
    (L : LasagnaTheory k) (j : ℕ) {Y : Type} (f : Y → K.X)
    (clear : ∀ x, f x ∉ (K.cap 0).closedDisk) :
    ((K.polygonPairs L j).surface).pullback f = SurfaceData.empty Y := by
  unfold SurfaceData.pullback SurfaceData.empty
  congr 1
  · exact eq_empty_iff_forall_notMem.mpr fun x hx =>
      clear x (K.polygonPairs_carrier_subset_closedDisk L j hx)
  · exact funext fun x => torusSurface_f_off
      (fun h => clear x ((K.cap 0).pairsChart_range_subset_closedDisk h))

/-- On any face missing the polygon cap, the same supported integral lift
has empty collapse tube and constant Thom path, at every intermediate time
(X l.8164–8169, F l.220–228). -/
theorem CapLift.empty_on_clear_cut {E : ClosedEvaluation k L K.X K.o K.cutY}
    {j : ℕ} (D : CapLift E j) (cut : Cut K.X)
    (clear : ∀ x : cut.Face, x.val ∉ (K.cap 0).closedDisk)
    (h : (K.polygonPairs L j).TransverseAt cut) :
    (CutTangle.ofFilling h D.lift).lift.tube = ∅ ∧
      ∀ t x, (CutTangle.ofFilling h D.lift).lift.path (t, x) = E.thom.zero :=
  ⟨eq_empty_iff_forall_notMem.mpr fun x hx =>
      clear x (D.tube_cap (h.includeExterior x) hx),
    fun t x => D.path_cap t (h.includeExterior x) (clear x)⟩

/-- The complete lifted restriction is the actual vacuum tangle, not only
an object with empty surface carrier (X l.231–237, 8164–8169). -/
theorem CapLift.tangle_eq_empty_on_clear_cut {E : ClosedEvaluation k L K.X K.o K.cutY}
    {j : ℕ} (D : CapLift E j) (cut : Cut K.X)
    (clear : ∀ x : cut.Face, x.val ∉ (K.cap 0).closedDisk)
    (h : (K.polygonPairs L j).TransverseAt cut) :
    CutTangle.ofFilling h D.lift = CutTangle.empty E.thom :=
  (CutTangle.ofFilling h D.lift).eq_empty_of_constant
    (K.polygonPairs_surface_pullback_of_clear L j Subtype.val clear)
    (D.empty_on_clear_cut cut clear h).1
    (fun z => (D.empty_on_clear_cut cut clear h).2 z.1 z.2)

/-- The face functor sends the supported restriction to its specified
vacuum object. This applies in particular to each of the three page cuts
once its geometric clearance is established (X l.8164–8169). -/
theorem CapLift.vacuum_on_clear_cut {E : ClosedEvaluation k L K.X K.o K.cutY}
    {j : ℕ} (D : CapLift E j) (cut : Cut K.X)
    (clear : ∀ x : cut.Face, x.val ∉ (K.cap 0).closedDisk)
    (h : (K.polygonPairs L j).TransverseAt cut) (face : FaceTheory k K.o cut E.thom) :
    face.obj (CutTangle.ofFilling h D.lift) = face.vacObj :=
  congrArg face.obj (D.tangle_eq_empty_on_clear_cut cut clear h)

end ExoticS4
