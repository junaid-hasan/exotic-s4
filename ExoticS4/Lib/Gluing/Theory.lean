/-
The derived gluing theory of paper F ("Gluing, sweep operators and skein width in dimension
four"), Theorem F:1.1, as an interface in the language of dg categories and bar constructions.
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import ExoticS4.Lib.Gl2.Blanchet.BlueFacetAttachments
public import ExoticS4.Lib.Gl2.Tangle.Movie.VacuumHomology
public import ExoticS4.Lib.Gluing.ExteriorSubstitution
public import ExoticS4.Lib.Lasagna.Reindex
public import ExoticS4.Lib.Lasagna.SignedInputs
public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Derived gluing (paper F)

Theorem F:1.1 (F l.237-287) assigns to an oriented collared three-manifold `M` with endpoint
configuration `p` a stable category `C(M; p)`, to a four-dimensional piece a module (cap) over
its boundary category, and to a pasting a derived tensor product (formula (1.2)); it gives a
linear map from ordinary lasagna fillings to the cohomology of the result.

`DerivedGluingTheory k` records the local inputs used for the headline. The evaluation
`ClosedEvaluation` is required only for the chosen knot-bar manifold and cut, as a field of
`VacuumSewing`; that structure also lists the comparisons used in X. No evaluation of every
manifold or comparison between arbitrary decompositions is required (F l.284-286).
The geometric evaluation belongs to node `C8` of `PLAN.md`.

**Interface warning.** The source statement is about homotopy-coherent actions of an operad of
three-balls on stable categories (F Sections 2.3-2.4, l.1307-1546; "we assume a coherent system
of operations on three-balls", F l.288-290, and Theorem F:1.1 is "conditional on the disk data
constructed next", F l.997). `CoherentDiskAlgebra` records the dg disk turn. The vacuum
case of excision uses actual face pieces with prescribed ends. Full band adjunctions and the natural
comparison of product caps in F.10 still require the spatial disk action.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff BigOperators
open TensorProduct Metric

variable {k : Type}

/-- A lasagna filling of `X` lies on the positive side of a cut: its surface and its input
balls are contained in `{f > 0}`. Such a filling is transverse to the cutting face, with empty
cut tangle, and its part in `{f ≤ 0}` is the empty filling. -/
def Filling.IsPositive {H : FramedLink → Type} {X : ClosedSmooth4} {o : X.Orientation}
    {c : SurfaceData X} (cut : Cut X) (F : Filling H X o c) : Prop :=
  (∀ x ∈ F.surface.carrier, 0 < cut.f x) ∧
    ∀ i, ∀ y ∈ closedBall (0 : E4) 1, 0 < cut.f (F.chart i y)

/-- Parallel torus pairs in a cap on the positive side of a cut lie on the positive side. -/
theorem Filling.torusPairs_isPositive (H : FramedLink → Type) {X : ClosedSmooth4}
    (o : X.Orientation) (cut : Cut X) (cap : TorusCap X) (h : ∀ p, 0 < cut.f (cap.ι p))
    (j : ℕ) :
    (Filling.torusPairs H o (SurfaceData.empty X) cap.injective cap.isLocalDiffeomorph
      j).IsPositive cut := by
  refine ⟨?_, fun i => i.elim0⟩
  rintro x ⟨p, -, rfl⟩
  exact h (p.1, torusPairsDisk p.2)

/-- **Nodes F.7, F.8(1)**: the lifted one-colour tangle category `C(M)` of a closed cutting face
(F l.231-236, 313-376), with its objects coming from actual links.

* `generate`: Theorem F:1.1(1), "Actual tangles generate `C(M; p)`" (F l.243). -/
structure GeneratedFace (k : Type) [Field k] {X : ClosedSmooth4}
    (o : X.Orientation) (cut : Cut X) (T : ThomModel) where
  /-- The category `C(M; ∅)`. -/
  C : DGCat k
  /-- The object of an actual lifted link in the oriented cut. -/
  obj : CutTangle cut T → C.Obj
  generate : C.Generates (Set.range obj)

/-- Closed cutting-face data with the exterior substitution of F 354–374.
The same placement reads the actual links and their opened disk coefficients. -/
structure FaceTheory (k : Type) [Field k] {X : ClosedSmooth4}
    (o : X.Orientation) (cut : Cut X) (T : ThomModel) extends GeneratedFace k o cut T where
  /-- Coherent disk-to-face evaluation in the supplied exterior diagram. -/
  substitution : FaceExteriorSubstitution o cut T C obj

namespace FaceTheory

variable [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
  (F : FaceTheory k o cut T)

/-- The actual links in this cutting face, with their integral lifts (F l.220–230). -/
abbrev Link (_ : FaceTheory k o cut T) : Type := CutTangle cut T

/-- The empty link with the constant lift (X l.231–237). -/
abbrev vac : F.Link := CutTangle.empty T

/-- The vacuum object. -/
abbrev vacObj : F.C.Obj := F.obj F.vac

end FaceTheory

/-- The two cap modules with their geometric markings for one fixed cut
(F l.267–280, 607–610, 692–713). Each marking reads its own bank and requires
agreement with the entire lift on the cut tangle. -/
structure MarkedCutCaps (k : Type) [Field k] (L : LasagnaTheory k) {X : ClosedSmooth4}
    {o : X.Orientation} {cut : Cut X} {T : ThomModel} (face : FaceTheory k o cut T) where
  /-- The cap of the negative bank. -/
  neg : face.C.LeftModule
  /-- The cap of the positive bank, in the reflected boundary convention. -/
  pos : face.C.RightModule
  /-- The negative cap marking on its actual bank filling. -/
  markNeg : ∀ (t : face.Link) (B : Filling.BankRestriction (H := L.algebra.H) cut .neg)
    (lift : B.Lift T), B.Matches lift t → (neg.obj (face.obj t)).H
  /-- The positive cap marking on its actual bank filling. -/
  markPos : ∀ (t : face.Link) (B : Filling.BankRestriction (H := L.algebra.H) cut .pos)
    (lift : B.Lift T), B.Matches lift t → (pos.obj (face.obj t)).H

namespace MarkedCutCaps

open Lasagna.SignedInputs

variable [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {face : FaceTheory k o cut T}
    (caps : MarkedCutCaps k L face)

/-- The marked length-zero class in cap order, using the actual bank restrictions
at their common lifted cut tangle (F l.277–280, 692–698). -/
noncomputable def pairInCutOrder (F : Filling L.algebra.H X o (SurfaceData.empty X))
    (h : F.TransverseAt cut)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X))) :
    (DGCat.barTensor caps.pos caps.neg).H :=
  let t := CutTangle.ofFilling h lift
  (DGCat.barPair caps.pos caps.neg (face.obj t)).mapH₂
    (caps.markPos t (F.restrictBank h .pos) (F.restrictBankLift h T lift .pos)
      (Filling.BankRestriction.restrict_matches h lift .pos))
    (caps.markNeg t (F.restrictBank h .neg) (F.restrictBankLift h T lift .neg)
      (Filling.BankRestriction.restrict_matches h lift .neg))

/-- The length-zero pairing read in the original enumeration of homogeneous
labels of the given homological degrees (F l.203–206, 272–279). -/
noncomputable def pairInOriginalOrder (caps : MarkedCutCaps k L face)
    (F : Filling L.algebra.H X o (SurfaceData.empty X)) (h : F.TransverseAt cut)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (degree : Fin F.n → ℤ) : (DGCat.barTensor caps.pos caps.neg).H :=
  ((sign degree (Equiv.refl _) (F.bankOrder cut).val : ℤ) : k) • caps.pairInCutOrder F h lift

/-- Extend the signed pairing to arbitrary labels by decomposing each into its
finite set of homogeneous components (F l.199–209, 275–280).
The chart, boundary links, exterior sheet and full lift are shared by all terms. -/
noncomputable def pairByHomologicalDegree (caps : MarkedCutCaps k L face)
    (grade : ∀ ℓ, ℤ → Submodule k (L.algebra.H ℓ))
    (internal : ∀ ℓ, DirectSum.IsInternal (grade ℓ))
    (F : Filling L.algebra.H X o (SurfaceData.empty X)) (h : F.TransverseAt cut)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X))) :
    (DGCat.barTensor caps.pos caps.neg).H := by
  classical
  let components := fun i : Fin F.n =>
    letI := (internal (F.link i)).chooseDecomposition
    DirectSum.decompose (grade (F.link i)) (F.label i)
  exact ∑ degree ∈ Fintype.piFinset (fun i => (components i).support),
    let G : Filling L.algebra.H X o (SurfaceData.empty X) :=
      { F with label := fun i => (components i (degree i)).val }
    caps.pairInOriginalOrder G ⟨h.balls_clear, h.sheet_transverse⟩ lift degree

/-- The signed transverse reading in the internal homological grading of the
chosen lasagna theory (F l.203–209, 275–280). -/
noncomputable def pair (F : Filling L.algebra.H X o (SurfaceData.empty X))
    (h : F.TransverseAt cut)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X))) :
    (DGCat.barTensor caps.pos caps.neg).H :=
  caps.pairByHomologicalDegree L.algebra.grade L.algebra.grade_internal F h lift

/-- With no labelled input balls, the signed pairing reduces to the sole original
length-zero tensor (F l.275–280, X l.269–272). -/
theorem pair_of_no_inputs (caps : MarkedCutCaps k L face)
    (F : Filling L.algebra.H X o (SurfaceData.empty X)) (h : F.TransverseAt cut)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (empty : F.n = 0) : caps.pair F h lift = caps.pairInCutOrder F h lift := by
  classical
  let : IsEmpty (Fin F.n) := ⟨fun i => Nat.not_lt_zero i.val (empty ▸ i.isLt)⟩
  let d : Fin F.n → ℤ := fun _ => 0
  have horder : (F.bankOrder cut).val = Equiv.refl _ := Equiv.ext fun i => isEmptyElim i
  have huniv : (Finset.univ : Finset (Fin F.n → ℤ)) = {d} :=
    Finset.ext fun f => ⟨fun _ => Finset.mem_singleton.mpr (funext (fun i => isEmptyElim i)),
      fun _ => Finset.mem_univ _⟩
  have hpair (label : ∀ i, L.algebra.H (F.link i)) :
      caps.pairInOriginalOrder { F with label := label } ⟨h.balls_clear, h.sheet_transverse⟩
        lift d = caps.pairInCutOrder F h lift := by
    have hlabel : label = F.label := funext fun i => isEmptyElim i
    subst label
    simp [pairInOriginalOrder, horder]
  simp only [pair, pairByHomologicalDegree, Fintype.piFinset_of_isEmpty, huniv, Finset.sum_singleton]
  exact hpair _

/-- Transverse coverage for the chosen closed manifold (F l.698–701, X l.273–280).
The transverse representative is chosen with sign one. The lift is on the
exterior of the input balls, with its full boundary paths. -/
def HasReadings (L : LasagnaTheory k) {X : ClosedSmooth4} (o : X.Orientation)
    (cut : Cut X) (T : ThomModel) : Prop :=
  ∀ F : Filling L.algebra.H X o (SurfaceData.empty X),
    ∃ G : Filling L.algebra.H X o (SurfaceData.empty X), F.SignedIsotopy L.algebra.grade G 1 ∧
      G.TransverseAt cut ∧
      Nonempty (FramedLift T (G.surface.pullback (Subtype.val : G.Exterior → X)))

/-- Evaluate by taking the length-zero pairing of one lifted transverse
representative (F l.275–280, 692–701). -/
noncomputable def evaluate (coverage : HasReadings L o cut T)
    (F : Filling L.algebra.H X o (SurfaceData.empty X)) :
    (DGCat.barTensor caps.pos caps.neg).H :=
  caps.pair (coverage F).choose (coverage F).choose_spec.2.1
    (coverage F).choose_spec.2.2.some

end MarkedCutCaps

/-- **Nodes F.9 (Theorem F:1.1(4), first paragraph; F l.267-280)**: the evaluation of a closed
oriented four-manifold cut in two pieces.

* `capNeg`, `capPos`: the caps of the two pieces, a left and a right module over the face
  category ("reflection identifies their actions there as a right and a left action",
  X l.246-248).
* `V = capPos ⊗^L_{C(M)} capNeg`: the pasting formula (1.2) for a closed face (X l.249-262).
* `evalFilling`: "There is a linear map from ordinary fillings ... to its cohomology"
  (F l.275-277), as a function on the lasagna fillings of `X` which respects the three relations
  of the skein module (`evalFilling_isotopic`, `evalFilling_subst`, `evalFilling_add`,
  `evalFilling_smul`). The linear map `ClosedEvaluation.fromLasagna` out of the skein quotient
  is constructed from it by `Skein.lift`.
* `pos`, `evalFilling_pos`: "A transverse filling maps to the length-zero pairing at its actual
  cut tangle" (F l.277), for the fillings lying in `{f > 0}`: the cut tangle is empty, the part
  in `{f ≤ 0}` is the empty filling, and `pos F` is the class of `F` in the cap of `{f ≥ 0}`.
  The torus classes `ClosedEvaluation.torusPos` are the values of `pos` on the fillings
  `Filling.torusPairs`. The field `evalFilling_cut` gives the same pairing at any actual
  transverse tangle. -/
structure ClosedEvaluation (k : Type) [Field k] (L : LasagnaTheory k) (X : ClosedSmooth4)
    (o : X.Orientation) (cut : Cut X) where
  /-- The classifying space for the integral lifts. -/
  thom : ThomModel
  /-- The theory of the actual oriented cutting face. -/
  face : FaceTheory k o cut thom
  /-- The two cap modules together with their markings. -/
  caps : MarkedCutCaps k L face
  /-- The empty filling of `{f ≤ 0}`. -/
  emptyNeg : (caps.neg.obj face.vacObj).V
  emptyNeg_closed : (caps.neg.obj face.vacObj).d emptyNeg = 0
  emptyNeg_deg : emptyNeg ∈ (caps.neg.obj face.vacObj).deg 0 0
  /-- The vacuum cycle represents the marking of the empty negative bank (F l.607–609). -/
  emptyNeg_mark :
    (caps.neg.obj face.vacObj).cls emptyNeg emptyNeg_closed =
      caps.markNeg face.vac (Filling.BankRestriction.empty cut .neg)
        (FramedLift.empty thom Set.preimage_empty)
        (Filling.BankRestriction.empty_matches cut .neg thom)
  /-- The element of the cap of `{f ≥ 0}` defined by a filling lying in `{f > 0}`. -/
  pos : ∀ F : Filling L.algebra.H X o (SurfaceData.empty X), F.IsPositive cut →
    (caps.pos.obj face.vacObj).V
  pos_closed : ∀ F hF, (caps.pos.obj face.vacObj).d (pos F hF) = 0
  /-- A positive-bank reading with the trivial boundary lift represents the
  positive cycle (F l.275–280, X l.269–272). -/
  pos_mark : ∀ F hF (h : F.TransverseAt cut) (lift : (F.restrictBank h .pos).Lift thom)
    (hl : (F.restrictBank h .pos).Matches lift face.vac),
    (caps.pos.obj face.vacObj).cls (pos F hF) (pos_closed F hF) =
      caps.markPos face.vac (F.restrictBank h .pos) lift hl
  /-- The paired tori (including the empty filling) have Euler characteristic zero and
  no labels or dots (X l.269–272). General positive fillings retain their own grading
  (F l.199–210, 4154–4177). -/
  pos_torusPairs_deg : ∀ (cap : TorusCap X) (h : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ),
    pos _ (Filling.torusPairs_isPositive L.algebra.H o cut cap h j) ∈
      (caps.pos.obj face.vacObj).deg 0 0
  /-- Transverse representatives and integral lifts on the chosen closed manifold. -/
  transverseReading : MarkedCutCaps.HasReadings L o cut thom
  evalFilling_isotopic : ∀ F F' (ε : ℤˣ), F.SignedIsotopy L.algebra.grade F' ε →
    caps.evaluate transverseReading F = ((ε : ℤ) : k) • caps.evaluate transverseReading F'
  evalFilling_subst : ∀ (F : Filling L.algebra.H X o (SurfaceData.empty X)) (i : Fin F.n)
    (G : BallFilling L.algebra.H (F.link i))
    (F' : Filling L.algebra.H X o (SurfaceData.empty X)) (ε : ℤˣ), G.IsInUnitBall →
    F.SignedSubst L.algebra.grade i G F' ε → L.algebra.ev G = F.label i →
    caps.evaluate transverseReading F = ((ε : ℤ) : k) • caps.evaluate transverseReading F'
  evalFilling_add : ∀ (F : Filling L.algebra.H X o (SurfaceData.empty X)) (i : Fin F.n)
    (v w : L.algebra.H (F.link i)),
    caps.evaluate transverseReading (F.updateLabel i (v + w)) =
      caps.evaluate transverseReading (F.updateLabel i v) +
        caps.evaluate transverseReading (F.updateLabel i w)
  evalFilling_smul : ∀ (F : Filling L.algebra.H X o (SurfaceData.empty X)) (i : Fin F.n)
    (a : k) (v : L.algebra.H (F.link i)),
    caps.evaluate transverseReading (F.updateLabel i (a • v)) =
      a • caps.evaluate transverseReading (F.updateLabel i v)
  /-- The full transverse-filling formula (F l.277–280, 692–701).
  Every lift gives the same value on the ordinary filling on the homotopy sphere
  of X l.273–280. -/
  evalFilling_cut : ∀ F (h : F.TransverseAt cut)
    (lift : FramedLift thom (F.surface.pullback (Subtype.val : F.Exterior → X))),
      caps.evaluate transverseReading F = caps.pair F h lift
  evalFilling_pos : ∀ F hF,
    caps.evaluate transverseReading F =
      (DGCat.barPair caps.pos caps.neg face.vacObj).mapH₂
        ((caps.pos.obj face.vacObj).cls (pos F hF) (pos_closed F hF))
        ((caps.neg.obj face.vacObj).cls emptyNeg emptyNeg_closed)

namespace ClosedEvaluation

variable [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  (E : ClosedEvaluation k L X o cut)

/-- The cap module of the negative bank (F l.267–280). -/
abbrev capNeg := E.caps.neg

/-- The cap module of the positive bank (F l.267–280). -/
abbrev capPos := E.caps.pos

/-- The evaluation obtained from the marked caps and a transverse reading
(F l.275–280, 692–701). -/
noncomputable abbrev evalFilling := E.caps.evaluate E.transverseReading

/-- **The map from the ordinary lasagna module** (F l.275-277), constructed from the evaluation
of fillings: it is the linear map out of the skein quotient induced by `evalFilling`. -/
noncomputable def fromLasagna : L.S X o →ₗ[k] (DGCat.barTensor E.capPos E.capNeg).H :=
  Skein.lift E.evalFilling E.evalFilling_isotopic E.evalFilling_subst E.evalFilling_add
    E.evalFilling_smul

/-- On the class of a filling the map is the evaluation of the filling. -/
@[simp] theorem fromLasagna_cls (F : Filling L.algebra.H X o (SurfaceData.empty X)) :
    E.fromLasagna (L.cls F) = E.evalFilling F :=
  Skein.lift_mk _ _ _ _ _ F

/-- The ordinary skein map reads the actual lifted cut tangle of a transverse
filling (F l.275–280). -/
theorem fromLasagna_cut (F : Filling L.algebra.H X o (SurfaceData.empty X))
    (h : F.TransverseAt cut)
    (lift : FramedLift E.thom (F.surface.pullback (Subtype.val : F.Exterior → X))) :
    E.fromLasagna (L.cls F) = E.caps.pair F h lift :=
  (E.fromLasagna_cls F).trans (E.evalFilling_cut F h lift)

/-- The skein map of an unlabelled transverse filling is the original length-zero
pairing in the two caps (F l.275–280, X l.269–272). -/
theorem fromLasagna_cut_noInputs (F : Filling L.algebra.H X o (SurfaceData.empty X))
    (h : F.TransverseAt cut)
    (lift : FramedLift E.thom (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (empty : F.n = 0) :
    E.fromLasagna (L.cls F) = E.caps.pairInCutOrder F h lift :=
  (E.fromLasagna_cut F h lift).trans (E.caps.pair_of_no_inputs F h lift empty)

/-- The filling of `{f ≥ 0}` by `j` parallel torus pairs in a cap on that side: the value of
`pos` on the filling `Filling.torusPairs`. -/
noncomputable def torusPos (cap : TorusCap X) (h : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ) :
    (E.capPos.obj E.face.vacObj).V :=
  E.pos _ (Filling.torusPairs_isPositive L.algebra.H o cut cap h j)

theorem torusPos_closed (cap : TorusCap X) (h : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ) :
    (E.capPos.obj E.face.vacObj).d (E.torusPos cap h j) = 0 :=
  E.pos_closed _ _

theorem torusPos_deg (cap : TorusCap X) (h : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ) :
    E.torusPos cap h j ∈ (E.capPos.obj E.face.vacObj).deg 0 0 :=
  E.pos_torusPairs_deg cap h j

/-- "A transverse filling maps to the length-zero pairing at its actual cut tangle" (F l.277),
for parallel torus pairs inside a cap on the positive side, where the cut tangle is empty. -/
theorem fromLasagna_torus (cap : TorusCap X) (h : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ) :
    E.fromLasagna (L.torusPairs X o cap j) =
      DGCat.barClass E.capPos E.capNeg E.face.vacObj (E.torusPos cap h j) E.emptyNeg
        (E.torusPos_closed cap h j) E.emptyNeg_closed E.emptyNeg_deg :=
  ((E.fromLasagna_cls _).trans (E.evalFilling_pos _ _)).trans
    (DGCat.barPair_mapH₂_eq_barClass _ _ _ _ _ E.emptyNeg_deg)

end ClosedEvaluation

/-- The complex `V(X)` of a two-piece decomposition (X l.260-262). -/
noncomputable abbrev ClosedEvaluation.V [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4}
    {o : X.Orientation} {cut : Cut X} (E : ClosedEvaluation k L X o cut) : GComplex k :=
  DGCat.barTensor E.capPos E.capNeg

/-- **Nodes F.4-F.6** (F Sections 2.3-2.4, l.1045-1180, 1307-1546): the coherent planar and
spatial disk algebra. Only a dg shadow is recorded: the disk turn (F l.1455-1546) as a dg
functor that is a quasi-equivalence on morphisms. The homotopy-coherent action of framed little
disks and of three-balls with exterior tangles has no statement in the present library. -/
structure CoherentDiskAlgebra (k : Type) [Field k] (T : Gl2DiskTheory k) where
  /-- The disk turn by one pair of endpoints. -/
  turn : ∀ m : ℕ, DGCat.DGFunctor (T.disk m) (T.disk m)
  turn_ff : ∀ m, (turn m).IsQuasiFullyFaithful

/-- The tangle category of an actual face piece at prescribed lifted ends
(F l.229–236, 245–247, 254–262). -/
structure FacePieceTheory (k : Type) [Field k] {X : ClosedSmooth4} (o : X.Orientation)
    {cut : Cut X} (seam : Cut.Seam cut) (side : Cut.Side) {T : ThomModel}
    (p : seam.LiftedEndpoints T) where
  /-- The category of tangles at these ends. -/
  C : DGCat k
  /-- The object of a geometric tangle on this bank at the prescribed ends. -/
  obj : seam.PieceTangle side p → C.Obj
  generate : C.Generates (Set.range obj)

/-- **Node F.8(3)** (Theorem F:1.1(3), F l.249-262), in the form used by paper X: excision for
a closed face `M = M₁ ∪_S M₂` along a closed surface whose band category is taken at the empty
endpoint configuration (X l.2719-2762, Proposition 5.1: "the
vacuum algebra on `Y` is the derived graph tensor of seam vacuum algebras over slot algebras").

`vacEnd` is the endomorphism algebra of the vacuum of `M`; the statement is that it is the
derived tensor product of the two vacuum modules over the band algebra. -/
structure Excision (k : Type) [Field k] {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} (F : FaceTheory k o cut T) (seam : Cut.Seam cut) where
  /-- The negative piece of the cutting face at the empty configuration. -/
  Mneg : FacePieceTheory k o seam .neg (Cut.Seam.LiftedEndpoints.empty seam T)
  /-- The positive piece of the cutting face at the empty configuration. -/
  Mpos : FacePieceTheory k o seam .pos (Cut.Seam.LiftedEndpoints.empty seam T)
  /-- The band category at the empty endpoint configuration. -/
  band : DGCat k
  /-- Width of the joining strip in the second height. -/
  width : ℝ
  width_pos : 0 < width
  /-- Band objects read in the actual strip with vacuum ends. -/
  bandObj : {t : F.Link // ∀ x ∈ t.surface.carrier, |seam.g x| < width} → band.Obj
  band_generate : band.Generates (Set.range bandObj)
  /-- The vacuum module of the negative piece. -/
  left : band.RightModule
  /-- The vacuum module of the positive piece. -/
  right : band.LeftModule
  /-- At the trivial band the left module is the vacuum Hom of the negative
  piece, as in the first factor of (1.1), F l.254–262. -/
  left_vac :
    let unit := bandObj ⟨F.vac, fun _ hx => hx.elim⟩
    let vac := Mneg.obj (Cut.Seam.PieceTangle.empty seam .neg T)
    GComplex.QuasiIsomorphic (left.obj unit) (Mneg.C.Hom vac vac)
  /-- At the trivial band the right module is the vacuum Hom of the positive piece. -/
  right_vac :
    let unit := bandObj ⟨F.vac, fun _ hx => hx.elim⟩
    let vac := Mpos.obj (Cut.Seam.PieceTangle.empty seam .pos T)
    GComplex.QuasiIsomorphic (right.obj unit) (Mpos.C.Hom vac vac)
  /-- The comparison for the pasting of the two banks of the actual seam. -/
  glue : GComplex.Hom (DGCat.barTensor left right) (F.C.Hom F.vacObj F.vacObj)
  glue_quasiIso : glue.QuasiIso

/-- The length-zero index of the trivial band (F l.254–262, 374–375). -/
noncomputable abbrev Excision.pt [Field k] {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T} {seam : Cut.Seam cut}
    (E : Excision k F seam) : E.band.Obj := E.bandObj ⟨F.vac, fun _ hx => hx.elim⟩

/-- The crossingless one-arc generator (F l.1201–1212). -/
def Matching.oneArc : Matching 1 where
  σ := Equiv.swap 0 1
  invol := by decide
  noFix := by decide
  noncrossing := by decide

/-- A cylinder represents a several-ball exterior when gluing its split input back in
recovers the specified framed ball up to isotopy. Distinct input labels retain the
ordering through both the substitution and the isotopy (F l.1294–1302). -/
def Movie.SphericalCobordism.presentsBall {n : ℕ} {src dst : FramedLink}
    (c : Movie.SphericalCobordism src dst)
    (inner : BallFilling (fun _ => Option (Fin n)) src)
    (target : BallFilling (fun _ => Option (Fin n)) dst) : Prop :=
  let i : Fin c.filling.n := ⟨0, by have := c.one; omega⟩
  let outer : BallFilling (fun _ => Option (Fin n)) dst := { c.filling with label := fun _ => none }
  ∃ grafted, outer.IsSubst i (c.input.symm ▸ inner) grafted ∧ grafted.Isotopic target

open scoped TensorProduct in
/-- A signed movie model on the specified matching disks. The split input ball
depends only on the ordered boundary links. Its exterior is an actual spherical
cobordism whose glued filling recovers the original ball (F l.1272–1302). -/
structure ClosedDiskMovies [Field k] (T : Gl2DiskTheory k) where
  /-- The signed evaluator into the reduced foam complexes of presented links. -/
  signed : FunctorialGl2Theory.{0,0,0} k
  disks_eq : signed.toGl2DiskTheory = T
  /-- The split union of the ordered incoming links. -/
  inputs : ∀ {n : ℕ}, (Fin n → FramedLink) → FramedLink
  /-- The split input ball, with each hole tagged by its original index. -/
  inner : ∀ {n} (links : Fin n → FramedLink),
    BallFilling (fun _ => Option (Fin n)) (inputs links)
  inner_unitBall : ∀ {n} (links : Fin n → FramedLink), (inner links).IsInUnitBall
  /-- The holes of the split ball with their ordered boundary identifications. -/
  order : ∀ {n} (links : Fin n → FramedLink), Fin (inner links).n ≃ Fin n
  inner_label : ∀ {n} (links : Fin n → FramedLink) i, (inner links).label i = some (order links i)
  inner_link : ∀ {n} (links : Fin n → FramedLink) i, (inner links).link i = links (order links i)
  /-- The Künneth comparison on the computed link homology of the split input. -/
  states : ∀ {n} (links : Fin n → FramedLink),
    (⨂[k] i, signed.linkHomology (links i)) ≃ₗ[k] signed.linkHomology (inputs links)
  /-- The spherical cobordism read from the complement of the split input ball. -/
  exterior : ∀ {ℓ} (B : BallFilling (fun _ => Unit) ℓ), Movie.SphericalCobordism (inputs B.link) ℓ
  presents : ∀ {ℓ} (B : BallFilling (fun _ => Unit) ℓ),
    (exterior B).presentsBall (inner B.link) { B with label := fun i => some i }
  empty_inputs : inputs (n := 0) Fin.elim0 = FramedLink.empty
  empty_reference : (signed.spherical.diagram FramedLink.empty).diagram.complex =
    Gl2.Tangle.Diagram.vacuum
  empty_states : HEq (states (n := 0) Fin.elim0 (⨂ₜ[k] i, Fin.elim0 i))
    ((signed.emptyLinkEquivVacuum empty_reference).symm signed.vacuumClass)

open scoped TensorProduct in
/-- Insert the ordered states and apply the signed spherical cobordism map of the
chosen exterior (F l.1294–1302). -/
noncomputable def ClosedDiskMovies.op [Field k] {T : Gl2DiskTheory k}
    (D : ClosedDiskMovies T) {ℓ} (B : BallFilling (fun _ => Unit) ℓ) :
    (⨂[k] i, D.signed.linkHomology (B.link i)) →ₗ[k] D.signed.linkHomology ℓ :=
  D.signed.cobordismMap (D.exterior B) ∘ₗ (D.states B.link).toLinearMap

open scoped TensorProduct in
/-- The signed ball operation on the fixed disk theory (F l.1205–1212, 1272–1302).
The operations take unlabelled geometric balls. A change of order on homogeneous inputs
acts by the Koszul sign of their actual disk degrees. -/
structure DiskTurnBallReadings [Field k] {T : Gl2DiskTheory k}
    (turn : ∀ m, DGCat.DGFunctor (T.disk m) (T.disk m)) extends ClosedDiskMovies T where
  /-- Rounded boundary of a pair of matching generators. -/
  round : ∀ {m}, Matching m → Matching m → FramedLink
  /-- The standard one-arc closure is the equatorial blue unknot in the chosen chart. -/
  unknot_cone : (round Matching.oneArc Matching.oneArc).cone =
    {x | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0}
  /-- The ordered normal coordinates mark its product framing. -/
  unknot_frame : ∀ᶠ x in nhdsSet (round Matching.oneArc Matching.oneArc).cone,
    (round Matching.oneArc Matching.oneArc).f x = ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2)
  /-- The two bends identify the disk Hom with the state space of its rounded link. -/
  bend : ∀ {m} (a b : Matching m),
    ((T.disk m).Hom (T.web a) (T.web b)).H ≃ₗ[k] signed.linkHomology (round a b)
  /-- Quantum shift for rounding the framed Hom; homological degrees are unchanged. -/
  roundShift : ∀ {m}, Matching m → Matching m → ℤ
  bend_grade : ∀ {m} (a b : Matching m) h q,
    (((T.disk m).Hom (T.web a) (T.web b)).Hdeg h q).map (bend a b).toLinearMap =
      (signed.linkComplex (round a b)).Hdeg h (q + roundShift a b)
  /-- Bending after the disk turn uses the same rounded boundary chart. -/
  turnedBend : ∀ {m} (a b : Matching m),
    ((T.disk m).Hom ((turn m).obj (T.web a)) ((turn m).obj (T.web b))).H ≃ₗ[k]
      signed.linkHomology (round a b)
  turn_eq : ∀ {m} (a b : Matching m) x,
    turnedBend a b (((turn m).map (T.web a) (T.web b)).mapH x) = bend a b x
  /-- Unit and dot degrees in the bent one-arc Hom, before the framing shift. -/
  oneArcParts : let C := (T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)
    (C.Hdeg 0 0 × C.Hdeg 0 2) ≃ₗ[k] C.H
  oneArcParts_apply : ∀ x, oneArcParts x = x.1.val + x.2.val
  cylinder_eq : ∀ {ℓ ℓ'} (c : Movie.SphericalCobordism ℓ ℓ')
    (x : ∀ i, signed.linkHomology (c.filling.link i)),
    toClosedDiskMovies.op c.filling (⨂ₜ[k] i, x i) =
      signed.cobordismMap c (c.input ▸ x ⟨0, by have := c.one; omega⟩)
  reindex_op : ∀ {ℓ} (B : BallFilling (fun _ => Unit) ℓ) (e : Equiv.Perm (Fin B.n))
    (h q : Fin B.n → ℤ) (v : ∀ i, signed.linkHomology (B.link i)),
    (∀ i, v i ∈ (signed.linkComplex (B.link i)).Hdeg (h i) (q i)) →
    toClosedDiskMovies.op (B.reindex e) (⨂ₜ[k] j, v (e j)) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : k) •
        toClosedDiskMovies.op B (⨂ₜ[k] i, v i)

/-- The signed ball readings at an assembled disk turn (F 1272–1302,
1539–1545). Their matching square can be evaluated before proving full
faithfulness on arbitrary perfect objects. -/
structure DiskBallEvaluator [Field k] {T : Gl2DiskTheory k}
    (U : CoherentDiskAlgebra k T) extends DiskTurnBallReadings U.turn

open scoped TensorProduct in
/-- The marking of ordinary lasagna by the signed disk evaluator (F l.1294–1302).
Every labelled ball, including a nullary ball, satisfies the same evaluation equation. -/
structure SignedBallMarking [Field k] {T : Gl2DiskTheory k} (U : CoherentDiskAlgebra k T)
    (L : LasagnaTheory k) where
  /-- The chosen signed evaluator on these disks. -/
  evaluator : DiskBallEvaluator U
  /-- Identification with closed-link states in this very evaluator. -/
  label : ∀ ℓ, L.algebra.H ℓ ≃ₗ[k] evaluator.signed.linkHomology ℓ
  /-- The ordinary homological grading used by signed transport is the disk grading,
  summed over quantum degrees (F l.1205–1212, 1283–1302). -/
  label_grade : ∀ ℓ h, (L.algebra.grade ℓ h).map (label ℓ).toLinearMap =
    evaluator.signed.linkGrade ℓ h
  ball_eq : ∀ {ℓ} (B : BallFilling L.algebra.H ℓ),
    label ℓ (L.algebra.ev B) =
      evaluator.toClosedDiskMovies.op B.geometry (⨂ₜ[k] i, label (B.link i) (B.label i))

/-- The ordinary unary ball carries the actual signed map on reduced link homology.
This is the coefficient comparison available to a signed disk-to-face cylinder
(F l.1272–1302). -/
theorem SignedBallMarking.cylinder [Field k] {T : Gl2DiskTheory k}
    {U : CoherentDiskAlgebra k T} {L : LasagnaTheory k} (M : SignedBallMarking U L)
    {a b : FramedLink} (c : Movie.SphericalCobordism a b)
    (v : ∀ i, L.algebra.H (c.filling.link i)) :
    M.label b (L.algebra.ev { c.filling with label := v }) =
      M.evaluator.signed.cobordismMap c
        (c.input ▸ M.label _ (v ⟨0, by have := c.one; omega⟩)) := by
  exact (M.ball_eq _).trans (M.evaluator.cylinder_eq c (fun i => M.label _ (v i)))

/-- Reordering the actual ordinary inputs has the Koszul sign read from their disk
degrees. This follows by applying the same marking on both sides (F l.1283–1302). -/
theorem SignedBallMarking.reindex_ball [Field k] {T : Gl2DiskTheory k}
    {U : CoherentDiskAlgebra k T} {L : LasagnaTheory k} (M : SignedBallMarking U L)
    {ℓ} (B : BallFilling L.algebra.H ℓ) (e : Equiv.Perm (Fin B.n))
    (h q : Fin B.n → ℤ) (homogeneous : ∀ i, M.label _ (B.label i) ∈
      (M.evaluator.signed.linkComplex (B.link i)).Hdeg (h i) (q i)) :
    L.algebra.ev (B.reindex e) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : k) • L.algebra.ev B := by
  apply (M.label ℓ).injective
  rw [map_smul, M.ball_eq, M.ball_eq]
  exact M.evaluator.reindex_op B.geometry e h q (fun i => M.label _ (B.label i)) homogeneous

/-- **The local inputs to the derived gluing calculation** (paper F, Theorem F:1.1).

The primary disk theory remains undeformed (`T = 0`). The auxiliary weighted colour used
by sweeps remains in `SweepTheory` (F Sections 3-4); this restriction removes no sweep input.
The chosen `ClosedEvaluation` is supplied by `VacuumSewing` for `KnotBarSphere.cutY`, along
with precisely the comparisons used in X. F l.284-286 explicitly separates the
fixed-decomposition filling map from comparisons between decompositions. -/
structure DerivedGluingTheory (k : Type) [Field k] where
  /-- The local undeformed gl₂ theory. -/
  gl2 : Gl2DiskTheory k
  /-- The coherent disk algebra (dg shadow). -/
  disks : CoherentDiskAlgebra k gl2
  /-- The ordinary lasagna module. -/
  lasagna : LasagnaTheory k
  /-- The signed ordinary ball marking for these disks (F l.1294–1302). -/
  marking : SignedBallMarking disks lasagna

/-- **Construct node C3** (paper F, Sections 1-2): the local inputs to the chosen gluing
calculation exist over a field of characteristic zero ("Over a field of characteristic zero
the following assignments exist", F l.238-239). -/
theorem exists_derivedGluingTheory (k : Type) [Field k] [CharZero k] :
    Nonempty (DerivedGluingTheory k) := by
  sorry

/-- The class in `H V(X)` of `j` parallel torus pairs in a cap (X l.8158-8160: "Write `c_j`
for the class in `H^{0,0} V(X_i)` of the `j` parallel pairs on polygon 0, with `c_0` the empty
filling"). -/
noncomputable def ClosedEvaluation.torusClass [Field k] {L : LasagnaTheory k}
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    (E : ClosedEvaluation k L X o cut) (cap : TorusCap X) (j : ℕ) : E.V.H :=
  E.fromLasagna (L.torusPairs X o cap j)

/-- **Node G.3a** (Theorem 1.1(1), X l.273-280): "a rational linear relation in the ordinary
module would give the same relation in the derived evaluation". If the classes of the torus
pairs are independent in `H V(X)`, they are independent in the lasagna module. -/
theorem ClosedEvaluation.torusPairs_linearIndependent [Field k] {L : LasagnaTheory k}
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    (E : ClosedEvaluation k L X o cut) (cap : TorusCap X)
    (h : LinearIndependent k (E.torusClass cap)) :
    LinearIndependent k (L.torusPairs X o cap) :=
  LinearIndependent.of_comp E.fromLasagna h

end ExoticS4
