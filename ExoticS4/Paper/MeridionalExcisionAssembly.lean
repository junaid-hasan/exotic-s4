/-
C9 word-level meridional excision, `IdentityBandCut` / `DGBicat.trace` operations, and
`SignedPowerExcision` → `AnnularHeartPackage` assembly (paper F, lines 262–266, 549–576,
1294–1302; paper X, lines 1752–1765, 3883–4929; targeting `AnnularClosure.lean:39`).
-/

import ExoticS4.Lib.Annular.IdentityBandGluing
import ExoticS4.Lib.Annular.MeridionalWordPlacement
import ExoticS4.Lib.Homological.DGCat.BankReading
import ExoticS4.Lib.Homological.DGCat.RightBarCone
import ExoticS4.Paper.AnnularHeartWiring
import ExoticS4.Paper.MarkedMeridionalCut

/-!
# Word-Level Meridional Excision, `IdentityBandCut` Operations, and C9 Assembly

This module constructs the meridional excision comparison feeding `AnnularComparisonAssembly` and
`AnnularHeartWiring` (targeting `AnnularClosure.lean:39`):

1. **Canonical `SignedCutOperations` from `IdentityBandCut` and `DGBicat.trace`**:
   - Proves `meridionalPowers_id_eq_insertZero`, identifying the strict trace unit of
     `A.meridionalPowers` with `Trace.insertZero (Bimodule.diagonal (A.Cat p p)) (A.idObj p) _`.
   - Constructs `BandBackedDisk.toSignedCutOperations` on any disk theory backed by a strict band
     bicategory `A : Strict.DGBicat k` via `identityCoefficientToDiagonal`, `Trace.insertZero`, and
     `DGBicat.traceComp`, proving `closed_unit`, left/right unit laws, strict associativity of
     `stack` on all normalized chains, and compatibility with `MarkedMeridionalCut.contract`
     (`contract_quasiIso`, `contract_twice`, `contract_pair`, `contract_collaredPair`).
2. **Word-level `SignedPowerExcision` constructor (`WordPlacedExcision` → `SignedPowerExcision`)**:
   - Uses `MeridionalCut.DiskLetters.existsUnique_placement`, `chainPlacement`, and `trace_ext` to
     construct `WordTracePlacement.toHom` directly from raw cyclic word evaluations vanishing on
     degenerate tails, and certifies `QuasiIso` via `WordConeReduction` (`cutRemainder` nilpotence
     on closed words and spanning target generators).
   - Builds `WordPlacedExcision.toSignedPowerExcision`, discharging `toPowerHom_unit`,
     `toPowerHom_stack_words`, `toPowerHom_stack`, `glue_quasiIso`, `glue_unit`, and
     `emptyIdentity_of_scalar` from word-level chain and cone reductions.
3. **Conditional `MeridionalExcisionPackage` → `AnnularHeartPackage` / C9 assembly**:
   - Connects `WordPlacedExcision` + `SignedCutPlacement` + `AnnularHeartWiring`
     (`BoundedHeartRealizationCompat` and `BoundedHeartDGInductionCompat`) to produce
     `AnnularTheory k`, `AnnularComparison G.gl2 A`, `scalar_comparison_of_boundedHeart`,
     `exists_comparison_of_boundedHeart`, and `exists_comparison_assembled_of_boundedHeart`,
     reducing `AnnularClosure.lean:39` cleanly to raw word-level placements.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Annular.MeridionalExcision

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DGCat Strict TensorProduct Annular

/-! ### Section 1: Canonical `SignedCutOperations` from `IdentityBandCut` & `DGBicat.trace` -/

section SignedCutIndexFacts

/-- Two `SignedCutIndex` witnesses for the same pair of signed boundary lists are equal. -/
theorem signedCutIndex_ext {P Q : List Bool} {i j : SignedCutIndex P Q} : i = j := by
  cases i with
  | mk p hp hw =>
    cases j with
    | mk q hq hqw =>
      have hpq : p = q := by omega
      subst hpq
      rfl

/-- `SignedCutIndex P Q` has at most one inhabitant. -/
theorem signedCutIndex_subsingleton (P Q : List Bool) : Subsingleton (SignedCutIndex P Q) :=
  ⟨fun _ _ => signedCutIndex_ext⟩

end SignedCutIndexFacts

section IdentityBandCutOperations

variable {k : Type} [CommRing k]

/-- The strict diagonal unit of `A.meridionalPowers` at a seam configuration `p` is the length-zero
insertion of the identity endomorphism of `A.idObj p` (paper X, lines 1757–1760, 4342–4343). -/
theorem meridionalPowers_id_eq_insertZero (A : Strict.DGBicat k) (p : A.Conf) :
    A.meridionalPowers.id p =
      Strict.Trace.insertZero (Strict.Bimodule.diagonal (A.Cat p p)) (A.idObj p)
        ((A.Cat p p).id (A.idObj p)) := by
  let M := A.tautologicalBimodule
  let T := Strict.DGBicat.StrictSeamTwist.identity A
  let x := A.identityClosure p
  let u := Strict.DGBicat.twistedTraceUnitCoefficient M T x
  have hunit : Strict.DGBicat.traceUnit M x =
      Strict.Trace.insertZero (A.identityCoefficient p p) (A.idObj p) u := by
    change (Strict.Trace.mapHom (Strict.DGBicat.identityToOrdinaryCoefficient M x x)).f
        (Strict.Trace.insertZero (Strict.DGBicat.twistedTraceCoefficient M T.toSeamTwist x x)
          (A.idObj p) u) = _
    exact Strict.Trace.mapHom_insertZero
      (Strict.DGBicat.identityToOrdinaryCoefficient M x x) (A.idObj p) u
  change (A.identityTraceMap p p).f (Strict.DGBicat.traceUnit M x) = _
  rw [hunit, A.identityTraceMap_insert p p (A.idObj p) u]
  refine congrArg (Strict.Trace.insertZero (Strict.Bimodule.diagonal (A.Cat p p)) (A.idObj p)) ?_
  have h1 : A.mul_id (A.idObj p) = A.id_mul (A.idObj p) := Subsingleton.elim _ _
  have h2 : (congrArg (fun b => (M.actL p p p).obj (b, A.idObj p)) (T.map_idObj p)).trans
      (M.id_actL (A.idObj p)) = A.mul_id (A.idObj p) := Subsingleton.elim _ _
  change ((A.Cat p p).castHom (A.id_mul (A.idObj p)) (A.mul_id (A.idObj p))).f
      (((A.Cat p p).castHom (M.actR_id (A.idObj p)).symm _).f ((A.Cat p p).id (A.idObj p))) =
    (A.Cat p p).id (A.idObj p)
  have hcomp := (A.Cat p p).castHom_comp (M.actR_id (A.idObj p)).symm (A.id_mul (A.idObj p))
    ((congrArg (fun b => (M.actL p p p).obj (b, A.idObj p)) (T.map_idObj p)).trans
      (M.id_actL (A.idObj p))).symm (A.mul_id (A.idObj p))
  have hret := LinearMap.congr_fun (congrArg GComplex.Hom.f hcomp) ((A.Cat p p).id (A.idObj p))
  exact hret.trans (by
    change ((A.Cat p p).castHom (rfl : A.idObj p = A.idObj p) (rfl : A.idObj p = A.idObj p)).f
        ((A.Cat p p).id (A.idObj p)) = (A.Cat p p).id (A.idObj p)
    rfl)

/-- Diagonal bimodule pushforward coefficient induced by a strict dg functor. -/
def diagonalPushCoeff {C D : DGCat k} (F : DGFunctor C D) :
    Strict.Bimodule.Hom (Strict.Bimodule.diagonal C)
      (((Strict.Bimodule.diagonal D).restrictSource F).restrictTarget F) where
  app a b := F.map a b
  natural_right a b d x f := F.map_comp a b d f x
  natural_left c d e g x := F.map_comp c d e x g

/-- Pushforward chain map on normalized diagonal traces induced by a strict dg functor. -/
def diagonalTracePush {C D : DGCat k} (F : DGFunctor C D) :
    GComplex.Hom
      (Strict.Trace.complex (Strict.Bimodule.diagonal C))
      (Strict.Trace.complex (Strict.Bimodule.diagonal D)) :=
  Strict.Trace.pushHom (diagonalPushCoeff F)

/-- `diagonalTracePush F` acts on length-zero insertions by applying `F` to the object and morphism.
-/
theorem diagonalTracePush_insertZero {C D : DGCat k} (F : DGFunctor C D) (a : C.Obj)
    (x : (C.Hom a a).V) :
    (diagonalTracePush F).f (Strict.Trace.insertZero (Strict.Bimodule.diagonal C) a x) =
      Strict.Trace.insertZero (Strict.Bimodule.diagonal D) (F.obj a) ((F.map a a).f x) :=
  Strict.Trace.pushHom_insertZero (diagonalPushCoeff F) a x

private theorem pushHom_diagonal_eq_id_of_eq {C : DGCat k} {H : DGFunctor C C}
    (hH : H = DGFunctor.id C)
    (ψ : Strict.Bimodule.Hom (Strict.Bimodule.diagonal C)
      (((Strict.Bimodule.diagonal C).restrictSource H).restrictTarget H))
    (happ : ∀ a b, (ψ.app a b).f = (H.map a b).f) :
    Strict.Trace.pushHom ψ =
      GComplex.Hom.id (Strict.Trace.complex (Strict.Bimodule.diagonal C)) := by
  subst hH
  have hψ : ψ = Strict.Trace.idPushCoefficient (Strict.Bimodule.diagonal C) := by
    cases ψ with
    | mk app nr nl =>
      congr 1
      funext a b
      exact GComplex.Hom.ext (happ a b)
  rw [hψ, Strict.Trace.pushHom_id]

/-- Strict inverse dg functors induce strict inverse pushforward maps on diagonal traces. -/
theorem diagonalTracePush_comp_inverse {C D : DGCat k} (F : DGFunctor C D) (G : DGFunctor D C)
    (hGF : G.compFunctor F = DGFunctor.id C) :
    (diagonalTracePush G).comp (diagonalTracePush F) =
      GComplex.Hom.id (Strict.Trace.complex (Strict.Bimodule.diagonal C)) := by
  unfold diagonalTracePush
  rw [← Strict.Trace.pushHom_comp]
  exact pushHom_diagonal_eq_id_of_eq hGF _ fun _ _ => rfl

end IdentityBandCutOperations

section BandBackedOperations

variable {k : Type} [Field k]

/-- A strict band dg bicategory backing the signed meridional cuts of a local `gl₂` disk theory
(paper F, lines 262–266; paper X, lines 1752–1765, 3982–3993). -/
structure BandBackedDisk (T : Gl2DiskTheory k) where
  /-- The strict dg bicategory of seam bands. -/
  bicat : Strict.DGBicat k
  /-- Seam configuration assigned to each signed boundary core list. -/
  conf : List Bool → bicat.Conf
  /-- Chain isomorphism from the normalized diagonal trace of the band category to the signed disk
  trace. -/
  toDiskTrace : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
    GComplex.Hom
      (Strict.Trace.complex (Strict.Bimodule.diagonal (bicat.Cat (conf P) (conf Q))))
      (i.chains T)
  /-- Inverse chain isomorphism from the signed disk trace back to the band trace. -/
  fromDiskTrace : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
    GComplex.Hom
      (i.chains T)
      (Strict.Trace.complex (Strict.Bimodule.diagonal (bicat.Cat (conf P) (conf Q))))
  /-- Left inverse law on normalized disk trace chains. -/
  toFromTrace : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
    (toDiskTrace i).comp (fromDiskTrace i) = GComplex.Hom.id (i.chains T)
  /-- Right inverse law on normalized band trace chains. -/
  fromToTrace : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
    (fromDiskTrace i).comp (toDiskTrace i) =
      GComplex.Hom.id
        (Strict.Trace.complex (Strict.Bimodule.diagonal (bicat.Cat (conf P) (conf Q))))

namespace BandBackedDisk

variable {T : Gl2DiskTheory k}

/-- Construct a `BandBackedDisk T` from mutually inverse strict dg functors between each band
category `bicat.Cat (conf P) (conf Q)` and the corresponding marked disk `T.disk i.pairs`. -/
def ofDGFunctorIso (bicat : Strict.DGBicat k) (conf : List Bool → bicat.Conf)
    (toDisk : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
      DGFunctor (bicat.Cat (conf P) (conf Q)) (T.disk i.pairs))
    (fromDisk : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
      DGFunctor (T.disk i.pairs) (bicat.Cat (conf P) (conf Q)))
    (toFrom : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
      (toDisk i).compFunctor (fromDisk i) = DGFunctor.id (T.disk i.pairs))
    (fromTo : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
      (fromDisk i).compFunctor (toDisk i) = DGFunctor.id (bicat.Cat (conf P) (conf Q))) :
    BandBackedDisk T where
  bicat := bicat
  conf := conf
  toDiskTrace i := diagonalTracePush (toDisk i)
  fromDiskTrace i := diagonalTracePush (fromDisk i)
  toFromTrace i := diagonalTracePush_comp_inverse (fromDisk i) (toDisk i) (toFrom i)
  fromToTrace i := diagonalTracePush_comp_inverse (toDisk i) (fromDisk i) (fromTo i)

private def traceEqHom {C D : DGCat k} (h : C = D) :
    GComplex.Hom
      (Strict.Trace.complex (Strict.Bimodule.diagonal C))
      (Strict.Trace.complex (Strict.Bimodule.diagonal D)) :=
  h ▸ GComplex.Hom.id (Strict.Trace.complex (Strict.Bimodule.diagonal C))

private theorem traceEqHom_comp_symm {C D : DGCat k} (h : C = D) :
    (traceEqHom h).comp (traceEqHom h.symm) =
      GComplex.Hom.id (Strict.Trace.complex (Strict.Bimodule.diagonal D)) := by
  subst h
  rfl

/-- Construct a `BandBackedDisk T` from strict equalities identifying each band category
`bicat.Cat (conf P) (conf Q)` with `T.disk i.pairs`. -/
def ofDiskEq (bicat : Strict.DGBicat k) (conf : List Bool → bicat.Conf)
    (diskEq : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
      bicat.Cat (conf P) (conf Q) = T.disk i.pairs) :
    BandBackedDisk T where
  bicat := bicat
  conf := conf
  toDiskTrace i := traceEqHom (diskEq i)
  fromDiskTrace i := traceEqHom (diskEq i).symm
  toFromTrace i := traceEqHom_comp_symm (diskEq i)
  fromToTrace i := traceEqHom_comp_symm (diskEq i).symm

variable (B : BandBackedDisk T)

/-- Applying `toDiskTrace` after `fromDiskTrace` is the identity on disk trace chains. -/
theorem toFromTrace_apply {P Q : List Bool} (i : SignedCutIndex P Q) (x : (i.chains T).V) :
    (B.toDiskTrace i).f ((B.fromDiskTrace i).f x) = x :=
  LinearMap.congr_fun (congrArg GComplex.Hom.f (B.toFromTrace i)) x

/-- Applying `fromDiskTrace` after `toDiskTrace` is the identity on band trace chains. -/
theorem fromToTrace_apply {P Q : List Bool} (i : SignedCutIndex P Q)
    (x : (Strict.Trace.complex
      (Strict.Bimodule.diagonal (B.bicat.Cat (B.conf P) (B.conf Q)))).V) :
    (B.fromDiskTrace i).f ((B.toDiskTrace i).f x) = x :=
  LinearMap.congr_fun (congrArg GComplex.Hom.f (B.fromToTrace i)) x

/-- Canonical `SignedCutOperations T` induced by `IdentityBandCut` (`identityCoefficientToDiagonal`
and `identityTraceMap`), `Trace.insertZero`, and `DGBicat.traceComp` (`meridionalComp`)
(paper F, lines 262–266; paper X, lines 1752–1765, 3982–3993). -/
def toSignedCutOperations : SignedCutOperations T where
  unit {P} i := (B.toDiskTrace i).f (B.bicat.meridionalPowers.id (B.conf P))
  closed_unit {P} i :=
    (B.toDiskTrace i).map_closed (B.bicat.meridionalPowers.id_closed (B.conf P))
  stack {P Q R} i j l :=
    (B.toDiskTrace l).comp
      ((B.bicat.meridionalComp (B.conf P) (B.conf Q) (B.conf R)).comp
        ((B.fromDiskTrace j).tensorMap (B.fromDiskTrace i)))

/-- The canonical band-backed unit chain has bidegree `(0, 0)`. -/
theorem unit_deg {P : List Bool} (i : SignedCutIndex P P) :
    B.toSignedCutOperations.unit i ∈ (i.chains T).deg 0 0 :=
  (B.toDiskTrace i).deg_le 0 0 (B.bicat.meridionalPowers.id_deg (B.conf P))

/-- The canonical band-backed unit chain is the image under `toDiskTrace` of the length-zero
identity insertion `Trace.insertZero _ (idObj (conf P)) (id _)`. -/
theorem unit_eq_insertZero {P : List Bool} (i : SignedCutIndex P P) :
    B.toSignedCutOperations.unit i =
      (B.toDiskTrace i).f
        (Strict.Trace.insertZero (Strict.Bimodule.diagonal (B.bicat.Cat (B.conf P) (B.conf P)))
          (B.bicat.idObj (B.conf P))
          ((B.bicat.Cat (B.conf P) (B.conf P)).id (B.bicat.idObj (B.conf P)))) :=
  congrArg (B.toDiskTrace i).f (meridionalPowers_id_eq_insertZero B.bicat (B.conf P))

/-- For a `BandBackedDisk` built from strict dg functor isomorphisms, the canonical unit chain is
literally `Trace.insertZero` of the identity on the image of `idObj (conf P)`. -/
theorem ofDGFunctorIso_unit_eq_insertZero (bicat : Strict.DGBicat k) (conf : List Bool → bicat.Conf)
    (toDisk : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
      DGFunctor (bicat.Cat (conf P) (conf Q)) (T.disk i.pairs))
    (fromDisk : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
      DGFunctor (T.disk i.pairs) (bicat.Cat (conf P) (conf Q)))
    (toFrom : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
      (toDisk i).compFunctor (fromDisk i) = DGFunctor.id (T.disk i.pairs))
    (fromTo : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
      (fromDisk i).compFunctor (toDisk i) = DGFunctor.id (bicat.Cat (conf P) (conf Q)))
    {P : List Bool} (i : SignedCutIndex P P) :
    (ofDGFunctorIso bicat conf toDisk fromDisk toFrom fromTo).toSignedCutOperations.unit i =
      Strict.Trace.insertZero (Strict.Bimodule.diagonal (T.disk i.pairs))
        ((toDisk i).obj (bicat.idObj (conf P)))
        ((T.disk i.pairs).id ((toDisk i).obj (bicat.idObj (conf P)))) := by
  rw [unit_eq_insertZero]
  exact (diagonalTracePush_insertZero (toDisk i) (bicat.idObj (conf P))
    ((bicat.Cat (conf P) (conf P)).id (bicat.idObj (conf P)))).trans
    (congrArg (Strict.Trace.insertZero (Strict.Bimodule.diagonal (T.disk i.pairs))
      ((toDisk i).obj (bicat.idObj (conf P)))) ((toDisk i).map_id (bicat.idObj (conf P))))

/-- Explicit evaluation of `B.toSignedCutOperations.stack` on pure tensors in terms of
`DGBicat.traceComp`, `identityTraceMap`, and `identityTraceInv`. -/
theorem stack_apply {P Q R : List Bool} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) (g : (j.chains T).V) (f : (i.chains T).V) :
    (B.toSignedCutOperations.stack i j l).f (g ⊗ₜ[k] f) =
      (B.toDiskTrace l).f
        ((B.bicat.identityTraceMap (B.conf P) (B.conf R)).f
          ((Strict.DGBicat.traceComp B.bicat.tautologicalBimodule
            (B.bicat.identityClosure (B.conf P))
            (B.bicat.identityClosure (B.conf Q))
            (B.bicat.identityClosure (B.conf R))).f
            ((B.bicat.identityTraceInv (B.conf Q) (B.conf R)).f ((B.fromDiskTrace j).f g) ⊗ₜ[k]
              (B.bicat.identityTraceInv (B.conf P) (B.conf Q)).f ((B.fromDiskTrace i).f f)))) := by
  change (B.toDiskTrace l).f ((B.bicat.meridionalComp (B.conf P) (B.conf Q) (B.conf R)).f
    (((B.fromDiskTrace j).tensorMap (B.fromDiskTrace i)).f (g ⊗ₜ[k] f))) = _
  rw [GComplex.Hom.tensorMap_tmul, B.bicat.meridionalComp_apply]
  rfl

/-- Left unit law for `B.toSignedCutOperations.stack` on all normalized chains. -/
theorem stack_unit_left {P Q : List Bool} (i : SignedCutIndex P Q) (j : SignedCutIndex Q Q)
    (f : (i.chains T).V) :
    (B.toSignedCutOperations.stack i j i).f (B.toSignedCutOperations.unit j ⊗ₜ[k] f) = f := by
  change (B.toDiskTrace i).f ((B.bicat.meridionalComp (B.conf P) (B.conf Q) (B.conf Q)).f
    (((B.fromDiskTrace j).tensorMap (B.fromDiskTrace i)).f
      ((B.toDiskTrace j).f (B.bicat.meridionalPowers.id (B.conf Q)) ⊗ₜ[k] f))) = f
  rw [GComplex.Hom.tensorMap_tmul, B.fromToTrace_apply j]
  exact (congrArg (B.toDiskTrace i).f
    (B.bicat.meridionalPowers.id_comp (B.conf P) (B.conf Q) ((B.fromDiskTrace i).f f))).trans
    (B.toFromTrace_apply i f)

/-- Right unit law for `B.toSignedCutOperations.stack` on all normalized chains. -/
theorem stack_unit_right {P Q : List Bool} (i : SignedCutIndex P P) (j : SignedCutIndex P Q)
    (g : (j.chains T).V) :
    (B.toSignedCutOperations.stack i j j).f (g ⊗ₜ[k] B.toSignedCutOperations.unit i) = g := by
  change (B.toDiskTrace j).f ((B.bicat.meridionalComp (B.conf P) (B.conf P) (B.conf Q)).f
    (((B.fromDiskTrace j).tensorMap (B.fromDiskTrace i)).f
      (g ⊗ₜ[k] (B.toDiskTrace i).f (B.bicat.meridionalPowers.id (B.conf P))))) = g
  rw [GComplex.Hom.tensorMap_tmul, B.fromToTrace_apply i]
  exact (congrArg (B.toDiskTrace j).f
    (B.bicat.meridionalPowers.comp_id (B.conf P) (B.conf Q) ((B.fromDiskTrace j).f g))).trans
    (B.toFromTrace_apply j g)

/-- Strict associativity of `B.toSignedCutOperations.stack` on all normalized chains
(paper F, lines 262–266, 562–576). -/
theorem stack_assoc {P Q R S : List Bool} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex R S) (ij : SignedCutIndex P R) (jl : SignedCutIndex Q S)
    (ijl : SignedCutIndex P S) (f : (i.chains T).V) (g : (j.chains T).V) (h : (l.chains T).V) :
    (B.toSignedCutOperations.stack i jl ijl).f
        ((B.toSignedCutOperations.stack j l jl).f (h ⊗ₜ[k] g) ⊗ₜ[k] f) =
      (B.toSignedCutOperations.stack ij l ijl).f
        (h ⊗ₜ[k] (B.toSignedCutOperations.stack i j ij).f (g ⊗ₜ[k] f)) := by
  change (B.toDiskTrace ijl).f ((B.bicat.meridionalComp (B.conf P) (B.conf Q) (B.conf S)).f
    (((B.fromDiskTrace jl).tensorMap (B.fromDiskTrace i)).f
      ((B.toDiskTrace jl).f ((B.bicat.meridionalComp (B.conf Q) (B.conf R) (B.conf S)).f
        (((B.fromDiskTrace l).tensorMap (B.fromDiskTrace j)).f (h ⊗ₜ[k] g))) ⊗ₜ[k] f))) =
    (B.toDiskTrace ijl).f ((B.bicat.meridionalComp (B.conf P) (B.conf R) (B.conf S)).f
      (((B.fromDiskTrace l).tensorMap (B.fromDiskTrace ij)).f
        (h ⊗ₜ[k] (B.toDiskTrace ij).f ((B.bicat.meridionalComp (B.conf P) (B.conf Q) (B.conf R)).f
          (((B.fromDiskTrace j).tensorMap (B.fromDiskTrace i)).f (g ⊗ₜ[k] f))))))
  simp only [GComplex.Hom.tensorMap_tmul, B.fromToTrace_apply]
  exact congrArg (B.toDiskTrace ijl).f
    (B.bicat.meridionalPowers.assoc (B.conf P) (B.conf Q) (B.conf R) (B.conf S)
      ((B.fromDiskTrace i).f f) ((B.fromDiskTrace j).f g) ((B.fromDiskTrace l).f h))

end BandBackedDisk

end BandBackedOperations

section MarkedContractCompatibility

variable {k : Type} [Field k] (G : DerivedGluingTheory k)

/-- Tensor product of two meridional collar contractions is a quasi-isomorphism on all normalized
chains (paper F, lines 572–576; paper X, lines 1752–1756). -/
theorem contractTensor_quasiIso (m n : ℕ) :
    ((MarkedMeridionalCut.contract G m).tensorMap (MarkedMeridionalCut.contract G n)).QuasiIso :=
  GComplex.Hom.tensorMap_quasiIso
    (MarkedMeridionalCut.contract_quasiIso G m) (MarkedMeridionalCut.contract_quasiIso G n)

/-- Precompose a signed cut stacking map with product-collar contraction on both inputs
(paper F, lines 263–266, 572–576). -/
def collaredStack (op : SignedCutOperations G.gl2) {P Q R : List Bool}
    (i : SignedCutIndex P Q) (j : SignedCutIndex Q R) (l : SignedCutIndex P R) :
    GComplex.Hom
      ((Strict.Trace.complex
        ((Strict.Bimodule.diagonal (G.gl2.disk j.pairs)).tensor
          (Strict.Bimodule.diagonal (G.gl2.disk j.pairs)))).tensor
        (Strict.Trace.complex
          ((Strict.Bimodule.diagonal (G.gl2.disk i.pairs)).tensor
            (Strict.Bimodule.diagonal (G.gl2.disk i.pairs)))))
      (l.chains G.gl2) :=
  (op.stack i j l).comp
    ((MarkedMeridionalCut.contract G j.pairs).tensorMap (MarkedMeridionalCut.contract G i.pairs))

/-- Explicit evaluation of `collaredStack` on pure tensors. -/
theorem collaredStack_apply (op : SignedCutOperations G.gl2) {P Q R : List Bool}
    (i : SignedCutIndex P Q) (j : SignedCutIndex Q R) (l : SignedCutIndex P R) (g f) :
    (collaredStack G op i j l).f (g ⊗ₜ[k] f) =
      (op.stack i j l).f
        ((MarkedMeridionalCut.contract G j.pairs).f g ⊗ₜ[k]
          (MarkedMeridionalCut.contract G i.pairs).f f) :=
  congrArg (op.stack i j l).f (GComplex.Hom.tensorMap_tmul _ _ g f)

/-- On transverse collared pairs at length zero, `collaredStack` contracts each factor to disk
composition in its given order via `MarkedMeridionalCut.contract_pair` and then applies `op.stack`
(paper F, lines 561–576). -/
theorem collaredStack_pair (op : SignedCutOperations G.gl2) {P Q R : List Bool}
    (i : SignedCutIndex P Q) (j : SignedCutIndex Q R) (l : SignedCutIndex P R)
    (a b : (G.gl2.disk i.pairs).Obj) (f₁ : ((G.gl2.disk i.pairs).Hom a b).V)
    (f₂ : ((G.gl2.disk i.pairs).Hom b a).V)
    (c d : (G.gl2.disk j.pairs).Obj) (g₁ : ((G.gl2.disk j.pairs).Hom c d).V)
    (g₂ : ((G.gl2.disk j.pairs).Hom d c).V) :
    let Δi := Strict.Bimodule.diagonal (G.gl2.disk i.pairs)
    let Δj := Strict.Bimodule.diagonal (G.gl2.disk j.pairs)
    (collaredStack G op i j l).f
        (Strict.Trace.insertZero (Δj.tensor Δj) c
            ((barPair ((G.gl2.disk j.pairs).coyoneda c) (Δj.left c) d).f (g₂ ⊗ₜ[k] g₁)) ⊗ₜ[k]
          Strict.Trace.insertZero (Δi.tensor Δi) a
            ((barPair ((G.gl2.disk i.pairs).coyoneda a) (Δi.left a) b).f (f₂ ⊗ₜ[k] f₁))) =
      (op.stack i j l).f
        (Strict.Trace.insertZero Δj c ((G.gl2.disk j.pairs).compL c d c g₂ g₁) ⊗ₜ[k]
          Strict.Trace.insertZero Δi a ((G.gl2.disk i.pairs).compL a b a f₂ f₁)) := by
  dsimp only
  rw [collaredStack_apply, MarkedMeridionalCut.contract_pair, MarkedMeridionalCut.contract_pair]

/-- On cohomology, stacking contracted `MarkedMeridionalCut.collaredPair` classes of rounded ball
skeins agrees with stacking their length-zero disk composites (paper F, lines 263–266, 572–576,
1294–1302). -/
theorem collaredStack_collaredPair (op : SignedCutOperations G.gl2) {P Q R : List Bool}
    (i : SignedCutIndex P Q) (j : SignedCutIndex Q R) (l : SignedCutIndex P R)
    (a b : Matching i.pairs) (x : MarkedMeridionalCut.Rounded G a b)
    (y : MarkedMeridionalCut.Rounded G b a)
    (c d : Matching j.pairs) (u : MarkedMeridionalCut.Rounded G c d)
    (v : MarkedMeridionalCut.Rounded G d c) :
    let Di := G.gl2.disk i.pairs
    let Dj := G.gl2.disk j.pairs
    (collaredStack G op i j l).mapH₂
        (MarkedMeridionalCut.collaredPair G c d u v)
        (MarkedMeridionalCut.collaredPair G a b x y) =
      (op.stack i j l).mapH₂
        ((Strict.Trace.insertZeroHom (Strict.Bimodule.diagonal Dj) (G.gl2.web c)).mapH
          ((Dj.comp (G.gl2.web c) (G.gl2.web d) (G.gl2.web c)).mapH₂
            (MarkedMeridionalCut.unbend G d c v) (MarkedMeridionalCut.unbend G c d u)))
        ((Strict.Trace.insertZeroHom (Strict.Bimodule.diagonal Di) (G.gl2.web a)).mapH
          ((Di.comp (G.gl2.web a) (G.gl2.web b) (G.gl2.web a)).mapH₂
            (MarkedMeridionalCut.unbend G b a y) (MarkedMeridionalCut.unbend G a b x))) := by
  dsimp only
  obtain ⟨ξ, hξ, hξeq⟩ := GComplex.exists_cls (MarkedMeridionalCut.collaredPair G c d u v)
  obtain ⟨η, hη, hηeq⟩ := GComplex.exists_cls (MarkedMeridionalCut.collaredPair G a b x y)
  have hL : (collaredStack G op i j l).mapH₂
      (MarkedMeridionalCut.collaredPair G c d u v)
      (MarkedMeridionalCut.collaredPair G a b x y) =
      (op.stack i j l).mapH₂
        ((MarkedMeridionalCut.contract G j.pairs).mapH
          (MarkedMeridionalCut.collaredPair G c d u v))
        ((MarkedMeridionalCut.contract G i.pairs).mapH
          (MarkedMeridionalCut.collaredPair G a b x y)) := by
    rw [← hξeq, ← hηeq]
    simp only [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls]
    exact GComplex.cls_congr _ _ _ (collaredStack_apply G op i j l ξ η)
  rw [hL, MarkedMeridionalCut.contract_collaredPair, MarkedMeridionalCut.contract_collaredPair]

/-- Contracting two successive product collars on the outer factor before stacking is invariant
under reassociation, via `MarkedMeridionalCut.contract_twice` (paper F, lines 263–266). -/
theorem collaredStack_contract_twice_left (op : SignedCutOperations G.gl2) {P Q R : List Bool}
    (i : SignedCutIndex P Q) (j : SignedCutIndex Q R) (l : SignedCutIndex P R) :
    let Δj := Strict.Bimodule.diagonal (G.gl2.disk j.pairs)
    (collaredStack G op i j l).comp
        (((Strict.Trace.mapHom
            ((Strict.Bimodule.rightUnitHom Δj).tensor (Strict.Bimodule.Hom.id Δj))).comp
          (Strict.Trace.mapHom (Strict.Bimodule.associatorInvHom Δj Δj Δj))).tensorMap
          (GComplex.Hom.id _)) =
      (collaredStack G op i j l).comp
        ((Strict.Trace.mapHom
            ((Strict.Bimodule.Hom.id Δj).tensor (Strict.Bimodule.rightUnitHom Δj))).tensorMap
          (GComplex.Hom.id _)) := by
  dsimp only
  apply GComplex.Hom.ext
  refine TensorProduct.ext' fun x y => ?_
  change (op.stack i j l).f
      ((((MarkedMeridionalCut.contract G j.pairs).comp
          (Strict.Trace.mapHom
            ((Strict.Bimodule.rightUnitHom _).tensor (Strict.Bimodule.Hom.id _)))).comp
          (Strict.Trace.mapHom (Strict.Bimodule.associatorInvHom _ _ _))).f x ⊗ₜ[k]
        (MarkedMeridionalCut.contract G i.pairs).f y) =
    (op.stack i j l).f
      (((MarkedMeridionalCut.contract G j.pairs).comp
          (Strict.Trace.mapHom
            ((Strict.Bimodule.Hom.id _).tensor (Strict.Bimodule.rightUnitHom _)))).f x ⊗ₜ[k]
        (MarkedMeridionalCut.contract G i.pairs).f y)
  rw [MarkedMeridionalCut.contract_twice G j.pairs]

/-- Contracting two successive product collars on the inner factor before stacking is invariant
under reassociation, via `MarkedMeridionalCut.contract_twice` (paper F, lines 263–266). -/
theorem collaredStack_contract_twice_right (op : SignedCutOperations G.gl2) {P Q R : List Bool}
    (i : SignedCutIndex P Q) (j : SignedCutIndex Q R) (l : SignedCutIndex P R) :
    let Δi := Strict.Bimodule.diagonal (G.gl2.disk i.pairs)
    (collaredStack G op i j l).comp
        ((GComplex.Hom.id _).tensorMap
          ((Strict.Trace.mapHom
              ((Strict.Bimodule.rightUnitHom Δi).tensor (Strict.Bimodule.Hom.id Δi))).comp
            (Strict.Trace.mapHom (Strict.Bimodule.associatorInvHom Δi Δi Δi)))) =
      (collaredStack G op i j l).comp
        ((GComplex.Hom.id _).tensorMap
          (Strict.Trace.mapHom
            ((Strict.Bimodule.Hom.id Δi).tensor (Strict.Bimodule.rightUnitHom Δi)))) := by
  dsimp only
  apply GComplex.Hom.ext
  refine TensorProduct.ext' fun x y => ?_
  change (op.stack i j l).f
      ((MarkedMeridionalCut.contract G j.pairs).f x ⊗ₜ[k]
        (((MarkedMeridionalCut.contract G i.pairs).comp
          (Strict.Trace.mapHom
            ((Strict.Bimodule.rightUnitHom _).tensor (Strict.Bimodule.Hom.id _)))).comp
          (Strict.Trace.mapHom (Strict.Bimodule.associatorInvHom _ _ _))).f y) =
    (op.stack i j l).f
      ((MarkedMeridionalCut.contract G j.pairs).f x ⊗ₜ[k]
        ((MarkedMeridionalCut.contract G i.pairs).comp
          (Strict.Trace.mapHom
            ((Strict.Bimodule.Hom.id _).tensor (Strict.Bimodule.rightUnitHom _)))).f y)
  rw [MarkedMeridionalCut.contract_twice G i.pairs]

/-- Associativity of triple collared stacks for band-backed `SignedCutOperations`. -/
theorem bandBacked_collaredStack_assoc (B : BandBackedDisk G.gl2) {P Q R S : List Bool}
    (i : SignedCutIndex P Q) (j : SignedCutIndex Q R) (l : SignedCutIndex R S)
    (ij : SignedCutIndex P R) (jl : SignedCutIndex Q S) (ijl : SignedCutIndex P S)
    (f g h) :
    (B.toSignedCutOperations.stack i jl ijl).f
        ((collaredStack G B.toSignedCutOperations j l jl).f (h ⊗ₜ[k] g) ⊗ₜ[k]
          (MarkedMeridionalCut.contract G i.pairs).f f) =
      (B.toSignedCutOperations.stack ij l ijl).f
        ((MarkedMeridionalCut.contract G l.pairs).f h ⊗ₜ[k]
          (collaredStack G B.toSignedCutOperations i j ij).f (g ⊗ₜ[k] f)) := by
  rw [collaredStack_apply, collaredStack_apply]
  exact B.stack_assoc i j l ij jl ijl _ _ _

end MarkedContractCompatibility

/-! ### Section 2: Word-Level `SignedPowerExcision` Constructor (`WordPlacedExcision`) -/

section WordLevelPlacement

variable {k : Type} [CommRing k]

/-- Assemble raw cyclic tail evaluations across all bar lengths and base objects into a linear map
out of `Strict.Trace.rawComplex (Strict.Bimodule.diagonal C)`. -/
def rawTraceEval {C : DGCat k} {V : Type} [AddCommGroup V] [Module k V]
    (read : ∀ (n : ℕ) (a : C.Obj),
      (barT ((Strict.Bimodule.diagonal C).left a) n a).V →ₗ[k] V) :
    (Strict.Trace.rawComplex (Strict.Bimodule.diagonal C)).V →ₗ[k] V :=
  letI := Classical.decEq C.Obj
  DirectSum.toModule k ℕ V fun n => DirectSum.toModule k C.Obj V (read n)

/-- Evaluating `rawTraceEval` on a raw cyclic summand recovers the corresponding tail map `read`. -/
theorem rawTraceEval_incl {C : DGCat k} {V : Type} [AddCommGroup V] [Module k V]
    (read : ∀ (n : ℕ) (a : C.Obj),
      (barT ((Strict.Bimodule.diagonal C).left a) n a).V →ₗ[k] V)
    (n : ℕ) (a : C.Obj) (x : (barT ((Strict.Bimodule.diagonal C).left a) n a).V) :
    rawTraceEval read
        (GComplex.sumIncl (Strict.Trace.rawLayerComplex (Strict.Bimodule.diagonal C)) n
          (GComplex.sumIncl (fun b => barT ((Strict.Bimodule.diagonal C).left b) n b) a x)) =
      read n a x := by
  let := Classical.decEq C.Obj
  let Δ := Strict.Bimodule.diagonal C
  let z := DirectSum.lof k C.Obj (fun b => (barT (Δ.left b) n b).V) a x
  have hinner : GComplex.sumIncl (fun b => barT (Δ.left b) n b) a x = z :=
    lof_dec_irrel (k := k) (N := fun b => (barT (Δ.left b) n b).V) _ _ a x
  have houter : GComplex.sumIncl (Strict.Trace.rawLayerComplex Δ) n z =
      DirectSum.lof k ℕ (Strict.Trace.RawLayer Δ) n z :=
    lof_dec_irrel (k := k) (N := Strict.Trace.RawLayer Δ) _ _ n z
  rw [hinner, houter]
  exact (DirectSum.toModule_lof k (M := Strict.Trace.RawLayer Δ) n z).trans
    (DirectSum.toModule_lof k (M := fun b => (barT (Δ.left b) n b).V) a x)

/-- If every raw tail evaluation `read n a` preserves bidegree `(h, q)`, then `rawTraceEval read`
sends `(Strict.Trace.rawComplex Δ).deg h q` into `X.deg h q`. -/
theorem rawTraceEval_deg {C : DGCat k} {X : GComplex k}
    (read : ∀ (n : ℕ) (a : C.Obj),
      (barT ((Strict.Bimodule.diagonal C).left a) n a).V →ₗ[k] X.V)
    (rawDeg : ∀ (n : ℕ) (a : C.Obj) (h q : ℤ),
      (barT ((Strict.Bimodule.diagonal C).left a) n a).deg h q ≤ (X.deg h q).comap (read n a))
    (h q : ℤ) :
    (Strict.Trace.rawComplex (Strict.Bimodule.diagonal C)).deg h q ≤
      (X.deg h q).comap (rawTraceEval read) := by
  let Δ := Strict.Bimodule.diagonal C
  refine GComplex.sum_deg_le (S := (X.deg h q).comap (rawTraceEval read)) fun n y hy => ?_
  refine (GComplex.sum_deg_le
    (S := ((X.deg h q).comap (rawTraceEval read)).comap
      (GComplex.sumIncl (Strict.Trace.rawLayerComplex Δ) n))
    fun a x hx => ?_) hy
  change rawTraceEval read
      (GComplex.sumIncl (Strict.Trace.rawLayerComplex Δ) n
        (GComplex.sumIncl (fun b => barT (Δ.left b) n b) a x)) ∈ X.deg h q
  rw [rawTraceEval_incl]
  exact rawDeg n a h q hx

private theorem rawTail_ext {C : DGCat k} {S : MeridionalCut.DiskLetters C}
    {V : Type} [AddCommGroup V] [Module k V] {a b : C.Obj} {n : ℕ}
    {f g : (barT ((Strict.Bimodule.diagonal C).left a) n b).V →ₗ[k] V}
    (test : ∀ w : S.Word a n b, f w.raw = g w.raw) : f = g := by
  induction n generalizing b with
  | zero => exact LinearMap.ext_on (S.span a b) fun x hx => test (.coeff ⟨x, hx⟩)
  | succ n ih =>
    refine barStep_ext fun b' u x => ?_
    let put := barGen C (barT ((Strict.Bimodule.diagonal C).left a) n) b b'
    exact LinearMap.congr_fun (LinearMap.ext_on (f := f ∘ₗ put.flip x) (g := g ∘ₗ put.flip x)
      (S.span b' b) (fun z hz => LinearMap.congr_fun
        (ih (f := f ∘ₗ put z) (g := g ∘ₗ put z) (fun t => test (.cons ⟨z, hz⟩ t))) x)) u

/-- Raw cyclic word evaluations on a disk category `C` vanishing on degenerate tails, preserving
bidegrees, and respecting the cyclic differential on geometric words (paper F, lines 549–576;
paper X, lines 1752–1760). -/
structure WordTracePlacement {C : DGCat k} (S : MeridionalCut.DiskLetters C) (X : GComplex k) where
  /-- Raw evaluation on cyclic bar tails of length `n` based at `a`. -/
  read : ∀ (n : ℕ) (a : C.Obj),
    (barT ((Strict.Bimodule.diagonal C).left a) n a).V →ₗ[k] X.V
  /-- Vanishing on degenerate open tails carrying scalar identity slots. -/
  vanishesDegen : ∀ (n : ℕ) (a : C.Obj),
    Strict.Trace.VanishesOnDegenTail (Strict.Bimodule.diagonal C) a n (read n a)
  /-- Raw bidegree preservation on every cyclic tail summand. -/
  rawDeg : ∀ (n : ℕ) (a : C.Obj) (h q : ℤ),
    (barT ((Strict.Bimodule.diagonal C).left a) n a).deg h q ≤ (X.deg h q).comap (read n a)
  /-- Agreement of the cyclic differential on every closed geometric word `w : S.Word a n a`. -/
  wordDiff : ∀ (n : ℕ) (a : C.Obj) (w : S.Word a n a),
    rawTraceEval read
        ((Strict.Trace.rawComplex (Strict.Bimodule.diagonal C)).d
          (GComplex.sumIncl (Strict.Trace.rawLayerComplex (Strict.Bimodule.diagonal C)) n
            (GComplex.sumIncl
              (fun b => barT ((Strict.Bimodule.diagonal C).left b) n b) a w.raw))) =
      X.d (read n a w.raw)

namespace WordTracePlacement

variable {C : DGCat k} {S : MeridionalCut.DiskLetters C} {X : GComplex k}
  (W : WordTracePlacement S X)

/-- Unique linear map on normalized diagonal trace chains descended from `W.read` via
`DiskLetters.existsUnique_placement`. -/
def toLinearMap : (Strict.Trace.complex (Strict.Bimodule.diagonal C)).V →ₗ[k] X.V :=
  (S.existsUnique_placement W.read W.vanishesDegen).choose

/-- On every closed geometric word, `W.toLinearMap` evaluates to `W.read n a w.raw`. -/
theorem toLinearMap_close (n : ℕ) (a : C.Obj) (w : S.Word a n a) :
    W.toLinearMap w.close = W.read n a w.raw :=
  (S.existsUnique_placement W.read W.vanishesDegen).choose_spec.1 n a w

/-- On every raw cyclic chain `z`, evaluating `W.toLinearMap` after normalization agrees with
`rawTraceEval W.read z`. -/
theorem toLinearMap_normalize (z : (Strict.Trace.rawComplex (Strict.Bimodule.diagonal C)).V) :
    W.toLinearMap (Strict.Trace.normalize (Strict.Bimodule.diagonal C) z) =
      rawTraceEval W.read z := by
  let Δ := Strict.Bimodule.diagonal C
  suffices h : W.toLinearMap ∘ₗ Strict.Trace.normalize Δ = rawTraceEval W.read from
    LinearMap.congr_fun h z
  refine GComplex.sum_ext fun n y => ?_
  refine LinearMap.congr_fun (GComplex.sum_ext
    (f := (W.toLinearMap ∘ₗ Strict.Trace.normalize Δ) ∘ₗ
      GComplex.sumIncl (Strict.Trace.rawLayerComplex Δ) n)
    (g := rawTraceEval W.read ∘ₗ GComplex.sumIncl (Strict.Trace.rawLayerComplex Δ) n)
    fun a x => ?_) y
  let lift := GComplex.sumIncl (Strict.Trace.rawLayerComplex Δ) n ∘ₗ
    GComplex.sumIncl (fun b => barT (Δ.left b) n b) a
  exact LinearMap.congr_fun (rawTail_ext (S := S)
    (f := W.toLinearMap ∘ₗ Strict.Trace.normalize Δ ∘ₗ lift)
    (g := rawTraceEval W.read ∘ₗ lift) fun w => by
      change W.toLinearMap w.close =
        rawTraceEval W.read
          (GComplex.sumIncl (Strict.Trace.rawLayerComplex Δ) n
            (GComplex.sumIncl (fun b => barT (Δ.left b) n b) a w.raw))
      rw [W.toLinearMap_close n a w, rawTraceEval_incl]) x

/-- On every length-zero insertion `Trace.insertZero Δ a x`, `W.toLinearMap` evaluates to
`W.read 0 a x`. -/
theorem toLinearMap_insertZero (a : C.Obj) (x : (C.Hom a a).V) :
    W.toLinearMap (Strict.Trace.insertZero (Strict.Bimodule.diagonal C) a x) = W.read 0 a x := by
  let Δ := Strict.Bimodule.diagonal C
  let z₀ := GComplex.sumIncl (Strict.Trace.rawLayerComplex Δ) 0
    (GComplex.sumIncl (fun b => barT (Δ.left b) 0 b) a x)
  have hnorm : Strict.Trace.normalize Δ z₀ = Strict.Trace.insertZero Δ a x :=
    (Strict.Trace.normalize_incl Δ 0 _).trans
      ((congrArg (GComplex.sumIncl (Strict.Trace.layerComplex Δ) 0)
        (Strict.Trace.normalizeLayer_incl Δ 0 a x)).trans
        (Strict.Trace.insertZero_eq_sumIncl Δ a x).symm)
  rw [← hnorm, W.toLinearMap_normalize z₀]
  exact rawTraceEval_incl W.read 0 a x

/-- `W.toLinearMap` preserves every bidegree `(h, q)` on normalized trace chains. -/
theorem toLinearMap_deg (h q : ℤ) :
    (Strict.Trace.complex (Strict.Bimodule.diagonal C)).deg h q ≤
      (X.deg h q).comap W.toLinearMap := by
  let Δ := Strict.Bimodule.diagonal C
  intro x hx
  obtain ⟨z, hz, rfl⟩ := (Strict.Trace.normalizeChainHom Δ).surjective_deg
    (Strict.Trace.normalize_surjective Δ) h q x hx
  change W.toLinearMap (Strict.Trace.normalize Δ z) ∈ X.deg h q
  rw [W.toLinearMap_normalize z]
  exact rawTraceEval_deg W.read W.rawDeg h q hz

/-- `W.toLinearMap` commutes with the normalized cyclic differential on every closed word. -/
theorem toLinearMap_d_close (n : ℕ) (a : C.Obj) (w : S.Word a n a) :
    W.toLinearMap ((Strict.Trace.complex (Strict.Bimodule.diagonal C)).d w.close) =
      X.d (W.toLinearMap w.close) := by
  let Δ := Strict.Bimodule.diagonal C
  let z := GComplex.sumIncl (Strict.Trace.rawLayerComplex Δ) n
    (GComplex.sumIncl (fun b => barT (Δ.left b) n b) a w.raw)
  have hd : (Strict.Trace.complex Δ).d w.close =
      Strict.Trace.normalize Δ ((Strict.Trace.rawComplex Δ).d z) :=
    ((Strict.Trace.normalizeChainHom Δ).comm_apply z).symm
  rw [hd, W.toLinearMap_normalize, W.toLinearMap_close]
  exact W.wordDiff n a w

/-- Bigraded chain map out of `Strict.Trace.complex (Strict.Bimodule.diagonal C)` built from raw
cyclic word evaluations via `DiskLetters.chainPlacement`. -/
def toHom : GComplex.Hom (Strict.Trace.complex (Strict.Bimodule.diagonal C)) X :=
  S.chainPlacement W.toLinearMap W.toLinearMap_deg W.toLinearMap_d_close

/-- `W.toHom` evaluates on every closed geometric word as `W.read n a w.raw`. -/
theorem toHom_close (n : ℕ) (a : C.Obj) (w : S.Word a n a) :
    W.toHom.f w.close = W.read n a w.raw :=
  W.toLinearMap_close n a w

/-- `W.toHom` composed with normalization equals `rawTraceEval W.read`. -/
theorem toHom_normalize (z : (Strict.Trace.rawComplex (Strict.Bimodule.diagonal C)).V) :
    W.toHom.f (Strict.Trace.normalize (Strict.Bimodule.diagonal C) z) = rawTraceEval W.read z :=
  W.toLinearMap_normalize z

/-- `W.toHom` evaluates on every length-zero insertion as `W.read 0 a x`. -/
theorem toHom_insertZero (a : C.Obj) (x : (C.Hom a a).V) :
    W.toHom.f (Strict.Trace.insertZero (Strict.Bimodule.diagonal C) a x) = W.read 0 a x :=
  W.toLinearMap_insertZero a x

/-- Uniqueness of `W.toHom` among chain maps agreeing with `W.read` on closed geometric words
(via `DiskLetters.trace_ext`). -/
theorem toHom_unique {φ : GComplex.Hom (Strict.Trace.complex (Strict.Bimodule.diagonal C)) X}
    (h : ∀ (n : ℕ) (a : C.Obj) (w : S.Word a n a), φ.f w.close = W.read n a w.raw) :
    φ = W.toHom :=
  GComplex.Hom.ext (S.trace_ext fun n a w => (h n a w).trans (W.toHom_close n a w).symm)

end WordTracePlacement

/-- Word-level cone reduction certifying quasi-isomorphism of a chain map out of the normalized
diagonal trace complex via nilpotence of `GComplex.cutRemainder` on closed geometric words and a
spanning family of target chains (paper F, lines 567–576; paper X, lines 1752–1760). -/
structure WordConeReduction {C : DGCat k} (S : MeridionalCut.DiskLetters C) {X : GComplex k}
    (φ : GComplex.Hom (Strict.Trace.complex (Strict.Bimodule.diagonal C)) X) where
  /-- Cone homotopy step operator on `GComplex.cone φ`. -/
  step : (GComplex.cone φ).V →ₗ[k] (GComplex.cone φ).V
  /-- Spanning family of chain generators in the target complex `X`. -/
  targetGen : Set X.V
  /-- The target generators span all chains of `X`. -/
  targetSpan : Submodule.span k targetGen = ⊤
  /-- Iterated cut remainder vanishes on every closed geometric word in the source. -/
  sourceNilpotent : ∀ (n : ℕ) (a : C.Obj) (w : S.Word a n a),
    ∃ m : ℕ, ((GComplex.cone φ).cutRemainder step ^ m) (w.close, 0) = 0
  /-- Iterated cut remainder vanishes on every spanning generator in the target. -/
  targetNilpotent : ∀ y ∈ targetGen,
    ∃ m : ℕ, ((GComplex.cone φ).cutRemainder step ^ m) (0, y) = 0

namespace WordConeReduction

/-- Construct a `WordConeReduction` from a one-step contracting homotopy whose `cutRemainder`
vanishes directly on closed geometric words and spanning target generators. -/
def ofOneStep {C : DGCat k} (S : MeridionalCut.DiskLetters C) {X : GComplex k}
    (φ : GComplex.Hom (Strict.Trace.complex (Strict.Bimodule.diagonal C)) X)
    (step : (GComplex.cone φ).V →ₗ[k] (GComplex.cone φ).V)
    (targetGen : Set X.V) (targetSpan : Submodule.span k targetGen = ⊤)
    (sourceZero : ∀ (n : ℕ) (a : C.Obj) (w : S.Word a n a),
      (GComplex.cone φ).cutRemainder step (w.close, 0) = 0)
    (targetZero : ∀ y ∈ targetGen, (GComplex.cone φ).cutRemainder step (0, y) = 0) :
    WordConeReduction S φ where
  step := step
  targetGen := targetGen
  targetSpan := targetSpan
  sourceNilpotent n a w := ⟨1, by simpa only [pow_one] using sourceZero n a w⟩
  targetNilpotent y hy := ⟨1, by simpa only [pow_one] using targetZero y hy⟩

/-- A `WordConeReduction` certifies that `φ` is a quasi-isomorphism on all bigraded cohomology
(paper F, lines 567–576; paper X, lines 1752–1760). -/
theorem quasiIso {k : Type} [Field k] {C : DGCat k} {S : MeridionalCut.DiskLetters C}
    {X : GComplex k} {φ : GComplex.Hom (Strict.Trace.complex (Strict.Bimodule.diagonal C)) X}
    (R : WordConeReduction S φ) : φ.QuasiIso := by
  let K := GComplex.cone φ
  let r := K.cutRemainder R.step
  let N := r.maxGenEigenspace 0
  have mem (x : K.V) : x ∈ N ↔ ∃ m : ℕ, (r ^ m) x = 0 := by
    simpa only [zero_smul, sub_zero] using r.mem_maxGenEigenspace 0 x
  let left := LinearMap.inl k (Strict.Trace.complex (Strict.Bimodule.diagonal C)).V X.V
  let right := LinearMap.inr k (Strict.Trace.complex (Strict.Bimodule.diagonal C)).V X.V
  have lhs : N.mkQ ∘ₗ left = 0 :=
    S.trace_ext fun n a w => (Submodule.Quotient.mk_eq_zero N).mpr ((mem _).mpr
      (R.sourceNilpotent n a w))
  have rhs : Submodule.span k R.targetGen ≤ N.comap right :=
    Submodule.span_le.mpr fun y hy => (mem _).mpr (R.targetNilpotent y hy)
  have allMem (x : K.V) : x ∈ N := by
    have hx := N.add_mem ((Submodule.Quotient.mk_eq_zero N).mp (LinearMap.congr_fun lhs x.1))
      (show right x.2 ∈ N from rhs (R.targetSpan.symm ▸ Submodule.mem_top))
    change (x.1 + 0, 0 + x.2) ∈ N at hx
    simpa only [add_zero, zero_add] using hx
  exact φ.quasiIso_of_acyclic_cone (GComplex.acyclic_of_cycles_bound
    fun x hx => ((mem x).mp (allMem x)).elim fun m hm => K.bounds_of_cutRemainder R.step m x hx hm)

end WordConeReduction

end WordLevelPlacement

section WordPlacedExcisionAssembly

variable {k : Type} [Field k] {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k}
  {irrep : ℕ × ℤ → ModuleCat k}

/-- Word-level excision input constructing `SignedPowerExcision op cut` directly from raw cyclic
word evaluations (`WordTracePlacement`) and cone reductions (`WordConeReduction`)
(paper F, lines 549–576; paper X, lines 1752–1765, 3982–3996). -/
structure WordPlacedExcision (op : SignedCutOperations T)
    (cut : Annular.GeometricLabelCut B.core B.pure irrep) where
  /-- Generating disk letters at each half-foot arity `m`. -/
  letters : ∀ m : ℕ, MeridionalCut.DiskLetters (T.disk m)
  /-- Raw cyclic word evaluations descending to normalized trace chains for every compatible cut. -/
  placement : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
    WordTracePlacement (letters i.pairs) (cut.powers.Hom (cut.power P) (cut.power Q))
  /-- Word-level cone reduction certifying quasi-isomorphism at every compatible cut. -/
  coneReduction : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
    WordConeReduction (letters i.pairs) (placement i).toHom
  /-- Raw cyclic representative of the collar unit chain `op.unit i`. -/
  unitRaw : ∀ {P : List Bool} (i : SignedCutIndex P P),
    (Strict.Trace.rawComplex (Strict.Bimodule.diagonal (T.disk i.pairs))).V
  /-- Normalization of `unitRaw i` recovers `op.unit i`. -/
  unitRawNorm : ∀ {P : List Bool} (i : SignedCutIndex P P),
    Strict.Trace.normalize (Strict.Bimodule.diagonal (T.disk i.pairs)) (unitRaw i) = op.unit i
  /-- Raw evaluation of `unitRaw i` gives the power identity `cut.powers.id (cut.power P)`. -/
  unitEval : ∀ {P : List Bool} (i : SignedCutIndex P P),
    rawTraceEval (placement i).read (unitRaw i) = cut.powers.id (cut.power P)
  /-- Word-level stacking compatibility on pairs of closed geometric words of independent lengths.
  -/
  stackWords : ∀ {P Q R : List Bool} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) (n : ℕ) (a : (T.disk j.pairs).Obj)
    (g : (letters j.pairs).Word a n a) (m : ℕ) (b : (T.disk i.pairs).Obj)
    (f : (letters i.pairs).Word b m b),
    (placement l).toLinearMap ((op.stack i j l).f (g.close ⊗ₜ[k] f.close)) =
      cut.powers.compL (cut.power P) (cut.power Q) (cut.power R)
        ((placement j).read n a g.raw) ((placement i).read m b f.raw)
  /-- Vanishing of Hom cohomology between incompatible signed windings. -/
  incompatible : ∀ P Q, coreWinding P ≠ coreWinding Q →
    Subsingleton (cut.powers.Hom (cut.power P) (cut.power Q)).H
  /-- Spanning of degree-zero trace cohomology by length-zero closures of matching endomorphisms. -/
  spanning : ∀ {P Q : List Bool} (i : SignedCutIndex P Q) (q : ℤ), (i.chains T).Hdeg 0 q ≤
    ⨆ a : Matching i.pairs, (((T.disk i.pairs).Hom (T.web a) (T.web a)).Hdeg 0 q).map
      (Strict.Trace.insertZeroHom (Strict.Bimodule.diagonal (T.disk i.pairs)) (T.web a)).mapH

namespace WordPlacedExcision

/-- Specialized constructor for `WordPlacedExcision` when `op.unit i` is a length-zero identity
insertion `Trace.insertZero _ (unitObj i) ((T.disk i.pairs).id (unitObj i))` (as produced by
`BandBackedDisk.ofDGFunctorIso`). -/
def ofInsertZeroUnit {op : SignedCutOperations T}
    {cut : Annular.GeometricLabelCut B.core B.pure irrep}
    (letters : ∀ m : ℕ, MeridionalCut.DiskLetters (T.disk m))
    (placement : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
      WordTracePlacement (letters i.pairs) (cut.powers.Hom (cut.power P) (cut.power Q)))
    (coneReduction : ∀ {P Q : List Bool} (i : SignedCutIndex P Q),
      WordConeReduction (letters i.pairs) (placement i).toHom)
    (unitObj : ∀ {P : List Bool} (i : SignedCutIndex P P), (T.disk i.pairs).Obj)
    (unitEq : ∀ {P : List Bool} (i : SignedCutIndex P P),
      op.unit i = Strict.Trace.insertZero (Strict.Bimodule.diagonal (T.disk i.pairs))
        (unitObj i) ((T.disk i.pairs).id (unitObj i)))
    (unitEval : ∀ {P : List Bool} (i : SignedCutIndex P P),
      (placement i).read 0 (unitObj i) ((T.disk i.pairs).id (unitObj i)) =
        cut.powers.id (cut.power P))
    (stackWords : ∀ {P Q R : List Bool} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
      (l : SignedCutIndex P R) (n : ℕ) (a : (T.disk j.pairs).Obj)
      (g : (letters j.pairs).Word a n a) (m : ℕ) (b : (T.disk i.pairs).Obj)
      (f : (letters i.pairs).Word b m b),
      (placement l).toLinearMap ((op.stack i j l).f (g.close ⊗ₜ[k] f.close)) =
        cut.powers.compL (cut.power P) (cut.power Q) (cut.power R)
          ((placement j).read n a g.raw) ((placement i).read m b f.raw))
    (incompatible : ∀ P Q, coreWinding P ≠ coreWinding Q →
      Subsingleton (cut.powers.Hom (cut.power P) (cut.power Q)).H)
    (spanning : ∀ {P Q : List Bool} (i : SignedCutIndex P Q) (q : ℤ), (i.chains T).Hdeg 0 q ≤
      ⨆ a : Matching i.pairs, (((T.disk i.pairs).Hom (T.web a) (T.web a)).Hdeg 0 q).map
        (Strict.Trace.insertZeroHom (Strict.Bimodule.diagonal (T.disk i.pairs)) (T.web a)).mapH) :
    WordPlacedExcision op cut where
  letters := letters
  placement := placement
  coneReduction := coneReduction
  unitRaw i :=
    GComplex.sumIncl (Strict.Trace.rawLayerComplex (Strict.Bimodule.diagonal (T.disk i.pairs))) 0
      (GComplex.sumIncl (fun b => barT ((Strict.Bimodule.diagonal (T.disk i.pairs)).left b) 0 b)
        (unitObj i) ((T.disk i.pairs).id (unitObj i)))
  unitRawNorm i := by
    let Δ := Strict.Bimodule.diagonal (T.disk i.pairs)
    exact ((Strict.Trace.normalize_incl Δ 0 _).trans
      ((congrArg (GComplex.sumIncl (Strict.Trace.layerComplex Δ) 0)
        (Strict.Trace.normalizeLayer_incl Δ 0 (unitObj i) _)).trans
        (Strict.Trace.insertZero_eq_sumIncl Δ (unitObj i) _).symm)).trans (unitEq i).symm
  unitEval i := (rawTraceEval_incl (placement i).read 0 (unitObj i) _).trans (unitEval i)
  stackWords := stackWords
  incompatible := incompatible
  spanning := spanning

variable {op : SignedCutOperations T} {cut : Annular.GeometricLabelCut B.core B.pure irrep}
  (W : WordPlacedExcision op cut)

/-- Assemble `SignedPowerExcision op cut` from `W : WordPlacedExcision op cut`, discharging
`toPowerHom`, `quasiIso`, `toPowerHom_unit`, and `toPowerHom_stack_words` from raw word
placements and cone reductions (paper F, lines 549–576; paper X, lines 1752–1765). -/
def toSignedPowerExcision : SignedPowerExcision op cut where
  toPowerHom i := (W.placement i).toHom
  quasiIso i := (W.coneReduction i).quasiIso
  toPowerHom_unit i := by
    rw [← W.unitRawNorm i]
    exact ((W.placement i).toHom_normalize (W.unitRaw i)).trans (W.unitEval i)
  letters := W.letters
  toPowerHom_stack_words i j l n a g m b f := by
    change (W.placement l).toLinearMap ((op.stack i j l).f (g.close ⊗ₜ[k] f.close)) =
      cut.powers.compL (cut.power _) (cut.power _) (cut.power _)
        ((W.placement j).toHom.f g.close) ((W.placement i).toHom.f f.close)
    rw [(W.placement j).toHom_close n a g, (W.placement i).toHom_close m b f]
    exact W.stackWords i j l n a g m b f
  incompatible := W.incompatible
  spanning := W.spanning

/-- Evaluation of `W.toSignedPowerExcision.toPowerHom` on any closed geometric word. -/
theorem toPowerHom_close {P Q : List Bool} (i : SignedCutIndex P Q) (n : ℕ)
    (a : (T.disk i.pairs).Obj) (w : (W.letters i.pairs).Word a n a) :
    (W.toSignedPowerExcision.toPowerHom i).f w.close = (W.placement i).read n a w.raw :=
  (W.placement i).toHom_close n a w

/-- Evaluation of `W.toSignedPowerExcision.toPowerHom` on any length-zero insertion. -/
theorem toPowerHom_insertZero {P Q : List Bool} (i : SignedCutIndex P Q)
    (a : (T.disk i.pairs).Obj) (x : ((T.disk i.pairs).Hom a a).V) :
    (W.toSignedPowerExcision.toPowerHom i).f
        (Strict.Trace.insertZero (Strict.Bimodule.diagonal (T.disk i.pairs)) a x) =
      (W.placement i).read 0 a x :=
  (W.placement i).toHom_insertZero a x

/-- Unit preservation of `W.toSignedPowerExcision.toPowerHom`. -/
theorem toPowerHom_unit {P : List Bool} (i : SignedCutIndex P P) :
    (W.toSignedPowerExcision.toPowerHom i).f (op.unit i) = cut.powers.id (cut.power P) :=
  W.toSignedPowerExcision.toPowerHom_unit i

/-- Stacking compatibility of `W.toSignedPowerExcision.toPowerHom` on pairs of closed words. -/
theorem toPowerHom_stack_words {P Q R : List Bool} (i : SignedCutIndex P Q)
    (j : SignedCutIndex Q R) (l : SignedCutIndex P R) (n : ℕ) (a : (T.disk j.pairs).Obj)
    (g : (W.letters j.pairs).Word a n a) (m : ℕ) (b : (T.disk i.pairs).Obj)
    (f : (W.letters i.pairs).Word b m b) :
    (W.toSignedPowerExcision.toPowerHom l).f ((op.stack i j l).f (g.close ⊗ₜ[k] f.close)) =
      cut.powers.compL (cut.power P) (cut.power Q) (cut.power R)
        ((W.toSignedPowerExcision.toPowerHom j).f g.close)
        ((W.toSignedPowerExcision.toPowerHom i).f f.close) :=
  W.toSignedPowerExcision.toPowerHom_stack_words i j l n a g m b f

/-- Full stacking compatibility of `W.toSignedPowerExcision.toPowerHom` on all normalized chains
(discharged via `DiskLetters.stack_ext`). -/
theorem toPowerHom_stack {P Q R : List Bool} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) (g : (j.chains T).V) (f : (i.chains T).V) :
    (W.toSignedPowerExcision.toPowerHom l).f ((op.stack i j l).f (g ⊗ₜ[k] f)) =
      cut.powers.compL (cut.power P) (cut.power Q) (cut.power R)
        ((W.toSignedPowerExcision.toPowerHom j).f g)
        ((W.toSignedPowerExcision.toPowerHom i).f f) :=
  W.toSignedPowerExcision.toPowerHom_stack i j l g f

/-- Quasi-isomorphism of the completed annular gluing map `W.toSignedPowerExcision.glue i`. -/
theorem glue_quasiIso {P Q : List Bool} (i : SignedCutIndex P Q) :
    (W.toSignedPowerExcision.glue i).QuasiIso :=
  W.toSignedPowerExcision.glue_quasiIso i

/-- Unit preservation of the completed annular gluing map `W.toSignedPowerExcision.glue i`. -/
theorem glue_unit {P : List Bool} (i : SignedCutIndex P P) :
    (W.toSignedPowerExcision.glue i).f (op.unit i) = B.Ann.id (B.core P) :=
  W.toSignedPowerExcision.glue_unit i

/-- Explicit evaluation of the completed annular gluing map on a closed geometric word. -/
theorem glue_close {P Q : List Bool} (i : SignedCutIndex P Q) (n : ℕ)
    (a : (T.disk i.pairs).Obj) (w : (W.letters i.pairs).Word a n a) :
    (W.toSignedPowerExcision.glue i).f w.close =
      (SignedPowerExcision.onPowers cut P Q).f ((W.placement i).read n a w.raw) :=
  congrArg (SignedPowerExcision.onPowers cut P Q).f (W.toPowerHom_close i n a w)

/-- Explicit evaluation of the completed annular gluing map on a length-zero insertion. -/
theorem glue_insertZero {P Q : List Bool} (i : SignedCutIndex P Q)
    (a : (T.disk i.pairs).Obj) (x : ((T.disk i.pairs).Hom a a).V) :
    (W.toSignedPowerExcision.glue i).f
        (Strict.Trace.insertZero (Strict.Bimodule.diagonal (T.disk i.pairs)) a x) =
      (SignedPowerExcision.onPowers cut P Q).f ((W.placement i).read 0 a x) :=
  congrArg (SignedPowerExcision.onPowers cut P Q).f (W.toPowerHom_insertZero i a x)

/-- Full stacking compatibility of the completed annular gluing map on all normalized chains. -/
theorem glue_stack {P Q R : List Bool} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) (g : (j.chains T).V) (f : (i.chains T).V) :
    (W.toSignedPowerExcision.glue l).f ((op.stack i j l).f (g ⊗ₜ[k] f)) =
      B.Ann.compL (B.core P) (B.core Q) (B.core R)
        ((W.toSignedPowerExcision.glue j).f g) ((W.toSignedPowerExcision.glue i).f f) :=
  W.toSignedPowerExcision.glue_stack i j l g f

include W in
/-- Discharge `emptyIdentity_of_scalar` directly from `W : WordPlacedExcision op cut`
(paper X, lines 4342–4343, 4923–4926). -/
theorem emptyIdentity_of_scalar (u : GComplex.Hom (GComplex.unit k) (emptyCut.chains T))
    (hu : u.QuasiIso) (mark : u.f (1 : k) = op.unit emptyCut) :
    (Gl2.Annular.emptyScalarMap (B.Ann.Hom (B.core []) (B.core []))
      (B.Ann.id _) (B.Ann.id_deg _) (B.Ann.id_closed _)).QuasiIso :=
  _root_.ExoticS4.SignedPowerExcision.emptyIdentity_of_scalar W.toSignedPowerExcision u hu mark

include W in
/-- Raw-representative variant of `emptyIdentity_of_scalar`: matching the normalized image of
`W.unitRaw emptyCut` suffices. -/
theorem emptyIdentity_of_rawScalar (u : GComplex.Hom (GComplex.unit k) (emptyCut.chains T))
    (hu : u.QuasiIso)
    (mark : u.f (1 : k) =
      Strict.Trace.normalize (Strict.Bimodule.diagonal (T.disk 0)) (W.unitRaw emptyCut)) :
    (Gl2.Annular.emptyScalarMap (B.Ann.Hom (B.core []) (B.core []))
      (B.Ann.id _) (B.Ann.id_deg _) (B.Ann.id_closed _)).QuasiIso :=
  W.emptyIdentity_of_scalar u hu (mark.trans (W.unitRawNorm emptyCut))

/-- Precomposing the completed annular gluing map of `W` with `MarkedMeridionalCut.contract` is a
quasi-isomorphism (paper F, lines 572–576; paper X, lines 1752–1756). -/
theorem collaredGlue_quasiIso {G : DerivedGluingTheory k} {op : SignedCutOperations G.gl2}
    (W : WordPlacedExcision (B := B) op cut) {P Q : List Bool} (i : SignedCutIndex P Q) :
    ((W.toSignedPowerExcision.glue i).comp (MarkedMeridionalCut.contract G i.pairs)).QuasiIso :=
  (W.glue_quasiIso i).comp (MarkedMeridionalCut.contract_quasiIso G i.pairs)

/-- Coherence of `W.toSignedPowerExcision.glue` with two successive product-collar contractions
via `MarkedMeridionalCut.contract_twice` (paper F, lines 263–266). -/
theorem collaredGlue_contract_twice {G : DerivedGluingTheory k} {op : SignedCutOperations G.gl2}
    (W : WordPlacedExcision (B := B) op cut) {P Q : List Bool} (i : SignedCutIndex P Q) :
    let Δ := Strict.Bimodule.diagonal (G.gl2.disk i.pairs)
    (((W.toSignedPowerExcision.glue i).comp (MarkedMeridionalCut.contract G i.pairs)).comp
        (Strict.Trace.mapHom
          ((Strict.Bimodule.rightUnitHom Δ).tensor (Strict.Bimodule.Hom.id Δ)))).comp
        (Strict.Trace.mapHom (Strict.Bimodule.associatorInvHom Δ Δ Δ)) =
      ((W.toSignedPowerExcision.glue i).comp (MarkedMeridionalCut.contract G i.pairs)).comp
        (Strict.Trace.mapHom
          ((Strict.Bimodule.Hom.id Δ).tensor (Strict.Bimodule.rightUnitHom Δ))) := by
  dsimp only
  apply GComplex.Hom.ext
  refine LinearMap.ext fun x => ?_
  change (W.toSignedPowerExcision.glue i).f
      ((((MarkedMeridionalCut.contract G i.pairs).comp
          (Strict.Trace.mapHom
            ((Strict.Bimodule.rightUnitHom _).tensor (Strict.Bimodule.Hom.id _)))).comp
          (Strict.Trace.mapHom (Strict.Bimodule.associatorInvHom _ _ _))).f x) =
    (W.toSignedPowerExcision.glue i).f
      (((MarkedMeridionalCut.contract G i.pairs).comp
          (Strict.Trace.mapHom
            ((Strict.Bimodule.Hom.id _).tensor (Strict.Bimodule.rightUnitHom _)))).f x)
  rw [MarkedMeridionalCut.contract_twice G i.pairs]

/-- Upgrade `WordPlacedExcision op cut` to `SignedPowerExcision.MarkedExcision` upon supplying the
stationary-collar unit calibration and physical two-hole sewing calibration
(paper X, lines 1752–1765; paper F, lines 1294–1302). -/
def toMarkedExcision {G : DerivedGluingTheory k} {place : SignedCutPlacement G}
    {op : SignedCutOperations G.gl2} (W : WordPlacedExcision (B := B) op cut)
    (unitCollar :
      (Strict.Trace.insertZeroHom (Strict.Bimodule.diagonal (G.gl2.disk 1))
        (G.gl2.web place.coreStack.out)).mapH
        ((G.gl2.disk 1).cohomologyCategory.id (G.gl2.web place.coreStack.out)) =
        (positiveCut.chains G.gl2).cls (op.unit positiveCut) (op.closed_unit positiveCut))
    (sewInsert : ∀ {P Q R : List Bool} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
      (l : SignedCutIndex P R) (s : PlacedStack G i j l), s ∈ place.exteriors i j l →
      ∀ x y, insertCutBall G l s.out (s.sew G x y) =
        (op.stack i j l).mapH₂
          (insertCutBall G j s.first x) (insertCutBall G i s.second y)) :
    SignedPowerExcision.MarkedExcision G place op cut where
  toSignedPowerExcision := W.toSignedPowerExcision
  unit_collar := unitCollar
  sew_insert := sewInsert

end WordPlacedExcision

end WordPlacedExcisionAssembly

/-! ### Section 3: Conditional `MeridionalExcisionPackage` → `AnnularHeartPackage` / C9 Assembly -/

section EndToEndC9Bridge

variable {k : Type} [Field k]

/-- **Word-level C9 meridional excision package**: combines `Prop72AnnularCoreInputs`,
`DerivedGluingTheory`, `SignedCutPlacement`, `SignedCutOperations`, `WordPlacedExcision`
(raw cyclic word placements + cone reductions), `MatchingDiskTraceComparison`, `PlacedHeartData`,
`HeartReconstruction`, and `DefectRealization` into one input record producing
`AnnularHeartPackage`
and discharging `AnnularClosure.lean:39` via `AnnularHeartWiring`
(paper F, lines 262–266, 549–576, 1294–1302; paper X, lines 1742–1961, 3883–4929). -/
structure MeridionalExcisionPackage.{u, v} (k : Type) [Field k] where
  /-- Proposition 7.2 core geometry inputs (Claim 4.0 generation, seam localization, Prop 7.2/7.3).
  -/
  core : Prop72AnnularCoreInputs k
  /-- Derived gluing theory supplying the marked disk and signed lasagna theory. -/
  disk : DerivedGluingTheory k
  /-- Signed power and pure-label geometric cut with binary-form coefficients. -/
  cut : Annular.GeometricLabelCut core.core core.pure (ordinaryLabelSpace k)
  /-- Independently specified identity and two-hole exteriors. -/
  placement : SignedCutPlacement disk
  /-- Ordered collar operations on the full signed disk traces. -/
  operations : SignedCutOperations disk.gl2
  /-- Word-level excision built from raw cyclic word evaluations and cone reductions. -/
  wordExcision : WordPlacedExcision (B := core.toAnnularCoreGeometry) operations cut
  /-- Calibration of the stationary annular collar with the length-zero cut cylinder. -/
  unitCollar :
    (Strict.Trace.insertZeroHom (Strict.Bimodule.diagonal (disk.gl2.disk 1))
      (disk.gl2.web placement.coreStack.out)).mapH
      ((disk.gl2.disk 1).cohomologyCategory.id (disk.gl2.web placement.coreStack.out)) =
      (positiveCut.chains disk.gl2).cls (operations.unit positiveCut)
        (operations.closed_unit positiveCut)
  /-- Calibration of physical two-hole sewing with the ordered collar stacking map. -/
  sewInsert : ∀ {P Q R : List Bool} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) (s : PlacedStack disk i j l), s ∈ placement.exteriors i j l →
    ∀ x y, insertCutBall disk l s.out (s.sew disk x y) =
      (operations.stack i j l).mapH₂
        (insertCutBall disk j s.first x) (insertCutBall disk i s.second y)
  /-- All-arity strict matching-disk trace comparison. -/
  traceComparison :
    MatchingDiskTraceComparison disk.marking.evaluator.signed.tee_transcendental disk.gl2
  /-- Placement and local tests constructing the represented symmetric heart. -/
  heartPlacement : Annular.PlacedHeartData.{u, v} cut
  /-- Tensor automorphisms of the constructed heart acting on its moving core. -/
  reconstruction : Annular.HeartReconstruction
    (PlacedHeartData.ordinaryHeart (B := core.toAnnularCoreGeometry) heartPlacement).heart
  /-- Realization defect at the annular vacuum. -/
  defect : Annular.DefectRealization core.Ann (core.core [])
  /-- Projection formula for the realization defect. -/
  projection : Annular.DefectProjection defect
  /-- Radial connecting line in the defect cofiber. -/
  boundary : Annular.RadialBoundary defect

namespace MeridionalExcisionPackage

/-- Construct a `MeridionalExcisionPackage` whose `SignedCutOperations` are supplied canonically
from a strict band bicategory `band : BandBackedDisk disk.gl2` via `IdentityBandCut` and
`DGBicat.traceComp`. -/
def ofBandBacked.{u, v} (core : Prop72AnnularCoreInputs k) (disk : DerivedGluingTheory k)
    (cut : Annular.GeometricLabelCut core.core core.pure (ordinaryLabelSpace k))
    (placement : SignedCutPlacement disk)
    (band : BandBackedDisk disk.gl2)
    (wordExcision :
      WordPlacedExcision (B := core.toAnnularCoreGeometry) band.toSignedCutOperations cut)
    (unitCollar :
      (Strict.Trace.insertZeroHom (Strict.Bimodule.diagonal (disk.gl2.disk 1))
        (disk.gl2.web placement.coreStack.out)).mapH
        ((disk.gl2.disk 1).cohomologyCategory.id (disk.gl2.web placement.coreStack.out)) =
        (positiveCut.chains disk.gl2).cls (band.toSignedCutOperations.unit positiveCut)
          (band.toSignedCutOperations.closed_unit positiveCut))
    (sewInsert : ∀ {P Q R : List Bool} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
      (l : SignedCutIndex P R) (s : PlacedStack disk i j l), s ∈ placement.exteriors i j l →
      ∀ x y, insertCutBall disk l s.out (s.sew disk x y) =
        (band.toSignedCutOperations.stack i j l).mapH₂
          (insertCutBall disk j s.first x) (insertCutBall disk i s.second y))
    (traceComparison :
      MatchingDiskTraceComparison disk.marking.evaluator.signed.tee_transcendental disk.gl2)
    (heartPlacement : Annular.PlacedHeartData.{u, v} cut)
    (reconstruction : Annular.HeartReconstruction
      (PlacedHeartData.ordinaryHeart (B := core.toAnnularCoreGeometry) heartPlacement).heart)
    (defect : Annular.DefectRealization core.Ann (core.core []))
    (projection : Annular.DefectProjection defect)
    (boundary : Annular.RadialBoundary defect) :
    MeridionalExcisionPackage.{u, v} k where
  core := core
  disk := disk
  cut := cut
  placement := placement
  operations := band.toSignedCutOperations
  wordExcision := wordExcision
  unitCollar := unitCollar
  sewInsert := sewInsert
  traceComparison := traceComparison
  heartPlacement := heartPlacement
  reconstruction := reconstruction
  defect := defect
  projection := projection
  boundary := boundary

/-- Construct a `MeridionalExcisionPackage` over `Gl2DiskTheory.arc` backed by a strict band
bicategory, discharging both `SignedCutOperations` (via `BandBackedDisk.toSignedCutOperations`)
and `MatchingDiskTraceComparison` (via `MatchingDiskTraceComparison.ofArc`). -/
def ofBandBackedArc.{u, v} (core : Prop72AnnularCoreInputs k) (disk : DerivedGluingTheory k)
    (hdisk : disk.gl2 = Gl2DiskTheory.arc disk.marking.evaluator.signed.pigments
      disk.marking.evaluator.signed.tee_transcendental)
    (cut : Annular.GeometricLabelCut core.core core.pure (ordinaryLabelSpace k))
    (placement : SignedCutPlacement disk)
    (band : BandBackedDisk disk.gl2)
    (wordExcision :
      WordPlacedExcision (B := core.toAnnularCoreGeometry) band.toSignedCutOperations cut)
    (unitCollar :
      (Strict.Trace.insertZeroHom (Strict.Bimodule.diagonal (disk.gl2.disk 1))
        (disk.gl2.web placement.coreStack.out)).mapH
        ((disk.gl2.disk 1).cohomologyCategory.id (disk.gl2.web placement.coreStack.out)) =
        (positiveCut.chains disk.gl2).cls (band.toSignedCutOperations.unit positiveCut)
          (band.toSignedCutOperations.closed_unit positiveCut))
    (sewInsert : ∀ {P Q R : List Bool} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
      (l : SignedCutIndex P R) (s : PlacedStack disk i j l), s ∈ placement.exteriors i j l →
      ∀ x y, insertCutBall disk l s.out (s.sew disk x y) =
        (band.toSignedCutOperations.stack i j l).mapH₂
          (insertCutBall disk j s.first x) (insertCutBall disk i s.second y))
    (heartPlacement : Annular.PlacedHeartData.{u, v} cut)
    (reconstruction : Annular.HeartReconstruction
      (PlacedHeartData.ordinaryHeart (B := core.toAnnularCoreGeometry) heartPlacement).heart)
    (defect : Annular.DefectRealization core.Ann (core.core []))
    (projection : Annular.DefectProjection defect)
    (boundary : Annular.RadialBoundary defect) :
    MeridionalExcisionPackage.{u, v} k :=
  ofBandBacked core disk cut placement band wordExcision unitCollar sewInsert
    (MatchingDiskTraceComparison.ofArc disk hdisk)
    heartPlacement reconstruction defect projection boundary

variable (M : MeridionalExcisionPackage.{u, v} k)

/-- The `SignedPowerExcision.MarkedExcision` constructed from `M.wordExcision`. -/
def toMarkedExcision :
    SignedPowerExcision.MarkedExcision (B := M.core.toAnnularCoreGeometry)
      M.disk M.placement M.operations M.cut :=
  M.wordExcision.toMarkedExcision M.unitCollar M.sewInsert

/-- Lift `M : MeridionalExcisionPackage k` directly to `AnnularHeartPackage k`. -/
abbrev toAnnularHeartPackage : AnnularHeartPackage.{u, v} k where
  prop72 := M.core.toProp72AnnularPackage
  cores_generate := M.core.cores_generate
  seam := M.core.seam
  seamVac := M.core.seamVac
  fibrePow := M.core.fibrePow
  lemma_4_1 := M.core.lemma_4_1
  disk := M.disk
  cut := M.cut
  placement := M.placement
  operations := M.operations
  excision := M.toMarkedExcision
  traceComparison := M.traceComparison
  heartPlacement := M.heartPlacement
  reconstruction := M.reconstruction
  defect := M.defect
  projection := M.projection
  boundary := M.boundary

/-- The underlying `AnnularComparisonPlacement k` assembled from `M`. -/
def toPlacement : AnnularComparisonPlacement.{u, v} k :=
  M.toAnnularHeartPackage.toPlacement

/-- Empty-core scalar quasi-isomorphism on `M` forced by signed zero-foot word excision
(paper X, lines 4342–4343, 4923–4924). -/
theorem emptyIdentity :
    (Gl2.Annular.emptyScalarMap (M.core.Ann.Hom (M.core.core []) (M.core.core []))
      (M.core.Ann.id _) (M.core.Ann.id_deg _) (M.core.Ann.id_closed _)).QuasiIso :=
  M.toMarkedExcision.emptyIdentity

/-- Homogeneous zero-foot scalar cycle on `M` representing the collar unit and closing to the
empty-core identity. -/
theorem zeroFootScalar :
    ∃ u : GComplex.Hom (GComplex.unit k) (emptyCut.chains M.disk.gl2), u.QuasiIso ∧
      u.mapH ((GComplex.unit k).cls (1 : k) rfl) =
        (emptyCut.chains M.disk.gl2).cls
          (M.operations.unit emptyCut) (M.operations.closed_unit emptyCut) ∧
      (M.toMarkedExcision.glue emptyCut).f (u.f (1 : k)) = M.core.Ann.id (M.core.core []) :=
  M.toMarkedExcision.zeroFootScalar

section BoundedHeartDischarge

variable {H : Type w} [Category.{w'} H] [Abelian H] [HasDerivedCategory.{w''} H]
  [HasZeroObject M.core.Ann.DerivedRightModules]
  [Preadditive M.core.Ann.DerivedRightModules]
  [∀ n : ℤ, (shiftFunctor M.core.Ann.DerivedRightModules n).Additive]
  [Pretriangulated M.core.Ann.DerivedRightModules]

/-- Wire `M` and `B : BoundedHeartRealizationCompat M.defect H` directly into
`AnnularAssemblyInputs M.disk` (`DetectionAssemblyWiring`). -/
def toAnnularAssemblyInputs
    (B : Annular.BoundedHeartRealizationCompat M.defect H) :
    AnnularAssemblyInputs.{u, v, w, w', w''} M.disk :=
  M.toAnnularHeartPackage.toAnnularAssemblyInputs B

/-- A bounded heart realization comparison discharges `M.toPlacement.CharacterLiftsVanish n` for
every nonzero perverse degree `n` (paper X, lines 4320–4353, 4923–4929). -/
theorem characterLiftsVanish_of_boundedHeart
    (B : Annular.BoundedHeartRealizationCompat M.defect H) {n : ℤ} (hn : n ≠ 0) :
    M.toPlacement.CharacterLiftsVanish n :=
  M.toAnnularHeartPackage.characterLiftsVanish_of_boundedHeart B hn

variable [CharZero k]

/-- Concrete `AnnularTheory k` assembled from `M` and
`B : BoundedHeartRealizationCompat M.defect H`. -/
def toAnnularTheoryOfBoundedHeart
    (B : Annular.BoundedHeartRealizationCompat M.defect H) : AnnularTheory k :=
  M.toAnnularHeartPackage.toAnnularTheoryOfBoundedHeart B

/-- Concrete `AnnularComparison M.disk.gl2 (M.toAnnularTheoryOfBoundedHeart B)` assembled from `M`
and `B : BoundedHeartRealizationCompat M.defect H`. -/
def toAnnularComparisonOfBoundedHeart
    (B : Annular.BoundedHeartRealizationCompat M.defect H) :
    AnnularComparison M.disk.gl2 (M.toAnnularTheoryOfBoundedHeart B) :=
  M.toAnnularHeartPackage.toAnnularComparisonOfBoundedHeart B

/-- All-degree derived-sections comparison `RΓ(J, D) = End(1) = k` on `M.defect` from
`B : BoundedHeartRealizationCompat M.defect H`. -/
def toVacuumSectionComparisonOfBoundedHeart
    (B : Annular.BoundedHeartRealizationCompat M.defect H) :
    Annular.VacuumSectionComparison M.defect :=
  M.toAnnularHeartPackage.toVacuumSectionComparisonOfBoundedHeart B

/-- One-core scalar-line multiplication theorem (`SignedPowerExcision.comparisonOn_scalar`) on
`M.toAnnularComparisonOfBoundedHeart B` (paper X, lines 1752–1765; paper F, lines 1299–1302). -/
theorem scalar_comparison_of_boundedHeart
    (B : Annular.BoundedHeartRealizationCompat M.defect H) :
    let A := M.toAnnularTheoryOfBoundedHeart B
    let S := M.placement.stationaryCore
    let a := Matching.oneArc
    let close := MarkedMeridionalCut.closeBall M.disk (M.toAnnularComparisonOfBoundedHeart B)
      (P := [true]) (Q := [true]) rfl rfl a
    let H₀ := ((M.disk.gl2.disk 1).Hom (M.disk.gl2.web a) (M.disk.gl2.web a)).Hdeg 0 0
    close (Skein.mk S.ball) = A.Ann.cohomologyCategory.id (A.core [true]) ∧
      ∀ x y, MarkedMeridionalCut.unbend M.disk a a x ∈ H₀ →
        MarkedMeridionalCut.unbend M.disk a a y ∈ H₀ →
        close (S.sew y x) = A.Ann.cohomologyCategory.compL _ _ _ (close y) (close x) :=
  M.toAnnularHeartPackage.scalar_comparison_of_boundedHeart B

/-- Conditional C9 existence theorem given `M` and `B : BoundedHeartRealizationCompat M.defect H`
(targeting `AnnularClosure.lean:39`, paper X, Theorem 7.1, lines 4316–4353, 4923–4929). -/
theorem exists_comparison_of_boundedHeart
    (B : Annular.BoundedHeartRealizationCompat M.defect H) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  M.toAnnularHeartPackage.exists_comparison_of_boundedHeart B

/-- Master assembled C9 theorem from `M` and `B : BoundedHeartRealizationCompat M.defect H`:
combines core geometry equality, strict diagonal trace Catalan ranks and `δ = 0` concentration,
first-order and all-order Artin moving-wire detection, and curved one-port non-lifting obstructions.
-/
theorem exists_comparison_assembled_of_boundedHeart
    (B : Annular.BoundedHeartRealizationCompat M.defect H) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k) (_C : AnnularComparison G.gl2 A),
      A.toAnnularCoreGeometry = M.core.toAnnularCoreGeometry ∧
      (∀ (P Q : List Bool) (m : ℕ), P.length + Q.length = 2 * m →
        coreWinding P = coreWinding Q →
        Module.finrank k ((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 0) = catalan m ∧
        ∀ {h q : ℤ}, h + q = 0 → h ≠ 0 → (A.Ann.Hom (A.core P) (A.core Q)).Hdeg h q = ⊥) ∧
      Annular.DetectsWireJet A.reconstruction.nu.hom ∧
      (∀ {N s : ℕ} (hN : 1 ≤ N), 1 ≤ s →
        Gl2.Annular.DetectsArtinWireJet A.reconstruction.nu.hom N s hN) ∧
      (letI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
       Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
          (Annular.wireResidue k).hom (Gl2.Annular.upperJetDisplacement A.reconstruction) ∧
       Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
          (Annular.wireResidue k).hom (Gl2.Annular.reflectedJetDisplacement A.radialWire) ∧
       (∀ {N s : ℕ} (hN : 2 ≤ N), s < N →
         Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
           (Gl2.Annular.wireArtinResidue k N (by omega)).hom
           (Gl2.Annular.artinUpperJetDisplacement A.reconstruction N s) ∧
         Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
           (Gl2.Annular.wireArtinResidue k N (by omega)).hom
           (Gl2.Annular.reflectedArtinJetDisplacement A.radialWire N s))) :=
  M.toAnnularHeartPackage.exists_comparison_assembled_of_boundedHeart B

end BoundedHeartDischarge

section DGInductionBoundedHeartDischarge

variable {C₀ : DGCat k} {u₀ : C₀.Obj}
  {H : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
  [HasZeroObject C₀.DerivedRightModules]
  [Preadditive C₀.DerivedRightModules]
  [∀ n : ℤ, (shiftFunctor C₀.DerivedRightModules n).Additive]
  [Pretriangulated C₀.DerivedRightModules]

variable [CharZero k]

/-- Concrete `AnnularTheory k` assembled from `M` and a `BoundedHeartDGInductionCompat`. -/
def toAnnularTheoryOfBoundedHeartDGInduction (F : DGFunctor C₀ M.core.Ann)
    (hu : F.obj u₀ = M.core.core [])
    (B : Annular.BoundedHeartDGInductionCompat M.defect F u₀ H) : AnnularTheory k :=
  M.toAnnularHeartPackage.toAnnularTheoryOfBoundedHeartDGInduction F hu B

/-- Concrete `AnnularComparison M.disk.gl2` assembled from `M` and a
`BoundedHeartDGInductionCompat`. -/
def toAnnularComparisonOfBoundedHeartDGInduction (F : DGFunctor C₀ M.core.Ann)
    (hu : F.obj u₀ = M.core.core [])
    (B : Annular.BoundedHeartDGInductionCompat M.defect F u₀ H) :
    AnnularComparison M.disk.gl2 (M.toAnnularTheoryOfBoundedHeartDGInduction F hu B) :=
  M.toAnnularHeartPackage.toAnnularComparisonOfBoundedHeartDGInduction F hu B

/-- One-core scalar-line multiplication theorem on
`M.toAnnularComparisonOfBoundedHeartDGInduction F hu B`. -/
theorem scalar_comparison_of_boundedHeartDGInduction (F : DGFunctor C₀ M.core.Ann)
    (hu : F.obj u₀ = M.core.core [])
    (B : Annular.BoundedHeartDGInductionCompat M.defect F u₀ H) :
    let A := M.toAnnularTheoryOfBoundedHeartDGInduction F hu B
    let S := M.placement.stationaryCore
    let a := Matching.oneArc
    let close := MarkedMeridionalCut.closeBall M.disk
      (M.toAnnularComparisonOfBoundedHeartDGInduction F hu B)
      (P := [true]) (Q := [true]) rfl rfl a
    let H₀ := ((M.disk.gl2.disk 1).Hom (M.disk.gl2.web a) (M.disk.gl2.web a)).Hdeg 0 0
    close (Skein.mk S.ball) = A.Ann.cohomologyCategory.id (A.core [true]) ∧
      ∀ x y, MarkedMeridionalCut.unbend M.disk a a x ∈ H₀ →
        MarkedMeridionalCut.unbend M.disk a a y ∈ H₀ →
        close (S.sew y x) = A.Ann.cohomologyCategory.compL _ _ _ (close y) (close x) :=
  M.toAnnularHeartPackage.scalar_comparison_of_boundedHeartDGInduction F hu B

/-- Conditional C9 existence theorem given `M` and a `BoundedHeartDGInductionCompat`. -/
theorem exists_comparison_of_boundedHeartDGInduction (F : DGFunctor C₀ M.core.Ann)
    (hu : F.obj u₀ = M.core.core [])
    (B : Annular.BoundedHeartDGInductionCompat M.defect F u₀ H) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  M.toAnnularHeartPackage.exists_comparison_of_boundedHeartDGInduction F hu B

/-- Master assembled C9 theorem from `M` and a `BoundedHeartDGInductionCompat`. -/
theorem exists_comparison_assembled_of_boundedHeartDGInduction (F : DGFunctor C₀ M.core.Ann)
    (B : Annular.BoundedHeartDGInductionCompat M.defect F u₀ H) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k) (_C : AnnularComparison G.gl2 A),
      A.toAnnularCoreGeometry = M.core.toAnnularCoreGeometry ∧
      (∀ (P Q : List Bool) (m : ℕ), P.length + Q.length = 2 * m →
        coreWinding P = coreWinding Q →
        Module.finrank k ((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 0) = catalan m ∧
        ∀ {h q : ℤ}, h + q = 0 → h ≠ 0 → (A.Ann.Hom (A.core P) (A.core Q)).Hdeg h q = ⊥) ∧
      Annular.DetectsWireJet A.reconstruction.nu.hom ∧
      (∀ {N s : ℕ} (hN : 1 ≤ N), 1 ≤ s →
        Gl2.Annular.DetectsArtinWireJet A.reconstruction.nu.hom N s hN) ∧
      (letI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
       Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
          (Annular.wireResidue k).hom (Gl2.Annular.upperJetDisplacement A.reconstruction) ∧
       Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
          (Annular.wireResidue k).hom (Gl2.Annular.reflectedJetDisplacement A.radialWire) ∧
       (∀ {N s : ℕ} (hN : 2 ≤ N), s < N →
         Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
           (Gl2.Annular.wireArtinResidue k N (by omega)).hom
           (Gl2.Annular.artinUpperJetDisplacement A.reconstruction N s) ∧
         Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
           (Gl2.Annular.wireArtinResidue k N (by omega)).hom
           (Gl2.Annular.reflectedArtinJetDisplacement A.radialWire N s))) :=
  M.toAnnularHeartPackage.exists_comparison_assembled_of_boundedHeartDGInduction F B

end DGInductionBoundedHeartDischarge

end MeridionalExcisionPackage

/-- **Direct word-level C9 existence reduction** (targeting `AnnularClosure.lean:39`):
given an arc-backed `DerivedGluingTheory`, a strict band bicategory `BandBackedDisk`, raw cyclic
word placements `WordPlacedExcision`, a `SignedCutPlacement` with collar/sewing calibrations,
heart/reconstruction/defect data, and a `BoundedHeartRealizationCompat`, constructs
`AnnularAssemblyInputs disk` and proves `∃ G A, Nonempty (AnnularComparison G.gl2 A)`. -/
theorem exists_annularComparison_of_wordPlacedExcision.{u, v, w, w', w''} [CharZero k]
    (core : Prop72AnnularCoreInputs k) (disk : DerivedGluingTheory k)
    (hdisk : disk.gl2 = Gl2DiskTheory.arc disk.marking.evaluator.signed.pigments
      disk.marking.evaluator.signed.tee_transcendental)
    (cut : Annular.GeometricLabelCut core.core core.pure (ordinaryLabelSpace k))
    (placement : SignedCutPlacement disk)
    (band : BandBackedDisk disk.gl2)
    (wordExcision :
      WordPlacedExcision (B := core.toAnnularCoreGeometry) band.toSignedCutOperations cut)
    (unitCollar :
      (Strict.Trace.insertZeroHom (Strict.Bimodule.diagonal (disk.gl2.disk 1))
        (disk.gl2.web placement.coreStack.out)).mapH
        ((disk.gl2.disk 1).cohomologyCategory.id (disk.gl2.web placement.coreStack.out)) =
        (positiveCut.chains disk.gl2).cls (band.toSignedCutOperations.unit positiveCut)
          (band.toSignedCutOperations.closed_unit positiveCut))
    (sewInsert : ∀ {P Q R : List Bool} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
      (l : SignedCutIndex P R) (s : PlacedStack disk i j l), s ∈ placement.exteriors i j l →
      ∀ x y, insertCutBall disk l s.out (s.sew disk x y) =
        (band.toSignedCutOperations.stack i j l).mapH₂
          (insertCutBall disk j s.first x) (insertCutBall disk i s.second y))
    (heartPlacement : Annular.PlacedHeartData.{u, v} cut)
    (reconstruction : Annular.HeartReconstruction
      (PlacedHeartData.ordinaryHeart (B := core.toAnnularCoreGeometry) heartPlacement).heart)
    (defect : Annular.DefectRealization core.Ann (core.core []))
    (projection : Annular.DefectProjection defect)
    (boundary : Annular.RadialBoundary defect)
    {H : Type w} [Category.{w'} H] [Abelian H] [HasDerivedCategory.{w''} H]
    [HasZeroObject core.Ann.DerivedRightModules]
    [Preadditive core.Ann.DerivedRightModules]
    [∀ n : ℤ, (shiftFunctor core.Ann.DerivedRightModules n).Additive]
    [Pretriangulated core.Ann.DerivedRightModules]
    (B : Annular.BoundedHeartRealizationCompat defect H) :
    Nonempty (AnnularAssemblyInputs.{u, v, w, w', w''} disk) ∧
      ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k),
        Nonempty (AnnularComparison G.gl2 A) := by
  let M := MeridionalExcisionPackage.ofBandBackedArc core disk hdisk cut placement band
    wordExcision unitCollar sewInsert heartPlacement reconstruction defect projection boundary
  let : HasZeroObject M.core.Ann.DerivedRightModules := ‹_›
  let : Preadditive M.core.Ann.DerivedRightModules := ‹_›
  let : ∀ n : ℤ, (shiftFunctor M.core.Ann.DerivedRightModules n).Additive := ‹_›
  let : Pretriangulated M.core.Ann.DerivedRightModules := ‹_›
  exact ⟨⟨M.toAnnularAssemblyInputs B⟩, M.exists_comparison_of_boundedHeart B⟩

end EndToEndC9Bridge

end ExoticS4.Annular.MeridionalExcision
