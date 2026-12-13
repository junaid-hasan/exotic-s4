module

public import ExoticS4.Lib.Gluing.SignedBandUnits

public import ExoticS4.Lib.Annular.RotationResolution
public import ExoticS4.Paper.EmptyCutSupport
public import ExoticS4.Paper.MeridionalBendCalibration
public import ExoticS4.Lib.Annular.MeridionalWordPlacement
public import ExoticS4.Lib.Annular.GeometricAugmentedHeart
public import ExoticS4.Lib.Annular.CharacterShiftReading
public import ExoticS4.Lib.Annular.RealizationAdjunction
public import ExoticS4.Lib.Annular.RadialFlag
public import ExoticS4.Lib.Annular.VacuumLowDegree
public import ExoticS4.Spikes.AnnularUnit
public import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Assembling the marked annular comparison

The signed self-cut compares with the normalized power category before the
heart or its reconstruction is chosen. The unit and the ordered product
in this comparison refer to the independently placed collars
(X 1752–1765, 3982–3996; F 263–266).
-/

@[expose] public noncomputable section

namespace ExoticS4

open CategoryTheory DGCat Strict TensorProduct Annular

variable {k : Type} [Field k]

/-- The half number of feet at a compatible signed meridional cut. -/
structure SignedCutIndex (P Q : List Bool) where
  /-- The matching disk has twice this many feet. -/
  pairs : ℕ
  length_eq : P.length + Q.length = 2 * pairs
  winding_eq : coreWinding P = coreWinding Q

/-- The full trace of the marked disk, including the positive bar lengths. -/
abbrev SignedCutIndex.chains {P Q : List Bool} (i : SignedCutIndex P Q) (T : Gl2DiskTheory k) :=
  Trace.complex (Bimodule.diagonal (T.disk i.pairs))

/-- Input operations obtained from stacking the bent signed cut (X 1752–1760,
F 263–266). They are specified independently of normalization. -/
structure SignedCutOperations (T : Gl2DiskTheory k) where
  /-- The chain assigned to the identity collar at the given cut. -/
  unit : ∀ {P}, (i : SignedCutIndex P P) → (i.chains T).V
  closed_unit : ∀ {P} (i : SignedCutIndex P P), (i.chains T).d (unit i) = 0
  /-- Ordered stacking before normalizing or applying the gluing functor. -/
  stack : ∀ {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R) (l : SignedCutIndex P R),
    GComplex.Hom ((j.chains T).tensor (i.chains T)) (l.chains T)

/-- Zero-foot cut of the empty core (X 4342–4343). -/
def emptyCut : SignedCutIndex [] [] := ⟨0, rfl, rfl⟩

/-- Index of the one positive core. -/
def positiveCut : SignedCutIndex [true] [true] := ⟨1, rfl, rfl⟩

variable (G : DerivedGluingTheory k)

/-- A ball in the specified marked disk with its actual rounded boundary. -/
abbrev CutBall {n : ℕ} (a : Matching n) :=
  BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a)

/-- Insert the signed evaluation of a physical ball at its own matching. -/
def insertCutBall {P Q} (i : SignedCutIndex P Q) (a : Matching i.pairs) (x : CutBall G a) :
    (i.chains G.gl2).H :=
  MarkedMeridionalCut.insertBall G a (Skein.mk x)

/-- An exterior with ordered incoming holes fixed independently of excision.
The outer and inner matchings can belong to three different signed disks. -/
structure PlacedStack {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) where
  /-- Matching for the outer morphism in the ordered composition. -/
  first : Matching j.pairs
  /-- Matching for the inner morphism in the ordered composition. -/
  second : Matching i.pairs
  /-- Matching on the boundary of the sewn output. -/
  out : Matching l.pairs
  /-- The fixed ambient filling carrying the two marked holes. -/
  exterior : CutBall G out
  /-- Hole receiving the outer morphism. -/
  left : Fin exterior.n
  /-- Hole receiving the inner morphism. -/
  right : Fin exterior.n
  distinct : left ≠ right
  leftLink : G.marking.evaluator.round first first = exterior.link left
  rightLink : G.marking.evaluator.round second second = exterior.link right

/-- Evaluate both inner fillings at the named holes of the exterior. -/
def PlacedStack.sew {P Q R i j l} (s : PlacedStack (P := P) (Q := Q) (R := R) G i j l)
    (x : CutBall G s.first) (y : CutBall G s.second) : CutBall G s.out :=
  (s.exterior.updateLabel s.left (s.leftLink ▸ G.lasagna.algebra.ev x)).updateLabel
    s.right (s.rightLink ▸ G.lasagna.algebra.ev y)

namespace MarkedMeridionalCut.StationaryCore

variable {G} {K : MarkedMeridionalCut.GeometricBendMarking G}
  (S : MarkedMeridionalCut.StationaryCore K)

/-- The actual twice-punctured stationary cylinder as an ordered input to
the geometric excision assembly (F 1299–1302, X 1758–1760). -/
def placedStack : PlacedStack G positiveCut positiveCut positiveCut where
  first := Matching.oneArc
  second := Matching.oneArc
  out := Matching.oneArc
  exterior := (S.left.after S.right S.disjoint (G.lasagna.algebra.ev S.ball)).puncture
    (G.lasagna.algebra.ev S.ball)
  left := (0 : Fin (S.ball.n + 2))
  right := (0 : Fin (S.ball.n + 1)).succ
  distinct := (Fin.succ_ne_zero _).symm
  leftLink := rfl
  rightLink := rfl

/-- The ordered input uses the same geometric sewing on every pair of balls
as the scalar-line test (F 1299–1302). -/
theorem placedStack_sew (x y : CutBall G Matching.oneArc) :
    Skein.mk (S.placedStack.sew G x y) = S.sew (Skein.mk x) (Skein.mk y) :=
  congrArg₂ (fun v w : G.lasagna.algebra.H (G.marking.evaluator.round Matching.oneArc
      Matching.oneArc) =>
        Skein.mk ((S.placedStack.exterior.updateLabel S.placedStack.left v).updateLabel
          S.placedStack.right w))
    (Skein.ballEval_mk (A := G.lasagna.algebra) x).symm
    (Skein.ballEval_mk (A := G.lasagna.algebra) y).symm

end MarkedMeridionalCut.StationaryCore

/-- The geometric exterior tests and the one-core unit filling. The core
test prevents an empty family of sewing comparisons (F 1294–1302). -/
structure SignedCutPlacement where
  /-- The geometric sewing tests at each triple of signed boundaries. -/
  exteriors : ∀ {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R), Set (PlacedStack G i j l)
  /-- The bends use the independently signed evaluations of rounded movies (F 1294–1302). -/
  bendMarking : MarkedMeridionalCut.GeometricBendMarking G
  /-- One stationary movie and its two collared placements (F 1299–1302). -/
  stationaryCore : MarkedMeridionalCut.StationaryCore bendMarking
  core_mem : stationaryCore.placedStack ∈ exteriors positiveCut positiveCut positiveCut

variable {G} in
/-- The required one-core exterior is obtained by puncturing the marked stationary filling twice. -/
abbrev SignedCutPlacement.coreStack (p : SignedCutPlacement G) := p.stationaryCore.placedStack

variable {G} in
/-- The identity of the placement is the ball of the very same stationary movie. -/
abbrev SignedCutPlacement.identity (p : SignedCutPlacement G) := p.stationaryCore.ball

variable {G} in
/-- The same open movie and snake identities fix the disk identity of the named
ball (F 1294–1302). -/
theorem SignedCutPlacement.disk_identity (p : SignedCutPlacement G) :
    MarkedMeridionalCut.unbend G _ _ (Skein.mk p.identity) =
      (G.gl2.disk 1).cohomologyCategory.id (G.gl2.web p.coreStack.out) :=
  p.stationaryCore.disk_unit

variable {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}

/-- The missing coherent excision on the same powers and the same marked
disk as the cut coefficient. The two compatibility tests involve all chains. -/
structure SignedPowerExcision (op : SignedCutOperations T)
    (cut : GeometricLabelCut B.core B.pure irrep) where
  /-- The signed chain comparison into the normalized power Homs. -/
  toPowerHom : ∀ {P Q} (i : SignedCutIndex P Q),
    GComplex.Hom (i.chains T) (cut.powers.Hom (cut.power P) (cut.power Q))
  quasiIso : ∀ {P Q} (i : SignedCutIndex P Q), (toPowerHom i).QuasiIso
  toPowerHom_unit : ∀ {P} (i : SignedCutIndex P P), (toPowerHom i).f (op.unit i) = cut.powers.id _
  /-- One-slot presentations of the marked disk chains (F 549–576). -/
  letters : ∀ m, MeridionalCut.DiskLetters (T.disk m)
  /-- The physical stack comparison on pairs of closed words
  at independent lengths (X 1752–1760). -/
  toPowerHom_stack_words : ∀ {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) n a (g : (letters j.pairs).Word a n a)
    m b (f : (letters i.pairs).Word b m b),
    (toPowerHom l).f ((op.stack i j l).f (g.close ⊗ₜ[k] f.close)) =
      cut.powers.compL _ _ _ ((toPowerHom j).f g.close) ((toPowerHom i).f f.close)
  incompatible : ∀ P Q, coreWinding P ≠ coreWinding Q →
    Subsingleton (cut.powers.Hom (cut.power P) (cut.power Q)).H
  spanning : ∀ {P Q} (i : SignedCutIndex P Q) (q : ℤ), (i.chains T).Hdeg 0 q ≤
    ⨆ a : Matching i.pairs, (((T.disk i.pairs).Hom (T.web a) (T.web a)).Hdeg 0 q).map
      (Trace.insertZeroHom (Bimodule.diagonal (T.disk i.pairs)) (T.web a)).mapH

namespace SignedPowerExcision

variable {op : SignedCutOperations T} {cut : GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut)

/-- Agreement on the placed words implies stacking on the full normalized
chain complexes, at every bar length (X 1752–1760, F 549–576). -/
theorem toPowerHom_stack {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) (g : (j.chains T).V) (f : (i.chains T).V) :
    (E.toPowerHom l).f ((op.stack i j l).f (g ⊗ₜ[k] f)) =
      cut.powers.compL _ _ _ ((E.toPowerHom j).f g) ((E.toPowerHom i).f f) :=
  LinearMap.congr_fun (LinearMap.congr_fun ((E.letters j.pairs).stack_ext (E.letters i.pairs)
    (f := TensorProduct.curry ((E.toPowerHom l).f ∘ₗ (op.stack i j l).f))
    (g := (cut.powers.compL _ _ _).compl₁₂ (E.toPowerHom j).f (E.toPowerHom i).f)
    (E.toPowerHom_stack_words i j l)) g) f

/-- The coherent gluing functor on an ordered pair of power objects. -/
def onPowers (cut : GeometricLabelCut B.core B.pure irrep) (P Q : List Bool) :=
  (B.Ann.castHom (cut.onPower P) (cut.onPower Q)).comp
    ((cut.extend.comp cut.glue).map (cut.power P) (cut.power Q))

private theorem cast_bijective {D : DGCat k} {a b a' b' : D.Obj} (ha : a = a') (hb : b = b') :
    (D.castHom ha hb).QuasiIso := by
  subst ha
  subst hb
  change Function.Bijective (fun x => (GComplex.Hom.id (D.Hom a b)).mapH x)
  simpa only [GComplex.Hom.mapH_id] using
    (show Function.Bijective (fun x : (D.Hom a b).H => x) from ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩)

private theorem onPowers_quasiIso (cut : GeometricLabelCut B.core B.pure irrep) (P Q : List Bool) :
    (onPowers cut P Q).QuasiIso := by
  change Function.Bijective (fun x => (onPowers cut P Q).mapH x)
  simp only [onPowers, DGFunctor.comp, GComplex.Hom.mapH_comp]
  exact (cast_bijective _ _).comp ((cut.gluePower _ Q).comp (cut.extendPower _ Q))

/-- The actual gluing on the completed annular category, after the signed chain map. -/
def glue {P Q} (i : SignedCutIndex P Q) := (onPowers cut P Q).comp (E.toPowerHom i)

theorem glue_quasiIso {P Q} (i : SignedCutIndex P Q) : (E.glue i).QuasiIso :=
  show Function.Bijective _ from by
    change Function.Bijective (fun x => ((onPowers cut P Q).comp (E.toPowerHom i)).mapH x)
    simp only [GComplex.Hom.mapH_comp]
    exact (onPowers_quasiIso cut P Q).comp (E.quasiIso i)

theorem glue_unit {P} (i : SignedCutIndex P P) : (E.glue i).f (op.unit i) = B.Ann.id _ :=
  (congrArg (onPowers cut P P).f (E.toPowerHom_unit i)).trans
    ((congrArg (B.Ann.castHom (cut.onPower P) (cut.onPower P)).f
      ((cut.extend.comp cut.glue).map_id _)).trans (B.Ann.castHom_id_obj _))

include E in
/-- The scalar map into the zero-foot disk Hochschild complex closes to the
identity on the same annulus as all the signed powers (X 4342–4343, 4923–4926). -/
theorem emptyIdentity_of_scalar (u : GComplex.Hom (GComplex.unit k) (emptyCut.chains T))
    (hu : u.QuasiIso) (mark : u.f (1 : k) = op.unit emptyCut) :
    (Gl2.Annular.emptyScalarMap (B.Ann.Hom (B.core []) (B.core []))
      (B.Ann.id _) (B.Ann.id_deg _) (B.Ann.id_closed _)).QuasiIso := by
  let sew := E.glue emptyCut
  have he : sew.comp u = Gl2.Annular.emptyScalarMap _ (B.Ann.id (B.core []))
      (B.Ann.id_deg _) (B.Ann.id_closed _) := by
    apply GComplex.Hom.ext
    apply LinearMap.ext_ring
    change sew.f (u.f (1 : k)) = (1 : k) • B.Ann.id _
    rw [mark, one_smul]
    exact E.glue_unit emptyCut
  rw [← he]
  change Function.Bijective (fun x => (sew.comp u).mapH x)
  simp only [GComplex.Hom.mapH_comp]
  exact (E.glue_quasiIso emptyCut).comp hu

include E in
/-- An unmarked rank calculation on the full zero-foot trace suffices. The
meridional quasi-isomorphism transfers the rank, and the identity of the actual
empty core is nonzero because it acts by identity (X 4342–4343, 4923–4924). -/
theorem emptyIdentity_of_rank (rank : Module.finrank k (emptyCut.chains T).H = 1) :
    (Gl2.Annular.emptyScalarMap (B.Ann.Hom (B.core []) (B.core []))
      (B.Ann.id _) (B.Ann.id_deg _) (B.Ann.id_closed _)).QuasiIso := by
  let X := B.core []
  let M := B.Ann.Hom X X
  let z := B.Ann.cohomologyCategory.id X
  let u := Gl2.Annular.emptyScalarMap M (B.Ann.id X) (B.Ann.id_deg X) (B.Ann.id_closed X)
  have hr : Module.finrank k M.H = 1 :=
    (LinearEquiv.ofBijective (E.glue emptyCut).mapH
      (E.glue_quasiIso emptyCut)).finrank_eq.symm.trans rank
  have nz : z ≠ 0 := MarkedMeridionalCut.id_ne_zero_of_rank _ _ (by
    simpa [X] using B.end_rank 0)
  have cls (t : k) : u.mapH ((GComplex.unit k).cls t rfl) = t • z :=
    u.mapH_cls t rfl
  constructor
  · intro x y eq
    obtain ⟨s, hs, rfl⟩ := GComplex.exists_cls x
    obtain ⟨t, ht, rfl⟩ := GComplex.exists_cls y
    have st : s = t := (smul_left_injective k nz) ((cls s).symm.trans (eq.trans (cls t)))
    exact (GComplex.unit k).cls_congr hs ht st
  · intro x
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' z nz).mp hr x
    exact ⟨(GComplex.unit k).cls t rfl, (cls t).trans ht⟩

theorem glue_stack {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) (g : (j.chains T).V) (f : (i.chains T).V) :
    (E.glue l).f ((op.stack i j l).f (g ⊗ₜ[k] f)) =
      B.Ann.compL _ _ _ ((E.glue j).f g) ((E.glue i).f f) :=
  (congrArg (onPowers cut P R).f (E.toPowerHom_stack i j l g f)).trans
    ((congrArg (B.Ann.castHom (cut.onPower P) (cut.onPower R)).f
      ((cut.extend.comp cut.glue).map_comp _ _ _ _ _)).trans
      (B.Ann.castHom_comp_f (cut.onPower P) (cut.onPower Q) (cut.onPower R) _ _))

theorem glue_span {P Q} (i : SignedCutIndex P Q) (q : ℤ) :
    (B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 q ≤
      ⨆ a : Matching i.pairs, (((T.disk i.pairs).Hom (T.web a) (T.web a)).Hdeg 0 q).map
        (((E.glue i).comp
          (Trace.insertZeroHom (Bimodule.diagonal (T.disk i.pairs)) (T.web a))).mapH) := by
  intro y hy
  let D := B.Ann.Hom (B.core P) (B.core Q)
  obtain ⟨v, dv, hv, rfl⟩ := D.exists_cls_of_mem_Hdeg hy
  obtain ⟨x, hx⟩ := (E.glue_quasiIso i).2 (D.cls v dv)
  have pre := E.spanning i q ((i.chains T).HProj_mem (0, q) x)
  have post := Submodule.mem_map_of_mem (f := (E.glue i).mapH) pre
  rw [Submodule.map_iSup] at post
  have hi : (E.glue i).mapH ((i.chains T).HProj (0, q) x) = D.cls v dv := by
    rw [GComplex.Hom.mapH_HProj, hx, GComplex.HProj_cls]
    exact D.cls_congr _ _ (D.proj_of_mem (0, q) hv)
  rw [← hi]
  apply IsMemLE.le_iff_mem_imp_mem.mp ?_ post
  apply iSup_mono
  intro a
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z, hz, GComplex.Hom.mapH_comp _ _ _⟩

/-- Both the disk comparison and the calibration of the independently
specified exteriors use this very signed ball marking (X 1752–1760). -/
structure MarkedExcision (G : DerivedGluingTheory k) (place : SignedCutPlacement G)
    (op : SignedCutOperations G.gl2) (cut : GeometricLabelCut B.core B.pure irrep)
    extends SignedPowerExcision op cut where
  /-- The stationary annular collar has the class of its length-zero cut cylinder (X 1752–1760). -/
  unit_collar : (Trace.insertZeroHom (Bimodule.diagonal (G.gl2.disk 1))
    (G.gl2.web place.coreStack.out)).mapH
      ((G.gl2.disk 1).cohomologyCategory.id (G.gl2.web place.coreStack.out)) =
    (positiveCut.chains G.gl2).cls (op.unit positiveCut) (op.closed_unit positiveCut)
  sew_insert : ∀ {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R) (l : SignedCutIndex P R)
    (s : PlacedStack G i j l), s ∈ place.exteriors i j l →
    ∀ x y, insertCutBall G l s.out (s.sew G x y) =
      (op.stack i j l).mapH₂ (insertCutBall G j s.first x) (insertCutBall G i s.second y)

variable {G : DerivedGluingTheory k} {place : SignedCutPlacement G}
  {ops : SignedCutOperations G.gl2} (exc : MarkedExcision G place ops cut)

include exc in
/-- The scalar map for the actual empty core is forced by signed zero-foot excision.
No independent trace augmentation or normalization is required (X 4342–4343, 4923–4924). -/
theorem MarkedExcision.emptyIdentity :
    (Gl2.Annular.emptyScalarMap (B.Ann.Hom (B.core []) (B.core []))
      (B.Ann.id _) (B.Ann.id_deg _) (B.Ann.id_closed _)).QuasiIso := by
  let A := B.Ann.Hom (B.core []) (B.core [])
  let f := exc.glue emptyCut
  have source (h q : ℤ) (hq : q ≠ 0) : (emptyCut.chains G.gl2).Hdeg h q = ⊥ := by
    rw [← G.marking.evaluator.disks_eq]
    exact G.marking.evaluator.signed.zeroFootTrace_support h q hq
  have full : A.Hdeg 0 0 = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨S, hs⟩ := A.exists_sum_HProj x
    rw [hs]
    apply Submodule.sum_mem
    rintro ⟨h, q⟩ _
    by_cases hq : q = 0
    · subst q
      rcases lt_trichotomy h 0 with hn | rfl | hp
      · have deg := A.Hdeg_le_Hδ (h := h) (q := 0) (add_zero h) (A.HProj_mem (h, 0) x)
        rw [B.hom_delta [] [] h hn, Submodule.mem_bot] at deg
        rw [deg]
        exact zero_mem _
      · exact A.HProj_mem (0, 0) x
      · have deg := A.HProj_mem (h, 0) x
        change A.HProj (h, 0) x ∈ (B.Ann.Hom (B.core []) (B.core [])).Hdeg h 0 at deg
        rw [B.hom_h [] [] h 0 hp, Submodule.mem_bot] at deg
        rw [deg]
        exact zero_mem _
    · obtain ⟨y, hy⟩ := (exc.glue_quasiIso emptyCut).2 x
      have mem := (emptyCut.chains G.gl2).HProj_mem (h, q) y
      change (emptyCut.chains G.gl2).HProj (h, q) y ∈ (emptyCut.chains G.gl2).Hdeg h q at mem
      rw [source h q hq, Submodule.mem_bot] at mem
      have hz := f.mapH_HProj (h, q) y
      change f.mapH y = x at hy
      rw [mem, map_zero, hy] at hz
      rw [← hz]
      exact zero_mem _
  apply exc.emptyIdentity_of_rank
  calc
    _ = Module.finrank k A.H :=
      (LinearEquiv.ofBijective f.mapH (exc.glue_quasiIso emptyCut)).finrank_eq
    _ = Module.finrank k (⊤ : Submodule k A.H) := (finrank_top k A.H).symm
    _ = Module.finrank k (A.Hdeg 0 0) := congrArg (fun S : Submodule k A.H =>
      Module.finrank k S) full.symm
    _ = 1 := by simpa [A] using B.end_rank 0

private theorem liftScalar {S A : GComplex k} (f : GComplex.Hom S A) (hf : f.QuasiIso)
    (e : S.V) (de : S.d e = 0) (z : A.V) (hz : z ∈ A.deg 0 0) (dz : A.d z = 0)
    (mark : f.f e = z) (scalar : (Gl2.Annular.emptyScalarMap A z hz dz).QuasiIso) :
    ∃ u : GComplex.Hom (GComplex.unit k) S, u.QuasiIso ∧
      u.mapH ((GComplex.unit k).cls (1 : k) rfl) = S.cls e de ∧ f.f (u.f (1 : k)) = z := by
  let u := Gl2.Annular.emptyScalarMap S (S.proj (0, 0) e) (S.proj_mem (0, 0) e) (by
    rw [S.d_proj_shift, de, map_zero])
  have closed : f.f (u.f (1 : k)) = z := by
    change f.f ((1 : k) • S.proj (0, 0) e) = z
    rw [one_smul, f.proj_apply, mark]
    exact A.proj_of_mem _ hz
  have comp : f.comp u = Gl2.Annular.emptyScalarMap A z hz dz := by
    apply GComplex.Hom.ext
    exact LinearMap.ext_ring (closed.trans (one_smul k z).symm)
  rw [← comp] at scalar
  have hu : Function.Bijective (fun x => f.mapH (u.mapH x)) := by
    change Function.Bijective (fun x => (f.comp u).mapH x) at scalar
    simpa only [GComplex.Hom.mapH_comp] using scalar
  refine ⟨u, ⟨fun _ _ he => hu.1 (congrArg f.mapH he), fun y => ?_⟩, ?_, closed⟩
  · obtain ⟨x, hx⟩ := hu.2 (f.mapH y)
    exact ⟨x, hf.1 hx⟩
  · apply hf.1
    simp only [GComplex.Hom.mapH_cls]
    exact A.cls_congr _ _ (closed.trans mark.symm)

include exc in
/-- The homogeneous zero-foot scalar on the cut represents the original marked collar
and closes to the literal empty-core identity. The supplied collar cycle may have
inhomogeneous exact components (X 4342–4343, 4923–4924). -/
theorem MarkedExcision.zeroFootScalar :
    ∃ u : GComplex.Hom (GComplex.unit k) (emptyCut.chains G.gl2), u.QuasiIso ∧
      u.mapH ((GComplex.unit k).cls (1 : k) rfl) =
        (emptyCut.chains G.gl2).cls (ops.unit emptyCut) (ops.closed_unit emptyCut) ∧
      (exc.glue emptyCut).f (u.f (1 : k)) = B.Ann.id (B.core []) :=
  liftScalar (exc.glue emptyCut) (exc.glue_quasiIso emptyCut) (ops.unit emptyCut)
    (ops.closed_unit emptyCut) _ (B.Ann.id_deg _) (B.Ann.id_closed _) (exc.glue_unit emptyCut)
    exc.emptyIdentity

include exc in
/-- Inserting the same ball at length zero gives the collar class (X 1752–1760). -/
theorem MarkedExcision.insert_identity :
    insertCutBall G positiveCut place.coreStack.out place.identity =
      (positiveCut.chains G.gl2).cls (ops.unit positiveCut) (ops.closed_unit positiveCut) :=
  (congrArg (Trace.insertZeroHom (Bimodule.diagonal (G.gl2.disk 1))
    (G.gl2.web place.coreStack.out)).mapH place.disk_identity).trans exc.unit_collar

/-- The actual named identity filling closes to the geometric core identity. -/
theorem close_identity :
    (exc.glue positiveCut).mapH (insertCutBall G positiveCut place.coreStack.out place.identity) =
      B.Ann.cohomologyCategory.id (B.core [true]) := by
  rw [exc.insert_identity, GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (exc.glue_unit positiveCut)

/-- Stacking the inserted classes of the two fillings agrees with closing
the independently sewn exterior on cohomology, in the indicated order. -/
theorem close_sewn {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) (s : PlacedStack G i j l) (hs : s ∈ place.exteriors i j l)
    (x : CutBall G s.first) (y : CutBall G s.second) :
    (exc.glue l).mapH (insertCutBall G l s.out (s.sew G x y)) =
      (B.Ann.comp _ _ _).mapH₂ ((exc.glue j).mapH (insertCutBall G j s.first x))
        ((exc.glue i).mapH (insertCutBall G i s.second y)) := by
  rw [exc.sew_insert i j l s hs x y]
  obtain ⟨g, dg, hg⟩ := GComplex.exists_cls (insertCutBall G j s.first x)
  obtain ⟨f, df, hf⟩ := GComplex.exists_cls (insertCutBall G i s.second y)
  rw [← hg, ← hf]
  simp only [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (exc.glue_stack i j l g f)

/-- The comparison on this particular annular theory. Its gluing is
definitionally the calibrated map in the unit and sewing theorems above. -/
def comparisonOn (A : AnnularTheory k)
    {cut : GeometricLabelCut A.core A.pure irrep}
    (exc : MarkedExcision (B := A.toAnnularCoreGeometry) G place ops cut) :
    AnnularComparison G.gl2 A where
  glue _ _ n h w := exc.glue ⟨n, h, w⟩
  glue_quasiIso _ _ n h w := exc.glue_quasiIso ⟨n, h, w⟩
  incompatible P Q h := by
    let := exc.incompatible P Q h
    exact (onPowers_quasiIso cut P Q).2.subsingleton
  closure_span _ _ n h w q := glue_span exc.toSignedPowerExcision ⟨n, h, w⟩ q

/-- For the comparison actually assembled from this excision, the required
exterior test proves multiplication on the entire one-core scalar line
(X 1752–1765, F 1299–1302). -/
theorem comparisonOn_scalar (A : AnnularTheory k)
    {cut : GeometricLabelCut A.core A.pure irrep}
    (exc : MarkedExcision (B := A.toAnnularCoreGeometry) G place ops cut) :
    let S := place.stationaryCore
    let a := Matching.oneArc
    let close := MarkedMeridionalCut.closeBall G (comparisonOn A exc)
      (P := [true]) (Q := [true]) rfl rfl a
    let H := ((G.gl2.disk 1).Hom (G.gl2.web a) (G.gl2.web a)).Hdeg 0 0
    close (Skein.mk S.ball) = A.Ann.cohomologyCategory.id (A.core [true]) ∧
      ∀ x y, MarkedMeridionalCut.unbend G a a x ∈ H → MarkedMeridionalCut.unbend G a a y ∈ H →
        close (S.sew y x) = A.Ann.cohomologyCategory.compL _ _ _ (close y) (close x) := by
  apply (place.stationaryCore.double_insertion_iff (comparisonOn A exc)).mp
  have h := close_sewn exc positiveCut positiveCut positiveCut place.coreStack place.core_mem
    place.identity place.identity
  exact (congrArg (MarkedMeridionalCut.closeBall G (comparisonOn A exc)
    (P := [true]) (Q := [true]) rfl rfl Matching.oneArc)
    (place.stationaryCore.placedStack_sew _ _).symm).trans h

/-- Supply C9 after constructing the common geometry and its independent
reconstruction and radial data on the assembled heart (X 3883–3896).
Only the initial power comparison and the trace spanning assertion enter
the resulting disk-cut fields. -/
theorem exists_annularComparison_of_signedCut (G : DerivedGluingTheory k)
    {place : SignedCutPlacement G} {op : SignedCutOperations G.gl2}
    (exc : MarkedExcision G place op cut) (H : RealizedCutHeart cut)
    (W : HeartReconstruction H.heart)
    (wire : RadialWireComparison W) (D : DefectRealization B.Ann (B.core []))
    (projection : DefectProjection D) (boundary : RadialBoundary D)
    (invariants : D.InvariantsVanish) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) := by
  let A : AnnularTheory k :=
    { toAnnularCoreGeometry := B
      heart := H.heart
      heartLabels := H.labels
      reconstruction := W
      radialWire := wire
      realization := D
      projection := projection
      radialBoundary := boundary
      thm_7_1_invariants := invariants }
  exact ⟨G, A, ⟨comparisonOn A exc⟩⟩

end SignedPowerExcision

/-- Underlying vector space of the binary-form projector of highest weight
`n`. Forgetting the constant action also forgets the determinant twist
(X 3962–3976, 4294–4302). -/
abbrev ordinaryLabelSpace (k : Type) [Field k] (a : ℕ × ℤ) : ModuleCat k :=
  ModuleCat.of k (MvPolynomial.homogeneousSubmodule (Fin 2) k a.1)

theorem ordinaryLabel_nonzero (a : ℕ × ℤ) : ¬CategoryTheory.Limits.IsZero
    (ordinaryLabelSpace k a) := by
  have : Nontrivial (ordinaryLabelSpace k a) :=
    Module.nontrivial_of_finrank_eq_succ (TauCeti.finrank_homogeneousSubmodule_fin_two k a.1)
  exact fun h => not_subsingleton _ (ModuleCat.subsingleton_of_isZero h)

/-- The ordinary projector images have nonzero finite fibers in every determinant
translate by the binary-form dimension formula (X 3962–3976, 4295–4297). -/
def PlacedHeartData.ordinaryHeart {B : AnnularCoreGeometry k}
    {cut : GeometricLabelCut B.core B.pure (ordinaryLabelSpace k)}
    (p : Annular.PlacedHeartData cut) :
    RealizedCutHeart cut :=
  p.realize B.cores_generate ordinaryLabel_nonzero (fun a =>
    (inferInstance : Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin 2) k a.1)))

namespace Annular

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

/-- The physical empty-annulus comparison after summing the internal weights.
The marked adjunction sends the unit map of this defect to the identity of the
same empty core, and the zero-foot cut is generated by that identity
(X 4342–4343, 4923–4926). -/
structure VacuumSectionComparison {C : DGCat k} {one : C.Obj} (D : DefectRealization C one) where
  /-- The derived adjunction for the empty-core representable in each perverse degree. -/
  equiv : ∀ n, D.vacuumSections n ≃+ ↥((C.Hom one one).Hδ n)
  equiv_unit : ((equiv 0).toEquiv.toFun D.vacuumUnit).val =
    (C.Hom one one).cls (C.id one) (C.id_closed one)
  /-- Sewing the scalar to this empty annulus is a quasi-isomorphism. -/
  emptyIdentity :
    (Gl2.Annular.emptyScalarMap (C.Hom one one) (C.id one) (C.id_deg one)
      (C.id_closed one)).QuasiIso

/-- The normalized zero-foot scalar and the marked adjunction compute every
nonzero-degree vacuum test of this defect (X 4342–4343, 4923–4926). -/
theorem VacuumSectionComparison.vanishes {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (V : VacuumSectionComparison D) {n : ℤ} (hn : n ≠ 0) : Subsingleton (D.vacuumSections n) := by
  let e := perverseIso _ V.emptyIdentity n
  have h := ofModule_perverse_isZero (ModuleCat.of k k) hn
  have : Subsingleton ↥((C.Hom one one).Hδ n) :=
    ModuleCat.subsingleton_of_isZero (h.of_iso e.symm)
  exact (V.equiv n).injective.subsingleton

/-- Construct the all-weight adjunction on the vacuum from the marked scalar cut
and graded lifts. The degree-zero component is forced by the unit triangle and sends
the actual section of one to the identity (X 4342–4343, 4923–4926). -/
def VacuumSectionComparison.ofLifts [CharZero k] {C : DGCat k} {one : C.Obj}
    {D : DefectRealization C one}
    (R : RadialBoundary D)
    (scalar : (Gl2.Annular.emptyScalarMap (C.Hom one one) (C.id one) (C.id_deg one)
      (C.id_closed one)).QuasiIso)
    (tests : ∀ n : ℤ, 2 ≤ n → VacuumLiftTests D n) : VacuumSectionComparison D := by
  let u := Gl2.Annular.emptyScalarMap (C.Hom one one) (C.id one) (C.id_deg one) (C.id_closed one)
  let ann : k ≃+ ↥((C.Hom one one).Hδ 0) :=
    (LinearEquiv.ofBijective (ordinaryClass (ModuleCat.of k k))
      (ordinaryClass_bijective _)).toAddEquiv.trans
        (perverseIso u scalar 0).toLinearEquiv.toAddEquiv
  let equiv (n : ℤ) : D.vacuumSections n ≃+ ↥((C.Hom one one).Hδ n) :=
    if h : n = 0 then h ▸ R.vacuumScalarEquiv.symm.trans ann else by
      have zero := ModuleCat.subsingleton_of_isZero
        ((ofModule_perverse_isZero (ModuleCat.of k k) h).of_iso (perverseIso u scalar n).symm)
      have : Subsingleton (D.vacuumSections n) := by
        by_cases hn : n < 2
        · exact R.vacuum_low_vanishes hn h
        · exact (tests n (by omega)).vanishes
      letI := uniqueOfSubsingleton (0 : D.vacuumSections n)
      letI := @uniqueOfSubsingleton ↥((C.Hom one one).Hδ n) zero 0
      exact AddEquiv.ofUnique
  refine ⟨equiv, ?_, scalar⟩
  change ((equiv 0) D.vacuumUnit).val = _
  simp only [equiv, dite_eq_left rfl, AddEquiv.trans_apply, ← R.vacuumScalarEquiv_one,
    AddEquiv.symm_apply_apply]
  exact (u.mapH_cls _ _).trans ((C.Hom one one).cls_congr _ _ (one_smul k _))

end Annular

/-- The geometric inputs left by the marked constructor. In particular
the heart, its representation and the meridional comparison are built
from the tests in these data (X 1752–1765, 3883–3896, 4294–4302). -/
structure AnnularComparisonPlacement.{u, v} (k : Type) [Field k] where
  /-- The marked disk and lasagna theory supplying the ball evaluations. -/
  disk : DerivedGluingTheory k
  /-- The annular core geometry, including its surface and seam data. -/
  base : AnnularCoreGeometry k
  /-- The signed power and label model with its binary-form coefficient. -/
  cut : GeometricLabelCut base.core base.pure (ordinaryLabelSpace k)
  /-- The independently specified identity and two-hole exteriors. -/
  placement : SignedCutPlacement disk
  /-- Ordered collar operations on the full signed disk traces. -/
  operations : SignedCutOperations disk.gl2
  /-- Excision of this disk with its unit and physical sewing calibrations. -/
  excision : SignedPowerExcision.MarkedExcision disk placement operations cut
  /-- Placement and local tests used to construct the represented symmetric heart. -/
  heartPlacement : PlacedHeartData.{u, v} cut
  /-- Tensor automorphisms of the constructed heart acting on its moving core. -/
  reconstruction :
    HeartReconstruction (PlacedHeartData.ordinaryHeart (B := base) heartPlacement).heart
  /-- The realization defect at the annular vacuum. -/
  defect : DefectRealization base.Ann (base.core [])
  /-- Projection formula for this same defect. -/
  projection : DefectProjection defect
  /-- The radial connecting line in its cofiber. -/
  boundary : RadialBoundary defect

/-- Annular comparison placement together with degree-two vanishing tests
(X 4342–4353, 4923–4929). -/
structure AnnularComparisonGeometry.{u, v} (k : Type) [Field k]
    extends AnnularComparisonPlacement.{u, v} k where
  /-- Degree-two compact lifts whose realizations have vanishing Hom space to `1`. -/
  vacuumTwo : VacuumLiftTests defect 2

open Gl2 Gl2.Tangle Annular.RadialClosure.Fibre in
/-- Comparison maps embedding the realized rotation-character Hom space into
the reduced radial foam Hom complex and the closed foam Hom complex into
`End(1)` (X 4685–4695, 4923–4929). -/
structure AnnularRadialComparison (p : AnnularComparisonPlacement k) (n q : ℤ) where
  /-- The remaining feet after closing the distinguished one. -/
  feet : Type
  /-- The parallel input complex in the reduced foam category (X 4685–4695). -/
  parallel : Cx (FoamCat₀ p.disk.marking.evaluator.signed.pigments k feet)
  /-- The open complex with its additional marked foot (X 4685–4695). -/
  radial : Cx (FoamCat₀ p.disk.marking.evaluator.signed.pigments k (feet ⊕ Unit))
  /-- Injection from the annular Hom space into the open radial foam Hom complex. -/
  toOpenHom : ↥((p.base.Ann.Hom
    (p.defect.realization (p.defect.coordinates.vacuumLift n q)).1 (p.base.core [])).Hdeg 0 0) ↪
    ↥((FoamCat₀.homComplex ((Cx.map place).obj parallel) radial).Hdeg (n - 2 * q) (2 * q))
  /-- Injection from the closed foam Hom complex into `End(1)`. -/
  fromClosedHom : ↥((FoamCat₀.homComplex parallel ((Cx.map close).obj radial)).Hdeg
    (n - 2 * q) (2 * q)) ↪ ↥((p.base.Ann.Hom (p.base.core []) (p.base.core [])).Hdeg
      (n - 2 * q) (2 * q))

/-- For every rotation weight `q`, the Hom space from the realization of the
degree-`n` lift of the weight-`q` rotation character to the unit of the annular
category vanishes. In X 4923–4929 this follows from the adjunction
`RΓ(J, D) = End(1) = k` in nonzero perverse degrees `n`. -/
def AnnularComparisonPlacement.CharacterLiftsVanish (p : AnnularComparisonPlacement k)
    (n : ℤ) : Prop :=
  ∀ q, Subsingleton (p.defect.L.obj (p.defect.coordinates.vacuumLift n q) ⟶
    p.base.Ann.derivedRepresentable (p.base.core []))

/-- In any nonzero perverse degree `n`, the `(n - 2 * q, 2 * q)` cohomology of
`End(1)` vanishes because the scalar map `k → End(1)` is a quasi-isomorphism
(X 4342–4343, 4923–4929). -/
theorem AnnularComparisonPlacement.subsingleton_end_unit_Hdeg
    (p : AnnularComparisonPlacement k) {n : ℤ} (hn : n ≠ 0) (q : ℤ) :
    Subsingleton
      ↥((p.base.Ann.Hom (p.base.core []) (p.base.core [])).Hdeg (n - 2 * q) (2 * q)) := by
  let H := p.base.Ann.Hom (p.base.core []) (p.base.core [])
  have hδ : Subsingleton ↥(H.Hδ n) := ModuleCat.subsingleton_of_isZero
    ((ofModule_perverse_isZero (ModuleCat.of k k) hn).of_iso
      (perverseIso _ p.excision.emptyIdentity n).symm)
  exact (Submodule.inclusion_injective (H.Hdeg_le_Hδ (h := n - 2 * q) (q := 2 * q) (n := n)
    (by omega))).subsingleton

/-- At degree two and rotation weight one, the full one-arc disk endomorphism
cohomology `H^{0, 2}` cannot inject into `H^{0, 2}(End(1))`: its dot has rank
one, whereas the empty-annulus scalar quasi-isomorphism kills `H^{0, 2}(End(1))`
(X 4535–4537, 4689–4695, 4923–4929). -/
theorem AnnularComparisonPlacement.no_oneArc_end_embedding (p : AnnularComparisonPlacement k) :
    let T := p.disk.gl2
    let a := T.web Matching.oneArc
    let one := p.base.core []
    IsEmpty (↥(((T.disk 1).Hom a a).Hdeg 0 2) ↪ ↥((p.base.Ann.Hom one one).Hdeg 0 2)) := by
  intro T a one
  let H := p.base.Ann.Hom one one
  have vac : Subsingleton ↥(H.Hδ 2) := ModuleCat.subsingleton_of_isZero
    ((ofModule_perverse_isZero (ModuleCat.of k k) (by decide : (2 : ℤ) ≠ 0)).of_iso
      (perverseIso _ p.excision.emptyIdentity 2).symm)
  have : Subsingleton ↥(H.Hdeg 0 2) :=
    (Submodule.inclusion_injective (H.Hdeg_le_Hδ (h := 0) (q := 2) (n := 2) rfl)).subsingleton
  have rank : Module.finrank k (((T.disk 1).Hom a a).Hdeg 0 2) = 1 :=
    (T.hom_rank 1 Matching.oneArc Matching.oneArc 2).trans
      ((congrArg (arcRank 1 · 2) Matching.oneArc.circleCount_self).trans (by decide))
  have := Module.nontrivial_of_finrank_eq_succ rank
  exact ⟨fun f => not_subsingleton _ f.injective.subsingleton⟩

open Gl2 Gl2.Tangle in
/-- The projected open Hom complex for a pair of Karoubi foam complexes,
matching the domain of `RadialClosure.gradedSummandMate` (F 1191–1195, 1519–1528). -/
def projectedOpenHom {R B : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)]
    {P : Pigments R}
    (K : CategoryTheory.Idempotents.Karoubi (Cx (FoamCat P k B)))
    (L : CategoryTheory.Idempotents.Karoubi (Cx (FoamCat P k (B ⊕ Unit)))) : GComplex k :=
  GComplex.sum ℤ fun r : ℤ =>
    let Lr : CategoryTheory.Idempotents.Karoubi (Cx (FoamCat P k (B ⊕ Unit))) :=
      ((CategoryTheory.Idempotents.functorExtension₂ _ _).obj (FoamCat.shiftCx r)).obj L
    let Ks := fun _ : Unit => K.X
    let Ls := fun _ : Unit => Lr.X
    let X := Annular.RadialClosure.projectorAt (k := k)
      (Cx.AdjunctionOn.realizeLeft Ks Ls Annular.RadialClosure.place Annular.RadialClosure.close)
      (.input ()) K.p K.idem
    let Y := Annular.RadialClosure.projectorAt (k := k)
      (Cx.AdjunctionOn.realizeRight Ks Ls Annular.RadialClosure.place Annular.RadialClosure.close)
      (.input ()) Lr.p Lr.idem
    ((X.map (Cx.AdjunctionOn.leftFunctor Ks Ls Annular.RadialClosure.place
      Annular.RadialClosure.close)).hom Y).complex.qshift r

open Gl2 Gl2.Tangle in
/-- The projected closed Hom complex for a pair of Karoubi foam complexes,
matching the codomain of `RadialClosure.gradedSummandMate` (F 1191–1195, 1519–1528). -/
def projectedClosedHom {R B : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)]
    {P : Pigments R}
    (K : CategoryTheory.Idempotents.Karoubi (Cx (FoamCat P k B)))
    (L : CategoryTheory.Idempotents.Karoubi (Cx (FoamCat P k (B ⊕ Unit)))) : GComplex k :=
  GComplex.sum ℤ fun r : ℤ =>
    let Lr : CategoryTheory.Idempotents.Karoubi (Cx (FoamCat P k (B ⊕ Unit))) :=
      ((CategoryTheory.Idempotents.functorExtension₂ _ _).obj (FoamCat.shiftCx r)).obj L
    let Ks := fun _ : Unit => K.X
    let Ls := fun _ : Unit => Lr.X
    let X := Annular.RadialClosure.projectorAt (k := k)
      (Cx.AdjunctionOn.realizeLeft Ks Ls Annular.RadialClosure.place Annular.RadialClosure.close)
      (.input ()) K.p K.idem
    let Y := Annular.RadialClosure.projectorAt (k := k)
      (Cx.AdjunctionOn.realizeRight Ks Ls Annular.RadialClosure.place Annular.RadialClosure.close)
      (.input ()) Lr.p Lr.idem
    (X.hom (Y.map (Cx.AdjunctionOn.rightFunctor Ks Ls Annular.RadialClosure.place
      Annular.RadialClosure.close))).complex.qshift r

open Gl2 Gl2.Tangle in
/-- Karoubi-projected radial foam comparison maps using
`RadialClosure.gradedSummandMate`. Retaining the endpoint idempotents avoids the
unprojected one-arc obstruction `no_oneArc_end_embedding`
(F 1191–1195, 1519–1528; X 4685–4695, 4923–4929). -/
structure AnnularProjectedRadialComparison (p : AnnularComparisonPlacement k) (n q : ℤ) where
  /-- The remaining feet after closing the distinguished one. -/
  feet : Type
  /-- Projected parallel input in the idempotent completion of finite foam complexes. -/
  parallel : CategoryTheory.Idempotents.Karoubi
    (Cx (FoamCat p.disk.marking.evaluator.signed.pigments k feet))
  /-- Projected open complex with its additional marked foot. -/
  radial : CategoryTheory.Idempotents.Karoubi
    (Cx (FoamCat p.disk.marking.evaluator.signed.pigments k (feet ⊕ Unit)))
  /-- Injection from the annular Hom space into the projected open foam Hom complex. -/
  toOpenHom : ↥((p.base.Ann.Hom
    (p.defect.realization (p.defect.coordinates.vacuumLift n q)).1 (p.base.core [])).Hdeg 0 0) ↪
    ↥((projectedOpenHom parallel radial).Hdeg (n - 2 * q) (2 * q))
  /-- Injection from the projected closed foam Hom complex into `End(1)`. -/
  fromClosedHom : ↥((projectedClosedHom parallel radial).Hdeg (n - 2 * q) (2 * q)) ↪
    ↥((p.base.Ann.Hom (p.base.core []) (p.base.core [])).Hdeg (n - 2 * q) (2 * q))

/-- In nonzero perverse degree `n`, injective comparison maps through the radial
foam adjunction into the `(n - 2 * q, 2 * q)` cohomology of `End(1)` imply that
the Hom spaces from the realized rotation-character lifts to the annular unit
vanish (X 4685–4695, 4923–4929). -/
theorem AnnularComparisonPlacement.characterLiftsVanish_of_radialComparison
    (p : AnnularComparisonPlacement k) {n : ℤ} (hn : n ≠ 0)
    (comp : ∀ q, Nonempty (AnnularRadialComparison p n q)) :
    p.CharacterLiftsVanish n := fun q => by
  obtain ⟨ch⟩ := comp q
  have := p.subsingleton_end_unit_Hdeg hn q
  exact (p.defect.radialVacuumTest _ n q ch.parallel ch.radial
    ch.toOpenHom ch.fromClosedHom).injective.subsingleton

/-- In nonzero perverse degree `n`, injective comparison maps through the
Karoubi-projected radial foam adjunction into the `(n - 2 * q, 2 * q)`
cohomology of `End(1)` imply that the Hom spaces from the realized
rotation-character lifts to the annular unit vanish
(F 1191–1195, 1519–1528; X 4685–4695, 4923–4929). -/
theorem AnnularComparisonPlacement.characterLiftsVanish_of_projectedRadialComparison
    (p : AnnularComparisonPlacement k) {n : ℤ} (hn : n ≠ 0)
    (comp : ∀ q, Nonempty (AnnularProjectedRadialComparison p n q)) :
    p.CharacterLiftsVanish n := fun q => by
  obtain ⟨ch⟩ := comp q
  have := p.subsingleton_end_unit_Hdeg hn q
  exact (p.defect.perfectRadialVacuumTest _ n q ch.parallel ch.radial
    ch.toOpenHom ch.fromClosedHom).injective.subsingleton

/-- In nonzero perverse degree `n`, an isomorphism identifying the realization
`D.L.obj (vacuumLift n q)` with the bigraded shift `1[-(n - 2q)]⟨-2q⟩` of the
annular unit implies that `Hom(D.L.obj (vacuumLift n q), 1)` vanishes because
`End(1) = k` in cohomology (X 4342–4353, 4923–4929). -/
theorem AnnularComparisonPlacement.characterLiftsVanish_of_bidegShift
    (p : AnnularComparisonPlacement k) {n : ℤ} (hn : n ≠ 0)
    (shifts : ∀ q : ℤ, Nonempty (p.defect.L.obj (p.defect.coordinates.vacuumLift n q) ≅
      p.base.Ann.bidegShiftedRepresentable (p.base.core []) (-(n - 2 * q)) (-(2 * q)))) :
    p.CharacterLiftsVanish n := fun q => by
  obtain ⟨e⟩ := shifts q
  have := p.subsingleton_end_unit_Hdeg hn q
  exact (p.defect.embedBidegShift (p.defect.coordinates.vacuumLift n q)
    (n - 2 * q) (2 * q) e).injective.subsingleton

/-- Construct C9 from an `AnnularComparisonPlacement` whose realized degree-two
rotation-character lifts have vanishing Hom space to the annular unit. The
empty-annulus scalar quasi-isomorphism, rational rotation-cycle descent, and
radial wire comparison are supplied unconditionally
(X 4342–4353, 4755–4794, 4923–4929). -/
theorem AnnularComparisonPlacement.exists_comparison [CharZero k] (p : AnnularComparisonPlacement k)
    (vanish : p.CharacterLiftsVanish 2) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) := by
  have tests := VacuumLiftTests.ofCharacters p.defect 2
    (p.defect.generate_of_rotationCycles 2 (p.defect.hasRotationCycles 2)) vanish
  apply SignedPowerExcision.exists_annularComparison_of_signedCut p.disk p.excision
    (PlacedHeartData.ordinaryHeart (B := p.base) p.heartPlacement) p.reconstruction
    (Annular.radialWireOfScalar p.reconstruction 1)
    p.defect p.projection p.boundary
  exact p.boundary.invariants_of_vacuum_two tests.vanishes

/-- Construct C9 from bigraded shift isomorphisms identifying the realized
degree-two rotation-character lifts with shifts of the annular unit
(X 4342–4353, 4923–4929). -/
theorem AnnularComparisonPlacement.exists_comparison_of_bidegShift [CharZero k]
    (p : AnnularComparisonPlacement k)
    (shifts : ∀ q : ℤ, Nonempty (p.defect.L.obj (p.defect.coordinates.vacuumLift 2 q) ≅
      p.base.Ann.bidegShiftedRepresentable (p.base.core []) (-(2 - 2 * q)) (-(2 * q)))) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  p.exists_comparison (p.characterLiftsVanish_of_bidegShift (by decide) shifts)

/-- Construct C9 from Karoubi-projected radial foam comparison maps on the
realized degree-two rotation-character lifts
(F 1191–1195, 1519–1528; X 4685–4695, 4923–4929). -/
theorem AnnularComparisonPlacement.exists_comparison_of_projectedRadialComparison [CharZero k]
    (p : AnnularComparisonPlacement k)
    (comp : ∀ q, Nonempty (AnnularProjectedRadialComparison p 2 q)) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  p.exists_comparison (p.characterLiftsVanish_of_projectedRadialComparison (by decide) comp)

/-- Construct C9 from split shift morphisms on the realized degree-two
rotation-character lifts. Rational rotation-cycle descent follows
unconditionally from right-translation coordinates on the graded arc group
(X 4342–4353, 4923–4929). -/
theorem AnnularComparisonPlacement.exists_comparison_of_splits [CharZero k]
    (p : AnnularComparisonPlacement k)
    (marks : ∀ q : ℤ,
      let X := (p.defect.realization (p.defect.coordinates.vacuumLift 2 q)).1
      let one := p.base.core []
      let A := p.base.Ann.cohomologyCategory
      ∃ (u : ↥((p.base.Ann.Hom one X).Hdeg (2 - 2 * q) (2 * q))) (v : (p.base.Ann.Hom X one).H),
        A.compL _ _ _ u.val v = A.id X) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) := by
  apply p.exists_comparison
  intro q
  obtain ⟨u, v, split⟩ := marks q
  have := p.subsingleton_end_unit_Hdeg (by decide : (2 : ℤ) ≠ 0) q
  exact (p.defect.splitCharacterEmbedding _ _ _ u v split).injective.subsingleton

/-- If the realization functor `p.defect.L` intertwines cohomological shift `[1]`
and weight-`1` rotation twist with the corresponding bigraded shifts on the
annular category, then `Hom(L(vacuumLift n q), 1)` vanishes in every nonzero
perverse degree `n` and every weight `q` by the adjunction `RΓ(J, D) = End(1) = k`
(X 4325–4353, 4923–4929). -/
theorem AnnularComparisonPlacement.characterLiftsVanish_of_gradedRealization
    (p : AnnularComparisonPlacement k) (G : Annular.GradedRealizationCompat p.defect)
    {n : ℤ} (hn : n ≠ 0) : p.CharacterLiftsVanish n :=
  p.characterLiftsVanish_of_bidegShift hn fun q => ⟨G.vacuumLiftIso n q⟩

/-- Derive the all-degree derived-sections comparison `RΓ(J, D) = End(1) = k`
(`VacuumSectionComparison p.defect`) from `GradedRealizationCompat p.defect`
and `p.excision.emptyIdentity` (X 4342–4353, 4923–4929). -/
def AnnularComparisonPlacement.vacuumSectionComparisonOfGradedRealization [CharZero k]
    (p : AnnularComparisonPlacement k) (G : Annular.GradedRealizationCompat p.defect) :
    Annular.VacuumSectionComparison p.defect :=
  Annular.VacuumSectionComparison.ofLifts p.boundary p.excision.emptyIdentity fun n hn =>
    Annular.VacuumLiftTests.ofCharacters p.defect n
      (p.defect.generate_of_rotationCycles n (p.defect.hasRotationCycles n))
      (p.characterLiftsVanish_of_gradedRealization G (by omega))

/-- Construct C9 from an `AnnularComparisonPlacement` whose realization functor
intertwines cohomological shift `[1]` and weight-`1` rotation twist with the
corresponding bigraded shifts (X 4325–4353, 4923–4929). -/
theorem AnnularComparisonPlacement.exists_comparison_of_gradedRealization [CharZero k]
    (p : AnnularComparisonPlacement k) (G : Annular.GradedRealizationCompat p.defect) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  p.exists_comparison (p.characterLiftsVanish_of_gradedRealization G (by decide))

/-- Winding-zero realization carries the grading comparisons of X 4325–4329.
Together with signed empty-disk excision, these imply character-lift Hom
vanishing in every nonzero perverse degree (X 4923–4929). -/
theorem AnnularComparisonPlacement.characterLiftsVanish
    (p : AnnularComparisonPlacement k) {n : ℤ} (hn : n ≠ 0) :
    p.CharacterLiftsVanish n :=
  p.characterLiftsVanish_of_gradedRealization p.defect.gradedCompat hn

/-- Derived sections of the same realization defect are the scalar complex,
with the unit sent to the identity (X 4342–4353, 4923–4929). All grading
comparisons are supplied by `p.defect`. -/
def AnnularComparisonPlacement.vacuumSectionComparison [CharZero k]
    (p : AnnularComparisonPlacement k) : Annular.VacuumSectionComparison p.defect :=
  p.vacuumSectionComparisonOfGradedRealization p.defect.gradedCompat

/-- A geometric annular placement suffices for C9: the realization interface
and signed empty-disk excision prove the remaining vanishing (X 4923–4929). -/
theorem AnnularComparisonPlacement.exists_comparison_of_placement [CharZero k]
    (p : AnnularComparisonPlacement k) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  p.exists_comparison (p.characterLiftsVanish (by decide))

/-- If `p.defect.L` on the degree-`n` rotation-character lifts factors through
derived induction `F.derivedInduceRight` along a dg realization functor
`F : DGFunctor C₀ p.base.Ann` sending `u₀` to `one`, then `CharacterLiftsVanish n`
follows for every `n ≠ 0` directly from the derived induction–restriction
adjunction `F.derivedInduceRight ⊣ F.derivedRestrictRight` and `End(1) = k`
(X 4330–4343, 4923–4929). -/
theorem AnnularComparisonPlacement.characterLiftsVanish_of_dgAdjunction
    (p : AnnularComparisonPlacement k) {C₀ : DGCat k}
    (F : DGCat.DGFunctor C₀ p.base.Ann) {u₀ : C₀.Obj} (hu : F.obj u₀ = p.base.core [])
    {n : ℤ} (hn : n ≠ 0)
    (factor : ∀ q : ℤ, Nonempty (p.defect.L.obj (p.defect.coordinates.vacuumLift n q) ≅
      F.derivedInduceRight.obj
        (C₀.bidegShiftedRepresentable u₀ (-(n - 2 * q)) (-(2 * q))))) :
    p.CharacterLiftsVanish n := fun q => by
  obtain ⟨e⟩ := factor q
  have := F.derivedInduceBidegShift_vanishes hu p.excision.emptyIdentity hn q
  exact (e.homCongr (Iso.refl _)).injective.subsingleton

/-- Construct C9 from an `AnnularComparisonPlacement` and a dg realization functor
`F : DGFunctor C₀ p.base.Ann` whose derived induction realizes the degree-two
rotation-character lifts (X 4330–4343, 4923–4929). -/
theorem AnnularComparisonPlacement.exists_comparison_of_dgAdjunction [CharZero k]
    (p : AnnularComparisonPlacement k) {C₀ : DGCat k}
    (F : DGCat.DGFunctor C₀ p.base.Ann) {u₀ : C₀.Obj} (hu : F.obj u₀ = p.base.core [])
    (factor : ∀ q : ℤ, Nonempty (p.defect.L.obj (p.defect.coordinates.vacuumLift 2 q) ≅
      F.derivedInduceRight.obj
        (C₀.bidegShiftedRepresentable u₀ (-(2 - 2 * q)) (-(2 * q))))) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  p.exists_comparison (p.characterLiftsVanish_of_dgAdjunction F hu (by decide) factor)

theorem AnnularComparisonGeometry.exists_comparison [CharZero k] (p : AnnularComparisonGeometry k) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  SignedPowerExcision.exists_annularComparison_of_signedCut p.disk p.excision
    (PlacedHeartData.ordinaryHeart (B := p.base) p.heartPlacement) p.reconstruction
    (Annular.radialWireOfScalar p.reconstruction 1) p.defect
    p.projection p.boundary (p.boundary.invariants_of_vacuum_two p.vacuumTwo.vanishes)

end ExoticS4
