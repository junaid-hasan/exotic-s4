module

public import ExoticS4.Paper.Manifold.SphereGroupMarking
public import ExoticS4.Paper.Page
public import ExoticS4.Paper.VacuumJointFractions
public import ExoticS4.Paper.Manifold.SatelliteBarGroups
public import ExoticS4.Paper.Manifold.PathGroup
public import TauCeti.Topology.Circle.Degree
public import ExoticS4.Lib.Strict.BarPushforward
public import ExoticS4.Lib.Gluing.SweepAlgebra.Character

/-!
# Comparisons used in the joint detection constructor

X l.1998–2024 fixes the coefficient field of the denominator test. X l.6357–6384
and 7962–8038 compare two cap modules, their vacuum and the omitted-seam map
across the same localization. These data belong to a *single* sewing.
-/

@[expose] public section

namespace ExoticS4

open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}

/-- The ordinary filling used at every stage of detection (X l.8156–8169). -/
noncomputable abbrev KnotBarSphere.polygonPairs (K : KnotBarSphere p₁ p₂) (L : LasagnaTheory k)
    (j : ℕ) := Filling.torusPairs L.algebra.H K.o (SurfaceData.empty K.X)
      (K.cap 0).injective (K.cap 0).isLocalDiffeomorph j

/-- The integral nullhomotopy is supported in the closed radius-one polygon cap. Its restriction to
the exterior cut is evaluated at the chosen vacuum object (X l.8164–8169). The empty
surface germ permits different extensions of its defining map off its support. -/
structure CapLift {L : LasagnaTheory k} (E : ClosedEvaluation k L K.X K.o K.cutY) (j : ℕ) where
  /-- The nullhomotopy of the torus filling’s integral Thom cocycle. -/
  lift : FramedLift E.thom ((K.polygonPairs L j).surface.pullback
    (Subtype.val : (K.polygonPairs L j).Exterior → K.X))
  tube_cap : ∀ x ∈ lift.tube, x.val ∈ (K.cap 0).closedDisk
  path_cap : ∀ t x, x.val ∉ (K.cap 0).closedDisk → lift.path (t, x) = E.thom.zero
  transverse : (K.polygonPairs L j).TransverseAt K.cutY
  tangle_vacuum : CutTangle.ofFilling transverse lift = E.face.vac

omit [CharZero k] in
/-- The actual lifted empty tangle selects the designated vacuum object
(X l.231–237, 8166–8168). -/
theorem CapLift.vacuum {L : LasagnaTheory k} {E : ClosedEvaluation k L K.X K.o K.cutY}
    {j : ℕ} (D : CapLift E j) :
    E.face.obj (CutTangle.ofFilling D.transverse D.lift) = E.face.vacObj :=
  congrArg E.face.obj D.tangle_vacuum

omit [CharZero k] in
/-- The supported reading gives the ordinary class of this very filling (F l.275–280,
X l.8164–8169). -/
theorem CapLift.pair_eq {L : LasagnaTheory k} {E : ClosedEvaluation k L K.X K.o K.cutY}
    {j : ℕ} (D : CapLift E j) :
    E.caps.pair (K.polygonPairs L j) D.transverse D.lift = E.torusClass (K.cap 0) j :=
  (E.fromLasagna_cut _ D.transverse D.lift).symm

/-- Extending the ordinary rational ball labels to the pin field commutes with the
evaluation of every ball. The induced map on the chosen sphere keeps the geometric
representative of every filling (X l.273–280, 8156–8159). -/
structure RationalFillingComparison (L : LasagnaTheory k) (K : KnotBarSphere p₁ p₂) where
  /-- The ordinary lasagna theory over the ground field of the denominator test. -/
  rational : LasagnaTheory ℚ
  /-- Extend the ordinary rational labels to the chosen pin field. -/
  label : ∀ ℓ, (k ⊗[ℚ] rational.algebra.H ℓ) ≃ₗ[k] L.algebra.H ℓ
  /-- Extending a homogeneous summand gives precisely that summand over the pin field. -/
  label_grade : ∀ ℓ h, Submodule.span k
    {x | ∃ v ∈ rational.algebra.grade ℓ h, label ℓ ((1 : k) ⊗ₜ[ℚ] v) = x} =
      L.algebra.grade ℓ h
  ball_eq : ∀ {ℓ} (B : BallFilling rational.algebra.H ℓ),
    label ℓ ((1 : k) ⊗ₜ[ℚ] rational.algebra.ev B) =
      L.algebra.ev { B with label := fun i => label _ ((1 : k) ⊗ₜ[ℚ] B.label i) }
  /-- The scalar-extension map on the ordinary skein module of this oriented sphere. -/
  fillings : (k ⊗[ℚ] rational.S K.X K.o) →ₗ[k] L.S K.X K.o
  filling_eq : ∀ (F : Filling rational.algebra.H K.X K.o (SurfaceData.empty K.X)),
    fillings ((1 : k) ⊗ₜ[ℚ] rational.cls F) =
      L.cls { F with label := fun i => label _ ((1 : k) ⊗ₜ[ℚ] F.label i) }

/-- The rational joint denominator monoid evaluated at the specified pin
(X l.1998–2024, F l.3124–3150). -/
noncomputable abbrev MatchedPin.vacuumDenominators {B : BarGroups} (p : MatchedPin k B) :=
  SweepAlgebra.oneColorDenominators
    (fun w : ExternalPinWord B => (p.ρ w.1 w.2.val).val.trace ^ 2)

/-- The rational joint Laurent coefficient ring of the pin, before extending scalars
(X l.1998–2024). Its variables have the designated external words and all orders. -/
abbrev MatchedPin.vacuumFractions {B : BarGroups} (p : MatchedPin k B) :=
  Localization p.vacuumDenominators

/-- Extend the actual vacuum sweep action to fractions and use the same endomorphisms
on both caps (F l.3118–3158, X l.1998–2024). -/
structure VacuumPinAction (S : VacuumSewing G K pin) where
  /-- The extension of the geometric vacuum action to all allowed fractions. -/
  coefficients : pin.vacuumFractions →+* Module.End k (S.R.Hom S.pt S.pt).H
  extends_action : ∀ d : MvPolynomial (ExternalPinWord K.bars × ℤ) ℚ,
    coefficients (algebraMap _ _ d) = S.vacuumAction (MvPolynomial.map (algebraMap ℚ k) d)
  /-- The two cap actions of a fraction use its value on the vacuum identity. -/
  rightAction :
    pin.vacuumFractions →+*
      Module.End k (S.N.obj S.pt).H
  /-- The action of the same fractions on the left cap. -/
  leftAction :
    pin.vacuumFractions →+*
      Module.End k (S.Kmod.obj S.pt).H
  right_eq : ∀ d x, rightAction d x = (S.N.act S.pt S.pt).mapH₂ x
    (coefficients d ((S.R.Hom S.pt S.pt).cls (S.R.id S.pt) (S.R.id_closed _)))
  left_eq : ∀ d x, leftAction d x = (S.Kmod.act S.pt S.pt).mapH₂
    (coefficients d ((S.R.Hom S.pt S.pt).cls (S.R.id S.pt) (S.R.id_closed _))) x

/-- Map the single-test localization to the full rational localization by the
canonical comparison of localizations (X l.2014–2024, F l.3124–3158). -/
noncomputable def MatchedPin.jointToVacuumFractions {B : BarGroups} (p : MatchedPin k B) :
    p.jointFractions →+* p.vacuumFractions :=
  IsLocalization.map (T := p.vacuumDenominators) p.vacuumFractions (RingHom.id _)
    (fun _ h => Submonoid.powers_le.mpr p.jointTest_mem h)

/-- The comparison preserves each rational polynomial before taking fractions
(X l.2014–2024, F l.3124–3158). -/
theorem MatchedPin.jointToVacuumFractions_map {B : BarGroups} (p : MatchedPin k B)
    (f : MvPolynomial (ExternalPinWord B × ℤ) ℚ) :
    p.jointToVacuumFractions (algebraMap _ _ f) = algebraMap _ _ f :=
  IsLocalization.map_eq (M := Submonoid.powers p.jointTest) (T := p.vacuumDenominators)
    (Q := p.vacuumFractions) (g := RingHom.id _) _ f

/-- Extra exterior localization for a model that also inverts the page tests on
`Y`. X l.3390–3395, 3737–3741 requires only the original leg fractions there. -/
def VacuumSewing.ExteriorPinned (S : VacuumSewing G K pin) : Prop :=
  ∀ d ∈ pin.vacuumDenominators,
    IsUnit (S.vacuumAction (MvPolynomial.map (algebraMap ℚ k) d))

/-- If the exterior model has this extra localization, its two cap actions
read the same vacuum class (F l.3155–3158). -/
noncomputable def VacuumPinAction.ofPinned (S : VacuumSewing G K pin)
    (hR : S.ExteriorPinned) : VacuumPinAction S :=
  letI := DGCat.cohEndRing S.R S.pt
  let D := pin.vacuumDenominators
  let h : ∀ d : D, IsUnit (S.vacuumPolynomialClass d) := fun d =>
    (S.vacuumPolynomialClass_isUnit_iff d).mpr (hR d d.property)
  let fractions := S.vacuumFractionClasses D h
  { coefficients := S.vacuumRegularAction.comp fractions
    extends_action := fun f =>
      (congrArg S.vacuumRegularAction (S.vacuumFractionClasses_map D h f)).trans
        (S.lmul_vacuumPolynomialClass f)
    rightAction := S.vacuumRightAction.comp (fractions.toOpposite fun x y =>
      (Commute.all x y).map fractions)
    leftAction := S.vacuumLeftAction.comp fractions
    right_eq := fun f x => by
      change S.vacuumRightAction (MulOpposite.op (fractions f)) x =
        (S.N.act S.pt S.pt).mapH₂ x (S.vacuumRegularAction (fractions f) _)
      rw [S.vacuumRegularAction_id]
      exact S.vacuumRightAction_apply (fractions f) x
    left_eq := fun f x => by
      change S.vacuumLeftAction (fractions f) x =
        (S.Kmod.act S.pt S.pt).mapH₂ (S.vacuumRegularAction (fractions f) _) x
      rw [S.vacuumRegularAction_id]
      exact S.vacuumLeftAction_apply (fractions f) x }

/-- The full vacuum action restricts to the action derived from the marked
single-test cone (F l.3155–3163, X l.3161–3170). -/
theorem VacuumPinAction.ofPinned_restrict {S : VacuumSewing G K pin}
    (hR : S.ExteriorPinned) (Q : S.JointVacuumCone) :
    (ofPinned S hR).coefficients.comp pin.jointToVacuumFractions = Q.coefficients := by
  apply IsLocalization.ringHom_ext (Submonoid.powers pin.jointTest)
  apply RingHom.ext
  intro f
  change (ofPinned S hR).coefficients (pin.jointToVacuumFractions (algebraMap _ _ f)) =
    Q.coefficients (algebraMap _ _ f)
  rw [pin.jointToVacuumFractions_map, (ofPinned S hR).extends_action, Q.extends_action]

/-- Both cap actions agree under restriction along this same fraction-ring comparison
(F l.3155–3158, X l.3161–3168). -/
theorem VacuumPinAction.ofPinned_restrict_caps {S : VacuumSewing G K pin}
    (hR : S.ExteriorPinned) (Q : S.JointVacuumCone) :
    (ofPinned S hR).rightAction.comp pin.jointToVacuumFractions = Q.rightAction ∧
      (ofPinned S hR).leftAction.comp pin.jointToVacuumFractions = Q.leftAction := by
  have h (f : pin.jointFractions) :
      (ofPinned S hR).coefficients (pin.jointToVacuumFractions f) = Q.coefficients f :=
    DFunLike.congr_fun (ofPinned_restrict hR Q) f
  constructor
  · exact RingHom.ext fun f => LinearMap.ext fun x => by
      change (ofPinned S hR).rightAction (pin.jointToVacuumFractions f) x = Q.rightAction f x
      rw [(ofPinned S hR).right_eq, Q.right_eq, h f]
      rfl
  · exact RingHom.ext fun f => LinearMap.ext fun x => by
      change (ofPinned S hR).leftAction (pin.jointToVacuumFractions f) x = Q.leftAction f x
      rw [(ofPinned S hR).left_eq, Q.left_eq, h f]
      rfl

variable {S : VacuumSewing G K pin} {M : PolygonModule S}

/-- The polygon met by each of the eleven slots, in the order of `polygonSlotSeams`
(X l.663–671, table (2.3)). -/
def slotPolygon : Fin 11 → Fin 4 := ![0, 0, 0, 1, 2, 2, 1, 3, 3, 2, 0]

/-- Identify the scalar used by C10 with the ordinary squared trace and invert the first
coefficients of those same four series (X l.6090–6177, 6357–6384). On the ordinary chart
the chosen point specializes each squared trace to its prescribed pin value. -/
structure PolygonTraceLocalization (M : PolygonModule S) where
  /-- The ordinary matched chart and its arc coefficient algebra before first-jet inversion. -/
  (chart arcs : Type)
  /-- The coordinate ring operations on the ordinary trace chart. -/
  [chartRing : CommRing chart]
  /-- The ring operations on its arc coefficients. -/
  [arcRing : CommRing arcs]
  /-- The base field acting on the ordinary character functions. -/
  [chartAlg : Algebra k chart]
  /-- The same base field acting on their arc coefficients. -/
  [arcAlg : Algebra k arcs]
  /-- The squared character functions and their value at the chosen ordinary point. -/
  squaredTrace : ∀ i, K.bars.H i → chart
  /-- The four squared polygon characters on the ordinary chart. -/
  polygonTrace : Fin 4 → chart
  matched : PolygonMatched K.bars squaredTrace polygonTrace
  /-- At geometric points these functions are the squared characters of actual projective
  holonomies. Representatives multiply up to a nonzero scalar (X l.166–170, 6081–6098). -/
  holonomy : ∀ (B : Type) [Field B] [IsAlgClosed B] [Algebra k B] (p : chart →ₐ[k] B),
    ∃ r : ∀ i, K.bars.H i → Matrix.GeneralLinearGroup (Fin 2) B,
      (∀ i g h, ∃ u : Bˣ, (r i (g * h)).val = (u : B) • ((r i g).val * (r i h).val)) ∧
      ∀ i g, p (squaredTrace i g) = sqTrace (r i g).val
  /-- Evaluation of the ordinary chart at the selected pin. -/
  atPin : chart →ₐ[k] k
  pin_eq : ∀ i g, atPin (squaredTrace i g) = (pin.ρ i g).val.trace ^ 2
  /-- The universal arc of that chart. -/
  arc : chart →ₐ[k] PowerSeries arcs
  universal : ∀ (B : Type) [CommRing B] [Algebra k B] (f : chart →ₐ[k] PowerSeries B),
    ∃! g : arcs →ₐ[k] B, ∀ a, PowerSeries.map g.toRingHom (arc a) = f a
  /-- Compare the specified four-fold inversion with the polygon algebra over the same field. -/
  [arcToFinal : Algebra arcs M.Af]
  [tower : IsScalarTower k arcs M.Af]
  localization : IsLocalization.Away (∏ i, PowerSeries.coeff 1 (arc (polygonTrace i))) M.Af
  trace_eq : ∀ i, algebraMap arcs M.Af (PowerSeries.coeff 0 (arc (polygonTrace i))) = M.t i
  /-- On the scalar copy in the final cap, the moving-wire coefficient at each actual slot
  is multiplication by the first coefficient of its polygon's trace series (X l.6077–6082). -/
  slotClass : ∀ (_ : Fin 11), (M.Rf.Hom M.ptf M.ptf).H
  slotClass_eq : ∀ e, let a := M.slotVacuum e
    HEq (slotClass e) ((((S.slotToR e).comp M.vacuumToFinal).map a a).mapH
      (((S.slotAlg e).Hom a a).cls ((M.slotFirstJet e).cycle a) ((M.slotFirstJet e).closed a)))
  slot_action : ∀ e b, (M.Nf.act M.ptf M.ptf).mapH₂ (M.scal b) (slotClass e) =
    M.scal (b * algebraMap arcs M.Af (PowerSeries.coeff 1 (arc (polygonTrace (slotPolygon e)))))

/-- The pointed comparison of both cap modules before imposing any sector
condition (X 7962–7964, 8160–8173). -/
structure FinalCapMaps (M : PolygonData S) where
  /-- The first-jet localization, with its marked object. -/
  point : M.vacuumToFinal.obj S.pt = M.ptf
  /-- The comparison of right caps over the final localization. -/
  right : S.N.Hom (M.vacuumToFinal.restrictRight M.Nf)
  /-- The comparison of left caps over the same final localization. -/
  left : S.Kmod.Hom (M.vacuumToFinal.restrictLeft M.Kf)
  left_unit : (left.app S.pt).f S.kO = M.Kf.elemAt point M.kOf
  fin_eq : M.fin.mapH = (M.vacuumToFinal.pushBarTensor right left).mapH

/-- The final sewing map is computed from the pair of cap maps, and at the marked object
the right cap map is the localization of the polygon module (X 8160–8173).

The passage of the page estimate across first-jet inversion (X 7962–7964) is not a field
here: it is `PageEstimateData.markedLocalization`, consumed by `PageEstimate.thm_11_1_f`.
The base changes of X 8002–8008 enter through the strictness fields of `PageEstimateData`. -/
structure FinalSewingComparison (P : PageEstimate M)
    extends caps : FinalCapMaps M.toPolygonData where
  right_at_point : ∀ x, HEq ((right.app S.pt).f x) (M.locN.f x)

end ExoticS4
