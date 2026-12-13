/-
Combined Paper X / Paper F assembly of seam volume geometry, marked seam volumes,
framed cap slides, horizontal disk cuts, integral good reduction, geometric detection
modules, collar-side sheet evaluations, rounded dot evaluations, signed cocenter saddles,
matching functor generators, one-core normalization, and meridional charge obstructions.
-/
module

public import ExoticS4.Paper.SeamVolumeGeometry
public import ExoticS4.Paper.MarkedSeamVolume
public import ExoticS4.Paper.SeamVolumeCap
public import ExoticS4.Paper.FramedCapSlide
public import ExoticS4.Paper.SeamCylinderCuts
public import ExoticS4.Paper.SeamIntegralTransport
public import ExoticS4.Paper.GeometricDetectionModules
public import ExoticS4.Paper.DetectionSheetReading
public import ExoticS4.Paper.MarkedDiskWeightOne
public import ExoticS4.Paper.SignedCocenterSaddles
public import ExoticS4.Paper.MarkedDotCoefficient
public import ExoticS4.Paper.RoundedDotReading
public import ExoticS4.Paper.MatchingFunctorGenerators
public import ExoticS4.Paper.OneCoreNormalization
public import ExoticS4.Paper.MeridionalCharge

/-!
# Seam volume, detection modules, rounded dot evaluation, and meridional charge assembly

This module collects fifteen Paper-layer modules of Paper X and Paper F into five
grouped conditional records and one combined summary interface:

1. **Seam volume geometry, marked volumes, cap transport, and framed cap slides
   (`SeamVolumeFramedCapPackage`):**
   Combines `SeamVolumeGeometry`, `MarkedSeamVolume`, `SeamVolumeCap`, and
   `FramedCapSlide`. Proves linearity and shift-invariance of `banks`, half-turn
   center exchange and disk disjointness for `normalChart`, collar height/sweep/lift
   identities, extended `SL₂` trace symmetries, monoid laws for `stack` and
   `insertCable`, iterated volume-fixing and negative-sector vanishing on cap powers,
   and geometric invariants of the positive-side framed slide `Collar03`.

2. **Horizontal disk cuts, integral good reduction, detection modules, and collar-side
   sheet evaluations (`SeamDetectionIntegralPackage`):**
   Combines `SeamCylinderCuts`, `SeamIntegralTransport`, `GeometricDetectionModules`,
   and `DetectionSheetReading`. Proves exterior functoriality of `DiskCut`, full
   functoriality of `endMap` and `stackAt`, equivalence/algebraic calculus and
   large-prime reduction for `ClearedPair`, construction of `IntegralPage` and
   `GeometricModules` from a `BankSheetReading`, and conditional cap-power sewing.

3. **Rounded disks, signed cocenter saddles, marked dot coefficients, and weight-one
   evaluations (`RoundedDotCocenterPackage`):**
   Combines `MarkedDiskWeightOne`, `SignedCocenterSaddles`, `MarkedDotCoefficient`,
   and `RoundedDotReading`. Proves uniqueness and nonvanishing of the split adjoint
   inclusion, linearity and cyclic/functorial properties of `descendTraceFunctional`,
   detection criteria for `markedCoefficient` and `markedWeightOne`, and connection
   of `roundedDotCut` to `mono_of_roundedDot`.

4. **Matching functor generators, top-dot criterion, and constant-`PGL₂` adjoint
   exhaustion (`MatchingGeneratorsExhaustionPackage`):**
   Combines `MatchingFunctorGenerators` with `SignedCocenterSaddles`,
   `MarkedDotCoefficient`, and `RoundedDotReading`. Establishes round-trip equivalence
   between `MatchingGenerators` and `DGFunctor`, pushforward along dg functors,
   top-dot bidegree and annihilation laws, arity-0 and one-arc diagonal
   quasi-isomorphisms, and combined generator-driven adjoint exhaustion.

5. **One-core normalization and meridional charge obstructions
   (`OneCoreMeridionalChargePackage`):**
   Combines `OneCoreNormalization` and `MeridionalCharge`. Establishes the `kˣ`-action
   laws of `scalePositive`, canonical normalization unit extraction and equivariance,
   additivity and charge-sum laws for `feet` and `charges`, exact winding dichotomy
   between compatible sectors (`[true] → [true]`, `[true, false] → []`) and
   incompatible sectors (`[true] → []`), and acyclicity/subsingleton vanishing under
   `scalePositive`.

6. **Combined Summary (`SeamVolumeDetectionReadingMasterAssembly`):**
   Bundles all five conditional records and restates their conclusions together:
   seam volume reduction, cap-power sewing, rounded dot detection, matching-generator
   adjoint exhaustion, one-core normalization, and meridional charge obstructions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Paper.SeamVolumeDetectionReadingAssembly

/-!
## Section 1: Seam volume geometry, marked volumes, cap transport & framed cap slides
-/

section SeamVolumeFramedCap

open ExoticS4 ExoticS4.SeamVolume ExoticS4.SeamVolume.CapSlide
open scoped unitInterval Topology Manifold ContDiff

section VolumeGeometry

/-- Every bank coefficient of the zero chain vanishes (X 8102–8107). -/
theorem banks_zero (e : Fin 11) : banks 0 e = (0, 0) := rfl

/-- The bank difference operator is additive on piece chains (X 8102–8107). -/
theorem banks_add (c₁ c₂ : Pieces → ℤ) (e : Fin 11) :
    banks (c₁ + c₂) e =
      ((banks c₁ e).1 + (banks c₂ e).1, (banks c₁ e).2 + (banks c₂ e).2) := by
  simp only [banks, Pi.add_apply, Prod.mk.injEq]
  constructor <;> ring

/-- The bank difference operator preserves subtraction of piece chains (X 8102–8107). -/
theorem banks_sub (c₁ c₂ : Pieces → ℤ) (e : Fin 11) :
    banks (c₁ - c₂) e =
      ((banks c₁ e).1 - (banks c₂ e).1, (banks c₁ e).2 - (banks c₂ e).2) := by
  simp only [banks, Pi.sub_apply, Prod.mk.injEq]
  constructor <;> ring

/-- Negating a piece chain negates both bank coefficients (X 8102–8107). -/
theorem banks_neg (c : Pieces → ℤ) (e : Fin 11) :
    banks (-c) e = (-(banks c e).1, -(banks c e).2) := by
  simp only [banks, Pi.neg_apply, Prod.mk.injEq]
  constructor <;> ring

/-- Scaling a piece chain scales both bank coefficients uniformly (X 8102–8107). -/
theorem banks_smul (n : ℤ) (c : Pieces → ℤ) (e : Fin 11) :
    banks (n • c) e = (n * (banks c e).1, n * (banks c e).2) := by
  simp only [banks, Pi.smul_apply, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

/-- A constant piece chain has zero bank differences at every slot (X 8106–8117). -/
theorem banks_const (a : ℤ) (e : Fin 11) : banks (fun _ => a) e = (0, 0) := by
  simp [banks]

/-- Adding a constant level shift leaves every slot bank invariant (X 8106–8117). -/
theorem banks_add_const (c : Pieces → ℤ) (a : ℤ) (e : Fin 11) :
    banks (fun i => c i + a) e = banks c e := by
  simp only [banks, Prod.mk.injEq]
  constructor <;> ring

/-- Subtracting `negCollars` from `cores` has vanishing bank difference at every slot
while taking value `1` on every piece (X 8106–8117). -/
theorem banks_cores_sub_negCollars (e : Fin 11) :
    banks (cores - negCollars) e = (0, 0) ∧ (cores - negCollars) = fun _ => 1 := by
  have h := boundary_and_level e
  refine ⟨?_, h.2.2⟩
  rw [h.2.2]
  exact banks_const 1 e

/-- The bank coefficients of `cores` and `negCollars` agree as functions on `Fin 11`. -/
theorem banks_cores_eq_negCollars : banks cores = banks negCollars :=
  funext fun e => (boundary_and_level e).1.trans (boundary_and_level e).2.1.symm

/-- Value of `cores` on core pieces and collar pieces. -/
theorem cores_eval :
    (∀ i : Fin 8, cores (.inl i) = 1) ∧ (∀ e : Fin 11, cores (.inr e) = 0) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Value of `negCollars` on core pieces and collar pieces. -/
theorem negCollars_eval :
    (∀ i : Fin 8, negCollars (.inl i) = 0) ∧ (∀ e : Fin 11, negCollars (.inr e) = -1) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Distinct slots have distinct departing strips via the bank bijection `stripOfSlot`. -/
theorem departing_fst_injective : Function.Injective (fun e : Fin 11 => (departing e).1) :=
  stripOfSlot.injective

/-- Every strip in `Fin 11` departs from a unique slot in the directed circuits. -/
theorem exists_unique_slot_of_strip (m : Fin 11) :
    ∃! e : Fin 11, (departing e).1 = m :=
  ⟨stripOfSlot.symm m, stripOfSlot.apply_symm_apply m, fun _ h =>
    stripOfSlot.injective (h.trans (stripOfSlot.apply_symm_apply m).symm)⟩

/-- At the origin of the normal disk, the positive chart sits at `-q * i` and the negative
chart sits at `+q * i` (X 8106–8113). -/
theorem normalChart_zero (q : Circle) :
    normalChart q true 0 = -((q : ℂ) * Complex.I) ∧
      normalChart q false 0 = (q : ℂ) * Complex.I := by
  simp [normalChart]

/-- Negating the phase interchanges the two chart centers (X 8108–8113). -/
theorem normalChart_neg_center (q : Circle) (b : Bool) :
    normalChart (-q) b 0 = normalChart q (!b) 0 := by
  cases b <;> simp [normalChart]

/-- The half-turn exchanges the two sheet centers between its start (`1`) and end (`-1`)
(X 8110–8113). -/
theorem normalChart_halfTurn_exchange :
    normalChart (halfTurn 1) true 0 = normalChart (halfTurn 0) false 0 ∧
      normalChart (halfTurn 1) false 0 = normalChart (halfTurn 0) true 0 := by
  rw [halfTurn.source, halfTurn.target]
  exact ⟨normalChart_neg_center 1 true, normalChart_neg_center 1 false⟩

/-- For fixed phase and sheet sign, `normalChart q b` is an isometry on `ℂ` (X 8107–8113). -/
theorem normalChart_dist (q : Circle) (b : Bool) (z₁ z₂ : ℂ) :
    dist (normalChart q b z₁) (normalChart q b z₂) = dist z₁ z₂ := by
  cases b
  · simp [normalChart, dist_eq_norm, ← map_sub]
  · simp [normalChart, dist_eq_norm]

/-- Each signed normal chart is injective for every phase `q` (X 8107–8113). -/
theorem normalChart_injective (q : Circle) (b : Bool) :
    Function.Injective (normalChart q b) := by
  intro z₁ z₂ h
  have hd : dist z₁ z₂ = 0 := by
    rw [← normalChart_dist q b z₁ z₂, h, dist_self]
  exact dist_eq_zero.mp hd

/-- Open disks of radius strictly less than `1` around the two sheet centers stay
disjoint for every phase `q : Circle` (X 8108–8113). -/
theorem normalChart_disjoint_unit_disks (q : Circle) {z₁ z₂ : ℂ}
    (h₁ : ‖z₁‖ < 1) (h₂ : ‖z₂‖ < 1) :
    normalChart q true z₁ ≠ normalChart q false z₂ := by
  intro heq
  have hsep : dist (normalChart q true 0) (normalChart q false 0) = 2 := chart_separation q
  have hd1 : dist (normalChart q true 0) (normalChart q true z₁) = ‖z₁‖ := by
    rw [normalChart_dist, dist_zero_left]
  have hd2 : dist (normalChart q false z₂) (normalChart q false 0) = ‖z₂‖ := by
    rw [normalChart_dist, dist_zero_right]
  have htri := dist_triangle (normalChart q true 0) (normalChart q true z₁)
    (normalChart q false 0)
  rw [heq, hd2] at htri
  rw [← heq, hd1] at htri
  linarith

/-- Normalized collar height equals `1` on the zero-level boundary of the negative bank. -/
theorem height_eq_one_of_zero {X : ClosedSmooth4} (cut : Cut X)
    {x : PageBank cut} (hx : cut.f x = 0) :
    height cut x = 1 :=
  Subtype.ext (by simp [height, hx])

/-- Normalized collar height vanishes at depth at least `1` inside the negative bank. -/
theorem height_eq_zero_of_le_neg_one {X : ClosedSmooth4} (cut : Cut X)
    {x : PageBank cut} (hx : cut.f x ≤ -1) :
    height cut x = 0 :=
  Subtype.ext (max_eq_left (by linarith))

/-- At every intermediate sweep time `s`, the displacement fixes the zero-level boundary. -/
theorem sweep_on_boundary {X : ClosedSmooth4} (cut : Cut X) (s : I)
    {x : PageBank cut} (hx : cut.f x = 0) :
    (sweep cut s).val x = 1 :=
  (sweep cut s).property x hx

/-- At time `1`, the sweep displacement is identically `1` on the entire negative bank. -/
theorem sweep_one_val {X : ClosedSmooth4} (cut : Cut X) (x : PageBank cut) :
    (sweep cut 1).val x = 1 :=
  (sweep_ends cut x).2

/-- At time `0`, the sweep displacement reads `Circle.expLoop (height cut x)`. -/
theorem sweep_zero_val {X : ClosedSmooth4} (cut : Cut X) (x : PageBank cut) :
    (sweep cut 0).val x = Circle.expLoop (height cut x) :=
  (sweep_ends cut x).1

/-- Pointwise evaluation of `liftReading` on any piece chain `c`. -/
theorem liftReading_val {X : ClosedSmooth4} (cut : Cut X) (c : Pieces → ℤ)
    (x : PageBank cut) :
    (liftReading cut c).val x = (sweep cut 0).val x ^ (c (.inl 0)) := by
  simp [liftReading, negCollars]

/-- Two piece chains with the same coefficient on core `0` produce the same
`liftReading` displacement (X 8114–8119). -/
theorem liftReading_eq_of_core0 {X : ClosedSmooth4} (cut : Cut X) {c₁ c₂ : Pieces → ℤ}
    (h : c₁ (.inl 0) = c₂ (.inl 0)) :
    liftReading cut c₁ = liftReading cut c₂ :=
  Subtype.ext (ContinuousMap.ext fun x => by simp [liftReading_val, h])

/-- `liftReading` of `cores` coincides with the time-zero sweep displacement. -/
theorem liftReading_cores_eq {X : ClosedSmooth4} (cut : Cut X) :
    liftReading cut cores = sweep cut 0 :=
  Subtype.ext (ContinuousMap.ext fun x => by simp [liftReading_val, cores])

/-- `liftReading` of `negCollars` coincides with the trivial time-one sweep displacement. -/
theorem liftReading_negCollars_eq {X : ClosedSmooth4} (cut : Cut X) :
    liftReading cut negCollars = sweep cut 1 :=
  Subtype.ext (ContinuousMap.ext fun x => by simp [liftReading_val, negCollars, sweep_one_val])

/-- Pointwise multiplication of lift readings corresponds to addition of piece chains. -/
theorem liftReading_add_val {X : ClosedSmooth4} (cut : Cut X) (c₁ c₂ : Pieces → ℤ)
    (x : PageBank cut) :
    (liftReading cut (c₁ + c₂)).val x =
      (liftReading cut c₁).val x * (liftReading cut c₂).val x := by
  simp only [liftReading_val, Pi.add_apply, zpow_add]

/-- Negating a piece chain inverts its lift reading pointwise on `Circle`. -/
theorem liftReading_neg_val {X : ClosedSmooth4} (cut : Cut X) (c : Pieces → ℤ)
    (x : PageBank cut) :
    (liftReading cut (-c)).val x = ((liftReading cut c).val x)⁻¹ := by
  simp only [liftReading_val, Pi.neg_apply, zpow_neg]

/-- Any two piece chains with core-0 coefficients `1` and `0` yield the same framed
homotopy component after attachment (X 8113–8120). -/
theorem framed_level_of_core0 {X : ClosedSmooth4} (cut : Cut X) {c₁ c₂ : Pieces → ℤ}
    (h₁ : c₁ (.inl 0) = 1) (h₂ : c₂ (.inl 0) = 0) :
    ZerothHomotopy.mk ((1 : Circle), liftReading cut c₁) =
      ZerothHomotopy.mk ((-1 : Circle), liftReading cut c₂) := by
  have hc₁ : liftReading cut c₁ = liftReading cut cores := liftReading_eq_of_core0 cut h₁
  have hc₂ : liftReading cut c₂ = liftReading cut negCollars := liftReading_eq_of_core0 cut h₂
  rw [hc₁, hc₂]
  exact framed_level cut

end VolumeGeometry

section SL2TracesAndStacks

open Characters.SL2

/-- Simultaneous conjugation of both generators preserves the punctured-torus handle trace
(X 868–884, 6503–6515). -/
theorem handle_trace_conj {A : Type*} [CommRing A]
    (u g h : Matrix.SpecialLinearGroup (Fin 2) A) :
    let g' := u * g * u⁻¹
    let h' := u * h * u⁻¹
    tr g' * tr (h' * g'⁻¹ * h'⁻¹) * tr ((g' * (h' * g'⁻¹ * h'⁻¹))⁻¹) =
      tr g ^ 2 * tr (g * h * g⁻¹ * h⁻¹) := by
  intro g' h'
  rw [handle_trace g' h']
  have h1 : tr g' = tr g := tr_conj g u
  have h2 : g' * h' * g'⁻¹ * h'⁻¹ = u * (g * h * g⁻¹ * h⁻¹) * u⁻¹ := by
    simp only [g', h']
    group
  rw [h1, h2, tr_conj]

/-- Replacing `h` by `h⁻¹` preserves the signed handle trace product (X 868–884). -/
theorem handle_trace_inv_right {A : Type*} [CommRing A]
    (g h : Matrix.SpecialLinearGroup (Fin 2) A) :
    tr g ^ 2 * tr (g * h⁻¹ * g⁻¹ * h) = tr g ^ 2 * tr (g * h * g⁻¹ * h⁻¹) := by
  have hw : g * h⁻¹ * g⁻¹ * h = h⁻¹ * (g * h * g⁻¹ * h⁻¹)⁻¹ * (h⁻¹)⁻¹ := by group
  rw [hw, tr_conj, tr_inv]

/-- Conjugating a commutator by any `u ∈ SL₂(A)` preserves the free-bar external trace. -/
theorem free_external_trace_conj {A : Type*} [CommRing A]
    (u a b : Matrix.SpecialLinearGroup (Fin 2) A) :
    tr ((u * b * u⁻¹) * (u * a * u⁻¹) * (u * b * u⁻¹)⁻¹ * (u * a * u⁻¹)⁻¹) =
      tr (a * b * a⁻¹ * b⁻¹) := by
  have hw : (u * b * u⁻¹) * (u * a * u⁻¹) * (u * b * u⁻¹)⁻¹ * (u * a * u⁻¹)⁻¹ =
      u * (b * a * b⁻¹ * a⁻¹) * u⁻¹ := by group
  rw [hw, tr_conj, free_external_trace]

/-- Symmetry of the opposite-end cable trace under swapping the two free legs (X 6299–6308). -/
theorem cable_trace_swap {A : Type} [Field A] (l r : Matrix (Fin 2) (Fin 2) A) :
    (l.trace * r.trace) * (l⁻¹.trace * r⁻¹.trace) =
      (r.trace * l.trace) * (r⁻¹.trace * l⁻¹.trace) := by
  rw [cable_trace, cable_trace, mul_comm]

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {M : PolygonData S}

/-- Stacking the empty word yields the cohomology identity endomorphism. -/
theorem stack_nil : stack M [] = M.Rf.cohomologyCategory.id M.ptf := rfl

/-- Stacking a cons list composes the head on the left of the stacked tail. -/
theorem stack_cons (u : EndAt M) (w : List (EndAt M)) :
    stack M (u :: w) = mulAt (M := M) u (stack M w) := rfl

/-- Stacking a singleton list yields the element itself. -/
theorem stack_singleton (u : EndAt M) : stack M [u] = u :=
  M.Rf.cohomologyCategory.comp_id M.ptf M.ptf u

/-- Stacking converts list concatenation into composition in seam cohomology. -/
theorem stack_append (w₁ w₂ : List (EndAt M)) :
    stack M (w₁ ++ w₂) = mulAt (M := M) (stack M w₁) (stack M w₂) := by
  induction w₁ with
  | nil =>
    simp only [List.nil_append, stack_nil]
    exact (M.Rf.cohomologyCategory.id_comp M.ptf M.ptf (stack M w₂)).symm
  | cons u us ih =>
    simp only [List.cons_append, stack_cons, ih]
    exact (M.Rf.cohomologyCategory.assoc M.ptf M.ptf M.ptf M.ptf (stack M w₂) (stack M us) u).symm

/-- Acting on the right by the empty stack is the identity on the polygon module. -/
theorem rightAct_stack_nil (x : (M.Nf.obj M.ptf).H) :
    rightAct (M := M) x (stack M []) = x :=
  M.Nf.cohomology.actR_id M.ptf x

/-- Acting on the left by the empty stack is the identity on the page module. -/
theorem leftAct_stack_nil (x : (M.Kf.obj M.ptf).H) :
    leftAct (M := M) (stack M []) x = x :=
  M.Kf.cohomology.id_actL M.ptf x

/-- Right action of a concatenated stack factors through the left and right segments. -/
theorem rightAct_stack_append (x : (M.Nf.obj M.ptf).H) (w₁ w₂ : List (EndAt M)) :
    rightAct (M := M) x (stack M (w₁ ++ w₂)) =
      rightAct (M := M) (rightAct (M := M) x (stack M w₁)) (stack M w₂) := by
  rw [stack_append]
  exact (M.Nf.cohomology.actR_actR M.ptf M.ptf M.ptf (stack M w₂) (stack M w₁) x).symm

/-- Left action of a concatenated stack factors through the right and left segments. -/
theorem leftAct_stack_append (w₁ w₂ : List (EndAt M)) (x : (M.Kf.obj M.ptf).H) :
    leftAct (M := M) (stack M (w₁ ++ w₂)) x =
      leftAct (M := M) (stack M w₁) (leftAct (M := M) (stack M w₂) x) := by
  rw [stack_append]
  exact (M.Kf.cohomology.actL_actL M.ptf M.ptf M.ptf (stack M w₂) (stack M w₁) x).symm

/-- `insertCable` is additive in the scalar coefficient `a : M.Af`. -/
theorem insertCable_add_left (a b : M.Af) (x : (M.Rcab.obj ()).H) :
    insertCable (M := M) (a + b) x = insertCable (M := M) a x + insertCable (M := M) b x := by
  have hcls : M.afCls (a + b) = M.afCls a + M.afCls b := rfl
  simp only [insertCable, hcls, map_add, LinearMap.add_apply]

/-- `insertCable` vanishes when the scalar coefficient is zero. -/
theorem insertCable_zero_left (x : (M.Rcab.obj ()).H) :
    insertCable (M := M) 0 x = 0 := by
  have hcls : M.afCls 0 = 0 := rfl
  simp only [insertCable, hcls, map_zero, LinearMap.zero_apply]

/-- Sliding the two cable legs through the relative bar commutes in `insertCable`
(X 6516–6519). -/
theorem slide_leg_comm (a : M.Af) (i j : Fin 2) (x : (M.Rcab.obj ()).H) :
    insertCable (M := M) a ((M.Rcab.act () ()).mapH₂ (leg (M := M) i)
      ((M.Rcab.act () ()).mapH₂ (leg (M := M) j) x)) =
    insertCable (M := M) a ((M.Rcab.act () ()).mapH₂ (leg (M := M) j)
      ((M.Rcab.act () ()).mapH₂ (leg (M := M) i) x)) := by
  rw [slide_leg, slide_leg, slide_leg, slide_leg]
  congr 1
  ring

/-- The right-hand scalar reading of `s.block 6` equals multiplication by `blockCoeff M 6`. -/
theorem placement_block_last {s : Sheets M} (P : Placement s) (a : M.Af) :
    rightAct (M := M) (M.scal a) (s.block 6) = M.scal (a * blockCoeff M 6) := by
  rw [P.cable a]
  have hempty (y : M.Af) :
      insertCable (M := M) y ((M.Rcab.obj ()).cls M.cabUnit M.cabUnit_closed) = M.scal y :=
    congrArg (fun z => ((M.skel M.ptf).incl 0).mapH (M.v0.mapH z))
      (DGCat.barPair_mapH₂_eq_barClass M.afMod M.Rcab () (m := y) rfl
        M.cabUnit_closed M.cabUnit_deg)
  exact (slide_leg a 0 _).trans ((slide_leg _ 1 _).trans ((hempty _).trans
    (congrArg M.scal (mul_assoc _ _ _))))

/-- Iterated right action of `P.volume` fixes every scalar `M.scal a` (X 6522–6523). -/
theorem placement_volume_iter_right {s : Sheets M} (P : Placement s) (a : M.Af) (n : ℕ) :
    rightAct (M := M) (M.scal a) (stack M (List.replicate n P.volume)) = M.scal a := by
  induction n with
  | zero => exact rightAct_stack_nil (M.scal a)
  | succ n ih =>
    rw [List.replicate_succ, stack_cons]
    have hact := (M.Nf.cohomology.actR_actR M.ptf M.ptf M.ptf
      (stack M (List.replicate n P.volume)) P.volume (M.scal a)).symm
    rw [hact, (P.fixes_both a).1, ih]

/-- Iterated left action of `P.volume` fixes the marked page vacuum (X 8126–8127). -/
theorem placement_volume_iter_left {s : Sheets M} (P : Placement s) (n : ℕ) :
    leftAct (M := M) (stack M (List.replicate n P.volume)) (vacuum M) = vacuum M := by
  induction n with
  | zero => exact leftAct_stack_nil (vacuum M)
  | succ n ih =>
    rw [List.replicate_succ, stack_cons]
    have hact := (M.Kf.cohomology.actL_actL M.ptf M.ptf M.ptf
      (stack M (List.replicate n P.volume)) P.volume (vacuum M)).symm
    rw [hact, ih, (P.fixes_both 1).2]

/-- The right action of `s.slot e` iterated `j` times multiplies `M.scal a` by
`M.t (slotPolygon e) ^ j`. -/
theorem placement_slot_iter_right {s : Sheets M} (P : Placement s)
    (e : Fin 11) (a : M.Af) (j : ℕ) :
    rightAct (M := M) (M.scal a) (stack M (List.replicate j (s.slot e))) =
      M.scal (a * M.t (Handles.MatchedArcs.slotPolygon e) ^ j) := by
  induction j generalizing a with
  | zero =>
    rw [List.replicate_zero, rightAct_stack_nil, pow_zero, mul_one]
  | succ j ih =>
    rw [List.replicate_succ, stack_cons]
    have hact := (M.Nf.cohomology.actR_actR M.ptf M.ptf M.ptf
      (stack M (List.replicate j (s.slot e))) (s.slot e) (M.scal a)).symm
    rw [hact, P.slots e a, ih (a * M.t (Handles.MatchedArcs.slotPolygon e)), pow_succ', ← mul_assoc]

/-- The geometric reading identity `geometric_readings` simultaneously implies equality
of both raw actions on scalars and on the vacuum for any `Placement s`. -/
theorem placement_raw_both_of_geometric {s : Sheets M} (P : Placement s) (a : M.Af) :
    rightAct (M := M) (M.scal a) s.num = rightAct (M := M) (M.scal a) s.den ∧
      leftAct (M := M) s.num (vacuum M) = leftAct (M := M) s.den (vacuum M) :=
  ⟨P.polygon_raw a, P.page_raw⟩

end SL2TracesAndStacks

section CapTransport

/-- Transporting along reflexivity is the identity. -/
theorem atPoint_rfl {ι : Type*} (V : ι → Type*) {p : ι} (x : V p) :
    atPoint V (rfl : p = p) x = x := rfl

/-- Transport composes along transitivity of equality. -/
theorem atPoint_trans {ι : Type*} (V : ι → Type*) {p q r : ι}
    (h₁ : p = q) (h₂ : q = r) (x : V p) :
    atPoint V (h₁.trans h₂) x = atPoint V h₂ (atPoint V h₁ x) := by
  cases h₁; cases h₂; rfl

/-- Transport along `h.symm` is a left inverse to transport along `h`. -/
theorem atPoint_symm_apply {ι : Type*} (V : ι → Type*) {p q : ι}
    (h : p = q) (x : V p) :
    atPoint V h.symm (atPoint V h x) = x := by
  cases h; rfl

/-- Transport along `h` is a right inverse to transport along `h.symm`. -/
theorem atPoint_apply_symm {ι : Type*} (V : ι → Type*) {p q : ι}
    (h : p = q) (y : V q) :
    atPoint V h (atPoint V h.symm y) = y := by
  cases h; rfl

/-- Pointed transport `atPoint` is injective. -/
theorem atPoint_injective {ι : Type*} (V : ι → Type*) {p q : ι} (h : p = q) :
    Function.Injective (atPoint V h) := by
  cases h; exact Function.injective_id

/-- Pointed transport preserves addition in a family of additive monoids. -/
theorem atPoint_add {ι : Type*} (V : ι → Type*) [∀ i, Add (V i)] {p q : ι} (h : p = q)
    (x y : V p) :
    atPoint V h (x + y) = atPoint V h x + atPoint V h y := by
  cases h; rfl

/-- Pointed transport preserves zero in a family of pointed types. -/
theorem atPoint_zero {ι : Type*} (V : ι → Type*) [∀ i, Zero (V i)] {p q : ι} (h : p = q) :
    atPoint V h 0 = 0 := by
  cases h; rfl

/-- Pointed transport preserves scalar multiplication. -/
theorem atPoint_smul {ι : Type*} {R : Type*} (V : ι → Type*) [∀ i, SMul R (V i)]
    {p q : ι} (h : p = q) (c : R) (x : V p) :
    atPoint V h (c • x) = c • atPoint V h x := by
  cases h; rfl

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {M : PolygonData S} {s : Sheets M}

/-- `capImage` is additive in the local cap cohomology class. -/
theorem capImage_add (v : S.N.Hom (M.vacuumToFinal.restrictRight M.Nf))
    (x y : S.polygonCap.C.H) :
    capImage s v (x + y) = capImage s v x + capImage s v y := by
  simp only [capImage, map_add, atPoint_add]

/-- `capImage` preserves zero. -/
theorem capImage_zero (v : S.N.Hom (M.vacuumToFinal.restrictRight M.Nf)) :
    capImage s v 0 = 0 := by
  simp only [capImage, map_zero, atPoint_zero]

/-- `capImage` is `k`-linear in the local cap cohomology class. -/
theorem capImage_smul (v : S.N.Hom (M.vacuumToFinal.restrictRight M.Nf))
    (c : k) (x : S.polygonCap.C.H) :
    capImage s v (c • x) = c • capImage s v x := by
  simp only [capImage, map_smul, atPoint_smul]

/-- **Cross-leaf cap-volume invariance**: the normalized seam volume `P.volume` fixes
every localized cap power `capImage s v (S.polygonCap.cls j)` for every `j : ℕ`
(X 6522–6523, 8169–8173). -/
theorem cap_powers_volume_fixed (P : Placement s)
    (v : S.N.Hom (M.vacuumToFinal.restrictRight M.Nf))
    (move : CapSlotMove s) (empty : capImage s v (S.polygonCap.cls 0) = M.scal 1) (j : ℕ) :
    rightAct (M := M) (capImage s v (S.polygonCap.cls j)) P.volume =
      capImage s v (S.polygonCap.cls j) := by
  rw [cap_powers P v move empty j]
  exact (P.fixes_both (M.t 0 ^ j)).1

/-- **Cross-leaf negative-sector vanishing on cap powers**: every localized cap power lies
in the kernel of the negative sector projection `Q.toRight false` (X 8126–8127, 8169–8173). -/
theorem cap_powers_negative_vanish (P : Placement s)
    (v : S.N.Hom (M.vacuumToFinal.restrictRight M.Nf))
    (move : CapSlotMove s) (empty : capImage s v (S.polygonCap.cls 0) = M.scal 1)
    (Q : DGCat.SectorSplitting M.Rf M.Nf M.Kf)
    (u : ∀ b, (M.Rf.Hom b b).H) (read : Q.ReadsVolume u) (mark : u M.ptf = P.volume)
    (j : ℕ) :
    ((Q.toRight false).app M.ptf).mapH (capImage s v (S.polygonCap.cls j)) = 0 := by
  rw [cap_powers P v move empty j]
  exact (P.negative_projections Q u read mark (M.t 0 ^ j)).1

/-- Base case (`j = 0`) of `sewn_cap_powers`: the empty torus filling sews to `M.scal 1`
paired with `vacuum M`. -/
theorem sewn_cap_powers_zero (P : Placement s)
    (v : S.N.Hom (M.vacuumToFinal.restrictRight M.Nf))
    (w : S.Kmod.Hom (M.vacuumToFinal.restrictLeft M.Kf))
    (move : CapSlotMove s) (empty : capImage s v (S.polygonCap.cls 0) = M.scal 1)
    (page : atPoint (fun b => (M.Kf.obj b).H) s.finalPt_eq
      ((w.app S.pt).mapH ((S.Kmod.obj S.pt).cls S.kO S.kO_closed)) = vacuum M) :
    (M.vacuumToFinal.pushBarTensor v w).mapH (S.toClv (S.eval.torusClass (K.cap 0) 0)) =
      (DGCat.barPair M.Nf M.Kf M.ptf).mapH₂ (M.scal 1) (vacuum M) := by
  simpa using sewn_cap_powers P v w move empty page 0

/-- Base case (`j = 0`) of `final_cap_powers`. -/
theorem final_cap_powers_zero {H : PolygonModule S} {E : PageEstimate H}
    (J : FinalSewingComparison E) {sh : Sheets H.toPolygonData} (marks : Placement sh)
    (move : CapSlotMove sh) :
    H.fin.mapH (S.toClv (S.eval.torusClass (K.cap 0) 0)) =
      (DGCat.barPair H.Nf H.Kf H.ptf).mapH₂ (H.toPolygonData.scal 1)
        (vacuum H.toPolygonData) := by
  simpa using final_cap_powers J marks move 0

end CapTransport

section FramedSlideGeometry

/-- Endpoint values and exact bounds for the compression factor `scale s` on `[0, 1]`. -/
theorem scale_endpoints_and_bounds (s : I) :
    scale 0 = 1 ∧ scale 1 = 1 / 8 ∧ 1 / 8 ≤ scale s ∧ scale s ≤ 1 := by
  refine ⟨by norm_num [scale], by norm_num [scale], ?_, ?_⟩
  · unfold scale; linarith [s.property.2]
  · unfold scale; linarith [s.property.1]

/-- `scale` is strictly decreasing on `ℝ`. -/
theorem scale_strictAnti : StrictAnti scale := by
  intro a b hab
  unfold scale
  linarith

/-- At `s = 0` the affine normal motion is the identity on `E2`. -/
theorem affine_zero (b z : E2) : affine b 0 z = z := by
  simp [affine, scale]

/-- At `s = 1` the affine normal motion translates by `b` and shrinks by `1 / 8`. -/
theorem affine_one (b z : E2) : affine b 1 z = b + (1 / 8 : ℝ) • z := by
  simp [affine, scale]
  norm_num

/-- `normalDiffeo` at `s = 0` is pointwise the identity. -/
theorem normalDiffeo_zero (b z : E2) : normalDiffeo b 0 z = z :=
  affine_zero b z

/-- `movingCap c b 0` agrees with `c` on the entire tube chart. -/
theorem movingCap_zero_apply {X : ClosedSmooth4} (c : TorusCap X) (b : E2) (p : Tube) :
    (tube (movingCap c b 0)).val p = (tube c).val p := by
  simp [tube_apply, affine_zero]
  rfl

/-- Pullback of the signed normal function stays invariant between any two slide times
`s₁, s₂ : I` (X 8164–8171). -/
theorem transported_germ_between {X : ClosedSmooth4} (c : TorusCap X) (b : E2)
    (s₁ s₂ : I) (p : Tube) :
    (torusSurface (tube (movingCap c b s₁)).val 1).f
        ((tube (movingCap c b s₁)).val p) =
      (torusSurface (tube (movingCap c b s₂)).val 1).f
        ((tube (movingCap c b s₂)).val p) :=
  (transported_germ c b s₁ p).trans (transported_germ c b s₂ p).symm

/-- `atSlot s` is injective on `Tube` for every push-off time `s : I` (X 8106–8113). -/
theorem atSlot_injective (s : I) : Function.Injective (atSlot s) := by
  intro a b h
  have hq := congrArg KnotBar.slotZeroThreeChart h
  have ha := slot_readback s a
  have hb := slot_readback s b
  dsimp only at ha hb
  rw [hq] at ha
  refine Prod.ext (Prod.ext (Subtype.ext (ha.2.1.symm.trans hb.2.1))
    (Subtype.ext (ha.2.2.symm.trans hb.2.2))) ?_
  apply torusPairsDisk.injOn (by simp [torusPairsDisk]) (by simp [torusPairsDisk])
  have hc := ha.1.symm.trans hb.1
  ext i
  fin_cases i
  · exact congrArg Prod.fst hc
  · exact congrArg Prod.snd hc

/-- At `s = 0` every point on the real axis `(u, !₂[a, 0])` lies on the cut `K.cutY.f = 0`
(X 8106–8113). -/
theorem collar_track_on_cut_at_zero {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K)
    (u : KnotBar.PolygonCap.Torus) (a : ℝ) :
    K.cutY.f (C.track 0 (u, !₂[a, 0])) = 0 :=
  sign_eq_zero_iff.mp ((C.track_height 0 u a).trans sign_zero)

/-- For every strictly positive push-off time `s > 0`, the real axis moves strictly into
the positive bank `K.cutY.f > 0` (X 8106–8113, 8169–8171). -/
theorem collar_track_pos_of_pos {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K)
    {s : I} (hs : 0 < (s : ℝ)) (u : KnotBar.PolygonCap.Torus) (a : ℝ) :
    0 < K.cutY.f (C.track s (u, !₂[a, 0])) :=
  sign_eq_one_iff.mp ((C.track_height s u a).trans (sign_pos hs))

/-- The two sheet centers at time `0` have strictly opposite seam-depth signs on the cut
(X 8106–8113). -/
theorem collar_signed_banks_mul_neg {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K)
    (u : KnotBar.PolygonCap.Torus) :
    C.seam.g (C.track 0 (u, !₂[1, 0])) * C.seam.g (C.track 0 (u, !₂[2, 0])) < 0 :=
  mul_neg_of_pos_of_neg (C.signed_banks u).1 (C.signed_banks u).2

/-- At time `1`, the track agrees pointwise with the marked slot tube. -/
theorem collar_track_one_eq_slot {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K)
    (p : Tube) :
    C.track 1 p = (tube C.slot).val p :=
  (C.slot_mark p).symm

/-- `SmoothMotion` is reflexive: the constant family of a positive tube is jointly smooth. -/
theorem smoothMotion_refl {X : ClosedSmooth4} {cut : Cut X} (a : PositiveTubes cut) :
    SmoothMotion a a :=
  ⟨Path.refl a, fun z => a.val.val z.2,
    (a.val.property.2.contMDiff).comp contMDiff_snd, fun _ _ => rfl⟩

/-- The positive-bank path `toSlot C` and the face-return path `C.toFace` start at the
marked cap tube `(tube (K.cap 0)).val`. -/
theorem collar_paths_endpoints {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K) :
    (toSlot C 0).val.val = (tube (K.cap 0)).val ∧
      (toSlot C 1).val.val = (tube C.slot).val ∧
      C.toFace 0 = (tube (K.cap 0)).val ∧
      C.toFace 1 = C.faceTube :=
  ⟨congrArg (fun x => x.val.val) (toSlot C).source,
    congrArg (fun x => x.val.val) (toSlot C).target,
    C.toFace.source, C.toFace.target⟩

end FramedSlideGeometry

/-- **Pillar 1 Package**: unified seam volume geometry, marked volume placement,
cap-power transport, and positive-bank framed cap slide (Leaves 1–4). -/
structure SeamVolumeFramedCapPackage {k : Type} [Field k] [CharZero k]
    {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (M : PolygonData S) where
  /-- The eight localized core classes and eleven localized slot classes. -/
  sheets : Sheets M
  /-- Both polygon and page placements of the marked seam volume. -/
  placement : Placement sheets
  /-- Framed collar joining cap `0` to the pushed-in A-end slot `0|3`. -/
  collar : CapSlide.Collar03 K
  /-- Pointed right-module localization morphism for cap classes. -/
  rightMap : S.N.Hom (M.vacuumToFinal.restrictRight M.Nf)
  /-- Pointed left-module localization morphism for the page vacuum. -/
  leftMap : S.Kmod.Hom (M.vacuumToFinal.restrictLeft M.Kf)
  /-- Source cap-to-slot operator move prior to final localization. -/
  capMove : CapSlotMove sheets
  /-- Empty cap normalization under the pointed right-module comparison. -/
  emptyCap : capImage sheets rightMap (S.polygonCap.cls 0) = M.scal 1
  /-- Vacuum normalization under the pointed left-module comparison. -/
  emptyPage : atPoint (fun b => (M.Kf.obj b).H) sheets.finalPt_eq
    ((leftMap.app S.pt).mapH ((S.Kmod.obj S.pt).cls S.kO S.kO_closed)) = vacuum M

namespace SeamVolumeFramedCapPackage

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {M : PolygonData S} (P : SeamVolumeFramedCapPackage M)

/-- Simultaneous summary of Pillar 1: geometric reading equality, volume invariance on
scalars and vacuum, cap-power computation, sewn cap-power formula, and smooth slide
component equality across Leaves 1–4. -/
theorem summary (a : M.Af) (j : ℕ) :
    ((List.ofFn (blockCoeff M)).prod, banks cores,
        ZerothHomotopy.mk ((1 : Circle), liftReading K.cutY cores)) =
      ((List.ofFn fun e : Fin 11 => M.t (Handles.MatchedArcs.slotPolygon e)).prod,
        banks negCollars, ZerothHomotopy.mk ((-1 : Circle), liftReading K.cutY negCollars)) ∧
    rightAct (M := M) (M.scal a) P.placement.volume = M.scal a ∧
    leftAct (M := M) P.placement.volume (vacuum M) = vacuum M ∧
    capImage P.sheets P.rightMap (S.polygonCap.cls j) = M.scal (M.t 0 ^ j) ∧
    (M.vacuumToFinal.pushBarTensor P.rightMap P.leftMap).mapH
      (S.toClv (S.eval.torusClass (K.cap 0) j)) =
        (DGCat.barPair M.Nf M.Kf M.ptf).mapH₂ (M.scal (M.t 0 ^ j)) (vacuum M) ∧
    Quot.mk CapSlide.SmoothMotion
      (CapSlide.positive K.cutY (K.cap 0) (fun _ => K.cap_pos 0 _)) =
      Quot.mk CapSlide.SmoothMotion
        (CapSlide.positive K.cutY P.collar.slot P.collar.slot_pos) :=
  ⟨geometric_readings M,
    (P.placement.fixes_both a).1,
    (P.placement.fixes_both a).2,
    cap_powers P.placement P.rightMap P.capMove P.emptyCap j,
    sewn_cap_powers P.placement P.rightMap P.leftMap P.capMove P.emptyCap P.emptyPage j,
    CapSlide.component_toSlot P.collar⟩

end SeamVolumeFramedCapPackage

end SeamVolumeFramedCap

/-!
## Section 2: Horizontal disk cuts, integral good reduction, detection modules & bank sheet readings
-/

section SeamDetectionIntegral

open ExoticS4 ExoticS4.SeamVolume DGCat

section DiskCutAndStacks

variable {k : Type} [Field k] {G : DerivedGluingTheory k}

/-- Post-compose the exterior contraction of a `DiskCut` along any `k`-linear map
(X 6499–6506, 8121–8123). -/
def mapDiskCut {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (d : DiskCut G V) : DiskCut G W where
  link := d.link
  ball := d.ball
  exterior := f.comp d.exterior

/-- Post-composing a `DiskCut` preserves its ordinary evaluation via `f`. -/
theorem mapDiskCut_ordinary {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (d : DiskCut G V) :
    (mapDiskCut f d).ordinary = f d.ordinary := rfl

/-- Post-composing a `DiskCut` preserves its signed cylinder evaluation via `f`. -/
theorem mapDiskCut_signed {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (d : DiskCut G V) :
    (mapDiskCut f d).signed = f d.signed :=
  ((mapDiskCut f d).signed_eq_ordinary).trans
    ((mapDiskCut_ordinary f d).trans (congrArg f d.signed_eq_ordinary.symm))

/-- A finite list of disk cuts mapped along `f` has equal signed and ordinary sums. -/
theorem mapDiskCut_sum_signed {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (ds : List (DiskCut G V)) :
    ((ds.map (mapDiskCut f)).map DiskCut.signed).sum = f ((ds.map DiskCut.ordinary).sum) := by
  rw [DiskCut.sum_signed, map_list_sum, List.map_map, List.map_map]
  rfl

/-- Stacking the empty word at a point `p` yields the cohomology identity. -/
theorem stackAt_nil {R : Type} [CommRing R] (C : DGCat R) (p : C.Obj) :
    stackAt C p [] = C.cohomologyCategory.id p := rfl

/-- Stacking a cons list composes on the left in `C.cohomologyCategory`. -/
theorem stackAt_cons {R : Type} [CommRing R] (C : DGCat R) (p : C.Obj)
    (x : (C.Hom p p).H) (xs : List (C.Hom p p).H) :
    stackAt C p (x :: xs) = C.cohomologyCategory.compL p p p x (stackAt C p xs) := rfl

/-- Stacking a singleton list returns the single endomorphism. -/
theorem stackAt_singleton {R : Type} [CommRing R] (C : DGCat R) (p : C.Obj)
    (x : (C.Hom p p).H) :
    stackAt C p [x] = x :=
  C.cohomologyCategory.comp_id p p x

/-- Stacking converts list concatenation into composition in `C.cohomologyCategory`. -/
theorem stackAt_append {R : Type} [CommRing R] (C : DGCat R) (p : C.Obj)
    (w₁ w₂ : List (C.Hom p p).H) :
    stackAt C p (w₁ ++ w₂) =
      C.cohomologyCategory.compL p p p (stackAt C p w₁) (stackAt C p w₂) := by
  induction w₁ with
  | nil =>
    simp only [List.nil_append, stackAt_nil]
    exact (C.cohomologyCategory.id_comp p p (stackAt C p w₂)).symm
  | cons x xs ih =>
    simp only [List.cons_append, stackAt_cons, ih]
    exact (C.cohomologyCategory.assoc p p p p (stackAt C p w₂) (stackAt C p xs) x).symm

/-- `endMap` distributes over arbitrary stacked words. -/
theorem endMap_stackAt {C D : DGCat k} (F : DGFunctor C D) {a : C.Obj} {b : D.Obj}
    (h : F.obj a = b) (word : List (C.Hom a a).H) :
    endMap F h (stackAt C a word) = stackAt D b (word.map (endMap F h)) := by
  induction word with
  | nil => exact endMap_id F h
  | cons x xs ih =>
    rw [stackAt_cons, endMap_mul F h x _, ih, List.map_cons, stackAt_cons]

/-- `endMap` is functorial under composition of `DGFunctor`s. -/
theorem endMap_comp {C D E : DGCat k} (F : DGFunctor C D) (G : DGFunctor D E)
    {a : C.Obj} {b : D.Obj} {c : E.Obj} (h₁ : F.obj a = b) (h₂ : G.obj b = c)
    (x : (C.Hom a a).H) :
    endMap (F.comp G) ((congrArg G.obj h₁).trans h₂) x =
      endMap G h₂ (endMap F h₁ x) := by
  subst h₁; subst h₂
  exact GComplex.Hom.mapH_comp (G.map (F.obj a) (F.obj a)) (F.map a a) x

/-- `endMap` preserves `sheetWord` whenever it matches core and slot generators. -/
theorem endMap_sheetWord {C D : DGCat k} (F : DGFunctor C D) {a : C.Obj} {b : D.Obj}
    (h : F.obj a = b)
    (cores : Fin 8 → (C.Hom a a).H) (slots : Fin 11 → (C.Hom a a).H)
    (cores' : Fin 8 → (D.Hom b b).H) (slots' : Fin 11 → (D.Hom b b).H)
    (hc : ∀ i, endMap F h (cores i) = cores' i)
    (hs : ∀ e, endMap F h (slots e) = slots' e) (num : Bool) :
    endMap F h (sheetWord C a cores slots num) = sheetWord D b cores' slots' num :=
  map_sheetWord (endMap F h) (endMap_id F h) (endMap_mul F h)
    cores slots cores' slots' hc hs num

end DiskCutAndStacks

section ClearedPairCalculus

variable {V : Type} [AddCommGroup V]

/-- Every element is cleared against itself with denominator `1`. -/
def clearedPairRefl (x : V) : ClearedPair x x where
  denominator := 1
  positive := Nat.one_pos
  kills := by simp

/-- Clearing a pair from an exact equality uses denominator `1`. -/
def clearedPairOfEq {x y : V} (h : x = y) : ClearedPair x y :=
  h ▸ clearedPairRefl x

/-- Symmetry of `ClearedPair`: the same positive denominator clears `y - x`. -/
def clearedPairSymm {x y : V} (d : ClearedPair x y) : ClearedPair y x where
  denominator := d.denominator
  positive := d.positive
  kills := by
    have h : y - x = -(x - y) := (neg_sub x y).symm
    rw [h, smul_neg, d.kills, neg_zero]

/-- Transitivity of `ClearedPair`: the product of denominators clears `x - z`. -/
def clearedPairTrans {x y z : V} (d₁ : ClearedPair x y) (d₂ : ClearedPair y z) :
    ClearedPair x z where
  denominator := d₁.denominator * d₂.denominator
  positive := Nat.mul_pos d₁.positive d₂.positive
  kills := by
    have hsplit : x - z = (x - y) + (y - z) := by abel
    rw [hsplit, smul_add, mul_comm d₁.denominator d₂.denominator, mul_smul, d₁.kills, smul_zero,
      zero_add, mul_comm d₂.denominator d₁.denominator, mul_smul, d₂.kills, smul_zero]

/-- Adding two cleared pairs is cleared by the product of their denominators. -/
def clearedPairAdd {x₁ y₁ x₂ y₂ : V} (d₁ : ClearedPair x₁ y₁) (d₂ : ClearedPair x₂ y₂) :
    ClearedPair (x₁ + x₂) (y₁ + y₂) where
  denominator := d₁.denominator * d₂.denominator
  positive := Nat.mul_pos d₁.positive d₂.positive
  kills := by
    have hsplit : (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by abel
    rw [hsplit, smul_add, mul_comm d₁.denominator d₂.denominator, mul_smul, d₁.kills, smul_zero,
      zero_add, mul_comm d₂.denominator d₁.denominator, mul_smul, d₂.kills, smul_zero]

/-- Pushing a cleared pair forward along any additive homomorphism preserves its denominator. -/
def clearedPairMap {W : Type} [AddCommGroup W] (f : V →+ W) {x y : V}
    (d : ClearedPair x y) : ClearedPair (f x) (f y) where
  denominator := d.denominator
  positive := d.positive
  kills := by
    rw [← map_sub, ← map_nsmul, d.kills, map_zero]

/-- Scaling the clearing denominator by any positive natural number still clears the pair. -/
def clearedPairMulDen {x y : V} (d : ClearedPair x y) (m : ℕ) (hm : 0 < m) :
    ClearedPair x y where
  denominator := m * d.denominator
  positive := Nat.mul_pos hm d.positive
  kills := by rw [mul_smul, d.kills, smul_zero]

/-- Any `ClearedPair` specializes automatically to every characteristic-zero field module
(X 8121–8125). -/
theorem clearedPair_specialize_charZero {x y : V} (d : ClearedPair x y)
    {F W : Type} [Field F] [CharZero F] [AddCommGroup W] [Module F W]
    (f : V →+ W) :
    f x = f y :=
  d.specialize (R := F) (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr d.positive.ne')) f

/-- Every prime strictly larger than `d.denominator` is a good reduction prime
(X 8123–8125). -/
theorem clearedPair_reduce_of_gt {x y : V} (d : ClearedPair x y)
    (p : ℕ) [Fact p.Prime] (hgt : d.denominator < p)
    {W : Type} [AddCommGroup W] [Module (ZMod p) W] (f : V →+ W) :
    f x = f y := by
  apply d.reduce p _ f
  intro hmem
  have hdvd : p ∣ d.denominator := Nat.dvd_of_mem_primeFactors hmem
  exact (Nat.le_of_dvd d.positive hdvd).not_gt hgt

/-- For every lower bound `N`, there exists a prime `p ≥ N` at which `d` reduces cleanly
(X 8123–8125). -/
theorem clearedPair_exists_good_prime {x y : V} (d : ClearedPair x y) (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ p ∉ d.denominator.primeFactors := by
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max N (d.denominator + 1))
  refine ⟨p, le_trans (le_max_left _ _) hpge, hp, fun hmem => ?_⟩
  have hgt : d.denominator < p := lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_trans (le_max_right _ _) hpge)
  exact (Nat.le_of_dvd d.positive (Nat.dvd_of_mem_primeFactors hmem)).not_gt hgt

end ClearedPairCalculus

section DetectionModulesAndBankReading

open scoped TensorProduct

/-- Additive group structure on `RationalPageGroup A` inherited from localization. -/
local instance rationalPageAddGroup (A : Type) [AddCommGroup A] :
    AddCommGroup (RationalPageGroup A) :=
  inferInstanceAs (AddCommGroup (LocalizedModule (nonZeroDivisors ℤ) A))

/-- Rational scalar action on `RationalPageGroup A`. -/
local instance rationalPageQModule (A : Type) [AddCommGroup A] :
    Module ℚ (RationalPageGroup A) :=
  LocalizedModule.moduleOfIsLocalization (S := nonZeroDivisors ℤ) (M := A) (T := ℚ)

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {M : PolygonData S}

/-- Signed and ordinary face core classes agree in `FaceEnd S` for every `SheetCuts`. -/
theorem sheetCuts_faceCore_eq_ordinary (c : SheetCuts M) (i : Fin 8) :
    c.faceCore i = ((c.cores i).map DiskCut.ordinary).sum.2 :=
  congrArg Prod.snd (DiskCut.sum_signed (c.cores i))

/-- Signed and ordinary face slot classes agree in `FaceEnd S` for every `SheetCuts`. -/
theorem sheetCuts_faceSlot_eq_ordinary (c : SheetCuts M) (e : Fin 11) :
    c.faceSlot e = ((c.slots e).map DiskCut.ordinary).sum.2 :=
  congrArg Prod.snd (DiskCut.sum_signed (c.slots e))

/-- Signed and ordinary sheet words agree in `EndAt M` on every core and slot. -/
theorem sheetCuts_sheets_eval_eq (c : SheetCuts M) :
    (∀ i, (c.sheets true).core i = (c.sheets false).core i) ∧
    (∀ e, (c.sheets true).slot e = (c.sheets false).slot e) ∧
    (c.sheets true).num = (c.sheets false).num ∧
    (c.sheets true).den = (c.sheets false).den := by
  have h := c.signed_eq
  exact ⟨fun i => congrArg (fun sh : Sheets M => sh.core i) h,
    fun e => congrArg (fun sh : Sheets M => sh.slot e) h,
    congrArg Sheets.num h, congrArg Sheets.den h⟩

/-- On a `BankSheetReading`, the numerator and denominator words evaluated on the empty
page agree once attached via `horizontalPage` (X 8096–8125). -/
theorem bankSheetReading_onPage_eq {c : SheetCuts M} {seam : K.cutY.Seam}
    {collar : seam.ProductCollar} {B : MarkedBanks k S.eval.thom collar}
    (r : BankSheetReading c B)
    (attach : (Fin 11 → ℤ × ℤ) → ZerothHomotopy (Circle × Displacement K.cutY) →
      (S.eval.capNeg.obj S.eval.face.vacObj).H)
    (coreAttachment : r.onPage true = attach (banks cores) (.mk (1, liftReading K.cutY cores)))
    (slotAttachment : r.onPage false =
      attach (banks negCollars) (.mk (-1, liftReading K.cutY negCollars))) :
    r.onPage true = r.onPage false :=
  coreAttachment.trans ((congrArg₂ attach banks_cores_eq_negCollars (framed_level K.cutY)).trans
    slotAttachment.symm)

/-- **Cross-leaf Bank-to-IntegralPage constructor**: combines `BankSheetReading` (Leaf 8)
with `IntegralSheetData` and scalar extension (Leaf 6) to produce an `IntegralPage`
with finite-prime good reduction directly from bank readings (X 8096–8125). -/
def integralPageOfBankReading {c : SheetCuts M} {seam : K.cutY.Seam}
    {collar : seam.ProductCollar} {B : MarkedBanks k S.eval.thom collar}
    (r : BankSheetReading c B)
    (attach : (Fin 11 → ℤ × ℤ) → ZerothHomotopy (Circle × Displacement K.cutY) →
      (S.eval.capNeg.obj S.eval.face.vacObj).H)
    (coreAttachment : r.onPage true = attach (banks cores) (.mk (1, liftReading K.cutY cores)))
    (slotAttachment : r.onPage false =
      attach (banks negCollars) (.mk (-1, liftReading K.cutY negCollars)))
    (base : DGFunctor S.eval.face.C M.Rf) (point : base.obj S.eval.face.vacObj = M.ptf)
    (pageMap : S.eval.capNeg.Hom (base.restrictLeft M.Kf))
    (empty : atPoint (fun b => (M.Kf.obj b).H) point ((pageMap.app _).mapH
      ((S.eval.capNeg.obj _).cls S.eval.emptyNeg S.eval.emptyNeg_closed)) = vacuum M)
    (core : ∀ i, endMap base point (((c.cores i).map DiskCut.ordinary).sum.2) =
      (c.sheets false).core i)
    (slot : ∀ e, endMap base point (((c.slots e).map DiskCut.ordinary).sum.2) =
      (c.sheets false).slot e)
    (z : IntegralSheetData)
    (read : (z.face.Hom z.pt z.pt).H → FaceEnd S)
    (read_id : read (z.face.cohomologyCategory.id z.pt) =
      S.eval.face.C.cohomologyCategory.id S.eval.face.vacObj)
    (read_comp : ∀ x y, read (z.face.cohomologyCategory.compL z.pt z.pt z.pt x y) =
      S.eval.face.C.cohomologyCategory.compL _ _ _ (read x) (read y))
    (core_read : ∀ i, read (z.core i) = c.faceCore i)
    (slot_read : ∀ e, read (z.slot e) = c.faceSlot e)
    (e : (k ⊗[ℚ] RationalPageGroup (z.page.obj z.pt).H) ≃ₗ[k]
      (S.eval.capNeg.obj S.eval.face.vacObj).H)
    (action : ∀ a, e (1 ⊗ₜ[ℚ] toRationalPage
      ((z.page.act z.pt z.pt).mapH₂ a z.empty)) = onEmpty (read a)) :
    IntegralPage (r.horizontalPage attach coreAttachment slotAttachment
      base point pageMap empty core slot).cut :=
  IntegralPage.ofSheetScalarExtension
    (r.horizontalPage attach coreAttachment slotAttachment
      base point pageMap empty core slot)
    z read read_id read_comp core_read slot_read e action

/-- **Cross-leaf Bank-to-GeometricModules constructor**: builds the full `GeometricModules`
record (Leaf 7) directly from a `BankSheetReading` (Leaf 8), ordinary polygon placement,
framed cap collar (Leaf 4), and cap pasting (Leaf 5). -/
def geometricModulesOfBankReading {D : PolygonSectorData S}
    (cuts : SheetCuts D.toPolygonData)
    {seam : K.cutY.Seam} {collar : seam.ProductCollar}
    {B : MarkedBanks k S.eval.thom collar}
    (r : BankSheetReading cuts B)
    (attach : (Fin 11 → ℤ × ℤ) → ZerothHomotopy (Circle × Displacement K.cutY) →
      (S.eval.capNeg.obj S.eval.face.vacObj).H)
    (coreAttachment : r.onPage true = attach (banks cores) (.mk (1, liftReading K.cutY cores)))
    (slotAttachment : r.onPage false =
      attach (banks negCollars) (.mk (-1, liftReading K.cutY negCollars)))
    (base : DGFunctor S.eval.face.C D.Rf) (point : base.obj S.eval.face.vacObj = D.ptf)
    (pageMap : S.eval.capNeg.Hom (base.restrictLeft D.Kf))
    (emptyPage : atPoint (fun b => (D.Kf.obj b).H) point ((pageMap.app _).mapH
      ((S.eval.capNeg.obj _).cls S.eval.emptyNeg S.eval.emptyNeg_closed)) =
        vacuum D.toPolygonData)
    (core : ∀ i, endMap base point (((cuts.cores i).map DiskCut.ordinary).sum.2) =
      (cuts.sheets false).core i)
    (slot : ∀ e, endMap base point (((cuts.slots e).map DiskCut.ordinary).sum.2) =
      (cuts.sheets false).slot e)
    (ordinary : PolygonPlacement (cuts.sheets false))
    (volume_eq : D.volumeClass D.ptf =
      mulAt (M := D.toPolygonData) ordinary.inverse (cuts.sheets false).num)
    (capCollar : CapSlide.Collar03 K)
    (pasting : CapPasting (s := cuts.sheets true) capCollar)
    (caps : FinalCapMaps D.toPolygonData)
    (emptyCap : capImage (cuts.sheets true) caps.right (S.polygonCap.cls 0) =
      D.toPolygonData.scal 1) :
    GeometricModules D where
  cylinders := {
    cuts := cuts
    ordinary := ordinary
    page := r.horizontalPage attach coreAttachment slotAttachment
      base point pageMap emptyPage core slot
    volume_eq := volume_eq
  }
  collar := capCollar
  pasting := pasting
  caps := caps
  empty := emptyCap

/-- On any `GeometricModules D`, iterating `A.polygon.polygonPair` `j` times on
`D.toPolygonData.scal a` multiplies the scalar by `D.toPolygonData.t 0 ^ j`. -/
theorem geometricModules_polygonPair_iter {D : PolygonSectorData S}
    (A : GeometricModules D) (a : D.toPolygonData.Af) (j : ℕ) :
    (A.polygon.polygonPair ^ j) (D.toPolygonData.scal a) =
      D.toPolygonData.scal (D.toPolygonData.t 0 ^ j * a) := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih a]
    have hstep : A.polygon.polygonPair (D.toPolygonData.scal (D.toPolygonData.t 0 ^ j * a)) =
        D.toPolygonData.scal (D.toPolygonData.t 0 * (D.toPolygonData.t 0 ^ j * a)) :=
      A.polygon.scalar_pair (D.toPolygonData.t 0 ^ j * a)
    exact hstep.trans (congrArg D.toPolygonData.scal (by ring))

/-- On any `GeometricModules D`, the localized cap map `A.loc` intertwines `j` iterations
of `S.polygonCap.pair` with `j` iterations of `A.polygon.polygonPair`. -/
theorem geometricModules_loc_cap_pow {D : PolygonSectorData S}
    (A : GeometricModules D) (j : ℕ) :
    A.loc.mapH (S.capToN.mapH (S.polygonCap.cls j)) =
      D.toPolygonData.scal (D.toPolygonData.t 0 ^ j) := by
  rw [A.loc_image]
  exact cap_powers A.cylinders.placement A.caps.right A.pasting.move A.empty j

/-- `A.finalComparison P` agrees with `A.cap_powers` via `final_cap_powers` from Leaf 3
(X 8162–8173). -/
theorem geometricModules_finalComparison_cap_powers {D : PolygonSectorData S}
    (A : GeometricModules D) (P : PageEstimateData A.polygon) (j : ℕ) :
    A.polygon.fin.mapH (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (barPair A.polygon.Nf A.polygon.Kf A.polygon.ptf).mapH₂
        (A.polygon.toPolygonData.scal (A.polygon.toPolygonData.t 0 ^ j))
        (vacuum A.polygon.toPolygonData) :=
  final_cap_powers (A.finalComparison P) A.cylinders.placement A.pasting.move j

/-- Every `IntegralPage c` admits good reduction modulo every prime strictly larger than
its clearing denominator, and automatic equality in every characteristic-zero module
(X 8121–8125). -/
theorem integralPage_good_reduction_primes {s : Sheets M} {c : PageCylinderCut s}
    (z : IntegralPage c) :
    ∃ d : ℕ, 0 < d ∧
      d • (z.value true - z.value false) = 0 ∧
      (∀ (p : ℕ) [Fact p.Prime], d < p → ∀ {W : Type} [AddCommGroup W] [Module (ZMod p) W]
        (f : (z.page.obj z.pt).H →+ W), f (z.value true) = f (z.value false)) ∧
      (∀ {F W : Type} [Field F] [CharZero F] [AddCommGroup W] [Module F W]
        (f : (z.page.obj z.pt).H →+ W), f (z.value true) = f (z.value false)) := by
  obtain ⟨cp⟩ := z.good_reduction
  refine ⟨cp.denominator, cp.positive, cp.kills,
    fun p _ hgt _ _ _ f => clearedPair_reduce_of_gt cp p hgt f,
    fun {F W} _ _ _ _ f => clearedPair_specialize_charZero (F := F) cp f⟩

end DetectionModulesAndBankReading

/-- Bundled horizontal disk cuts, collar-side sheet evaluations, integral
good reduction, and geometric detection modules. -/
structure SeamDetectionIntegralPackage {k : Type} [Field k] [CharZero k]
    {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (D : PolygonSectorData S) where
  /-- Assembled geometric detection modules (cuts, collar, pasting, final cap maps). -/
  modules : GeometricModules D
  /-- Integral page marking for the horizontal page cut, supplying good reduction. -/
  integral : IntegralPage modules.cylinders.page.cut

namespace SeamDetectionIntegralPackage

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {D : PolygonSectorData S} (P : SeamDetectionIntegralPackage D)

/-- Extracted `SeamVolumeFramedCapPackage` (Pillar 1) from Pillar 2 data. -/
def toFramedCapPackage : SeamVolumeFramedCapPackage D.toPolygonData where
  sheets := P.modules.sheets
  placement := P.modules.cylinders.placement
  collar := P.modules.collar
  rightMap := P.modules.caps.right
  leftMap := P.modules.caps.left
  capMove := P.modules.pasting.move
  emptyCap := P.modules.empty
  emptyPage := P.modules.page_empty

/-- Simultaneous summary of Pillar 2: volume sign on both modules, negative sector
vanishing, cycle primitive for the page vacuum, good reduction of the integral classes,
and cap-power sewing across Leaves 5–8. -/
theorem summary (a : D.toPolygonData.Af) (j : ℕ) :
    rightAct (M := D.toPolygonData) (D.toPolygonData.scal a) (D.volumeClass D.ptf) =
      D.toPolygonData.scal a ∧
    leftAct (M := D.toPolygonData) (D.volumeClass D.ptf) (vacuum D.toPolygonData) =
      vacuum D.toPolygonData ∧
    ((D.sectors.toRight false).app D.ptf).mapH (D.toPolygonData.scal a) = 0 ∧
    ((D.sectors.toLeft false).app D.ptf).mapH (vacuum D.toPolygonData) = 0 ∧
    Nonempty (ClearedPair (P.integral.value true) (P.integral.value false)) ∧
    D.fin.mapH (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (barPair D.Nf D.Kf D.ptf).mapH₂ (D.toPolygonData.scal (D.toPolygonData.t 0 ^ j))
        (vacuum D.toPolygonData) :=
  ⟨(P.modules.cylinders.sign a).1,
    (P.modules.cylinders.sign a).2,
    (P.modules.cylinders.negative a).1,
    (P.modules.cylinders.negative a).2,
    P.integral.good_reduction,
    P.modules.cap_powers j⟩

end SeamDetectionIntegralPackage

end SeamDetectionIntegral

/-!
## Section 3: Rounded disks, signed cocenter saddles, marked dot coefficients & weight-one readings
-/

section RoundedDotCocenter

open CategoryTheory Limits DerivedCategory Pretriangulated TauCeti
open ExoticS4 ExoticS4.Strict ExoticS4.Annular ExoticS4.MarkedMeridionalCut
open scoped TensorProduct

section RoundedMoviesAndAdjointSplitting

/-- Existence formulation of `RoundedMovies.read_exterior`: for every movie `m`, there
exists a representing cocycle `x` of the split label state whose signed cylinder action
unbends to `M.disk m` (F 1294–1302, X 4454–4459). -/
theorem roundedMovies_exists_cycle_read {k : Type} [Field k] {G : DerivedGluingTheory k}
    {n : ℕ} {a b : Matching n} (M : RoundedMovies G a b)
    (reads : M.Reads (G.marking.evaluator.bend a b).toLinearMap) (m : M.Movie) :
    let D := G.marking.evaluator.signed
    let c := G.marking.evaluator.exterior (M.ball m).geometry
    ∃ (x : (D.linkComplex (G.marking.evaluator.inputs (M.ball m).link)).V)
      (hx : (D.linkComplex (G.marking.evaluator.inputs (M.ball m).link)).d x = 0),
      (G.marking.evaluator.bend a b).symm
        ((D.linkComplex _).cls ((G.marking.cylinderAction c).f x)
          ((G.marking.cylinderAction c).map_closed hx)) = M.disk m := by
  intro D c
  obtain ⟨x, hx, hcls⟩ := GComplex.exists_cls (G.marking.evaluator.states (M.ball m).link
    (⨂ₜ[k] i, G.marking.label _ ((M.ball m).label i)))
  exact ⟨x, hx, M.read_exterior reads m x hx hcls⟩

/-- In `adjoint_of_marked_dot`, the scalar summand of `split.inv ≫ dot` vanishes
(X 4721–4737). -/
theorem adjoint_of_marked_dot_inl_zero {A : Type*} [Category* A] [Abelian A]
    {unit adj power coeff : A} (split : power ≅ unit ⊞ adj)
    (empty : Subsingleton (unit ⟶ coeff)) (dot : power ⟶ coeff) :
    biprod.inl ≫ split.inv ≫ dot = 0 :=
  empty.elim _ 0

/-- In `adjoint_of_marked_dot`, the constructed adjoint inclusion is nonzero
(X 4721–4737). -/
theorem adjoint_of_marked_dot_ne_zero {A : Type*} [Category* A] [Abelian A]
    {unit adj power coeff : A} [Simple adj] (split : power ≅ unit ⊞ adj)
    (empty : Subsingleton (unit ⟶ coeff)) (dot : power ⟶ coeff) (hd : dot ≠ 0) :
    biprod.inr ≫ split.inv ≫ dot ≠ 0 := by
  have h := (adjoint_of_marked_dot split empty dot hd).2
  intro hz
  exact hd (by simpa [hz] using h.symm)

/-- Uniqueness of the adjoint factorization in `adjoint_of_marked_dot`: any arrow
`inc : adj ⟶ coeff` whose projection recovers `dot` equals `biprod.inr ≫ split.inv ≫ dot`
(X 4721–4737). -/
theorem adjoint_of_marked_dot_unique {A : Type*} [Category* A] [Abelian A]
    {unit adj power coeff : A} (split : power ≅ unit ⊞ adj) (dot : power ⟶ coeff)
    {inc : adj ⟶ coeff} (hrec : split.hom ≫ biprod.snd ≫ inc = dot) :
    inc = biprod.inr ≫ split.inv ≫ dot := by
  calc
    inc = (biprod.inr (X := unit) (Y := adj) ≫ biprod.snd) ≫ inc := by simp
    _ = biprod.inr ≫ (split.inv ≫ split.hom) ≫ biprod.snd ≫ inc := by simp
    _ = biprod.inr ≫ split.inv ≫ (split.hom ≫ biprod.snd ≫ inc) := by simp
    _ = biprod.inr ≫ split.inv ≫ dot := by rw [hrec]

end RoundedMoviesAndAdjointSplitting

section TraceFunctionalsAndRoundedDot

variable {k : Type} [Field k]

/-- Length-zero evaluation of the zero family of functionals vanishes identically. -/
theorem evalLengthZero_zero {C : DGCat k} :
    Trace.evalLengthZero (C := C) (fun _ => 0) = 0 := by
  classical
  ext n
  rcases n with _ | n
  · simp [Trace.evalLengthZero]
  · simp [Trace.evalLengthZero]

/-- Length-zero evaluation is additive in the family of diagonal functionals. -/
theorem evalLengthZero_add {C : DGCat k}
    (tr₁ tr₂ : ∀ c : C.Obj, (C.Hom c c).V →ₗ[k] k)
    (z : Trace.Chains (Bimodule.diagonal C)) :
    Trace.evalLengthZero (fun c => tr₁ c + tr₂ c) z =
      Trace.evalLengthZero tr₁ z + Trace.evalLengthZero tr₂ z := by
  classical
  let lhs : Trace.Chains (Bimodule.diagonal C) →ₗ[k] k :=
    Trace.evalLengthZero (fun c => tr₁ c + tr₂ c)
  let rhs : Trace.Chains (Bimodule.diagonal C) →ₗ[k] k :=
    Trace.evalLengthZero tr₁ + Trace.evalLengthZero tr₂
  suffices h : lhs = rhs from LinearMap.congr_fun h z
  apply DirectSum.linearMap_ext
  intro n
  rcases n with _ | n
  · apply DirectSum.linearMap_ext
    intro c
    ext x
    simp [lhs, rhs, Trace.evalLengthZero]
  · ext x
    simp [lhs, rhs, Trace.evalLengthZero]

/-- Length-zero evaluation commutes with scalar multiplication of functionals. -/
theorem evalLengthZero_smul {C : DGCat k} (α : k)
    (tr : ∀ c : C.Obj, (C.Hom c c).V →ₗ[k] k)
    (z : Trace.Chains (Bimodule.diagonal C)) :
    Trace.evalLengthZero (fun c => α • tr c) z = α • Trace.evalLengthZero tr z := by
  classical
  let lhs : Trace.Chains (Bimodule.diagonal C) →ₗ[k] k :=
    Trace.evalLengthZero (fun c => α • tr c)
  let rhs : Trace.Chains (Bimodule.diagonal C) →ₗ[k] k :=
    α • Trace.evalLengthZero tr
  suffices h : lhs = rhs from LinearMap.congr_fun h z
  apply DirectSum.linearMap_ext
  intro n
  rcases n with _ | n
  · apply DirectSum.linearMap_ext
    intro c
    ext x
    simp [lhs, rhs, Trace.evalLengthZero]
  · ext x
    simp [lhs, rhs, Trace.evalLengthZero]

/-- Every descended graded trace functional identifies the two orders of any
degree-`(0, 1)` saddle pair `(f, g)` (X 4454–4459, 4731–4734). -/
theorem descendTraceFunctional_cyclic_pair {C : DGCat k}
    (tr : ∀ c : C.Obj, (C.Hom c c).V →ₗ[k] k)
    (tr_d : ∀ c x, tr c ((C.Hom c c).d x) = 0)
    (tr_comm : ∀ a b {h₁ q₁ h₂ q₂ : ℤ} {f : (C.Hom b a).V} {x : (C.Hom a b).V},
      f ∈ (C.Hom b a).deg h₁ q₁ → x ∈ (C.Hom a b).deg h₂ q₂ →
        tr a (C.compL a b a f x) = (Int.negOnePow (h₁ * h₂) : ℤ) • tr b (C.compL b a b x f))
    {a b : C.Obj} (f : Trace.DiskArrow (C := C) a b 1) (g : Trace.DiskArrow b a 1) :
    Trace.descendTraceFunctional tr tr_d tr_comm
        ((Trace.insertZeroHom (Bimodule.diagonal C) a).mapH
          ((C.Hom a a).cls (g.comp f).val (g.comp f).closed)) =
      Trace.descendTraceFunctional tr tr_d tr_comm
        ((Trace.insertZeroHom (Bimodule.diagonal C) b).mapH
          ((C.Hom b b).cls (f.comp g).val (f.comp g).closed)) := by
  rw [Trace.descendTraceFunctional_insertZero, Trace.descendTraceFunctional_insertZero]
  have hc := tr_comm a b g.deg f.deg
  simp only [Int.mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
  exact hc

/-- Pulling back a graded trace functional along a `DGFunctor F : C → D` yields a graded
trace functional on `C` (X 4454–4464, 4731–4734). -/
def pullbackTraceFunctional {C D : DGCat k} (F : DGCat.DGFunctor C D)
    (tr : ∀ d : D.Obj, (D.Hom d d).V →ₗ[k] k)
    (tr_d : ∀ d x, tr d ((D.Hom d d).d x) = 0)
    (tr_comm : ∀ a b {h₁ q₁ h₂ q₂ : ℤ} {f : (D.Hom b a).V} {x : (D.Hom a b).V},
      f ∈ (D.Hom b a).deg h₁ q₁ → x ∈ (D.Hom a b).deg h₂ q₂ →
        tr a (D.compL a b a f x) = (Int.negOnePow (h₁ * h₂) : ℤ) • tr b (D.compL b a b x f)) :
    (Trace.complex (Bimodule.diagonal C)).H →ₗ[k] k :=
  Trace.descendTraceFunctional (fun c => (tr (F.obj c)).comp (F.map c c).f)
    (fun c x => by
      change tr (F.obj c) ((F.map c c).f ((C.Hom c c).d x)) = 0
      rw [(F.map c c).comm_apply x, tr_d])
    (fun a b {h₁ q₁ h₂ q₂ f x} hf hx => by
      have h1 : (F.map a a).f (C.compL a b a f x) =
          D.compL (F.obj a) (F.obj b) (F.obj a) ((F.map b a).f f) ((F.map a b).f x) :=
        F.map_comp a b a x f
      have h2 : (F.map b b).f (C.compL b a b x f) =
          D.compL (F.obj b) (F.obj a) (F.obj b) ((F.map a b).f x) ((F.map b a).f f) :=
        F.map_comp b a b f x
      change tr (F.obj a) ((F.map a a).f (C.compL a b a f x)) =
        (Int.negOnePow (h₁ * h₂) : ℤ) • tr (F.obj b) ((F.map b b).f (C.compL b a b x f))
      rw [h1, h2]
      exact tr_comm (F.obj a) (F.obj b) ((F.map b a).deg_le h₁ q₁ hf)
        ((F.map a b).deg_le h₂ q₂ hx))

/-- Evaluating the pulled-back trace functional on a length-zero inserted cycle computes
`tr (F.obj a) ((F.map a a).f x)`. -/
theorem pullbackTraceFunctional_insertZero {C D : DGCat k} (F : DGCat.DGFunctor C D)
    (tr : ∀ d : D.Obj, (D.Hom d d).V →ₗ[k] k)
    (tr_d : ∀ d x, tr d ((D.Hom d d).d x) = 0)
    (tr_comm : ∀ a b {h₁ q₁ h₂ q₂ : ℤ} {f : (D.Hom b a).V} {x : (D.Hom a b).V},
      f ∈ (D.Hom b a).deg h₁ q₁ → x ∈ (D.Hom a b).deg h₂ q₂ →
        tr a (D.compL a b a f x) = (Int.negOnePow (h₁ * h₂) : ℤ) • tr b (D.compL b a b x f))
    (a : C.Obj) (x : (C.Hom a a).V) (hx : (C.Hom a a).d x = 0) :
    pullbackTraceFunctional F tr tr_d tr_comm
        ((Trace.insertZeroHom (Bimodule.diagonal C) a).mapH ((C.Hom a a).cls x hx)) =
      tr (F.obj a) ((F.map a a).f x) :=
  Trace.descendTraceFunctional_insertZero _ _ _ a x hx

/-- The balanced two-strand cut index has one matching pair and zero core winding. -/
theorem balancedTwoCut_spec :
    balancedTwoCut.pairs = 1 ∧ coreWinding [true, false] = 0 ∧ coreWinding [] = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The canonical one-arc dot class lies in `Hdeg 0 2` and is nonzero. -/
theorem oneArcDot_spec (G : DerivedGluingTheory k) :
    (oneArcDot G).val ∈
      ((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc) (G.gl2.web Matching.oneArc)).Hdeg 0 2 ∧
    (oneArcDot G).val ≠ 0 :=
  ⟨(oneArcDot G).property, oneArcDot_ne_zero G⟩

/-- The signed and ordinary evaluations of `p.roundedDotCut` agree and both lie in
`Hdeg 0 2` of the balanced two-strand annular Hom (X 4731–4734). -/
theorem roundedDotCut_signed_spec (p : AnnularComparisonPlacement k) :
    p.roundedDotCut.signed = p.roundedDotCut.ordinary ∧
    p.roundedDotCut.signed ∈
      (p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).Hdeg 0 2 :=
  ⟨p.roundedDotCut.signed_eq_ordinary,
    p.roundedDotCut.signed_eq_ordinary.symm ▸ p.roundedDotCut_mem_Hdeg⟩

/-- Placing any class already in `Hdeg 0 2` via `placeRoundedDot` is recovered exactly
by `twoStrandArrowEquiv` (X 4731–4734). -/
theorem twoStrandArrowEquiv_placeRoundedDot_of_mem (p : AnnularComparisonPlacement k)
    (V : p.defect.coordinates.Rep) (finite : Module.Finite k V)
    (real : p.defect.L.obj (p.defect.coordinates.finiteSingle V finite 2) ≅
      p.base.Ann.bidegShiftedRepresentable (p.base.core [true, false]) 0 (-2))
    {u : (p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).H}
    (hu : u ∈ (p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).Hdeg 0 2) :
    (p.twoStrandArrowEquiv V finite real (p.placeRoundedDot V finite real u)).val = u := by
  simp only [AnnularComparisonPlacement.placeRoundedDot, Equiv.apply_symm_apply]
  obtain ⟨y, dy, hy, hcy⟩ := (p.base.Ann.Hom _ _).exists_cls_of_mem_Hdeg hu
  rw [← hcy, GComplex.HProj_cls]
  exact (p.base.Ann.Hom _ _).cls_congr _ _ ((p.base.Ann.Hom _ _).proj_of_mem (0, 2) hy)

/-- Placing the signed rounded dot cut equals placing the ordinary rounded dot cut, and
`twoStrandArrowEquiv` recovers its closed excision image directly. -/
theorem placeRoundedDot_roundedDotCut_signed (p : AnnularComparisonPlacement k)
    (V : p.defect.coordinates.Rep) (finite : Module.Finite k V)
    (real : p.defect.L.obj (p.defect.coordinates.finiteSingle V finite 2) ≅
      p.base.Ann.bidegShiftedRepresentable (p.base.core [true, false]) 0 (-2)) :
    p.placeRoundedDot V finite real p.roundedDotCut.signed =
      p.placeRoundedDot V finite real p.roundedDotCut.ordinary ∧
    (p.twoStrandArrowEquiv V finite real
      (p.placeRoundedDot V finite real p.roundedDotCut.signed)).val =
        (p.excision.glue balancedTwoCut).mapH
          ((Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
            (p.disk.gl2.web Matching.oneArc)).mapH (oneArcDot p.disk).val) := by
  refine ⟨congrArg _ p.roundedDotCut.signed_eq_ordinary, ?_⟩
  rw [p.roundedDotCut.signed_eq_ordinary,
    twoStrandArrowEquiv_placeRoundedDot_of_mem p V finite real p.roundedDotCut_mem_Hdeg,
    p.roundedDotCut_ordinary]

end TraceFunctionalsAndRoundedDot

section MarkedDotAndWeightOne

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
  {M : DerivedCategory D.coordinates.Rep} [M.IsGE 2] (j : D.defect ⟶ M)
  (V : D.coordinates.Rep) (finite : Module.Finite k V)

/-- Every arrow in the range of `D.unitComparison` has zero `markedCoefficient`
(X 4731–4745). -/
theorem markedCoefficient_unitComparison_zero
    {boundary : M ⟶ D.coordinates.unit⟦(1 : ℤ)⟧}
    (triangle : Triangle.mk D.defectUnit j boundary ∈ distTriang _)
    (g : (D.coordinates.finiteSingle V finite 2).obj ⟶ D.coordinates.unit) :
    D.markedCoefficient j V finite (D.unitComparison _ g) = 0 :=
  (D.markedCoefficient_zero_iff j V finite triangle _).mpr ⟨g, rfl⟩

/-- Nonvanishing of `markedCoefficient` is equivalent to lying outside the image of
classical unit maps (X 4731–4745). -/
theorem markedCoefficient_ne_zero_iff
    {boundary : M ⟶ D.coordinates.unit⟦(1 : ℤ)⟧}
    (triangle : Triangle.mk D.defectUnit j boundary ∈ distTriang _)
    (f : D.L.obj (D.coordinates.finiteSingle V finite 2) ⟶ C.derivedRepresentable one) :
    D.markedCoefficient j V finite f ≠ 0 ↔
      f ∉ Set.range (D.unitComparison (D.coordinates.finiteSingle V finite 2)) :=
  not_iff_not.mpr (D.markedCoefficient_zero_iff j V finite triangle f)

/-- Evaluating `markedWeightOne` on a rotation-weight-one vector agrees with the
underlying `markedCoefficient` arrow (X 4738–4745). -/
theorem markedWeightOne_apply
    (f : D.L.obj (D.coordinates.finiteSingle V finite 2) ⟶ C.derivedRepresentable one)
    (x : D.coordinates.weightOne V) :
    (D.markedWeightOne j V finite f x).val = (D.markedCoefficient j V finite f).toLinearMap x.val :=
  rfl

/-- If `markedCoefficient` vanishes on `f`, then the restricted weight-one linear map
`markedWeightOne` vanishes as well (X 4738–4745). -/
theorem markedWeightOne_eq_zero_of_unitComparison
    {boundary : M ⟶ D.coordinates.unit⟦(1 : ℤ)⟧}
    (triangle : Triangle.mk D.defectUnit j boundary ∈ distTriang _)
    (g : (D.coordinates.finiteSingle V finite 2).obj ⟶ D.coordinates.unit) :
    D.markedWeightOne j V finite (D.unitComparison _ g) = 0 := by
  ext x
  rw [markedWeightOne_apply, markedCoefficient_unitComparison_zero D j V finite triangle g]
  rfl

/-- Composing two equivariant morphisms preserves membership in `GradedArcCoordinates.weightOne`. -/
theorem gradedArcCoordinates_map_weightOne_comp {B : GradedArcCoordinates k}
    {U W Z : B.Rep} (f : U ⟶ W) (g : W ⟶ Z) (x : B.weightOne U) :
    (f ≫ g) x.val ∈ B.weightOne Z :=
  GradedArcCoordinates.map_weightOne g ⟨f x.val, GradedArcCoordinates.map_weightOne f x⟩

/-- **Enhanced rounded-dot adjoint theorem**: under the hypotheses of `mono_of_roundedDot`,
simultaneously yields monicity, nonvanishing, uniqueness of the adjoint factorization,
and nonvanishing of the placed dot's `markedCoefficient` outside classical unit maps
(X 4454–4464, 4721–4745). -/
theorem mono_of_roundedDot_full (p : AnnularComparisonPlacement k)
    {M : DerivedCategory p.defect.coordinates.Rep} [M.IsGE 2]
    {j : p.defect.defect ⟶ M} {boundary : M ⟶ p.defect.coordinates.unit⟦(1 : ℤ)⟧}
    (triangle : Triangle.mk p.defect.defectUnit j boundary ∈ distTriang _)
    (V : p.defect.coordinates.Rep) (finite : Module.Finite k V)
    {scalar adj : p.defect.coordinates.Rep} [Simple adj] (split : V ≅ scalar ⊞ adj)
    (empty : Subsingleton (scalar ⟶ (homologyFunctor _ 2).obj M))
    (real : p.defect.L.obj (p.defect.coordinates.finiteSingle V finite 2) ≅
      p.base.Ann.bidegShiftedRepresentable (p.base.core [true, false]) 0 (-2))
    (classical_zero : ∀ g : (p.defect.coordinates.finiteSingle V finite 2).obj ⟶
      p.defect.coordinates.unit,
      p.defect.unitComparison (p.defect.coordinates.finiteSingle V finite 2) g =
        (p.twoStrandArrowEquiv V finite real).symm 0)
    (readTrace : (Trace.complex (Bimodule.diagonal (p.disk.gl2.disk 1))).H →ₗ[k] k)
    (detectsDot : readTrace
      ((Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
        (p.disk.gl2.web Matching.oneArc)).mapH (oneArcDot p.disk).val) ≠ 0) :
    let f := p.placeRoundedDot V finite real p.roundedDotCut.signed
    let dot := p.defect.markedCoefficient j V finite f
    let inc := biprod.inr ≫ split.inv ≫ dot
    Mono inc ∧
    split.hom ≫ biprod.snd ≫ inc = dot ∧
    dot ≠ 0 ∧
    inc ≠ 0 ∧
    f ∉ Set.range (p.defect.unitComparison (p.defect.coordinates.finiteSingle V finite 2)) ∧
    (∀ inc' : adj ⟶ (homologyFunctor _ 2).obj M,
      split.hom ≫ biprod.snd ≫ inc' = dot → inc' = inc) := by
  intro f dot inc
  have hmain := p.mono_of_roundedDot triangle V finite split empty real classical_zero
    readTrace detectsDot
  have hnotrange : f ∉ Set.range
      (p.defect.unitComparison (p.defect.coordinates.finiteSingle V finite 2)) := by
    rintro ⟨g, hg⟩
    have hzero : (p.twoStrandArrowEquiv V finite real f).val = 0 := by
      rw [← hg, classical_zero g, Equiv.apply_symm_apply]
      rfl
    have hval := (placeRoundedDot_roundedDotCut_signed p V finite real).2
    have hglue : (p.excision.glue balancedTwoCut).mapH
        ((Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
          (p.disk.gl2.web Matching.oneArc)).mapH (oneArcDot p.disk).val) = 0 :=
      hval.symm.trans hzero
    have hinj := (p.excision.glue_quasiIso balancedTwoCut).1
    have htr0 : (Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
        (p.disk.gl2.web Matching.oneArc)).mapH (oneArcDot p.disk).val = 0 :=
      hinj (hglue.trans (map_zero _).symm)
    exact detectsDot (by rw [htr0, map_zero])
  have hdot : dot ≠ 0 :=
    (markedCoefficient_ne_zero_iff p.defect j V finite triangle f).mpr hnotrange
  have hinc : inc ≠ 0 := adjoint_of_marked_dot_ne_zero split empty dot hdot
  exact ⟨hmain.1, hmain.2, hdot, hinc, hnotrange,
    fun inc' hrec => adjoint_of_marked_dot_unique split dot hrec⟩

end MarkedDotAndWeightOne

/-- **Pillar 3 Package**: unified rounded disk movies, signed cocenter saddles,
marked dot coefficients, and weight-one adjoint inclusion (Leaves 9–12). -/
structure RoundedDotCocenterPackage.{u, v} (k : Type) [Field k] where
  /-- Annular comparison placement carrying the marked disk and excision. -/
  placement : AnnularComparisonPlacement.{u, v} k
  /-- Target cofiber object in `DerivedCategory placement.defect.coordinates.Rep`. -/
  cofiber : DerivedCategory placement.defect.coordinates.Rep
  cofiber_isGE : cofiber.IsGE 2
  /-- Unit cofiber projection morphism. -/
  proj : placement.defect.defect ⟶ cofiber
  /-- Connecting morphism completing the distinguished unit triangle. -/
  boundary : cofiber ⟶ placement.defect.coordinates.unit⟦(1 : ℤ)⟧
  triangle : Triangle.mk placement.defect.defectUnit proj boundary ∈ distTriang _
  /-- Finite-dimensional two-strand test representation. -/
  testRep : placement.defect.coordinates.Rep
  testRep_finite : Module.Finite k testRep
  /-- Scalar summand of the two-strand test. -/
  scalar : placement.defect.coordinates.Rep
  /-- Simple adjoint summand of the two-strand test. -/
  adj : placement.defect.coordinates.Rep
  adj_simple : Simple adj
  /-- Direct-sum splitting `testRep ≅ scalar ⊞ adj`. -/
  split : testRep ≅ scalar ⊞ adj
  /-- Vanishing of maps from the scalar summand into `H²(cofiber)`. -/
  emptyScalar : Subsingleton (scalar ⟶ (homologyFunctor _ 2).obj cofiber)
  /-- Realization of the degree-2 test as the shifted balanced two-strand core. -/
  real :
    placement.defect.L.obj (placement.defect.coordinates.finiteSingle testRep testRep_finite 2) ≅
      placement.base.Ann.bidegShiftedRepresentable (placement.base.core [true, false]) 0 (-2)
  /-- Classical unit maps vanish on the realized two-strand test. -/
  classical_zero : ∀ g :
    (placement.defect.coordinates.finiteSingle testRep testRep_finite 2).obj ⟶
      placement.defect.coordinates.unit,
    placement.defect.unitComparison
      (placement.defect.coordinates.finiteSingle testRep testRep_finite 2) g =
      (placement.twoStrandArrowEquiv testRep testRep_finite real).symm 0
  /-- Trace functional on the one-arc Hochschild cocenter detecting `oneArcDot`. -/
  readTrace : (Trace.complex (Bimodule.diagonal (placement.disk.gl2.disk 1))).H →ₗ[k] k
  detectsDot : readTrace
    ((Trace.insertZeroHom (Bimodule.diagonal (placement.disk.gl2.disk 1))
      (placement.disk.gl2.web Matching.oneArc)).mapH (oneArcDot placement.disk).val) ≠ 0

namespace RoundedDotCocenterPackage

variable {k : Type} [Field k] (P : RoundedDotCocenterPackage.{u, v} k)

/-- Placed signed rounded dot arrow on the realized two-strand test. -/
def dotArrow :
    P.placement.defect.L.obj
        (P.placement.defect.coordinates.finiteSingle P.testRep P.testRep_finite 2) ⟶
      P.placement.base.Ann.derivedRepresentable (P.placement.base.core []) :=
  P.placement.placeRoundedDot P.testRep P.testRep_finite P.real P.placement.roundedDotCut.signed

/-- The extracted marked coefficient morphism `testRep ⟶ H²(cofiber)`. -/
def dotCoefficient : P.testRep ⟶ (homologyFunctor _ 2).obj P.cofiber :=
  letI := P.cofiber_isGE
  P.placement.defect.markedCoefficient P.proj P.testRep P.testRep_finite P.dotArrow

/-- The constructed adjoint inclusion `adj ⟶ H²(cofiber)`. -/
def adjointInclusion : P.adj ⟶ (homologyFunctor _ 2).obj P.cofiber :=
  biprod.inr ≫ P.split.inv ≫ P.dotCoefficient

/-- Simultaneous summary of Pillar 3: monic nonzero unique adjoint inclusion,
nonvanishing marked coefficient outside classical unit maps, and agreement of
signed and ordinary rounded dot cuts across Leaves 9–12. -/
theorem summary :
    Mono P.adjointInclusion ∧
    P.split.hom ≫ biprod.snd ≫ P.adjointInclusion = P.dotCoefficient ∧
    P.dotCoefficient ≠ 0 ∧
    P.adjointInclusion ≠ 0 ∧
    P.placement.roundedDotCut.signed = P.placement.roundedDotCut.ordinary := by
  let _ := P.cofiber_isGE
  let _ := P.adj_simple
  have h := mono_of_roundedDot_full P.placement P.triangle P.testRep P.testRep_finite
    P.split P.emptyScalar P.real P.classical_zero P.readTrace P.detectsDot
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, P.placement.roundedDotCut.signed_eq_ordinary⟩

end RoundedDotCocenterPackage

end RoundedDotCocenter

/-!
## Section 4: Matching functor generators, top-dot criterion & adjoint exhaustion
-/

section MatchingGeneratorsExhaustion

open CategoryTheory Equiv TauCeti Gl2 Gl2.Annular ExoticS4 ExoticS4.Annular ExoticS4.Strict

section GeneratorCalculus

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Pigments R} (hT : Transcendental k pig.teeVal)
  {m : ℕ} {r : Matching m} {J : DGCat k}

/-- Object action of `M.toDGFunctor` equals `M.obj`. -/
theorem matchingGenerators_toDGFunctor_obj (M : MatchingGenerators hT r J) :
    M.toDGFunctor.obj = M.obj := rfl

/-- On every single-sheet dot `Arc₀.dot₀ (A a) p`, `M.toDGFunctor` evaluates to `M.dot a p`
(X 3982–3996, 4454–4464). -/
theorem matchingGenerators_toDGFunctor_dot (M : MatchingGenerators hT r J)
    (a : Matching m) (p : Matching.Evens m) :
    (M.toDGFunctor.map a a).f (Arc₀.dot₀ (Matching.toArc pig k r a) p) = M.dot a p := by
  have h := M.mapHom_comp_dot₀ a a (Arc₀.dotted₀ hT (Matching.toArc pig k r a)
    (Matching.toArc pig k r a) ∅) p
  rw [M.mapHom_dotted₀, M.basisImage_empty, M.undot_self, J.compL_id,
    dotted_empty_id hT, Category.id_comp] at h
  exact h

/-- On every undotted generator `dotted₀ a b ∅`, `M.toDGFunctor` evaluates to `M.undot a b`. -/
theorem matchingGenerators_toDGFunctor_undot (M : MatchingGenerators hT r J)
    (a b : Matching m) :
    (M.toDGFunctor.map a b).f (Arc₀.dotted₀ hT (Matching.toArc pig k r a)
      (Matching.toArc pig k r b) ∅) = M.undot a b :=
  (M.mapHom_dotted₀ a b ∅).trans (M.basisImage_empty a b)

/-- Round-trip identity `ofDGFunctor M.toDGFunctor`: recovers `obj`, `dot`, and `undot`
exactly (X 3982–3996). -/
theorem matchingGenerators_roundtrip_fields (M : MatchingGenerators hT r J) :
    (MatchingGenerators.ofDGFunctor M.toDGFunctor).obj = M.obj ∧
    (∀ a p, (MatchingGenerators.ofDGFunctor M.toDGFunctor).dot a p = M.dot a p) ∧
    (∀ a b, (MatchingGenerators.ofDGFunctor M.toDGFunctor).undot a b = M.undot a b) :=
  ⟨rfl, fun a p => matchingGenerators_toDGFunctor_dot hT M a p,
    fun a b => matchingGenerators_toDGFunctor_undot hT M a b⟩

/-- Round-trip identity `(ofDGFunctor F).toDGFunctor`: recovers the chain map `(F.map a b).f`
on every morphism of `matchingDisk hT r` (X 3982–3996). -/
theorem matchingGenerators_ofDGFunctor_roundtrip_map
    (F : DGCat.DGFunctor (matchingDisk hT r) J) (a b : Matching m) :
    ((MatchingGenerators.ofDGFunctor F).toDGFunctor.map a b).f = (F.map a b).f := by
  classical
  let A := Matching.toArc pig k r
  refine (Arc₀.dotted₀Basis hT (A a) (A b)).ext fun S => ?_
  simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply]
  change ((MatchingGenerators.ofDGFunctor F).mapHom a b).f
      (Arc₀.dotted₀ hT (A a) (A b) S) = (F.map a b).f (Arc₀.dotted₀ hT (A a) (A b) S)
  rw [MatchingGenerators.mapHom_dotted₀]
  induction S using Finset.induction_on with
  | empty => rfl
  | insert C S hC ih =>
    have hdot : Arc₀.dotted₀ hT (A a) (A b) (insert C S) =
        Arc₀.dotted₀ hT (A a) (A b) S ≫ Arc₀.dot₀ (A b) C.out := by
      rw [Arc₀.dotted₀_comp_dot₀, Quotient.out_eq, ite_eq_right hC]
    have hc : (F.map a b).f (Arc₀.dotted₀ hT (A a) (A b) S ≫ Arc₀.dot₀ (A b) C.out) =
        J.compL _ _ _ ((F.map b b).f (Arc₀.dot₀ (A b) C.out))
          ((F.map a b).f (Arc₀.dotted₀ hT (A a) (A b) S)) :=
      F.map_comp a b b (Arc₀.dotted₀ hT (A a) (A b) S) (Arc₀.dot₀ (A b) C.out)
    rw [MatchingGenerators.basisImage, MatchingGenerators.applyDots_insert _ hC, hdot, hc]
    exact congrArg (J.compL _ _ _ ((F.map b b).f (Arc₀.dot₀ (A b) C.out))) ih

/-- Multiplying the top dot on `a` by any single-sheet dot `M.dot a p` vanishes identically
(X 4454–4464). -/
theorem matchingGenerators_comp_dot_topDot (M : MatchingGenerators hT r J)
    (a : Matching m) (p : Matching.Evens m) :
    J.compL _ _ _ (M.dot a p) (M.topDot a) = 0 := by
  classical
  rw [MatchingGenerators.topDot, M.comp_dot_basisImage]
  exact ite_eq_left (Finset.mem_univ _)

open Classical in
/-- The top dot `M.topDot a` has exact bidegree `(0, Arc₀.degree (A a) (A a) Finset.univ)`. -/
theorem matchingGenerators_topDot_deg (M : MatchingGenerators hT r J) (a : Matching m) :
    M.topDot a ∈ (J.Hom (M.obj a) (M.obj a)).deg 0
      (Arc₀.degree (Matching.toArc pig k r a) (Matching.toArc pig k r a) Finset.univ) :=
  M.basisImage_deg a a Finset.univ

/-- Pushforward of `MatchingGenerators` along any dg functor `G : J → J'`
(X 4454–4464). -/
def pushforwardMatchingGenerators {J' : DGCat k} (M : MatchingGenerators hT r J)
    (G : DGCat.DGFunctor J J') : MatchingGenerators hT r J' :=
  MatchingGenerators.ofDGFunctor (M.toDGFunctor.comp G)

/-- Pushing `MatchingGenerators` forward along `G` applies `G` to objects, dots, and
undotted generators. -/
theorem pushforwardMatchingGenerators_eval {J' : DGCat k} (M : MatchingGenerators hT r J)
    (G : DGCat.DGFunctor J J') :
    (∀ a, (pushforwardMatchingGenerators hT M G).obj a = G.obj (M.obj a)) ∧
    (∀ a p, (pushforwardMatchingGenerators hT M G).dot a p =
      (G.map (M.obj a) (M.obj a)).f (M.dot a p)) ∧
    (∀ a b, (pushforwardMatchingGenerators hT M G).undot a b =
      (G.map (M.obj a) (M.obj b)).f (M.undot a b)) :=
  ⟨fun _ => rfl,
    fun a p => congrArg (G.map (M.obj a) (M.obj a)).f
      (matchingGenerators_toDGFunctor_dot hT M a p),
    fun a b => congrArg (G.map (M.obj a) (M.obj b)).f
      (matchingGenerators_toDGFunctor_undot hT M a b)⟩

end GeneratorCalculus

section LowArityGenerators

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Pigments R} (hT : Transcendental k pig.teeVal)

/-- At arity `0`, the top dot of `ofZeroDisk` is the identity endomorphism `(T.disk 0).id (T.web a)`
(X 4342–4343). -/
theorem ofZeroDisk_topDot (T : Gl2DiskTheory k) (r₀ : Matching 0) (a : Matching 0) :
    (MatchingGenerators.ofZeroDisk (hT := hT) T r₀).topDot a = (T.disk 0).id (T.web a) := by
  classical
  have huniv : (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc pig k r₀ a).perm⁻¹ * (Matching.toArc pig k r₀ a).perm)))) = ∅ := by
    ext C
    simp only [Finset.notMem_empty, iff_false]
    exact Fin.elim0 C.out.val
  change (MatchingGenerators.ofZeroDisk (hT := hT) T r₀).basisImage a a Finset.univ = _
  rw [huniv, MatchingGenerators.basisImage_empty]
  exact (MatchingGenerators.ofZeroDisk (hT := hT) T r₀).undot_self a

/-- At arity `0`, the identity endomorphism class in `(T.disk 0).Hom (T.web a) (T.web a)`
is unconditionally nonzero (X 4342–4343). -/
theorem ofZeroDisk_topDot_ne_zero (T : Gl2DiskTheory k) (r₀ : Matching 0) (a : Matching 0) :
    ((T.disk 0).Hom (T.web a) (T.web a)).cls
        ((MatchingGenerators.ofZeroDisk (hT := hT) T r₀).topDot a)
        ((MatchingGenerators.ofZeroDisk (hT := hT) T r₀).topDot_closed a) ≠ 0 := by
  have hrank : Module.finrank k
      ↥(((T.disk 0).Hom (T.web a) (T.web a)).Hdeg 0 0) = 1 :=
    (T.hom_rank 0 a a 0).trans
      ((congrArg (arcRank 0 · 0) a.circleCount_self).trans (by decide))
  have := Module.nontrivial_of_finrank_eq_succ hrank
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : ↥(((T.disk 0).Hom (T.web a) (T.web a)).Hdeg 0 0))
  intro hzero
  have hid0 : (T.disk 0).cohomologyCategory.id (T.web a) = 0 := by
    have htop := ofZeroDisk_topDot hT T r₀ a
    exact (((T.disk 0).Hom (T.web a) (T.web a)).cls_congr _ _ htop.symm).trans hzero
  have hξ0 : ξ.val = 0 := by
    calc
      ξ.val = (T.disk 0).cohomologyCategory.compL (T.web a) (T.web a) (T.web a)
          ((T.disk 0).cohomologyCategory.id (T.web a)) ξ.val :=
        ((T.disk 0).cohomologyCategory.id_comp (T.web a) (T.web a) ξ.val).symm
      _ = (T.disk 0).cohomologyCategory.compL (T.web a) (T.web a) (T.web a) 0 ξ.val := by
        rw [hid0]
      _ = 0 := by simp
  exact hξ (Subtype.ext hξ0)

/-- At arity `0`, `ofZeroDisk` is unconditionally a diagonal quasi-isomorphism into
every `Gl2DiskTheory k` (X 4342–4343). -/
theorem ofZeroDisk_diagonal_quasiIso (T : Gl2DiskTheory k) (r₀ : Matching 0) (a : Matching 0) :
    ((MatchingGenerators.ofZeroDisk (hT := hT) T r₀).toDGFunctor.map a a).QuasiIso :=
  (MatchingGenerators.ofZeroDisk (hT := hT) T r₀).diagonal_quasiIso_of_topDot rfl a
    (ofZeroDisk_topDot_ne_zero hT T r₀ a)

include hT in
/-- **Unconditional arity-0 degree-two vanishing**: for any `SignedPowerExcision`, the
empty-core degree-`(0, 2)` Hom space has `finrank = 0` (hence is subsingleton) via
`ofZeroDisk` (X 4342–4343, 4454–4464). -/
theorem emptyCut_hdeg_two_subsingleton {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k}
    {irrep : ℕ × ℤ → ModuleCat k} {op : SignedCutOperations T}
    {cut : GeometricLabelCut B.core B.pure irrep}
    (E : SignedPowerExcision op cut) (r₀ : Matching 0) :
    Module.Finite k ((B.Ann.Hom (B.core []) (B.core [])).Hdeg 0 2) ∧
    Module.finrank k ((B.Ann.Hom (B.core []) (B.core [])).Hdeg 0 2) = 0 := by
  have hb := E.bound_of_matching_generators hT emptyCut r₀
    (MatchingGenerators.ofZeroDisk (hT := hT) T r₀) rfl
    (fun a => ofZeroDisk_topDot_ne_zero hT T r₀ a)
  have hzero : TauCeti.halfCount (2 * emptyCut.pairs) 2 = 0 :=
    TauCeti.halfCount_eq_zero_iff.mpr (Or.inl (by decide))
  exact ⟨hb.1, Nat.eq_zero_of_le_zero (hzero ▸ hb.2)⟩

/-- At arity `1`, the top dot of `ofOneArcDot (hT := hT) T x ...` equals `x` itself
(X 4731–4734). -/
theorem ofOneArcDot_topDot (T : Gl2DiskTheory k)
    (x : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).V)
    (hxDeg : x ∈ ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).deg 0 2)
    (hxClosed : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).d x = 0)
    (hxSq : (T.disk 1).compL _ _ _ x x = 0) :
    (MatchingGenerators.ofOneArcDot (hT := hT) T x hxDeg hxClosed hxSq).topDot Matching.oneArc =
      x := by
  classical
  let M := MatchingGenerators.ofOneArcDot (hT := hT) T x hxDeg hxClosed hxSq
  let A := Matching.toArc pig k Matching.oneArc Matching.oneArc
  let c₀ : Quotient (Perm.SameCycle.setoid (A.perm⁻¹ * A.perm)) :=
    Quotient.mk _ ⟨(0 : Fin 2), Even.zero⟩
  have huniv : (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid
      (A.perm⁻¹ * A.perm)))) = insert c₀ ∅ := by
    ext C
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.notMem_empty, or_false, true_iff]
    refine Quotient.inductionOn C fun ⟨p, hp⟩ => ?_
    have hp0 : p = (0 : Fin 2) := by
      fin_cases p
      · rfl
      · rcases hp with ⟨r, hr⟩
        change (1 : ℕ) = r + r at hr
        omega
    subst hp0
    rfl
  change M.basisImage Matching.oneArc Matching.oneArc Finset.univ = x
  rw [huniv, MatchingGenerators.basisImage,
    M.applyDots_insert (Finset.notMem_empty c₀),
    M.applyDots_empty]
  change (T.disk 1).compL _ _ _ x ((T.disk 1).id (T.web Matching.oneArc)) = x
  exact (T.disk 1).compL_id (T.web Matching.oneArc) (T.web Matching.oneArc) x

/-- At arity `1`, a single closed square-zero dot `x` in bidegree `(0, 2)` with nonzero
cohomology class gives a diagonal quasi-isomorphism on `matchingDisk hT Matching.oneArc`
and bounds `H^{0, 2}` for every `pairs = 1` cut index (X 4454–4464, 4731–4734). -/
theorem ofOneArcDot_diagonal_quasiIso (T : Gl2DiskTheory k)
    (x : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).V)
    (hxDeg : x ∈ ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).deg 0 2)
    (hxClosed : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).d x = 0)
    (hxSq : (T.disk 1).compL _ _ _ x x = 0)
    (hxNe : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).cls x hxClosed ≠ 0)
    (a : Matching 1) :
    ((MatchingGenerators.ofOneArcDot (hT := hT) T x hxDeg hxClosed hxSq).toDGFunctor.map
      a a).QuasiIso := by
  cases MarkedMeridionalCut.eq_oneArc a
  refine (MatchingGenerators.ofOneArcDot (hT := hT) T x hxDeg hxClosed
    hxSq).diagonal_quasiIso_of_topDot rfl Matching.oneArc ?_
  intro hzero
  have htop := ofOneArcDot_topDot hT T x hxDeg hxClosed hxSq
  exact hxNe ((((T.disk 1).Hom _ _).cls_congr _ _ htop.symm).trans hzero)

include hT in
/-- Degree-two finrank bound for the balanced two-strand cut `[true, false] → []` from a
single closed square-zero dot with nonzero cohomology class (X 4454–4464, 4731–4734). -/
theorem balancedTwoCut_bound_of_oneArcDot {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k}
    {irrep : ℕ × ℤ → ModuleCat k} {op : SignedCutOperations T}
    {cut : GeometricLabelCut B.core B.pure irrep}
    (E : SignedPowerExcision op cut)
    (x : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).V)
    (hxDeg : x ∈ ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).deg 0 2)
    (hxClosed : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).d x = 0)
    (hxSq : (T.disk 1).compL _ _ _ x x = 0)
    (hxNe : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).cls x hxClosed ≠ 0) :
    Module.Finite k ((B.Ann.Hom (B.core [true, false]) (B.core [])).Hdeg 0 2) ∧
    Module.finrank k ((B.Ann.Hom (B.core [true, false]) (B.core [])).Hdeg 0 2) ≤ 1 := by
  have hb := E.bound_of_matching_functor hT balancedTwoCut Matching.oneArc
    (MatchingGenerators.ofOneArcDot (hT := hT) T x hxDeg hxClosed hxSq).toDGFunctor rfl
    (fun a => ofOneArcDot_diagonal_quasiIso hT T x hxDeg hxClosed hxSq hxNe a)
  have hhc : TauCeti.halfCount (2 * balancedTwoCut.pairs) 2 = 1 :=
    TauCeti.halfCount_self 2
  exact ⟨hb.1, hhc ▸ hb.2⟩

end LowArityGenerators

/-- **Pillar 4 Package**: unified all-arity `MatchingGenerators`, top-dot nonvanishing,
diagonal quasi-isomorphisms, degree-two multiplicity bounds, and constant-`PGL₂` adjoint
exhaustion (Leaves 10, 11, 13). -/
structure MatchingGeneratorsExhaustionPackage (k R : Type) [Field k] [CommRing R]
    [Invertible (2 : R)] [Algebra k R] {pig : Pigments R}
    (hT : Transcendental k pig.teeVal) where
  /-- Disk theory supplying the signed matching disk categories. -/
  T : Gl2DiskTheory k
  /-- Annular core geometry carrying the annular category and pure cores. -/
  B : AnnularCoreGeometry k
  /-- Irreducible label spaces indexed by `(n, q)`. -/
  irrep : ℕ × ℤ → ModuleCat k
  /-- Signed cut operations on the matching disk theory `T`. -/
  op : SignedCutOperations T
  /-- Geometric label cut connecting `B.core` and `B.pure` to `irrep`. -/
  cut : GeometricLabelCut B.core B.pure irrep
  /-- Signed power excision bridging disk traces into the annular category. -/
  excision : SignedPowerExcision op cut
  /-- Candidate adjoint comodule for `PGL₂`. -/
  Adj : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  /-- Weight-one coefficient comodule for `PGL₂`. -/
  N : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  /-- Monic inclusion `Adj ⟶ N` to be proved an isomorphism. -/
  inc : Adj ⟶ N
  inc_mono : Mono inc
  /-- Separating power objects testing multiplicity at each arity `e : ℕ`. -/
  power : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  separates : (ObjectProperty.ofObj power).IsSeparating
  /-- Signed foot configurations at each arity `e`. -/
  feet : ℕ → List Bool
  /-- Compatible signed cut index for `feet e → []` at each arity `e`. -/
  idx : ∀ e, SignedCutIndex (feet e) []
  arity : ∀ e, (idx e).pairs = e
  /-- Reference noncrossing matching for `matchingDisk` at each arity `e`. -/
  ref : ∀ e, Matching (idx e).pairs
  /-- Generator presentation of the matching functor at each arity `e`. -/
  gens : ∀ e, MatchingGenerators hT (ref e) (T.disk (idx e).pairs)
  webs : ∀ e, (gens e).obj = T.web (m := (idx e).pairs)
  /-- Nonvanishing of the top-dot cohomology class on every matching at every arity. -/
  topDot : ∀ e a, ((T.disk (idx e).pairs).Hom ((gens e).obj a) ((gens e).obj a)).cls
    ((gens e).topDot a) ((gens e).topDot_closed a) ≠ 0
  /-- Identification of power-object Hom spaces with degree-`(0, 2)` annular Homs. -/
  homIso : ∀ e, (power e ⟶ N) ≃ₗ[k] (B.Ann.Hom (B.core (feet e)) (B.core [])).Hdeg 0 2
  /-- Tensor-rule lower bound on `Adj` multiplicities. -/
  tensorRule : ∀ e, TauCeti.halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ Adj)

namespace MatchingGeneratorsExhaustionPackage

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Pigments R} {hT : Transcendental k pig.teeVal}
  (P : MatchingGeneratorsExhaustionPackage k R hT)

/-- Simultaneous summary of Pillar 4: diagonal quasi-isomorphism at every arity,
finite-dimensionality and exact `halfCount (2 * e) 2` upper bound on every degree-2
annular Hom, and full isomorphism `IsIso P.inc` (Leaves 10, 11, 13). -/
theorem summary :
    (∀ e a, ((P.gens e).toDGFunctor.map a a).QuasiIso) ∧
    (∀ e, Module.Finite k ((P.B.Ann.Hom (P.B.core (P.feet e)) (P.B.core [])).Hdeg 0 2) ∧
      Module.finrank k ((P.B.Ann.Hom (P.B.core (P.feet e)) (P.B.core [])).Hdeg 0 2) ≤
        TauCeti.halfCount (2 * e) 2) ∧
    IsIso P.inc := by
  let _ := P.inc_mono
  refine ⟨fun e a => (P.gens e).diagonal_quasiIso_of_topDot (P.webs e) a (P.topDot e a),
    fun e => ?_,
    adjoint_iso_of_matching_generators hT P.excision P.inc P.power P.separates
      P.feet P.idx P.arity P.ref P.gens P.webs P.topDot P.homIso P.tensorRule⟩
  have hb := P.excision.bound_of_matching_generators hT (P.idx e) (P.ref e)
    (P.gens e) (P.webs e) (P.topDot e)
  rw [P.arity e] at hb
  exact hb

end MatchingGeneratorsExhaustionPackage

end MatchingGeneratorsExhaustion

/-!
## Section 5: One-core normalization & meridional charge obstructions
-/

section OneCoreMeridionalCharge

open DGCat Strict ExoticS4 ExoticS4.MarkedMeridionalCut
open OAI.AlgebraicTopology.SingularChains

section OneCoreGroupAction

variable {k : Type} [Field k] {A : AnnularTheory k} {G : DerivedGluingTheory k}

local notation "arc" => Matching.oneArc
local notation "eUnit" => DGCat.id (DGCat.cohomologyCategory A.Ann) (A.core [true])
local notation "close" => fun K => closeBall G K (P := [true]) (Q := [true]) rfl rfl arc

/-- Scaling the positive-core pair by `1 : kˣ` preserves every closed rounded ball. -/
theorem close_scalePositive_one (C : AnnularComparison G.gl2 A) (x : Rounded G arc arc) :
    close (scalePositive C 1) x = close C x := by
  rw [close_scalePositive, Units.val_one, one_smul]

/-- Consecutive positive-core rescalings multiply in `kˣ` on every closed rounded ball
(X 1752–1760). -/
theorem close_scalePositive_mul (C : AnnularComparison G.gl2 A) (c₁ c₂ : kˣ)
    (x : Rounded G arc arc) :
    close (scalePositive (scalePositive C c₁) c₂) x = close (scalePositive C (c₂ * c₁)) x := by
  rw [close_scalePositive, close_scalePositive, close_scalePositive, Units.val_mul, mul_smul]

/-- Rescaling by `c` and then `c⁻¹` recovers the original closure map on every ball. -/
theorem close_scalePositive_inv_right (C : AnnularComparison G.gl2 A) (c : kˣ)
    (x : Rounded G arc arc) :
    close (scalePositive (scalePositive C c) c⁻¹) x = close C x := by
  rw [close_scalePositive_mul, inv_mul_cancel, close_scalePositive_one]

/-- Rescaling by `c⁻¹` and then `c` recovers the original closure map on every ball. -/
theorem close_scalePositive_inv_left (C : AnnularComparison G.gl2 A) (c : kˣ)
    (x : Rounded G arc arc) :
    close (scalePositive (scalePositive C c⁻¹) c) x = close C x := by
  rw [close_scalePositive_mul, mul_inv_cancel, close_scalePositive_one]

/-- The stationary ball closure under any raw comparison `C` is nonzero (X 1752–1765). -/
theorem stationaryCore_close_ne_zero (C : AnnularComparison G.gl2 A)
    {K : GeometricBendMarking G} (S : StationaryCore K) :
    close C (Skein.mk S.ball) ≠ 0 := by
  obtain ⟨c, hc, _⟩ := S.unique_normalization C
  have he : eUnit ≠ 0 := id_ne_zero_of_rank _ _ ((A.end_rank 1).trans catalan_one)
  intro h0
  apply he
  rw [← hc, close_scalePositive, h0, smul_zero]

/-- The unique canonical scalar unit `c : kˣ` normalizing a raw comparison `C` on a
stationary core `S` (X 1752–1765). -/
def normalizationUnit (C : AnnularComparison G.gl2 A)
    {K : GeometricBendMarking G} (S : StationaryCore K) : kˣ :=
  (S.unique_normalization C).choose

/-- The canonically normalized annular comparison obtained by applying `normalizationUnit`
to `C` (X 1752–1765). -/
def normalizedComparison (C : AnnularComparison G.gl2 A)
    {K : GeometricBendMarking G} (S : StationaryCore K) : AnnularComparison G.gl2 A :=
  scalePositive C (normalizationUnit C S)

/-- Under `normalizedComparison C S`, the stationary ball closes to the annular identity
`eUnit` (X 1752–1765). -/
theorem normalizedComparison_unit (C : AnnularComparison G.gl2 A)
    {K : GeometricBendMarking G} (S : StationaryCore K) :
    close (normalizedComparison C S) (Skein.mk S.ball) = eUnit :=
  (S.unique_normalization C).choose_spec.1

/-- Uniqueness characterization of `normalizationUnit C S`. -/
theorem eq_normalizationUnit (C : AnnularComparison G.gl2 A)
    {K : GeometricBendMarking G} (S : StationaryCore K) {c : kˣ}
    (hc : close (scalePositive C c) (Skein.mk S.ball) = eUnit) :
    c = normalizationUnit C S :=
  (S.unique_normalization C).choose_spec.2 c hc

/-- `normalizationUnit C S = 1` if and only if `C` already sends `S.ball` to `eUnit`. -/
theorem normalizationUnit_eq_one_iff (C : AnnularComparison G.gl2 A)
    {K : GeometricBendMarking G} (S : StationaryCore K) :
    normalizationUnit C S = 1 ↔ close C (Skein.mk S.ball) = eUnit := by
  constructor
  · intro h1
    have hu := normalizedComparison_unit C S
    rw [normalizedComparison, h1, close_scalePositive_one] at hu
    exact hu
  · intro hC
    exact (eq_normalizationUnit C S ((close_scalePositive_one C _).trans hC)).symm

/-- `kˣ`-equivariance of `normalizationUnit`: rescaling `C` by `a` shifts the
normalizing unit by `a⁻¹` (X 1752–1765). -/
theorem normalizationUnit_scalePositive (C : AnnularComparison G.gl2 A)
    {K : GeometricBendMarking G} (S : StationaryCore K) (a : kˣ) :
    normalizationUnit (scalePositive C a) S = normalizationUnit C S * a⁻¹ := by
  symm
  apply eq_normalizationUnit (scalePositive C a) S
  rw [close_scalePositive_mul, mul_assoc, inv_mul_cancel, mul_one]
  exact normalizedComparison_unit C S

/-- Canonical normalization is invariant under arbitrary positive-core rescalings of the
raw comparison `C` (X 1752–1765). -/
theorem close_normalizedComparison_scalePositive (C : AnnularComparison G.gl2 A)
    {K : GeometricBendMarking G} (S : StationaryCore K) (a : kˣ) (x : Rounded G arc arc) :
    close (normalizedComparison (scalePositive C a) S) x =
      close (normalizedComparison C S) x := by
  rw [normalizedComparison, normalizationUnit_scalePositive, close_scalePositive_mul,
    mul_assoc, inv_mul_cancel, mul_one]
  rfl

/-- Applying canonical normalization a second time has unit factor `1`. -/
theorem normalizationUnit_idempotent (C : AnnularComparison G.gl2 A)
    {K : GeometricBendMarking G} (S : StationaryCore K) :
    normalizationUnit (normalizedComparison C S) S = 1 :=
  (normalizationUnit_eq_one_iff (normalizedComparison C S) S).mpr
    (normalizedComparison_unit C S)

/-- Under `normalizedComparison C S`, both the stationary ball and its double sewing
close to `eUnit`, and scalar sewing is strictly multiplicative on the entire `(0, 0)`
scalar line (X 1758–1765, F 1299–1302). -/
theorem normalizedComparison_scalar_sewing (C : AnnularComparison G.gl2 A)
    {K : GeometricBendMarking G} (S : StationaryCore K) :
    let u := Skein.mk S.ball
    let H := ((G.gl2.disk 1).Hom (G.gl2.web arc) (G.gl2.web arc)).Hdeg 0 0
    let f := close (normalizedComparison C S)
    f u = eUnit ∧ f (S.sew u u) = eUnit ∧
      ∀ x y, unbend G arc arc x ∈ H → unbend G arc arc y ∈ H →
        f (S.sew y x) = A.Ann.cohomologyCategory.compL _ _ _ (f y) (f x) := by
  obtain ⟨c, hc, hsew, hmul⟩ := S.exists_normalized_scalar_sewing C
  have heq : c = normalizationUnit C S := eq_normalizationUnit C S hc
  subst heq
  exact ⟨hc, hsew, hmul⟩

end OneCoreGroupAction

section MeridionalChargeObstructions

/-- Core winding of the empty word is `0`. -/
theorem coreWinding_nil : coreWinding [] = 0 := rfl

/-- Core winding of the positive one-core word `[true]` is `1`. -/
theorem coreWinding_oneCore : coreWinding [true] = 1 := rfl

/-- Core winding of the negative one-core word `[false]` is `-1`. -/
theorem coreWinding_negOneCore : coreWinding [false] = -1 := rfl

/-- Core winding of the balanced two-strand word `[true, false]` is `0`. -/
theorem coreWinding_balancedTwo : coreWinding [true, false] = 0 := rfl

/-- Core winding is additive under list concatenation (X 1744–1748). -/
theorem coreWinding_append (P Q : List Bool) :
    coreWinding (P ++ Q) = coreWinding P + coreWinding Q := by
  simp [coreWinding, List.map_append, List.sum_append]

/-- The positive one-core word `[true]` and empty word `[]` have distinct core windings. -/
theorem coreWinding_oneCore_ne_empty : coreWinding [true] ≠ coreWinding [] := by
  decide

/-- Summing all vertex multiplicities in `charges P v` recovers `coreWinding P`
(X 1744–1748, F 1201–1204). -/
theorem charges_sum_eq_coreWinding {V : Type*} (P : List Bool) (v : Fin P.length → V) :
    (charges P v).sum (fun _ n => n) = coreWinding P := by
  induction P with
  | nil => simp [charges, coreWinding]
  | cons s P ih =>
    simp only [charges]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, ih]
    cases s <;> simp [coreWinding]

/-- The boundary of `coreChain P p` always has zero augmentation (X 1748–1756). -/
theorem augmentation_boundary_coreChain {X : Type*} [TopologicalSpace X]
    (P : List Bool) (p : Fin P.length → X) :
    Chains.augmentation ℤ (Chains.boundary ℤ 0 (coreChain P p)) = 0 :=
  Chains.augmentation_boundary ℤ (coreChain P p)

/-- In any path-connected space, any two placements of the same core word `P` bound an
integral 1-chain (X 1752–1756). -/
theorem exists_boundary_same_word {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (P : List Bool) (p q : Fin P.length → X) :
    ∃ z : Chains ℤ X 1, Chains.boundary ℤ 0 z = feet P q - feet P p :=
  (exists_boundary_iff P P p q).mpr rfl

/-- In any path-connected space, the balanced two-strand word `[true, false]` and the
empty word `[]` bound an integral 1-chain (X 1752–1756, 4731–4734). -/
theorem exists_boundary_balancedTwo_empty {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (p : Fin 2 → X) (q : Fin 0 → X) :
    ∃ z : Chains ℤ X 1, Chains.boundary ℤ 0 z = feet [] q - feet [true, false] p :=
  (exists_boundary_iff [true, false] [] p q).mpr rfl

/-- No integral 1-chain can connect words of unequal core winding in any topological space
(X 1744–1747, 1765). -/
theorem not_exists_boundary_of_winding_ne {X : Type*} [TopologicalSpace X]
    {P Q : List Bool} (hw : coreWinding P ≠ coreWinding Q)
    (p : Fin P.length → X) (q : Fin Q.length → X) :
    ¬ ∃ z : Chains ℤ X 1, Chains.boundary ℤ 0 z = feet Q q - feet P p :=
  fun ⟨_, hz⟩ => hw (winding_of_boundary hz)

/-- In any topological space, there is no integral 1-chain between the one-core word
`[true]` and the empty word `[]` (X 1744–1747, 1765). -/
theorem not_exists_boundary_oneCore_empty {X : Type*} [TopologicalSpace X]
    (p : Fin 1 → X) (q : Fin 0 → X) :
    ¬ ∃ z : Chains ℤ X 1, Chains.boundary ℤ 0 z = feet [] q - feet [true] p :=
  not_exists_boundary_of_winding_ne coreWinding_oneCore_ne_empty p q

/-- In any incompatible sector, a surjectively placed trace kills every bidegree
`Hdeg h q` of the target annular Hom and vanishes on cohomology (X 1752–1765). -/
theorem incompatible_annular_hdeg_eq_bot {k : Type} [Field k] {D : DGCat k}
    {X : Type*} [TopologicalSpace X] {P Q : List Bool}
    (p : Fin P.length → X) (q : Fin Q.length → X)
    {I : Type*} (web : I → D.Obj) (gen : D.Generates (Set.range web))
    (chain : I → Chains ℤ X 1) (ends : ∀ i, Chains.boundary ℤ 0 (chain i) = feet Q q - feet P p)
    (hw : coreWinding P ≠ coreWinding Q) (B : Bimodule D D) (A : AnnularTheory k)
    (place : GComplex.Hom (Trace.complex B) (A.Ann.Hom (A.core P) (A.core Q)))
    (covers : Function.Surjective place.mapH) :
    (∀ h r, (A.Ann.Hom (A.core P) (A.core Q)).Hdeg h r = ⊥) ∧
    place.mapH = 0 := by
  have := incompatible_annular p q web gen chain ends hw B A place covers
  refine ⟨fun h r => (Submodule.eq_bot_iff _).mpr fun x _ => Subsingleton.elim x 0, ?_⟩
  ext x
  exact Subsingleton.elim _ _

/-- Concrete incompatible-sector vanishing for the one-core-to-empty pair `([true], [])`
(X 1752–1765). -/
theorem incompatible_annular_oneCore_empty {k : Type} [Field k] {D : DGCat k}
    {X : Type*} [TopologicalSpace X]
    (p : Fin 1 → X) (q : Fin 0 → X)
    {I : Type*} (web : I → D.Obj) (gen : D.Generates (Set.range web))
    (chain : I → Chains ℤ X 1)
    (ends : ∀ i, Chains.boundary ℤ 0 (chain i) = feet [] q - feet [true] p)
    (B : Bimodule D D) (A : AnnularTheory k)
    (place : GComplex.Hom (Trace.complex B) (A.Ann.Hom (A.core [true]) (A.core [])))
    (covers : Function.Surjective place.mapH) :
    Subsingleton (A.Ann.Hom (A.core [true]) (A.core [])).H :=
  incompatible_annular p q web gen chain ends coreWinding_oneCore_ne_empty B A place covers

/-- Positive-core rescaling `scalePositive` preserves the incompatible-sector vanishing
field of `AnnularComparison` (X 1752–1765). -/
theorem scalePositive_incompatible {k : Type} [Field k] {T : Gl2DiskTheory k}
    {A : AnnularTheory k} (C : AnnularComparison T A) (c : kˣ)
    {P Q : List Bool} (hw : coreWinding P ≠ coreWinding Q) :
    Subsingleton (A.Ann.Hom (A.core P) (A.core Q)).H :=
  (scalePositive C c).incompatible P Q hw

end MeridionalChargeObstructions

/-- **Pillar 5 Package**: unified one-core normalization and meridional charge
obstructions (Leaves 14–15). -/
structure OneCoreMeridionalChargePackage (k : Type) [Field k] (Slab : Type)
    [TopologicalSpace Slab] [PathConnectedSpace Slab] where
  /-- Derived gluing theory supplying rounded balls and bends. -/
  G : DerivedGluingTheory k
  /-- Target annular theory receiving the C9 comparison. -/
  A : AnnularTheory k
  /-- Raw C9 annular comparison prior to positive-core scalar normalization. -/
  rawComparison : AnnularComparison G.gl2 A
  /-- Geometric bend marking calibrating open and rounded movies. -/
  bendMarking : GeometricBendMarking G
  /-- Stationary one-core cylinder fixing the unique scalar normalization. -/
  stationary : StationaryCore bendMarking

namespace OneCoreMeridionalChargePackage

variable {k Slab : Type} [Field k] [TopologicalSpace Slab] [PathConnectedSpace Slab]
  (P : OneCoreMeridionalChargePackage k Slab)

/-- The canonically normalized C9 comparison extracted from `P.rawComparison` and
`P.stationary`. -/
def normalized : AnnularComparison P.G.gl2 P.A :=
  normalizedComparison P.rawComparison P.stationary

/-- Simultaneous summary of Pillar 5: unique normalization unit, multiplicative scalar
sewing on the normalized comparison, opposite closures (in characteristic zero), exact
boundary existence for compatible sectors, and non-existence plus annular vanishing in
every incompatible sector (Leaves 14–15). -/
theorem summary [CharZero k] :
    let e := DGCat.id (DGCat.cohomologyCategory P.A.Ann) (P.A.core [true])
    let u := Skein.mk P.stationary.ball
    let H := ((P.G.gl2.disk 1).Hom (P.G.gl2.web Matching.oneArc)
      (P.G.gl2.web Matching.oneArc)).Hdeg 0 0
    let f := closeBall P.G P.normalized (P := [true]) (Q := [true]) rfl rfl Matching.oneArc
    (f u = e ∧ f (P.stationary.sew u u) = e ∧
      ∀ x y, unbend P.G Matching.oneArc Matching.oneArc x ∈ H →
        unbend P.G Matching.oneArc Matching.oneArc y ∈ H →
        f (P.stationary.sew y x) = P.A.Ann.cohomologyCategory.compL _ _ _ (f y) (f x)) ∧
    (∃ Cpos Cneg : AnnularComparison P.G.gl2 P.A,
      closeBall P.G Cpos (P := [true]) (Q := [true]) rfl rfl Matching.oneArc u = e ∧
      closeBall P.G Cneg (P := [true]) (Q := [true]) rfl rfl Matching.oneArc u = -e ∧
      -e ≠ e) ∧
    (∀ (W₁ W₂ : List Bool), coreWinding W₁ ≠ coreWinding W₂ →
      Subsingleton (P.A.Ann.Hom (P.A.core W₁) (P.A.core W₂)).H) :=
  ⟨normalizedComparison_scalar_sewing P.rawComparison P.stationary,
    P.stationary.opposite_closures P.rawComparison,
    fun W₁ W₂ hw => P.normalized.incompatible W₁ W₂ hw⟩

end OneCoreMeridionalChargePackage

end OneCoreMeridionalCharge

/-!
## Section 6: Master Assembly & flagship cross-leaf theorems
-/

section MasterAssembly

open CategoryTheory Limits DGCat Strict Gl2 Gl2.Annular
open ExoticS4 ExoticS4.SeamVolume ExoticS4.Annular ExoticS4.MarkedMeridionalCut
open OAI.AlgebraicTopology.SingularChains

/-- **Master Seam Volume, Detection & Reading Assembly**: bundles all five cross-leaf
pillars unifying all fifteen Paper-layer modules:
1. `SeamVolumeGeometry`, `MarkedSeamVolume`, `SeamVolumeCap`, `FramedCapSlide`
2. `SeamCylinderCuts`, `SeamIntegralTransport`, `GeometricDetectionModules`,
   `DetectionSheetReading`
3. `MarkedDiskWeightOne`, `SignedCocenterSaddles`, `MarkedDotCoefficient`,
   `RoundedDotReading`
4. `MatchingFunctorGenerators`
5. `OneCoreNormalization`, `MeridionalCharge` -/
structure SeamVolumeDetectionReadingMasterAssembly.{u, v} (k R Slab : Type) [Field k] [CharZero k]
    [CommRing R] [Invertible (2 : R)] [Algebra k R] {pig : Pigments R}
    (hT : Transcendental k pig.teeVal) [TopologicalSpace Slab] [PathConnectedSpace Slab]
    {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (D : PolygonSectorData S) where
  /-- Pillar 1 & 2: Seam volume detection modules, framed cap slide, and integral
  good reduction package. -/
  detectionIntegral : SeamDetectionIntegralPackage D
  /-- Pillar 3: Rounded dot reading, cocenter trace detection, and weight-one adjoint
  inclusion package. -/
  roundedDot : RoundedDotCocenterPackage.{u, v} k
  /-- Pillar 4: All-arity matching functor generators and constant-`PGL₂` adjoint
  exhaustion package. -/
  matchingExhaustion : MatchingGeneratorsExhaustionPackage k R hT
  /-- Pillar 5: One-core normalization and meridional charge obstruction package. -/
  oneCoreCharge : OneCoreMeridionalChargePackage k Slab

namespace SeamVolumeDetectionReadingMasterAssembly

variable {k R Slab : Type} [Field k] [CharZero k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Pigments R} {hT : Transcendental k pig.teeVal}
  [TopologicalSpace Slab] [PathConnectedSpace Slab]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {D : PolygonSectorData S}
  (M : SeamVolumeDetectionReadingMasterAssembly.{u, v} k R Slab hT D)

/-- Extracted Pillar 1 package from the master assembly. -/
def framedCap : SeamVolumeFramedCapPackage D.toPolygonData :=
  M.detectionIntegral.toFramedCapPackage

/-- Combined conditional summary of seam volume geometry, integral good reduction,
and cap-power sewing given `M : SeamVolumeDetectionReadingMasterAssembly`. -/
theorem flagship_seam_volume_integral_cap_powers (a : D.toPolygonData.Af) (j : ℕ) :
    ((List.ofFn (blockCoeff D.toPolygonData)).prod, banks cores,
        ZerothHomotopy.mk ((1 : Circle), liftReading K.cutY cores)) =
      ((List.ofFn fun e : Fin 11 =>
          D.toPolygonData.t (Handles.MatchedArcs.slotPolygon e)).prod,
        banks negCollars, ZerothHomotopy.mk ((-1 : Circle), liftReading K.cutY negCollars)) ∧
    rightAct (M := D.toPolygonData) (D.toPolygonData.scal a) (D.volumeClass D.ptf) =
      D.toPolygonData.scal a ∧
    leftAct (M := D.toPolygonData) (D.volumeClass D.ptf) (vacuum D.toPolygonData) =
      vacuum D.toPolygonData ∧
    ((D.sectors.toRight false).app D.ptf).mapH (D.toPolygonData.scal a) = 0 ∧
    ((D.sectors.toLeft false).app D.ptf).mapH (vacuum D.toPolygonData) = 0 ∧
    Quot.mk CapSlide.SmoothMotion
      (CapSlide.positive K.cutY (K.cap 0) (fun _ => K.cap_pos 0 _)) =
      Quot.mk CapSlide.SmoothMotion
        (CapSlide.positive K.cutY M.detectionIntegral.modules.collar.slot
          M.detectionIntegral.modules.collar.slot_pos) ∧
    (∃ d : ℕ, 0 < d ∧
      d • (M.detectionIntegral.integral.value true -
        M.detectionIntegral.integral.value false) = 0 ∧
      ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ {W : Type} [AddCommGroup W] [Module (ZMod p) W]
        (f : (M.detectionIntegral.integral.page.obj M.detectionIntegral.integral.pt).H →+ W),
        f (M.detectionIntegral.integral.value true) =
          f (M.detectionIntegral.integral.value false)) ∧
    D.fin.mapH (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (barPair D.Nf D.Kf D.ptf).mapH₂ (D.toPolygonData.scal (D.toPolygonData.t 0 ^ j))
        (vacuum D.toPolygonData) := by
  have h1 := M.framedCap.summary a j
  have h2 := M.detectionIntegral.summary a j
  obtain ⟨d, hdpos, hdkills, hred, _⟩ :=
    integralPage_good_reduction_primes M.detectionIntegral.integral
  exact ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h1.2.2.2.2.2,
    ⟨d, hdpos, hdkills, hred⟩, h2.2.2.2.2.2⟩

/-- **Flagship Theorem 2 (Rounded dot detection & matching-generator exhaustion — Leaves 9–13)**:
unites `MarkedDiskWeightOne`, `SignedCocenterSaddles`, `MarkedDotCoefficient`,
`RoundedDotReading`, and `MatchingFunctorGenerators` into a simultaneous verification of
the monic nonzero adjoint inclusion from the rounded one-arc dot, unconditional
nonvanishing of `oneArcTraceDot`, all-arity diagonal quasi-isomorphisms and degree-two
multiplicity bounds from `MatchingGenerators`, and full constant-`PGL₂` adjoint
exhaustion `IsIso`. -/
theorem flagship_rounded_dot_and_adjoint_exhaustion :
    Mono M.roundedDot.adjointInclusion ∧
    M.roundedDot.split.hom ≫ biprod.snd ≫ M.roundedDot.adjointInclusion =
      M.roundedDot.dotCoefficient ∧
    M.roundedDot.adjointInclusion ≠ 0 ∧
    M.roundedDot.placement.roundedDotCut.signed =
      M.roundedDot.placement.roundedDotCut.ordinary ∧
    (∀ e a, ((M.matchingExhaustion.gens e).toDGFunctor.map a a).QuasiIso) ∧
    (∀ e, Module.finrank k
      ((M.matchingExhaustion.B.Ann.Hom (M.matchingExhaustion.B.core (M.matchingExhaustion.feet e))
        (M.matchingExhaustion.B.core [])).Hdeg 0 2) ≤ TauCeti.halfCount (2 * e) 2) ∧
    IsIso M.matchingExhaustion.inc := by
  have h3 := M.roundedDot.summary
  have h4 := M.matchingExhaustion.summary
  exact ⟨h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2, h4.1, fun e => (h4.2.1 e).2, h4.2.2⟩

/-- **Flagship Theorem 3 (One-core normalization & meridional charge dichotomy —
Leaves 12, 14, 15)**: establishes the sharp threefold sector dichotomy across compatible
one-core, balanced two-strand, and incompatible meridional sectors:
- On `[true] → [true]` (`coreWinding = 1`), `StationaryCore` determines a unique
  normalization making closure of the stationary ball equal to the nonzero identity `e`
  and making scalar sewing strictly multiplicative.
- On `[true, false] → []` (`coreWinding = 0`), integral boundary chains exist in the
  path-connected slab.
- On every incompatible sector `coreWinding W₁ ≠ coreWinding W₂` (in particular
  `[true] → []`), no integral boundary chain exists and the annular Hom is subsingleton. -/
theorem flagship_one_core_and_meridional_dichotomy :
    let e := DGCat.id (DGCat.cohomologyCategory M.oneCoreCharge.A.Ann)
      (M.oneCoreCharge.A.core [true])
    let u := Skein.mk M.oneCoreCharge.stationary.ball
    let f := closeBall M.oneCoreCharge.G M.oneCoreCharge.normalized
      (P := [true]) (Q := [true]) rfl rfl Matching.oneArc
    f u = e ∧
    f (M.oneCoreCharge.stationary.sew u u) = e ∧
    (∀ (p : Fin 2 → Slab) (q : Fin 0 → Slab),
      ∃ z : Chains ℤ Slab 1, Chains.boundary ℤ 0 z = feet [] q - feet [true, false] p) ∧
    (∀ (p : Fin 1 → Slab) (q : Fin 0 → Slab),
      ¬ ∃ z : Chains ℤ Slab 1, Chains.boundary ℤ 0 z = feet [] q - feet [true] p) ∧
    (∀ W₁ W₂ : List Bool, coreWinding W₁ ≠ coreWinding W₂ →
      Subsingleton (M.oneCoreCharge.A.Ann.Hom
        (M.oneCoreCharge.A.core W₁) (M.oneCoreCharge.A.core W₂)).H) := by
  have h5 := M.oneCoreCharge.summary
  exact ⟨h5.1.1, h5.1.2.1,
    fun p q => exists_boundary_balancedTwo_empty p q,
    fun p q => not_exists_boundary_oneCore_empty p q,
    h5.2.2⟩

/-- **Master Unified Theorem (all 15 leaves)**: combines Flagship Theorems 1, 2, and 3
into one end-to-end verification across all five pillars of the seam-volume, detection,
rounded-dot, matching-generator, one-core, and meridional-charge assembly. -/
theorem full_unified_theorem (a : D.toPolygonData.Af) (j : ℕ) :
    rightAct (M := D.toPolygonData) (D.toPolygonData.scal a) (D.volumeClass D.ptf) =
      D.toPolygonData.scal a ∧
    leftAct (M := D.toPolygonData) (D.volumeClass D.ptf) (vacuum D.toPolygonData) =
      vacuum D.toPolygonData ∧
    Nonempty (ClearedPair (M.detectionIntegral.integral.value true)
      (M.detectionIntegral.integral.value false)) ∧
    D.fin.mapH (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (barPair D.Nf D.Kf D.ptf).mapH₂ (D.toPolygonData.scal (D.toPolygonData.t 0 ^ j))
        (vacuum D.toPolygonData) ∧
    Mono M.roundedDot.adjointInclusion ∧
    IsIso M.matchingExhaustion.inc ∧
    closeBall M.oneCoreCharge.G M.oneCoreCharge.normalized
        (P := [true]) (Q := [true]) rfl rfl Matching.oneArc
        (Skein.mk M.oneCoreCharge.stationary.ball) =
      DGCat.id (DGCat.cohomologyCategory M.oneCoreCharge.A.Ann)
        (M.oneCoreCharge.A.core [true]) ∧
    Subsingleton (M.oneCoreCharge.A.Ann.Hom
      (M.oneCoreCharge.A.core [true]) (M.oneCoreCharge.A.core [])).H := by
  have h1 := M.flagship_seam_volume_integral_cap_powers a j
  have h2 := M.flagship_rounded_dot_and_adjoint_exhaustion
  have h3 := M.flagship_one_core_and_meridional_dichotomy
  exact ⟨h1.2.1, h1.2.2.1, M.detectionIntegral.integral.good_reduction,
    h1.2.2.2.2.2.2.2, h2.1, h2.2.2.2.2.2.2, h3.1,
    h3.2.2.2.2 [true] [] coreWinding_oneCore_ne_empty⟩

end SeamVolumeDetectionReadingMasterAssembly

end MasterAssembly

end ExoticS4.Paper.SeamVolumeDetectionReadingAssembly
