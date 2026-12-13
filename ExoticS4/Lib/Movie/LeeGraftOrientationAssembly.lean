/-
Unified pure-library assembly for Lee finite surface parity, collared fillings, isotopy covers,
single- and multi-circle graft geometry and evaluation laws, unfiltered orientation sums, radial
units, and relative ball/shell/pants/rounded-core transport (Paper F §2 l.582–605, 1272–1306,
1351–1354; MWW Example 5.4 & 5.6; Ren–Willis §2.2, Proposition 2.6 & 2.8, equations (11)–(12)).
-/
module

public import ExoticS4.Lib.Movie.LeeFiniteSurface
public import ExoticS4.Lib.Movie.LeeSurfaceParity
public import ExoticS4.Lib.Movie.LeeFilling
public import ExoticS4.Lib.Movie.LeeIsotopy
public import ExoticS4.Lib.Movie.LeeCollarCover
public import ExoticS4.Lib.Movie.LeeGraftGeometry
public import ExoticS4.Lib.Movie.LeeMultiGraftGeometry
public import ExoticS4.Lib.Movie.LeeMultiGraft
public import ExoticS4.Lib.Movie.LeeOrientationSum
public import ExoticS4.Lib.Movie.LeeRadial
public import ExoticS4.Lib.Movie.LeeRadialUnit
public import ExoticS4.Lib.Movie.LeeRelativeBall
public import ExoticS4.Lib.Movie.LeeRelativeShell
public import ExoticS4.Lib.Movie.LeePants
public import ExoticS4.Lib.Movie.LeeRoundedCore

/-!
# Lee Graft, Orientation Sum, Radial Unit & Rounded-Core Assembly

This pure-library assembly unifies all fifteen `ExoticS4.Lib.Movie.Lee*` leaf modules into five
cohesive layers:

1. **Finite surface parity, collared Lee fillings & isotopy covers:**
   Combines `LeeFiniteSurface`, `LeeSurfaceParity`, `LeeFilling`, `LeeIsotopy`, and
   `LeeCollarCover` into `StrictCorePackage`, `GraftOpenCoverData`, and `SurfaceCappingHypothesis`,
   proving exact boundary-component counting, sheet-by-sheet and global Euler characteristic
   identities (`eulerChar F.surface.carrier = ∑ c, sheetEuler F c`), functoriality of `sheetEquiv`
   and isotopy invariance of `exponentNumerator` and `HasEvenExponents`, and total Euler additivity
   along arbitrary multi-circle grafts from the thickened collar cover.

2. **Single- and multi-circle Lee graft geometry & graft evaluation laws:**
   Unifies `LeeGraftGeometry`, `LeeMultiGraftGeometry`, and `LeeMultiGraft` into
   `MultiGraftPackage`, establishing the pushout universal property of `sheetQuotientEquiv`,
   compatibility of `graftOrientations` with `connectedGraftOrientations`, dual inner (`G`-side)
   and outer (`B`-side) spectator sheet preservation, empty-seam (`0`-circle) graft evaluation
   without parity hypotheses, multilinearity of `graftLabels`, and two-step operadic
   associativity for disjoint and nested multi-sheet grafts.

3. **Unfiltered orientation sums, radial operations & radial units:**
   Unifies `LeeOrientationSum`, `LeeRadial`, and `LeeRadialUnit` into `RadialFillingPackage`,
   proving weight nonvanishing, output-vanishing for unmatched or opposite-sheet orientations,
   generalized isotopy transport `operation_isotopic` on arbitrary input labels, complete
   characterization of radial fillings (`sheetEuler = 0`, `exponentNumerator = 0`, `weight = 1`,
   `HasEvenExponents`, `operation_radial = id`), and left and right radial unit graft laws.

4. **Relative ball, relative shell, Lee pants & rounded-core transport:**
   Unifies `LeeRelativeBall`, `LeeRelativeShell`, `LeePants`, and `LeeRoundedCore` into
   `RoundedShellPackage` and `RelativeOrderedGraftPackage`, proving planar pants Euler and
   connectedness invariants, isotopy invariance of labelled spherical cobordisms, multi-sheet
   grafting into rounded split shells with explicit `±2 / 0` split-coordinate evaluation, and
   signed-ball-marking coherence tying `SignedBallMarking.ordered_graft_operation` to
   `SphericalCobordism.eval` and `M.evaluator.signed.cobordismMap`.

5. **Combined Lee graft & orientation assembly:**
   Packages fifteen modules into bundled interfaces (`LeeFillingCompleteInterface`,
   `LeeMultiGraftCompleteInterface`) together with three combined theorems covering the
   Ren–Willis Proposition 2.8(5) graft law (given `SurfaceCappingHypothesis`), radial unitality
   and vacuum laws, and relative rounded-shell / signed-ball-marking transport.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeGraftOrientationAssembly

open CategoryTheory Filter Function Metric Set TauCeti
open ExoticS4.Movie ExoticS4.Movie.LeeFilling ExoticS4.Movie.LeeRadial
open scoped BigOperators ContDiff ContinuousMap Manifold TensorProduct Topology unitInterval

attribute [local instance] LeeFilling.finite_sheet Movie.finite_connectedComponents_linkSupport

/-! ### Section 1: Finite Surface Parity, Collared Lee Fillings & Isotopy Covers -/

section FiniteSurfaceParityAndIsotopy

/-- The intrinsic compact oriented surface capping hypothesis: every compact connected oriented
smooth surface with boundary admits a closed connected oriented smooth capping whose punctured
complement is homotopy equivalent to the surface and whose puncture set corresponds bijectively
to the boundary components (F l.590–598, 1294–1306; Ren–Willis (12)). -/
def SurfaceCappingHypothesis : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
    [IsManifold (𝓡∂ 2) ∞ N], Manifold.Orientation (𝓡∂ 2) N (Fin 2) →
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
      P.Finite ∧ Nonempty (HomologicalOrientation M (Fin 2 → ℝ) 2) ∧
      Nonempty (N ≃ₕ ↥Pᶜ) ∧ Nonempty (P ≃ ConnectedComponents ((𝓡∂ 2).boundary N))

/-- Intrinsic surface capping implies even exponent numerators on every sheet of every collared
ball filling (F l.590–598, 1294–1306; Ren–Willis (12)). -/
theorem hasEvenExponents_of_surfaceCapping {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) (cap : SurfaceCappingHypothesis) : HasEvenExponents F :=
  fun c => even_exponentNumerator_of_surfaceCapping F c cap

/-- A strict conical cutoff package for a collared ball filling `F`, recording a cutoff radius
strictly beyond every input ball and strictly inside the conical end (F l.590–598, 1294–1306). -/
structure StrictCorePackage {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L) where
  /-- The strict cutoff radius in the conical end. -/
  endRadius : EndRadius F
  /-- A smaller radius beyond which `F` already coincides with the cone over `L`. -/
  innerRadius : ℝ
  /-- The cutoff radius lies strictly beyond the conical onset radius. -/
  inner_lt_radius : innerRadius < endRadius.radius
  /-- Every closed input ball chart image lies strictly inside the open ball of radius
  `endRadius.radius`. -/
  balls_inside : ∀ j, F.chart j '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) endRadius.radius
  /-- Outside `innerRadius`, both the defining map and the carrier agree with `L`. -/
  cone_eq : ∀ y : E4, innerRadius ≤ ‖y‖ →
    F.surface.f y = L.f y ∧ (y ∈ F.surface.carrier ↔ y ∈ L.cone)

namespace StrictCorePackage

variable {H : FramedLink → Type} {L : FramedLink} {F : BallFilling H L}

/-- Every collared ball filling admits a `StrictCorePackage` by stepping one unit beyond its
compact perturbation radius (F l.590–598, 1294–1306). -/
theorem exists_package (F : BallFilling H L) : Nonempty (StrictCorePackage F) := by
  obtain ⟨r, hr, hb, hc⟩ := F.exists_radius
  have hr' : r < r + 1 := lt_add_one r
  refine ⟨⟨⟨r + 1, hr.trans hr', fun y hy => (hc y (hr'.le.trans hy)).2⟩, r, hr',
    fun j => (hb j).trans (ball_subset_ball hr'.le), hc⟩⟩

/-- The compact core selected by a strict cutoff is compact (F l.1294–1306). -/
theorem compactSpace_core (pkg : StrictCorePackage F) :
    CompactSpace (Core F pkg.endRadius.radius) :=
  LeeFilling.compactSpace_core F pkg.endRadius.radius

/-- The compact core selected by a strict cutoff has finite surface type (F l.1294–1306). -/
theorem finiteSurfaceType_core (pkg : StrictCorePackage F) :
    FiniteSurfaceType (Core F pkg.endRadius.radius) :=
  LeeFilling.finiteSurfaceType_core F pkg.endRadius

/-- The cutoff boundary homeomorphism of a strict core package (F l.590–598, 1294–1306). -/
@[no_expose] def boundaryHomeomorph (pkg : StrictCorePackage F) :
    (linkSupport L ⊕ ((i : Fin F.n) × linkSupport (F.link i))) ≃ₜ CoreBoundary pkg.endRadius :=
  coreBoundaryHomeomorph pkg.endRadius pkg.balls_inside

/-- The connected boundary components of sheet `c` on the strict cutoff core correspond bijectively
to the incident outgoing and incoming link components (F l.590–598, 1294–1306). -/
@[no_expose] def sheetBoundaryComponents (pkg : StrictCorePackage F) (c : Sheet F) :
    _root_.ConnectedComponents
        {x : CoreBoundary pkg.endRadius // ConnectedComponents.mk x.val.val = c} ≃
      {j // pkg.endRadius.outputSheet j = c} ⊕
        {j : InputCircle F // inputSheet F j.1 j.2 = c} :=
  coreBoundaryComponents pkg.endRadius c pkg.balls_inside

/-- The number of boundary circles of sheet `c` on the strict cutoff core equals the sum of its
incident outgoing circles and incoming circles, independently of the choice of end radius
(F l.590–598, 1294–1306). -/
theorem card_sheetBoundaryComponents (pkg : StrictCorePackage F) (c : Sheet F) :
    Nat.card (_root_.ConnectedComponents
        {x : CoreBoundary pkg.endRadius // ConnectedComponents.mk x.val.val = c}) =
      Nat.card {j : LinkComponent L // (LeeFilling.endRadius F).outputSheet j = c} +
        Nat.card {j : InputCircle F // inputSheet F j.1 j.2 = c} := by
  have hout : {j : LinkComponent L // pkg.endRadius.outputSheet j = c} ≃
      {j : LinkComponent L // (LeeFilling.endRadius F).outputSheet j = c} :=
    Equiv.subtypeEquivRight fun j => by
      rw [pkg.endRadius.outputSheet_eq (LeeFilling.endRadius F)]
  have h1 := Nat.card_congr ((pkg.sheetBoundaryComponents c).trans (hout.sumCongr (Equiv.refl _)))
  exact h1.trans Nat.card_sum

/-- A strict core package yields a smooth regular sublevel presentation of the compact core inside
an oriented boundaryless two-manifold (F l.590–598, 1294–1306). -/
theorem exists_regular_core (pkg : StrictCorePackage F) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SigmaCompactSpace M)
      (_ : ChartedSpace (Fin 2 → ℝ) M) (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M)
      (f : M → ℝ), Nonempty (Manifold.Orientation 𝓘(ℝ, Fin 2 → ℝ) M (Fin 2)) ∧
      ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ f ∧
      IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) f 0 ∧
      ∃ e : Core F pkg.endRadius.radius ≃ₜ {x | f x ≤ 0}, ∀ x,
        f (e x).val = 0 ↔ ‖x.val.val‖ = pkg.endRadius.radius ∨
          x.val.val ∈ ⋃ j, F.chart j '' sphere (0 : E4) 1 :=
  exists_regular_core_of_strict_cut F pkg.endRadius.pos pkg.inner_lt_radius
    pkg.balls_inside pkg.cone_eq

/-- Capping a single sheet `c` with punctures in bijection with its strict-core boundary components
yields evenness of `exponentNumerator F (endRadius F).outputSheet c` (F l.590–598, 1294–1306). -/
theorem even_exponentNumerator_of_boundaryCapping (pkg : StrictCorePackage F) (c : Sheet F)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (Fin 2 → ℝ) M] [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M]
    (o : HomologicalOrientation M (Fin 2 → ℝ) 2) {P : Set M} (hP : P.Finite)
    (sheet : {x : F.surface.carrier // ConnectedComponents.mk x = c} ≃ₕ ↥Pᶜ)
    (points : P ≃ _root_.ConnectedComponents
      {x : CoreBoundary pkg.endRadius // ConnectedComponents.mk x.val.val = c}) :
    Even (exponentNumerator F (LeeFilling.endRadius F).outputSheet c) := by
  have hout := pkg.endRadius.outputSheet_eq (LeeFilling.endRadius F)
  have h := even_exponentNumerator_of_capping F pkg.endRadius.outputSheet c o hP sheet
    (points.trans (pkg.sheetBoundaryComponents c))
  rw [hout] at h
  exact h

/-- Every individual sheet of the strict cutoff core has finite surface type (F l.1294–1306). -/
theorem finiteSurfaceType_coreSheet (pkg : StrictCorePackage F) (c : Sheet F) :
    FiniteSurfaceType {x : Core F pkg.endRadius.radius // ConnectedComponents.mk x.val = c} :=
  FiniteSurfaceType.of_equiv (pkg.endRadius.coreSheetHomotopyEquiv c).symm
    (finiteSurfaceType_sheetUnion F (fun c' => c' = c))

end StrictCorePackage

/-- For any conical cutoff `e` and any sheet `c : Sheet F` (without assuming connectedness), the
sheet on the compact core has finite surface type and its cellular Euler characteristic equals
`sheetEuler F c` (F l.1294–1306, 1351–1354). -/
theorem sheetEuler_eq_eulerChar_coreSheet {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) (e : EndRadius F) (c : Sheet F) :
    letI := (FiniteSurfaceType.of_equiv (e.coreSheetHomotopyEquiv c).symm
      (finiteSurfaceType_sheetUnion F (fun c' => c' = c))).finiteCW
    sheetEuler F c =
      eulerChar {x : Core F e.radius // ConnectedComponents.mk x.val = c} := by
  classical
  let hS := finiteSurfaceType_sheetUnion F (fun c' => c' = c)
  let := hS.finiteCW
  let := (FiniteSurfaceType.of_equiv (e.coreSheetHomotopyEquiv c).symm hS).finiteCW
  let := Fintype.ofFinite (Sheet F)
  have hE : eulerChar {x : F.surface.carrier // ConnectedComponents.mk x = c} =
      sheetEuler F c := by
    have h := eulerChar_sheetUnion F (fun c' => c' = c)
    have hsing : ∑ c' ∈ Finset.univ.filter (fun c' => c' = c), sheetEuler F c' =
        sheetEuler F c := by
      rw [Finset.sum_eq_single c]
      · intro c' hc' hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
        exact (hne hc').elim
      · simp
    exact h.trans hsing
  exact hE.symm.trans (e.coreSheetHomotopyEquiv c).eulerChar_eq

open Classical in
/-- The Euler characteristic of the whole punctured surface carrier is the sum of `sheetEuler`
over all sheets (F l.1294–1306, 1351–1354). -/
theorem eulerChar_carrier_eq_sum_sheetEuler {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) :
    letI := (finiteSurfaceType_carrier F).finiteCW
    letI := Fintype.ofFinite (Sheet F)
    eulerChar F.surface.carrier = ∑ c : Sheet F, sheetEuler F c := by
  let := (finiteSurfaceType_carrier F).finiteCW
  let := (finiteSurfaceType_sheetUnion F (fun _ => True)).finiteCW
  let := Fintype.ofFinite (Sheet F)
  let eqv : F.surface.carrier ≃ₜ {x : F.surface.carrier // True} :=
    (Homeomorph.Set.univ F.surface.carrier).symm
  have h1 := eqv.toHomotopyEquiv.eulerChar_eq
  have h2 := eulerChar_sheetUnion F (fun _ => True)
  simpa only [Finset.filter_true] using h1.trans h2

open Classical in
/-- The Euler characteristic of any conical core `Core F e.radius` equals the sum of `sheetEuler`
over all sheets of `F` (F l.1294–1306, 1351–1354). -/
theorem eulerChar_core_eq_sum_sheetEuler {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) (e : EndRadius F) :
    letI := (finiteSurfaceType_core F e).finiteCW
    letI := Fintype.ofFinite (Sheet F)
    eulerChar (Core F e.radius) = ∑ c : Sheet F, sheetEuler F c := by
  let := (finiteSurfaceType_carrier F).finiteCW
  let := (finiteSurfaceType_core F e).finiteCW
  let := Fintype.ofFinite (Sheet F)
  exact e.coreHomotopyEquiv.symm.eulerChar_eq.trans (eulerChar_carrier_eq_sum_sheetEuler F)

open Classical in
private theorem sum_card_fiber_univ {A S : Type} [Finite A] [Finite S] (f : A → S) :
    letI := Fintype.ofFinite S
    ∑ s : S, Nat.card {x : A // f x = s} = Nat.card A := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite A
  let e : A ≃ Σ s : S, {x : A // f x = s} :=
    { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨s, ⟨x, rfl⟩⟩
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Nat.card_eq_fintype_card (α := {x : A // f x = s})

open Classical in
/-- The sum of the Ren–Willis equation (12) exponent numerators over all sheets of `F` equals
`−χ(F) + #outgoing − #incoming` (F l.1294–1306; Ren–Willis (12)). -/
theorem sum_exponentNumerator_eq {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) :
    letI := (finiteSurfaceType_carrier F).finiteCW
    letI := Fintype.ofFinite (Sheet F)
    ∑ c : Sheet F, exponentNumerator F (endRadius F).outputSheet c =
      -(eulerChar F.surface.carrier) + (Nat.card (LinkComponent L) : ℤ) -
        Nat.card (InputCircle F) := by
  let := (finiteSurfaceType_carrier F).finiteCW
  let := Fintype.ofFinite (Sheet F)
  unfold exponentNumerator
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Nat.cast_sum]
  rw [← eulerChar_carrier_eq_sum_sheetEuler F,
    sum_card_fiber_univ (endRadius F).outputSheet,
    sum_card_fiber_univ (fun z : InputCircle F => inputSheet F z.1 z.2)]

open Classical in
/-- Global Euler parity: if every sheet of `F` has even exponent numerator, then
`−χ(F) + #outgoing − #incoming` is even (F l.1294–1306; Ren–Willis (12)). -/
theorem even_global_exponentNumerator {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) (hF : HasEvenExponents F) :
    letI := (finiteSurfaceType_carrier F).finiteCW
    Even (-(eulerChar F.surface.carrier) + (Nat.card (LinkComponent L) : ℤ) -
      Nat.card (InputCircle F)) := by
  let := (finiteSurfaceType_carrier F).finiteCW
  let := Fintype.ofFinite (Sheet F)
  rw [← sum_exponentNumerator_eq F]
  have hsum : ∀ s : Finset (Sheet F),
      Even (∑ c ∈ s, exponentNumerator F (endRadius F).outputSheet c) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hF a).add ih
  exact hsum Finset.univ

/-! #### Functoriality of `sheetEquiv` and full isotopy invariance -/

/-- `sheetEquiv` sends the identity homeomorphism to the identity bijection on sheets. -/
@[simp] theorem sheetEquiv_refl {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L) :
    sheetEquiv (Homeomorph.refl F.surface.carrier) = Equiv.refl (Sheet F) := by
  ext c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

/-- `sheetEquiv` respects composition of surface homeomorphisms. -/
theorem sheetEquiv_trans {H : FramedLink → Type} {L : FramedLink}
    {B C D : BallFilling H L}
    (d₁ : B.surface.carrier ≃ₜ C.surface.carrier)
    (d₂ : C.surface.carrier ≃ₜ D.surface.carrier) :
    sheetEquiv (d₁.trans d₂) = (sheetEquiv d₁).trans (sheetEquiv d₂) := by
  ext c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

/-- `sheetEquiv` respects inverses of surface homeomorphisms. -/
theorem sheetEquiv_symm {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} (d : B.surface.carrier ≃ₜ D.surface.carrier) :
    sheetEquiv d.symm = (sheetEquiv d).symm := by
  ext c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

/-- Isotopic ball fillings have the same number of connected sheets (F l.1294–1306). -/
theorem card_sheet_eq_of_isotopic {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin D.n}
    (motion : B.IsotopicAlong D Φ e) :
    Nat.card (Sheet B) = Nat.card (Sheet D) :=
  Nat.card_congr (sheetEquiv (carrierIso motion))

/-- Transport link components on input sphere `i` across an isotopy `B.IsotopicAlong D Φ e`. -/
def inputEquivOfIsotopic {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin D.n}
    (motion : B.IsotopicAlong D Φ e) (i : Fin B.n) :
    LinkComponent (B.link i) ≃ LinkComponent (D.link (e i)) :=
  linkComponentCast (congrArg Sigma.fst (motion.2.1 i).symm)

/-- Naturality of input-sphere sheet incidence under an isotopy of collared fillings
(F l.199–209, 1302–1306). -/
theorem inputSheet_isotopic_natural {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin D.n}
    (motion : B.IsotopicAlong D Φ e) (i : Fin B.n) (c : LinkComponent (B.link i)) :
    sheetEquiv (carrierIso motion) (inputSheet B i c) =
      inputSheet D (e i) (inputEquivOfIsotopic motion i c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let h : B.link i = D.link (e i) := congrArg Sigma.fst (motion.2.1 i).symm
  change sheetEquiv (carrierIso motion) (inputSheet B i (.mk x)) =
    inputSheet D (e i) (linkComponentCast h (.mk x))
  rw [linkComponentCast_mk h x]
  exact input_component_eq motion i _ _ rfl

private theorem card_fiber_equiv {A A' S S' : Type} (a : A ≃ A') (s : S ≃ S')
    (f : A → S) (g : A' → S') (h : ∀ x, s (f x) = g (a x)) (c : S) :
    Nat.card {x // f x = c} = Nat.card {y // g y = s c} :=
  Nat.card_congr (a.subtypeEquiv fun x => by rw [← h, s.injective.eq_iff])

/-- The integer exponent numerator of each sheet is invariant under ambient isotopy of collared
fillings (F l.1294–1306; Ren–Willis equation (12)). -/
theorem exponentNumerator_eq_of_isotopic {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin D.n}
    (motion : B.IsotopicAlong D Φ e) (b : EndRadius B) (d : EndRadius D) (c : Sheet B) :
    exponentNumerator B b.outputSheet c =
      exponentNumerator D d.outputSheet (sheetEquiv (carrierIso motion) c) := by
  let s := sheetEquiv (carrierIso motion)
  let a : InputCircle B ≃ InputCircle D := Equiv.sigmaCongr e (inputEquivOfIsotopic motion)
  have hi := card_fiber_equiv a s (fun x : InputCircle B => inputSheet B x.1 x.2)
    (fun y : InputCircle D => inputSheet D y.1 y.2)
    (fun x => inputSheet_isotopic_natural motion x.1 x.2) c
  have ho := card_fiber_equiv (Equiv.refl _) s b.outputSheet d.outputSheet
    (output_component_eq motion b d) c
  rw [exponentNumerator, exponentNumerator, sheetEuler_eq (carrierIso motion), hi, ho]

/-- Per-sheet exponent parity `HasEvenExponents` is invariant under every compactly supported
ambient isotopy of collared fillings (F l.1294–1306; Ren–Willis (12)). -/
theorem hasEvenExponents_iff_of_isotopic {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin D.n}
    (motion : B.IsotopicAlong D Φ e) :
    HasEvenExponents B ↔ HasEvenExponents D := by
  constructor
  · intro hB d
    obtain ⟨c, rfl⟩ := (sheetEquiv (carrierIso motion)).surjective d
    rw [← exponentNumerator_eq_of_isotopic motion (endRadius B) (endRadius D) c]
    exact hB c
  · intro hD c
    rw [exponentNumerator_eq_of_isotopic motion (endRadius B) (endRadius D) c]
    exact hD (sheetEquiv (carrierIso motion) c)

open Classical in
/-- The sum of sheet Euler numbers is invariant under isotopy of collared fillings
(F l.1294–1306). -/
theorem sum_sheetEuler_eq_of_isotopic {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin D.n}
    (motion : B.IsotopicAlong D Φ e) :
    letI := Fintype.ofFinite (Sheet B)
    letI := Fintype.ofFinite (Sheet D)
    ∑ c : Sheet B, sheetEuler B c = ∑ c : Sheet D, sheetEuler D c := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet D)
  refine Fintype.sum_equiv (sheetEquiv (carrierIso motion)) _ _ fun c => ?_
  exact sheetEuler_eq (carrierIso motion) c

/-- The cellular Euler characteristic of the punctured surface carrier is invariant under isotopy
(F l.1294–1306). -/
theorem eulerChar_carrier_eq_of_isotopic {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin D.n}
    (motion : B.IsotopicAlong D Φ e) :
    letI := (finiteSurfaceType_carrier B).finiteCW
    letI := (finiteSurfaceType_carrier D).finiteCW
    eulerChar B.surface.carrier = eulerChar D.surface.carrier := by
  let := (finiteSurfaceType_carrier B).finiteCW
  let := (finiteSurfaceType_carrier D).finiteCW
  exact (carrierIso motion).toHomotopyEquiv.eulerChar_eq

/-- Unfiltered Lee evaluation depends only on the isotopy class `B.Isotopic D` (F l.1294–1306). -/
theorem evaluate_eq_of_isotopic {L : FramedLink} {B D : BallFilling Label L}
    (h : B.Isotopic D) : evaluate B = evaluate D := by
  obtain ⟨Φ, e, motion⟩ := h
  exact evaluate_isotopic motion

/-- Reindexing the input balls of a labelled filling leaves its unfiltered Lee evaluation
unchanged (there are no Koszul signs in the unfiltered orientation sum) (F l.1294–1306). -/
theorem evaluate_reindex {L : FramedLink} (B : BallFilling Label L) (e : Equiv.Perm (Fin B.n)) :
    evaluate (B.reindex e) = evaluate B :=
  evaluate_isotopic (Filling.reindex_isotopicAlong B e)

/-- Reindexing input balls preserves per-sheet exponent parity `HasEvenExponents`
(F l.1294–1306). -/
theorem hasEvenExponents_reindex {H : FramedLink → Type} {L : FramedLink}
    (B : BallFilling H L) (e : Equiv.Perm (Fin B.n)) :
    HasEvenExponents (B.reindex e) ↔ HasEvenExponents B :=
  hasEvenExponents_iff_of_isotopic (Filling.reindex_isotopicAlong B e)

/-! #### Thickened collar open cover & global Mayer–Vietoris Euler additivity -/

/-- A bundled Mayer–Vietoris open cover of a collared graft `B.IsSubstAlong i G D a`,
packaging the thickened outer and inner pieces and their seam-link overlap from `LeeCollarCover`
(F l.1294–1306, 1351–1354). -/
structure GraftOpenCoverData {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}
    (hG : G.IsInUnitBall) (b : EndRadius B) where
  /-- Thickened outer open set in `D.surface.carrier`. -/
  outerSet : Set D.surface.carrier
  /-- Thickened inner open set in `D.surface.carrier`. -/
  innerSet : Set D.surface.carrier
  isOpen_outer : IsOpen outerSet
  isOpen_inner : IsOpen innerSet
  union_eq_univ : outerSet ∪ innerSet = univ
  /-- Homotopy equivalence identifying the thickened outer piece with `Core B b.radius`. -/
  outerEquiv : outerSet ≃ₕ Core B b.radius
  /-- Homotopy equivalence identifying the thickened inner piece with the unit core of `G`. -/
  innerEquiv : innerSet ≃ₕ Core G (unitEndRadius hG).radius
  /-- Homotopy equivalence identifying the overlap with the seam link support. -/
  overlapEquiv : ↥(outerSet ∩ innerSet) ≃ₕ linkSupport (B.link i)

namespace GraftOpenCoverData

variable {H : FramedLink → Type} {L : FramedLink}
  {B D : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}
  {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}

/-- Every collared graft with `G.IsInUnitBall` admits a `GraftOpenCoverData`
(F l.1294–1306, 1351–1354). -/
theorem exists_cover (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall) (b : EndRadius B) :
    Nonempty (GraftOpenCoverData (B := B) (D := D) (i := i) (G := G) hG b) := by
  obtain ⟨U, V, hU, hV, hUV, ⟨eU⟩, ⟨eV⟩, ⟨eW⟩⟩ := exists_graft_openCover graft hG b
  exact ⟨⟨U, V, hU, hV, hUV, eU, eV, eW⟩⟩

/-- The thickened outer piece of a graft cover has finite surface type (F l.1294–1306). -/
theorem finiteSurfaceType_outer {hG : G.IsInUnitBall} {b : EndRadius B}
    (cov : GraftOpenCoverData (B := B) (D := D) (i := i) (G := G) hG b) :
    FiniteSurfaceType cov.outerSet :=
  FiniteSurfaceType.of_equiv cov.outerEquiv (finiteSurfaceType_core B b)

/-- The thickened inner piece of a graft cover has finite surface type (F l.1294–1306). -/
theorem finiteSurfaceType_inner {hG : G.IsInUnitBall} {b : EndRadius B}
    (cov : GraftOpenCoverData (B := B) (D := D) (i := i) (G := G) hG b) :
    FiniteSurfaceType cov.innerSet :=
  FiniteSurfaceType.of_equiv cov.innerEquiv (finiteSurfaceType_core G (unitEndRadius hG))

/-- The seam overlap of a graft cover has finite CW type and Euler characteristic zero, for any
(possibly empty or multi-circle) framed seam link `B.link i` (F l.582–586, 1294–1306). -/
theorem eulerChar_overlap_zero {hG : G.IsInUnitBall} {b : EndRadius B}
    (cov : GraftOpenCoverData (B := B) (D := D) (i := i) (G := G) hG b) :
    ∃ _ : FiniteCWType ↥(cov.outerSet ∩ cov.innerSet),
      eulerChar ↥(cov.outerSet ∩ cov.innerSet) = 0 := by
  obtain ⟨hfin, hzero⟩ := eulerChar_linkSupport_clopen (B.link i) (fun _ => True)
  let eqv : linkSupport (B.link i) ≃ₜ {z : linkSupport (B.link i) // True} :=
    (Homeomorph.Set.univ _).symm
  let tot := cov.overlapEquiv.trans eqv.toHomotopyEquiv
  let := hfin
  let := tot.finiteCWType
  exact ⟨tot.finiteCWType, tot.eulerChar_eq.trans hzero⟩

/-- Mayer–Vietoris total Euler additivity directly from `GraftOpenCoverData`
(F l.1294–1306, 1351–1354). -/
theorem eulerChar_carrier_add {hG : G.IsInUnitBall} {b : EndRadius B}
    (cov : GraftOpenCoverData (B := B) (D := D) (i := i) (G := G) hG b) :
    letI := (finiteSurfaceType_carrier D).finiteCW
    letI := (finiteSurfaceType_carrier B).finiteCW
    letI := (finiteSurfaceType_carrier G).finiteCW
    eulerChar D.surface.carrier = eulerChar B.surface.carrier + eulerChar G.surface.carrier := by
  let := (finiteSurfaceType_carrier D).finiteCW
  let := (finiteSurfaceType_carrier B).finiteCW
  let := (finiteSurfaceType_carrier G).finiteCW
  let := (finiteSurfaceType_core B b).finiteCW
  let := (finiteSurfaceType_core G (unitEndRadius hG)).finiteCW
  let := cov.finiteSurfaceType_outer.finiteCW
  let := cov.finiteSurfaceType_inner.finiteCW
  obtain ⟨_, hWzero⟩ := cov.eulerChar_overlap_zero
  have hMV := eulerChar_add_eulerChar_inter_of_union_eq_univ
    cov.isOpen_outer cov.isOpen_inner cov.union_eq_univ
  rw [hWzero, add_zero, cov.outerEquiv.eulerChar_eq, cov.innerEquiv.eulerChar_eq,
    b.coreHomotopyEquiv.symm.eulerChar_eq,
    (unitEndRadius hG).coreHomotopyEquiv.symm.eulerChar_eq] at hMV
  exact hMV

end GraftOpenCoverData

/-- **Global Euler additivity for arbitrary multi-sheet, multi-circle grafts:**
`χ(D) = χ(B) + χ(G)` on the punctured surface carriers (F l.1294–1306, 1351–1354). -/
theorem eulerChar_graft_carrier {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}
    {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall) :
    letI := (finiteSurfaceType_carrier D).finiteCW
    letI := (finiteSurfaceType_carrier B).finiteCW
    letI := (finiteSurfaceType_carrier G).finiteCW
    eulerChar D.surface.carrier = eulerChar B.surface.carrier + eulerChar G.surface.carrier := by
  obtain ⟨cov⟩ := GraftOpenCoverData.exists_cover graft hG (endRadius B)
  exact cov.eulerChar_carrier_add

/-- **Global core Euler additivity:** for any end cutoffs on `B`, `G`, and `D`, the compact core
Euler characteristics satisfy `χ(Core D) = χ(Core B) + χ(Core G)` (F l.1294–1306, 1351–1354). -/
theorem eulerChar_graft_core {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}
    {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (b : EndRadius B) (g : EndRadius G) (d : EndRadius D) :
    letI := (finiteSurfaceType_core D d).finiteCW
    letI := (finiteSurfaceType_core B b).finiteCW
    letI := (finiteSurfaceType_core G g).finiteCW
    eulerChar (Core D d.radius) = eulerChar (Core B b.radius) + eulerChar (Core G g.radius) := by
  let := (finiteSurfaceType_carrier D).finiteCW
  let := (finiteSurfaceType_carrier B).finiteCW
  let := (finiteSurfaceType_carrier G).finiteCW
  let := (finiteSurfaceType_core D d).finiteCW
  let := (finiteSurfaceType_core B b).finiteCW
  let := (finiteSurfaceType_core G g).finiteCW
  rw [d.coreHomotopyEquiv.symm.eulerChar_eq, b.coreHomotopyEquiv.symm.eulerChar_eq,
    g.coreHomotopyEquiv.symm.eulerChar_eq]
  exact eulerChar_graft_carrier graft hG

open Classical in
/-- Total sum of sheet Euler numbers is additive under arbitrary multi-sheet, multi-circle
grafting (F l.1294–1306, 1351–1354). -/
theorem sum_sheetEuler_graft {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}
    {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall) :
    letI := Fintype.ofFinite (Sheet D)
    letI := Fintype.ofFinite (Sheet B)
    letI := Fintype.ofFinite (Sheet G)
    ∑ d : Sheet D, sheetEuler D d =
      (∑ b : Sheet B, sheetEuler B b) + (∑ g : Sheet G, sheetEuler G g) := by
  let := (finiteSurfaceType_carrier D).finiteCW
  let := (finiteSurfaceType_carrier B).finiteCW
  let := (finiteSurfaceType_carrier G).finiteCW
  let := Fintype.ofFinite (Sheet D)
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  rw [← eulerChar_carrier_eq_sum_sheetEuler D, ← eulerChar_carrier_eq_sum_sheetEuler B,
    ← eulerChar_carrier_eq_sum_sheetEuler G]
  exact eulerChar_graft_carrier graft hG

end FiniteSurfaceParityAndIsotopy

/-! ### Section 2: Single- & Multi-Circle Lee Graft Geometry and Graft Evaluation Laws -/

section MultiGraftAssembly

/-- Transparent transport of a Lee orientation label along an equality of framed links. -/
def castLabel {K₁ K₂ : FramedLink} (h : K₁ = K₂) (w : Label K₁) : Label K₂ :=
  fun s => w (s ∘ linkComponentCast h)

@[simp] theorem castLabel_rfl {K : FramedLink} (w : Label K) :
    castLabel rfl w = w := rfl

private theorem tag_eq_of_castLabel {K₁ K₂ : FramedLink} (h : K₁ = K₂) (w : Label K₁) :
    (⟨K₂, castLabel h w⟩ : Σ K, Label K) = ⟨K₁, w⟩ := by
  subst h
  rfl

/-- Bundled geometric data for a collared ball substitution `B.IsSubstAlong i G D a` with `G`
collared inside the unit ball (F l.1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)). -/
structure MultiGraftPackage {H : FramedLink → Type} {L : FramedLink}
    (B D : BallFilling H L) (i : Fin B.n) (G : BallFilling H (B.link i))
    (a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n) where
  /-- Geometric ball-substitution certificate. -/
  graft : B.IsSubstAlong i G D a
  /-- Unit-ball collar certificate on the inserted filling `G`. -/
  inUnitBall : G.IsInUnitBall

namespace MultiGraftPackage

variable {H : FramedLink → Type} {L : FramedLink}
  {B D : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}
  {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}

/-- The canonical unit end cutoff on the inserted filling `G`. -/
def unitEnd (P : MultiGraftPackage B D i G a) : EndRadius G :=
  unitEndRadius P.inUnitBall

/-- The seam homeomorphism identifying `linkSupport (B.link i)` with the intersection of the
outer and inserted carriers (F l.1294–1306). -/
@[no_expose] def seamHomeomorph (P : MultiGraftPackage B D i G a) :
    linkSupport (B.link i) ≃ₜ
      ↥(B.surface.carrier ∩ B.chart i '' (G.surface.carrier ∩ closedBall 0 1)) :=
  graftSeamHomeomorph P.inUnitBall

/-- The sheet-gluing pushout bijection `Quot (GraftRel B i G) ≃ Sheet D` (F l.1294–1306). -/
@[no_expose] def sheetQuotient (P : MultiGraftPackage B D i G a) :
    Quot (GraftRel B i G) ≃ Sheet D :=
  sheetQuotientEquiv P.graft P.inUnitBall

/-- The orientation-coloring bijection between `Sheet D → Bool` and seam-compatible pairs
`(Sheet B → Bool) × (Sheet G → Bool)` (Ren–Willis Prop. 2.8(5)). -/
@[no_expose] def orientations (P : MultiGraftPackage B D i G a) :
    (Sheet D → Bool) ≃
      {p : (Sheet B → Bool) × (Sheet G → Bool) //
        ∀ c : LinkComponent (B.link i),
          p.1 (inputSheet B i c) = p.2 ((endRadius G).outputSheet c)} :=
  graftOrientations P.graft P.inUnitBall

/-- **Universal property of the sheet-gluing pushout:** any pair of maps `fB : Sheet B → α` and
`fG : Sheet G → α` agreeing along every seam circle descends to a map `Sheet D → α`
(F l.1294–1306). -/
@[no_expose] def sheetPushoutLift (P : MultiGraftPackage B D i G a) {α : Type*}
    (fB : Sheet B → α) (fG : Sheet G → α)
    (hseam : ∀ c : LinkComponent (B.link i),
      fB (inputSheet B i c) = fG ((endRadius G).outputSheet c)) :
    Sheet D → α :=
  Quot.lift (Sum.elim fB fG) (by
    rintro (b | g) (b' | g') h
    · exact h.elim
    · obtain ⟨c, rfl, rfl⟩ := h
      exact hseam c
    · exact h.elim
    · exact h.elim) ∘ (sheetQuotientEquiv P.graft P.inUnitBall).symm

/-- `sheetPushoutLift` restricts along `graftSheetB` to `fB`. -/
theorem sheetPushoutLift_graftSheetB (P : MultiGraftPackage B D i G a) {α : Type*}
    (fB : Sheet B → α) (fG : Sheet G → α)
    (hseam : ∀ c : LinkComponent (B.link i),
      fB (inputSheet B i c) = fG ((endRadius G).outputSheet c))
    (b : Sheet B) :
    P.sheetPushoutLift fB fG hseam (graftSheetB P.graft b) = fB b := by
  change Quot.lift (Sum.elim fB fG) _
    ((sheetQuotientEquiv P.graft P.inUnitBall).symm (graftSheetB P.graft b)) = fB b
  rw [← sheetQuotientEquiv_inl P.graft P.inUnitBall b, Equiv.symm_apply_apply]
  rfl

/-- `sheetPushoutLift` restricts along `graftSheetG` to `fG`. -/
theorem sheetPushoutLift_graftSheetG (P : MultiGraftPackage B D i G a) {α : Type*}
    (fB : Sheet B → α) (fG : Sheet G → α)
    (hseam : ∀ c : LinkComponent (B.link i),
      fB (inputSheet B i c) = fG ((endRadius G).outputSheet c))
    (g : Sheet G) :
    P.sheetPushoutLift fB fG hseam (graftSheetG P.graft P.inUnitBall g) = fG g := by
  change Quot.lift (Sum.elim fB fG) _
    ((sheetQuotientEquiv P.graft P.inUnitBall).symm (graftSheetG P.graft P.inUnitBall g)) = fG g
  rw [← sheetQuotientEquiv_inr P.graft P.inUnitBall g, Equiv.symm_apply_apply]
  rfl

/-- Uniqueness of the pushout descent on `Sheet D`. -/
theorem sheetPushoutLift_unique (P : MultiGraftPackage B D i G a) {α : Type*}
    (fD₁ fD₂ : Sheet D → α)
    (hB : ∀ b : Sheet B, fD₁ (graftSheetB P.graft b) = fD₂ (graftSheetB P.graft b))
    (hG : ∀ g : Sheet G, fD₁ (graftSheetG P.graft P.inUnitBall g) =
      fD₂ (graftSheetG P.graft P.inUnitBall g)) :
    fD₁ = fD₂ := by
  funext d
  obtain ⟨q, rfl⟩ := (sheetQuotientEquiv P.graft P.inUnitBall).surjective d
  refine Quot.inductionOn q ?_
  rintro (b | g)
  · rw [sheetQuotientEquiv_inl]
    exact hB b
  · rw [sheetQuotientEquiv_inr]
    exact hG g

/-- Every sheet of the graft `D` comes from either a sheet of `B` or a sheet of `G`
(F l.1294–1306). -/
theorem sheet_mem_range_graftB_or_graftG (P : MultiGraftPackage B D i G a) (d : Sheet D) :
    (∃ b : Sheet B, graftSheetB P.graft b = d) ∨
      (∃ g : Sheet G, graftSheetG P.graft P.inUnitBall g = d) := by
  obtain ⟨q, rfl⟩ := (sheetQuotientEquiv P.graft P.inUnitBall).surjective d
  refine Quot.inductionOn q ?_
  rintro (b | g)
  · exact .inl ⟨b, (sheetQuotientEquiv_inl P.graft P.inUnitBall b).symm⟩
  · exact .inr ⟨g, (sheetQuotientEquiv_inr P.graft P.inUnitBall g).symm⟩

/-- When `B`, `G`, and `D` are connected, the general multi-sheet orientation bijection
`graftOrientations` agrees on the underlying pair of functions with `connectedGraftOrientations`
(Ren–Willis Prop. 2.8(5)). -/
theorem orientations_eq_connectedGraftOrientations (P : MultiGraftPackage B D i G a)
    [Unique (Sheet B)] [Unique (Sheet G)] [Unique (Sheet D)] (sD : Sheet D → Bool) :
    (P.orientations sD).val = (connectedGraftOrientations (B := B) (G := G) (D := D) sD).val := by
  apply Prod.ext
  · funext b
    change (graftOrientations P.graft P.inUnitBall sD).val.1 b = sD default
    rw [graftOrientations_apply_fst]
    exact congrArg sD (Subsingleton.elim _ _)
  · funext g
    change (graftOrientations P.graft P.inUnitBall sD).val.2 g = sD default
    rw [graftOrientations_apply_snd]
    exact congrArg sD (Subsingleton.elim _ _)

open Classical in
/-- Global sum of exponent numerators is additive under arbitrary multi-sheet, multi-circle
grafting (F l.1294–1306; Ren–Willis equation (12)). -/
theorem sum_exponentNumerator_graft (P : MultiGraftPackage B D i G a) :
    letI := Fintype.ofFinite (Sheet D)
    letI := Fintype.ofFinite (Sheet B)
    letI := Fintype.ofFinite (Sheet G)
    ∑ d : Sheet D, exponentNumerator D (endRadius D).outputSheet d =
      (∑ b : Sheet B, exponentNumerator B (endRadius B).outputSheet b) +
      (∑ g : Sheet G, exponentNumerator G (endRadius G).outputSheet g) := by
  let := Fintype.ofFinite (Sheet D)
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  calc ∑ d : Sheet D, exponentNumerator D (endRadius D).outputSheet d
      = ∑ d : Sheet D,
          ((∑ b ∈ Finset.univ.filter (fun b => graftSheetB P.graft b = d),
            exponentNumerator B (endRadius B).outputSheet b) +
          (∑ g ∈ Finset.univ.filter (fun g => graftSheetG P.graft P.inUnitBall g = d),
            exponentNumerator G (endRadius G).outputSheet g)) :=
        Finset.sum_congr rfl fun d _ => exponentNumerator_graft_component P.graft P.inUnitBall d
    _ = (∑ d : Sheet D, ∑ b ∈ Finset.univ.filter (fun b => graftSheetB P.graft b = d),
          exponentNumerator B (endRadius B).outputSheet b) +
        (∑ d : Sheet D, ∑ g ∈ Finset.univ.filter (fun g => graftSheetG P.graft P.inUnitBall g = d),
          exponentNumerator G (endRadius G).outputSheet g) := Finset.sum_add_distrib
    _ = (∑ b : Sheet B, exponentNumerator B (endRadius B).outputSheet b) +
        (∑ g : Sheet G, exponentNumerator G (endRadius G).outputSheet g) := by
        rw [Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := graftSheetB P.graft)
          (fun _ _ => Finset.mem_univ _),
          Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
            (g := graftSheetG P.graft P.inUnitBall) (fun _ _ => Finset.mem_univ _)]

open Classical in
/-- Global sum of Ren–Willis equation (12) exponents is additive under multi-sheet, multi-circle
grafting whenever both pieces have per-sheet parity (F l.1294–1306; Ren–Willis (12)). -/
theorem sum_exponent_graft (P : MultiGraftPackage B D i G a)
    (hB : HasEvenExponents B) (hG : HasEvenExponents G) :
    letI := Fintype.ofFinite (Sheet D)
    letI := Fintype.ofFinite (Sheet B)
    letI := Fintype.ofFinite (Sheet G)
    ∑ d : Sheet D, exponent D (endRadius D).outputSheet d =
      (∑ b : Sheet B, exponent B (endRadius B).outputSheet b) +
      (∑ g : Sheet G, exponent G (endRadius G).outputSheet g) := by
  let := Fintype.ofFinite (Sheet D)
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  calc ∑ d : Sheet D, exponent D (endRadius D).outputSheet d
      = ∑ d : Sheet D,
          ((∑ b ∈ Finset.univ.filter (fun b => graftSheetB P.graft b = d),
            exponent B (endRadius B).outputSheet b) +
          (∑ g ∈ Finset.univ.filter (fun g => graftSheetG P.graft P.inUnitBall g = d),
            exponent G (endRadius G).outputSheet g)) :=
        Finset.sum_congr rfl fun d _ =>
          exponent_graft_component P.graft P.inUnitBall hB hG d
    _ = (∑ d : Sheet D, ∑ b ∈ Finset.univ.filter (fun b => graftSheetB P.graft b = d),
          exponent B (endRadius B).outputSheet b) +
        (∑ d : Sheet D, ∑ g ∈ Finset.univ.filter (fun g => graftSheetG P.graft P.inUnitBall g = d),
          exponent G (endRadius G).outputSheet g) := Finset.sum_add_distrib
    _ = (∑ b : Sheet B, exponent B (endRadius B).outputSheet b) +
        (∑ g : Sheet G, exponent G (endRadius G).outputSheet g) := by
        rw [Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := graftSheetB P.graft)
          (fun _ _ => Finset.mem_univ _),
          Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
            (g := graftSheetG P.graft P.inUnitBall) (fun _ _ => Finset.mem_univ _)]

/-! #### Dual inner (`G`-side) and outer (`B`-side) spectator sheet laws -/

open Classical in
/-- **Inner spectator fiber isolation:** a sheet `g : Sheet G` disjoint from the seam link
`B.link i` (for instance, a closed component inside the inserted unit ball `G`) is merged with
no other sheet of `G` and no sheet of `B` (F l.1294–1306). -/
theorem innerSpectator_fiber (P : MultiGraftPackage B D i G a) (g : Sheet G)
    (hspec : ∀ c : LinkComponent (B.link i), (endRadius G).outputSheet c ≠ g) :
    (∀ g' : Sheet G, graftSheetG P.graft P.inUnitBall g' = graftSheetG P.graft P.inUnitBall g ↔
      g' = g) ∧
    (∀ b : Sheet B, graftSheetB P.graft b ≠ graftSheetG P.graft P.inUnitBall g) := by
  let p : Sheet D → Bool := P.sheetPushoutLift (fun _ => false) (fun g' => decide (g' = g))
    (fun c => by simp [hspec c])
  have hpB (b : Sheet B) : p (graftSheetB P.graft b) = false :=
    P.sheetPushoutLift_graftSheetB _ _ _ b
  have hpG (g' : Sheet G) : p (graftSheetG P.graft P.inUnitBall g') = decide (g' = g) :=
    P.sheetPushoutLift_graftSheetG _ _ _ g'
  refine ⟨fun g' => ⟨fun h => ?_, fun h => h ▸ rfl⟩, fun b h => ?_⟩
  · have := congrArg p h
    rw [hpG g', hpG g] at this
    simpa using this
  · have := congrArg p h
    rw [hpB b, hpG g] at this
    simp at this

/-- An inner spectator sheet `g : Sheet G` disjoint from the seam retains its exact Euler number
in the graft `D` (F l.1294–1306). -/
theorem innerSpectator_sheetEuler (P : MultiGraftPackage B D i G a) (g : Sheet G)
    (hspec : ∀ c : LinkComponent (B.link i), (endRadius G).outputSheet c ≠ g) :
    sheetEuler D (graftSheetG P.graft P.inUnitBall g) = sheetEuler G g := by
  classical
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  obtain ⟨hG', hB'⟩ := P.innerSpectator_fiber g hspec
  rw [sheetEuler_graft_component P.graft P.inUnitBall (graftSheetG P.graft P.inUnitBall g)]
  have hsumB : ∑ b ∈ Finset.univ.filter (fun b => graftSheetB P.graft b =
      graftSheetG P.graft P.inUnitBall g), sheetEuler B b = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact (hB' b hb).elim
  have hsumG : ∑ g' ∈ Finset.univ.filter (fun g' => graftSheetG P.graft P.inUnitBall g' =
      graftSheetG P.graft P.inUnitBall g), sheetEuler G g' = sheetEuler G g := by
    rw [Finset.sum_eq_single g]
    · intro g' hg' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'
      exact (hne ((hG' g').mp hg')).elim
    · simp
  rw [hsumB, hsumG, zero_add]

/-- Given `P : MultiGraftPackage B D i G a`, an inner spectator sheet `g : Sheet G` disjoint
from the seam retains its exact exponent numerator in `D` (F l.1294–1306). -/
theorem innerSpectator_exponentNumerator (P : MultiGraftPackage B D i G a) (g : Sheet G)
    (hspec : ∀ c : LinkComponent (B.link i), (endRadius G).outputSheet c ≠ g) :
    exponentNumerator D (endRadius D).outputSheet (graftSheetG P.graft P.inUnitBall g) =
      exponentNumerator G (endRadius G).outputSheet g := by
  classical
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  obtain ⟨hG', hB'⟩ := P.innerSpectator_fiber g hspec
  rw [exponentNumerator_graft_component P.graft P.inUnitBall (graftSheetG P.graft P.inUnitBall g)]
  have hsumB : ∑ b ∈ Finset.univ.filter (fun b => graftSheetB P.graft b =
      graftSheetG P.graft P.inUnitBall g),
      exponentNumerator B (endRadius B).outputSheet b = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact (hB' b hb).elim
  have hsumG : ∑ g' ∈ Finset.univ.filter (fun g' => graftSheetG P.graft P.inUnitBall g' =
      graftSheetG P.graft P.inUnitBall g),
      exponentNumerator G (endRadius G).outputSheet g' =
      exponentNumerator G (endRadius G).outputSheet g := by
    rw [Finset.sum_eq_single g]
    · intro g' hg' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'
      exact (hne ((hG' g').mp hg')).elim
    · simp
  rw [hsumB, hsumG, zero_add]

/-- Given `P : MultiGraftPackage B D i G a`, an inner spectator sheet `g : Sheet G` disjoint
from the seam retains its Ren–Willis equation (12) exponent in `D` without requiring
`HasEvenExponents` (F l.1294–1306). -/
theorem innerSpectator_exponent (P : MultiGraftPackage B D i G a) (g : Sheet G)
    (hspec : ∀ c : LinkComponent (B.link i), (endRadius G).outputSheet c ≠ g) :
    exponent D (endRadius D).outputSheet (graftSheetG P.graft P.inUnitBall g) =
      exponent G (endRadius G).outputSheet g := by
  simp only [exponent_eq_numerator_div_two]
  rw [P.innerSpectator_exponentNumerator g hspec]

/-- Given `P : MultiGraftPackage B D i G a`, an outer spectator sheet `b : Sheet B` disjoint
from ball `i` retains its exact exponent numerator in `D` (F l.1294–1306). -/
theorem outerSpectator_exponentNumerator (P : MultiGraftPackage B D i G a) (b : Sheet B)
    (hspec : ∀ c : LinkComponent (B.link i), inputSheet B i c ≠ b) :
    exponentNumerator D (endRadius D).outputSheet (graftSheetB P.graft b) =
      exponentNumerator B (endRadius B).outputSheet b := by
  classical
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  obtain ⟨hB', hG'⟩ := spectator_fiber P.graft P.inUnitBall b hspec
  rw [exponentNumerator_graft_component P.graft P.inUnitBall (graftSheetB P.graft b)]
  have hsumB : ∑ b' ∈ Finset.univ.filter (fun b' => graftSheetB P.graft b' =
      graftSheetB P.graft b),
      exponentNumerator B (endRadius B).outputSheet b' =
      exponentNumerator B (endRadius B).outputSheet b := by
    rw [Finset.sum_eq_single b]
    · intro b' hb' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
      exact (hne ((hB' b').mp hb')).elim
    · simp
  have hsumG : ∑ g ∈ Finset.univ.filter (fun g => graftSheetG P.graft P.inUnitBall g =
      graftSheetB P.graft b),
      exponentNumerator G (endRadius G).outputSheet g = 0 := by
    refine Finset.sum_eq_zero fun g hg => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact (hG' g hg).elim
  rw [hsumB, hsumG, add_zero]

/-- Given `P : MultiGraftPackage B D i G a`, an outer spectator sheet `b : Sheet B` disjoint
from ball `i` retains its Ren–Willis equation (12) exponent in `D` without requiring
`HasEvenExponents` (F l.1294–1306). -/
theorem outerSpectator_exponent_unconditional (P : MultiGraftPackage B D i G a) (b : Sheet B)
    (hspec : ∀ c : LinkComponent (B.link i), inputSheet B i c ≠ b) :
    exponent D (endRadius D).outputSheet (graftSheetB P.graft b) =
      exponent B (endRadius B).outputSheet b := by
  simp only [exponent_eq_numerator_div_two]
  rw [P.outerSpectator_exponentNumerator b hspec]

/-! #### Empty-seam (`0`-circle) graft theorems (without parity hypotheses) -/

/-- When the seam link `B.link i` is empty, the number of sheets of `D` is the sum of the numbers
of sheets of `B` and `G` (F l.1294–1306). -/
theorem emptySeam_card_sheet (P : MultiGraftPackage B D i G a)
    [IsEmpty (LinkComponent (B.link i))] :
    Nat.card (Sheet D) = Nat.card (Sheet B) + Nat.card (Sheet G) :=
  (Nat.card_congr (sheetEquivOfEmptySeam P.graft P.inUnitBall).symm).trans Nat.card_sum

/-- On an empty-seam graft, every sheet of `B` is an outer spectator retaining its exact Euler
number and exponent in `D` (F l.1294–1306). -/
theorem emptySeam_sheetEuler_and_exponent_inl (P : MultiGraftPackage B D i G a)
    [IsEmpty (LinkComponent (B.link i))] (b : Sheet B) :
    sheetEuler D (graftSheetB P.graft b) = sheetEuler B b ∧
      exponent D (endRadius D).outputSheet (graftSheetB P.graft b) =
        exponent B (endRadius B).outputSheet b :=
  ⟨spectator_sheetEuler P.graft P.inUnitBall b (fun c => IsEmpty.elim inferInstance c),
    P.outerSpectator_exponent_unconditional b (fun c => IsEmpty.elim inferInstance c)⟩

/-- On an empty-seam graft, every sheet of `G` is an inner spectator retaining its exact Euler
number and exponent in `D` (F l.1294–1306). -/
theorem emptySeam_sheetEuler_and_exponent_inr (P : MultiGraftPackage B D i G a)
    [IsEmpty (LinkComponent (B.link i))] (g : Sheet G) :
    sheetEuler D (graftSheetG P.graft P.inUnitBall g) = sheetEuler G g ∧
      exponent D (endRadius D).outputSheet (graftSheetG P.graft P.inUnitBall g) =
        exponent G (endRadius G).outputSheet g :=
  ⟨P.innerSpectator_sheetEuler g (fun c => IsEmpty.elim inferInstance c),
    P.innerSpectator_exponent g (fun c => IsEmpty.elim inferInstance c)⟩

/-- Explicit empty-seam sheet equivalence sending `.inl b ↦ graftSheetB b` and
`.inr g ↦ graftSheetG g` (F l.1294–1306). -/
def emptySeamSheetEquiv (P : MultiGraftPackage B D i G a)
    [IsEmpty (LinkComponent (B.link i))] :
    Sheet B ⊕ Sheet G ≃ Sheet D where
  toFun := Sum.elim (graftSheetB P.graft) (graftSheetG P.graft P.inUnitBall)
  invFun := P.sheetPushoutLift Sum.inl Sum.inr (fun c => IsEmpty.elim inferInstance c)
  left_inv x := by
    cases x with
    | inl b => exact P.sheetPushoutLift_graftSheetB _ _ _ b
    | inr g => exact P.sheetPushoutLift_graftSheetG _ _ _ g
  right_inv d := by
    obtain ⟨q, rfl⟩ := (sheetQuotientEquiv P.graft P.inUnitBall).surjective d
    refine Quot.inductionOn q ?_
    rintro (b | g)
    · rw [sheetQuotientEquiv_inl, P.sheetPushoutLift_graftSheetB]
      rfl
    · rw [sheetQuotientEquiv_inr, P.sheetPushoutLift_graftSheetG]
      rfl

open Classical in
/-- **Weight multiplicativity on an empty-seam graft:** given `P : MultiGraftPackage B D i G a`
with `[IsEmpty (LinkComponent (B.link i))]`, since `Sheet D ≃ Sheet B ⊕ Sheet G`, the
orientation weight factors as a product without requiring `HasEvenExponents`
(F l.1294–1306; Ren–Willis equation (12)). -/
theorem emptySeam_weight_mul (P : MultiGraftPackage B D i G a)
    [IsEmpty (LinkComponent (B.link i))] (sD : Sheet D → Bool) :
    weight B (endRadius B).outputSheet (sD ∘ graftSheetB P.graft) *
        weight G (endRadius G).outputSheet (sD ∘ graftSheetG P.graft P.inUnitBall) =
      weight D (endRadius D).outputSheet sD := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  let := Fintype.ofFinite (Sheet D)
  let e := P.emptySeamSheetEquiv
  unfold weight
  rw [← e.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun b _ => ?_
    change (if sD (graftSheetB P.graft b) then (-2 : ℚ) else 2) ^
        exponent B (endRadius B).outputSheet b =
      (if sD (graftSheetB P.graft b) then (-2 : ℚ) else 2) ^
        exponent D (endRadius D).outputSheet (graftSheetB P.graft b)
    rw [(P.emptySeam_sheetEuler_and_exponent_inl b).2]
  · refine Finset.prod_congr rfl fun g _ => ?_
    change (if sD (graftSheetG P.graft P.inUnitBall g) then (-2 : ℚ) else 2) ^
        exponent G (endRadius G).outputSheet g =
      (if sD (graftSheetG P.graft P.inUnitBall g) then (-2 : ℚ) else 2) ^
        exponent D (endRadius D).outputSheet (graftSheetG P.graft P.inUnitBall g)
    rw [(P.emptySeam_sheetEuler_and_exponent_inr g).2]

private theorem tag_apply_eq_label {t u : Σ K, Label K} (h : t = u)
    (v : LinkComponent u.1 → Bool) :
    t.2 (v ∘ linkComponentCast (congrArg Sigma.fst h)) = u.2 v := by
  subst u
  rfl

open Classical in
/-- **Empty-seam (`0`-circle) Lee graft law:** given `P : MultiGraftPackage B D i G a` with
`[IsEmpty (LinkComponent (B.link i))]`, grafting a closed filling into an empty input ball
composes the Lee evaluations without requiring `HasEvenExponents`
(F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
theorem emptySeam_evaluate_graft_unconditional {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (P : MultiGraftPackage B D i G a) [IsEmpty (LinkComponent (B.link i))] :
    evaluate D = operation B (Function.update B.label i (evaluate G)) := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  let := Fintype.ofFinite (Sheet D)
  funext o
  change operation D D.label o = operation B (Function.update B.label i (operation G G.label)) o
  rw [operation_apply D (endRadius D), operation_apply B (endRadius B)]
  let e : (Sheet D → Bool) ≃ (Sheet B → Bool) × (Sheet G → Bool) :=
    (graftOrientations P.graft P.inUnitBall).trans
      (Equiv.subtypeUnivEquiv fun _ c => IsEmpty.elim inferInstance c)
  have hRHS :
      (∑ sB : Sheet B → Bool,
        (∏ j : Fin B.n, Function.update B.label i (operation G G.label) j (sB ∘ inputSheet B j)) *
          (if sB ∘ (endRadius B).outputSheet = o then
            weight B (endRadius B).outputSheet sB else 0)) =
      ∑ p : (Sheet B → Bool) × (Sheet G → Bool),
        ((∏ j : {j : Fin B.n // j ≠ i}, B.label j.val (p.1 ∘ inputSheet B j.val)) *
          (∏ k : Fin G.n, G.label k (p.2 ∘ inputSheet G k))) *
        (if p.1 ∘ (endRadius B).outputSheet = o then
          weight B (endRadius B).outputSheet p.1 * weight G (endRadius G).outputSheet p.2
        else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun sB _ => ?_
    have hprodB :
        (∏ j : Fin B.n,
            Function.update B.label i (operation G G.label) j (sB ∘ inputSheet B j)) =
          operation G G.label (sB ∘ inputSheet B i) *
            ∏ j : {j : Fin B.n // j ≠ i}, B.label j.val (sB ∘ inputSheet B j.val) := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by rw [Function.update_of_ne j.property]
    rw [hprodB, operation_apply G (endRadius G), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun sG _ => ?_
    have hvac : sG ∘ (endRadius G).outputSheet = sB ∘ inputSheet B i :=
      funext fun c => IsEmpty.elim inferInstance c
    by_cases ho : sB ∘ (endRadius B).outputSheet = o
    · simp only [hvac, ho, ite_true]
      ring
    · simp only [hvac, ho, ite_true, ite_false]
      ring
  rw [hRHS]
  refine Fintype.sum_equiv e _ _ fun sD => ?_
  have he1 : (e sD).1 = sD ∘ graftSheetB P.graft :=
    graftOrientations_apply_fst P.graft P.inUnitBall sD
  have he2 : (e sD).2 = sD ∘ graftSheetG P.graft P.inUnitBall :=
    graftOrientations_apply_snd P.graft P.inUnitBall sD
  have hout : sD ∘ (endRadius D).outputSheet =
      (sD ∘ graftSheetB P.graft) ∘ (endRadius B).outputSheet :=
    funext fun c => congrArg sD (graft_outputSheet P.graft c)
  have hprod :
      (∏ m : Fin D.n, D.label m (sD ∘ inputSheet D m)) =
        (∏ j : {j : Fin B.n // j ≠ i},
          B.label j.val ((sD ∘ graftSheetB P.graft) ∘ inputSheet B j.val)) *
        (∏ k : Fin G.n, G.label k ((sD ∘ graftSheetG P.graft P.inUnitBall) ∘ inputSheet G k)) := by
    rw [← a.symm.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      have htag := tag_apply_eq_label (P.graft.1 j).1.symm (sD ∘ inputSheet D (a.symm (.inl j)))
      exact htag.symm.trans (congrArg (B.label j.val)
        (funext fun c => congrArg sD (graft_inputSheet_inl P.graft j c)))
    · refine Finset.prod_congr rfl fun k _ => ?_
      have htag := tag_apply_eq_label (P.graft.2.1 k).1.symm (sD ∘ inputSheet D (a.symm (.inr k)))
      exact htag.symm.trans (congrArg (G.label k)
        (funext fun c => congrArg sD (graft_inputSheet_inr P.graft P.inUnitBall k c)))
  rw [he1, he2, hprod, hout, ← P.emptySeam_weight_mul sD]

/-! #### Multilinearity, evaluation laws & two-step operadic associativity -/

/-- Direct `evaluate` form of the general multi-sheet, multi-circle Lee graft law
(F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
theorem evaluate_graft {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (P : MultiGraftPackage B D i G a) (hB : HasEvenExponents B) (hG : HasEvenExponents G) :
    evaluate D = operation B (Function.update B.label i (evaluate G)) :=
  operation_graft P.graft P.inUnitBall hB hG

/-- Direct `evaluate` form discharging per-sheet parity from intrinsic surface capping
(F l.590–598, 1294–1306; Ren–Willis Prop. 2.8(5)). -/
theorem evaluate_graft_of_surfaceCapping {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (P : MultiGraftPackage B D i G a) (cap : SurfaceCappingHypothesis) :
    evaluate D = operation B (Function.update B.label i (evaluate G)) :=
  operation_graft_of_surfaceCapping P.graft P.inUnitBall cap

/-- The general multi-sheet, multi-circle Lee graft law lifts cleanly to disjoint spectator
coordinates `operationWithSpectator` (F l.1294–1306, 1351–1354). -/
theorem evaluate_graft_with_spectator {K M : FramedLink} {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (P : MultiGraftPackage B D i G a) (hB : HasEvenExponents B) (hG : HasEvenExponents G)
    (S : BallFilling Label K) (split : LinkComponent M ≃ LinkComponent L ⊕ LinkComponent K) :
    operationWithSpectator S split (evaluate D) =
      operationWithSpectator S split (operation B (Function.update B.label i (evaluate G))) :=
  operation_graft_connected_with_spectator S split (P.evaluate_graft hB hG)

/-- Updating an uncontracted `B`-input in `graftLabels` adds linearly under `operation D`
(F l.1294–1306). -/
theorem operation_graft_update_B_add {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (P : MultiGraftPackage B D i G a) (hB : HasEvenExponents B) (hG : HasEvenExponents G)
    (vB : ∀ j, Label (B.link j)) (vG : ∀ k, Label (G.link k))
    (j : {j : Fin B.n // j ≠ i}) (u w : Label (B.link j.val)) :
    operation D (graftLabels P.graft (Function.update vB j.val (u + w)) vG) =
      operation D (graftLabels P.graft (Function.update vB j.val u) vG) +
        operation D (graftLabels P.graft (Function.update vB j.val w) vG) := by
  rw [operation_graft_labels P.graft P.inUnitBall hB hG,
    operation_graft_labels P.graft P.inUnitBall hB hG,
    operation_graft_labels P.graft P.inUnitBall hB hG,
    Function.update_comm j.property, Function.update_comm j.property,
    Function.update_comm j.property]
  exact (operation B).map_update_add _ j.val u w

/-- Updating an uncontracted `B`-input in `graftLabels` scales linearly under `operation D`
(F l.1294–1306). -/
theorem operation_graft_update_B_smul {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (P : MultiGraftPackage B D i G a) (hB : HasEvenExponents B) (hG : HasEvenExponents G)
    (vB : ∀ j, Label (B.link j)) (vG : ∀ k, Label (G.link k))
    (j : {j : Fin B.n // j ≠ i}) (r : ℚ) (u : Label (B.link j.val)) :
    operation D (graftLabels P.graft (Function.update vB j.val (r • u)) vG) =
      r • operation D (graftLabels P.graft (Function.update vB j.val u) vG) := by
  rw [operation_graft_labels P.graft P.inUnitBall hB hG,
    operation_graft_labels P.graft P.inUnitBall hB hG,
    Function.update_comm j.property, Function.update_comm j.property]
  exact (operation B).map_update_smul _ j.val r u

/-- Updating a `G`-input in `graftLabels` adds linearly under `operation D` (F l.1294–1306). -/
theorem operation_graft_update_G_add {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (P : MultiGraftPackage B D i G a) (hB : HasEvenExponents B) (hG : HasEvenExponents G)
    (vB : ∀ j, Label (B.link j)) (vG : ∀ k, Label (G.link k))
    (k : Fin G.n) (u w : Label (G.link k)) :
    operation D (graftLabels P.graft vB (Function.update vG k (u + w))) =
      operation D (graftLabels P.graft vB (Function.update vG k u)) +
        operation D (graftLabels P.graft vB (Function.update vG k w)) := by
  rw [operation_graft_labels P.graft P.inUnitBall hB hG,
    operation_graft_labels P.graft P.inUnitBall hB hG,
    operation_graft_labels P.graft P.inUnitBall hB hG,
    (operation G).map_update_add vG k u w]
  exact (operation B).map_update_add vB i _ _

/-- Updating a `G`-input in `graftLabels` scales linearly under `operation D` (F l.1294–1306). -/
theorem operation_graft_update_G_smul {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (P : MultiGraftPackage B D i G a) (hB : HasEvenExponents B) (hG : HasEvenExponents G)
    (vB : ∀ j, Label (B.link j)) (vG : ∀ k, Label (G.link k))
    (k : Fin G.n) (r : ℚ) (u : Label (G.link k)) :
    operation D (graftLabels P.graft vB (Function.update vG k (r • u))) =
      r • operation D (graftLabels P.graft vB (Function.update vG k u)) := by
  rw [operation_graft_labels P.graft P.inUnitBall hB hG,
    operation_graft_labels P.graft P.inUnitBall hB hG,
    (operation G).map_update_smul vG k r u]
  exact (operation B).map_update_smul vB i r _

/-- For a connected one-input shell with a single circular seam, evenness of the single-sheet
exponent numerator is equivalent to `HasEvenExponents` (F l.1294–1306). -/
theorem hasEvenExponents_of_connected_shell {B : BallFilling H L} {i : Fin B.n}
    [ConnectedSpace B.surface.carrier] (hB : B.n = 1)
    (seam : linkSupport (B.link i) ≃ₜ Circle) (c : Sheet B)
    (hparity : Even (-sheetEuler B c + (Nat.card (LinkComponent L) : ℤ) - 1)) :
    HasEvenExponents B := by
  let : ConnectedSpace (linkSupport (B.link i)) := seam.connectedSpace_iff.mpr inferInstance
  let : Unique (LinkComponent (B.link i)) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (seam.symm 1))
  let : Unique (Fin B.n) := ⟨⟨i⟩, fun j => Fin.ext (by omega)⟩
  have hin : Nat.card (InputCircle B) = 1 :=
    (Nat.card_congr (Equiv.uniqueSigma _ : InputCircle B ≃ LinkComponent (B.link i))).trans
      Nat.card_unique
  intro c'
  rw [Subsingleton.elim c' c, exponentNumerator,
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)),
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)), hin]
  exact hparity

/-- Updating the label of an uncontracted `B`-input `j ≠ i` simultaneously on `B` and `D`
preserves `IsSubstAlong` (F l.1294–1306). -/
theorem isSubstAlong_updateLabel_inl {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (P : MultiGraftPackage B D i G a) (j : {j : Fin B.n // j ≠ i})
    (w : Label (D.link (a.symm (.inl j)))) :
    (B.updateLabel j.val (castLabel (congrArg Sigma.fst (P.graft.1 j).1) w)).IsSubstAlong i G
      (D.updateLabel (a.symm (.inl j)) w) a := by
  refine ⟨fun j' => ⟨?_, (P.graft.1 j').2⟩, fun k => ⟨?_, (P.graft.2.1 k).2⟩, P.graft.2.2⟩
  · by_cases hjj : j' = j
    · rw [hjj]
      change (⟨D.link (a.symm (.inl j)), Function.update D.label (a.symm (.inl j)) w
          (a.symm (.inl j))⟩ : Σ K, Label K) =
        ⟨B.link j.val, Function.update B.label j.val _ j.val⟩
      rw [Function.update_self, Function.update_self]
      exact (tag_eq_of_castLabel (congrArg Sigma.fst (P.graft.1 j).1) w).symm
    · have hne1 : a.symm (.inl j') ≠ a.symm (.inl j) := fun h =>
        hjj (Sum.inl.inj (a.symm.injective h))
      have hne2 : j'.val ≠ j.val := fun h => hjj (Subtype.ext h)
      have hupd1 : Function.update D.label (a.symm (.inl j)) w (a.symm (.inl j')) =
          D.label (a.symm (.inl j')) := Function.update_of_ne hne1 _ _
      have hupd2 : Function.update B.label j.val
          (castLabel (congrArg Sigma.fst (P.graft.1 j).1) w) j'.val = B.label j'.val :=
        Function.update_of_ne hne2 _ _
      change (⟨D.link (a.symm (.inl j')), Function.update D.label (a.symm (.inl j)) w
          (a.symm (.inl j'))⟩ : Σ K, Label K) =
        ⟨B.link j'.val, Function.update B.label j.val
          (castLabel (congrArg Sigma.fst (P.graft.1 j).1) w) j'.val⟩
      rw [hupd1, hupd2]
      exact (P.graft.1 j').1
  · have hne : a.symm (.inr k) ≠ a.symm (.inl j) := fun h => by
      have := a.symm.injective h
      cases this
    change (⟨D.link (a.symm (.inr k)), Function.update D.label (a.symm (.inl j)) w
        (a.symm (.inr k))⟩ : Σ K, Label K) = G.tag k
    rw [Function.update_of_ne hne]
    exact (P.graft.2.1 k).1

/-- Updating the label of an inner `G`-input `k` simultaneously on `G` and `D` preserves
`IsSubstAlong` (F l.1294–1306). -/
theorem isSubstAlong_updateLabel_inr {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (P : MultiGraftPackage B D i G a) (k : Fin G.n)
    (w : Label (D.link (a.symm (.inr k)))) :
    B.IsSubstAlong i (G.updateLabel k (castLabel (congrArg Sigma.fst (P.graft.2.1 k).1) w))
      (D.updateLabel (a.symm (.inr k)) w) a := by
  refine ⟨fun j' => ⟨?_, (P.graft.1 j').2⟩, fun k' => ⟨?_, (P.graft.2.1 k').2⟩, P.graft.2.2⟩
  · have hne : a.symm (.inl j') ≠ a.symm (.inr k) := fun h => by
      have := a.symm.injective h
      cases this
    change (⟨D.link (a.symm (.inl j')), Function.update D.label (a.symm (.inr k)) w
        (a.symm (.inl j'))⟩ : Σ K, Label K) = B.tag j'.val
    rw [Function.update_of_ne hne]
    exact (P.graft.1 j').1
  · by_cases hkk : k' = k
    · rw [hkk]
      change (⟨D.link (a.symm (.inr k)), Function.update D.label (a.symm (.inr k)) w
          (a.symm (.inr k))⟩ : Σ K, Label K) =
        ⟨G.link k, Function.update G.label k _ k⟩
      rw [Function.update_self, Function.update_self]
      exact (tag_eq_of_castLabel (congrArg Sigma.fst (P.graft.2.1 k).1) w).symm
    · have hne : a.symm (.inr k') ≠ a.symm (.inr k) := fun h =>
        hkk (Sum.inr.inj (a.symm.injective h))
      have hupd1 : Function.update D.label (a.symm (.inr k)) w (a.symm (.inr k')) =
          D.label (a.symm (.inr k')) := Function.update_of_ne hne _ _
      have hupd2 : Function.update G.label k
          (castLabel (congrArg Sigma.fst (P.graft.2.1 k).1) w) k' = G.label k' :=
        Function.update_of_ne hkk _ _
      change (⟨D.link (a.symm (.inr k')), Function.update D.label (a.symm (.inr k)) w
          (a.symm (.inr k'))⟩ : Σ K, Label K) =
        ⟨G.link k', Function.update G.label k
          (castLabel (congrArg Sigma.fst (P.graft.2.1 k).1) w) k'⟩
      rw [hupd1, hupd2]
      exact (P.graft.2.1 k').1

end MultiGraftPackage

/-- **Disjoint two-step operadic grafting law:** grafting `G₁` into ball `i` of `B` to get `D₁`,
and then grafting `G₂` into an uncontracted ball `a₁.symm (.inl j)` of `D₁` to get `D₂`, preserves
per-sheet parity and evaluates to updating both `i` and `j` on `B` simultaneously
(F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
theorem evaluate_iterated_graft_disjoint {L : FramedLink}
    {B D₁ D₂ : BallFilling Label L} {i : Fin B.n}
    {G₁ : BallFilling Label (B.link i)}
    {a₁ : Fin D₁.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G₁.n}
    (j : {j : Fin B.n // j ≠ i})
    {G₂ : BallFilling Label (D₁.link (a₁.symm (.inl j)))}
    {a₂ : Fin D₂.n ≃ {m : Fin D₁.n // m ≠ a₁.symm (.inl j)} ⊕ Fin G₂.n}
    (P₁ : MultiGraftPackage B D₁ i G₁ a₁)
    (P₂ : MultiGraftPackage D₁ D₂ (a₁.symm (.inl j)) G₂ a₂)
    (hB : HasEvenExponents B) (hG₁ : HasEvenExponents G₁) (hG₂ : HasEvenExponents G₂) :
    HasEvenExponents D₂ ∧
      evaluate D₂ = operation B (Function.update
        (Function.update B.label i (evaluate G₁)) j.val
        (castLabel (congrArg Sigma.fst (P₁.graft.1 j).1) (evaluate G₂))) := by
  have hD₁ : HasEvenExponents D₁ := hasEvenExponents_graft P₁.graft P₁.inUnitBall hB hG₁
  refine ⟨hasEvenExponents_graft P₂.graft P₂.inUnitBall hD₁ hG₂, ?_⟩
  have h1 := P₂.evaluate_graft hD₁ hG₂
  have h2 := operation_graft (P₁.isSubstAlong_updateLabel_inl j (evaluate G₂))
    P₁.inUnitBall hB hG₁
  change evaluate D₂ =
    operation (D₁.updateLabel (a₁.symm (.inl j)) (evaluate G₂))
      (D₁.updateLabel (a₁.symm (.inl j)) (evaluate G₂)).label at h1
  rw [h1, h2]
  exact congrArg (operation B) (Function.update_comm j.property _ _ _)

/-- **Nested two-step operadic grafting law:** grafting `G₁` into ball `i` of `B` to get `D₁`,
and then grafting `G₂` into an inner ball `a₁.symm (.inr k)` of `D₁` to get `D₂`, preserves
per-sheet parity and evaluates to the nested composition on `B` and `G₁`
(F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
theorem evaluate_iterated_graft_nested {L : FramedLink}
    {B D₁ D₂ : BallFilling Label L} {i : Fin B.n}
    {G₁ : BallFilling Label (B.link i)}
    {a₁ : Fin D₁.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G₁.n}
    (k : Fin G₁.n)
    {G₂ : BallFilling Label (D₁.link (a₁.symm (.inr k)))}
    {a₂ : Fin D₂.n ≃ {m : Fin D₁.n // m ≠ a₁.symm (.inr k)} ⊕ Fin G₂.n}
    (P₁ : MultiGraftPackage B D₁ i G₁ a₁)
    (P₂ : MultiGraftPackage D₁ D₂ (a₁.symm (.inr k)) G₂ a₂)
    (hB : HasEvenExponents B) (hG₁ : HasEvenExponents G₁) (hG₂ : HasEvenExponents G₂) :
    HasEvenExponents D₂ ∧
      evaluate D₂ = operation B (Function.update B.label i
        (operation G₁ (Function.update G₁.label k
          (castLabel (congrArg Sigma.fst (P₁.graft.2.1 k).1) (evaluate G₂))))) := by
  have hD₁ : HasEvenExponents D₁ := hasEvenExponents_graft P₁.graft P₁.inUnitBall hB hG₁
  refine ⟨hasEvenExponents_graft P₂.graft P₂.inUnitBall hD₁ hG₂, ?_⟩
  have h1 := P₂.evaluate_graft hD₁ hG₂
  have h2 := operation_graft (P₁.isSubstAlong_updateLabel_inr k (evaluate G₂))
    P₁.inUnitBall hB hG₁
  exact h1.trans h2

/-- **Operadic associativity of Lee graft evaluation:** when `D₂` is built by outer-first grafting
(`G₁` into `B`, then `G₂'` into the inherited ball `k`) and `D₂'` is built by inner-first grafting
(`G₂` into `G₁` at `k` to form `G₁'`, then `G₁'` into `B` at `i`), both composites yield identical
Lee evaluations (F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
theorem evaluate_graft_associative {L : FramedLink}
    {B D₁ D₂ D₂' : BallFilling Label L} {i : Fin B.n}
    {G₁ G₁' : BallFilling Label (B.link i)}
    {a₁ : Fin D₁.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G₁.n}
    (k : Fin G₁.n)
    {G₂ : BallFilling Label (G₁.link k)}
    {G₂' : BallFilling Label (D₁.link (a₁.symm (.inr k)))}
    {a₂ : Fin D₂.n ≃ {m : Fin D₁.n // m ≠ a₁.symm (.inr k)} ⊕ Fin G₂'.n}
    {b₁ : Fin G₁'.n ≃ {m : Fin G₁.n // m ≠ k} ⊕ Fin G₂.n}
    {b₂ : Fin D₂'.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G₁'.n}
    (P₁ : MultiGraftPackage B D₁ i G₁ a₁)
    (P₂ : MultiGraftPackage D₁ D₂ (a₁.symm (.inr k)) G₂' a₂)
    (Q₁ : MultiGraftPackage G₁ G₁' k G₂ b₁)
    (Q₂ : MultiGraftPackage B D₂' i G₁' b₂)
    (hB : HasEvenExponents B) (hG₁ : HasEvenExponents G₁)
    (hG₂ : HasEvenExponents G₂) (hG₂' : HasEvenExponents G₂')
    (hmatch : castLabel (congrArg Sigma.fst (P₁.graft.2.1 k).1) (evaluate G₂') = evaluate G₂) :
    evaluate D₂ = evaluate D₂' := by
  have hG₁' : HasEvenExponents G₁' := hasEvenExponents_graft Q₁.graft Q₁.inUnitBall hG₁ hG₂
  have h1 := (evaluate_iterated_graft_nested k P₁ P₂ hB hG₁ hG₂').2
  have hstep :
      operation B (Function.update B.label i
        (operation G₁ (Function.update G₁.label k
          (castLabel (congrArg Sigma.fst (P₁.graft.2.1 k).1) (evaluate G₂'))))) =
      operation B (Function.update B.label i
        (operation G₁ (Function.update G₁.label k (evaluate G₂)))) :=
    congrArg (fun x => operation B (Function.update B.label i
      (operation G₁ (Function.update G₁.label k x)))) hmatch
  rw [h1, hstep, Q₂.evaluate_graft hB hG₁', Q₁.evaluate_graft hG₁ hG₂]

end MultiGraftAssembly

/-! ### Section 3: Unfiltered Orientation Sums, Radial Operations & Radial Units -/

section OrientationSumsAndRadialUnits

/-! #### Structural properties of unfiltered Lee orientation sums -/

open Classical in
/-- Every component orientation weight in Ren–Willis equation (12) is nonzero (F l.1294–1306). -/
theorem weight_ne_zero {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L)
    (out : LinkComponent L → Sheet F) (s : Sheet F → Bool) :
    weight F out s ≠ 0 := by
  let := Fintype.ofFinite (Sheet F)
  unfold weight
  refine Finset.prod_ne_zero_iff.mpr fun c _ => zpow_ne_zero _ ?_
  cases s c <;> norm_num

/-- The orientation weight is independent of the choice of conical cutoff `EndRadius`
(F l.1294–1303). -/
theorem weight_eq_of_endRadius {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L)
    (e₁ e₂ : EndRadius F) (s : Sheet F → Bool) :
    weight F e₁.outputSheet s = weight F e₂.outputSheet s := by
  rw [e₁.outputSheet_eq e₂]

/-- Setting any input label to zero annihilates `evaluate` (F l.1294–1306). -/
theorem evaluate_update_zero {L : FramedLink} (B : BallFilling Label L) (i : Fin B.n) :
    evaluate (B.updateLabel i 0) = 0 :=
  (operation B).map_update_zero B.label i

/-- An output orientation `o` that does not factor through `(endRadius F).outputSheet` receives
coefficient zero under `operation F` (Ren–Willis equations (11)–(12)). -/
theorem operation_eq_zero_of_unmatched_output {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) (v : ∀ i, Label (F.link i)) (o : LinkComponent L → Bool)
    (hunmatched : ∀ s : Sheet F → Bool, s ∘ (endRadius F).outputSheet ≠ o) :
    operation F v o = 0 := by
  classical
  let := Fintype.ofFinite (Sheet F)
  rw [operation_apply F (endRadius F)]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [ite_eq_right (hunmatched s), mul_zero]

/-- If two outgoing link components lie on the same sheet of `F` and an output orientation `o`
assigns them opposite reversal bits, then `operation F v o = 0` (Ren–Willis equations (11)–(12)). -/
theorem operation_eq_zero_of_sameSheet_opposite {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) (v : ∀ i, Label (F.link i)) (o : LinkComponent L → Bool)
    {c₁ c₂ : LinkComponent L}
    (hsame : (endRadius F).outputSheet c₁ = (endRadius F).outputSheet c₂)
    (hopp : o c₁ ≠ o c₂) :
    operation F v o = 0 := by
  refine operation_eq_zero_of_unmatched_output F v o fun s hs => hopp ?_
  calc o c₁ = s ((endRadius F).outputSheet c₁) := (congrFun hs c₁).symm
    _ = s ((endRadius F).outputSheet c₂) := congrArg s hsame
    _ = o c₂ := congrFun hs c₂

/-- Transport an arbitrary tuple of input labels on `B` along an isotopy `B.IsotopicAlong D Φ e`
to a tuple of input labels on `D` (F l.199–209, 1302–1306). -/
def transportLabels {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin D.n}
    (motion : B.IsotopicAlong D Φ e) (v : ∀ i, Label (B.link i)) (j : Fin D.n) :
    Label (D.link j) :=
  fun s => v (e.symm j)
    (s ∘ linkComponentCast (congrArg D.link (e.apply_symm_apply j)) ∘
      inputEquivOfIsotopic motion (e.symm j))

private theorem tag_apply_eq' {t u : Σ K, Label K} (h : t = u) (v : LinkComponent u.1 → Bool) :
    t.2 (v ∘ linkComponentCast (congrArg Sigma.fst h)) = u.2 v := by
  subst u
  rfl

private theorem transportLabels_apply_equiv {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin D.n}
    (motion : B.IsotopicAlong D Φ e) (v : ∀ i, Label (B.link i))
    (i : Fin B.n) (s : LinkComponent (D.link (e i)) → Bool) :
    transportLabels motion v (e i) s = v i (s ∘ inputEquivOfIsotopic motion i) := by
  have haux : ∀ (i' : Fin B.n) (he : e i' = e i),
      v i' (s ∘ linkComponentCast (congrArg D.link he) ∘ inputEquivOfIsotopic motion i') =
        v i (s ∘ inputEquivOfIsotopic motion i) := by
    intro i' he
    obtain rfl := e.injective he
    rfl
  exact haux (e.symm (e i)) (e.apply_symm_apply (e i))

/-- Transporting the filling's own labels `B.label` along an isotopy recovers `D.label`
(F l.1302–1306). -/
theorem transportLabels_self {L : FramedLink}
    {B D : BallFilling Label L} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin D.n}
    (motion : B.IsotopicAlong D Φ e) :
    transportLabels motion B.label = D.label := by
  funext j s
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [transportLabels_apply_equiv]
  exact tag_apply_eq' (motion.2.1 i).symm s

open Classical in
/-- **Generalized isotopy invariance of the multilinear Lee operation:** for arbitrary input label
tuples (not just the fillings' intrinsic labels), `operation B v = operation D (transportLabels
motion v)` (F l.199–209, 1294–1306; Ren–Willis Prop. 2.8(5)). -/
theorem operation_isotopic {H : FramedLink → Type} {L : FramedLink}
    {B D : BallFilling H L} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin D.n}
    (motion : B.IsotopicAlong D Φ e) (v : ∀ i, Label (B.link i)) :
    operation B v = operation D (transportLabels motion v) := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet D)
  let b := endRadius B
  let d := endRadius D
  let s := sheetEquiv (carrierIso motion)
  let orient := Equiv.arrowCongr s.symm (Equiv.refl Bool)
  funext o
  rw [operation_apply B b, operation_apply D d]
  symm
  apply Fintype.sum_equiv orient
  intro w
  symm
  change (∏ i, v i ((w ∘ s) ∘ inputSheet B i)) *
      (if (w ∘ s) ∘ b.outputSheet = o then weight B b.outputSheet (w ∘ s) else 0) =
    (∏ j, transportLabels motion v j (w ∘ inputSheet D j)) *
      (if w ∘ d.outputSheet = o then weight D d.outputSheet w else 0)
  have hout : (w ∘ s) ∘ b.outputSheet = w ∘ d.outputSheet :=
    funext fun z => congrArg w (output_component_eq motion b d z)
  have hweight : weight B b.outputSheet (w ∘ s) = weight D d.outputSheet w := by
    unfold weight
    refine Fintype.prod_equiv s _ _ fun c => ?_
    rw [exponent_eq motion b d c]
    rfl
  rw [hout, hweight]
  congr 1
  refine Fintype.prod_equiv e _ _ fun i => ?_
  rw [transportLabels_apply_equiv]
  apply congrArg (v i)
  funext c
  exact congrArg w (inputSheet_isotopic_natural motion i c)

/-- The empty ball filling vacuously has per-sheet exponent parity `HasEvenExponents`
(Ren–Willis Prop. 2.8(1)). -/
theorem hasEvenExponents_emptyBall : HasEvenExponents (Filling.emptyBall Label) := by
  intro c
  have hempty : IsEmpty (Sheet (Filling.emptyBall Label)) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr (inferInstanceAs (IsEmpty (∅ : Set E4)))
  exact IsEmpty.elim hempty c

/-- Pointwise evaluation of the empty ball filling gives the rational vacuum `1`
(Ren–Willis Prop. 2.8(1)). -/
@[simp] theorem evaluate_emptyBall_apply (o : LinkComponent FramedLink.empty → Bool) :
    evaluate (Filling.emptyBall Label) o = 1 :=
  congrFun evaluate_emptyBall o

/-- The Euler characteristic of the empty ball filling's carrier is `0`. -/
theorem eulerChar_emptyBall :
    letI := (finiteSurfaceType_carrier (Filling.emptyBall Label)).finiteCW
    eulerChar (Filling.emptyBall Label).surface.carrier = 0 := by
  classical
  let := (finiteSurfaceType_carrier (Filling.emptyBall Label)).finiteCW
  let := Fintype.ofFinite (Sheet (Filling.emptyBall Label))
  rw [eulerChar_carrier_eq_sum_sheetEuler]
  have hempty : IsEmpty (Sheet (Filling.emptyBall Label)) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr (inferInstanceAs (IsEmpty (∅ : Set E4)))
  exact Fintype.sum_empty _

/-! #### Radial filling package & unit laws -/

/-- Bundled geometric and homological package for the canonical radial filling
`Filling.radial L r hr v` (MWW Example 5.4 & 5.6; Ren–Willis Prop. 2.8(5)). -/
structure RadialFillingPackage (L : FramedLink) (r : ℝ) (hr : 0 < r) (v : Label L) where
  /-- Polar coordinate homeomorphism `Exterior L r ≃ₜ linkSupport L × Ici r`. -/
  polarHomeo : Exterior L r ≃ₜ linkSupport L × Ici r
  /-- Bijection between link components of `L` and sheets of the radial filling. -/
  sheetBijection : LinkComponent L ≃ Sheet (Filling.radial L r hr v)

namespace RadialFillingPackage

variable {L : FramedLink} {r : ℝ} {hr : 0 < r} {v : Label L}

/-- Construct the canonical `RadialFillingPackage` for any framed link `L`, radius `r > 0`, and
label `v : Label L`. -/
def canonical (L : FramedLink) (r : ℝ) (hr : 0 < r) (v : Label L) :
    RadialFillingPackage L r hr v where
  polarHomeo := LeeRadial.polar L r hr
  sheetBijection := radialSheets r hr v

/-- The number of sheets of the radial filling equals the number of components of `L`
(F l.199–210). -/
theorem card_sheet (L : FramedLink) (r : ℝ) (hr : 0 < r) (v : Label L) :
    Nat.card (Sheet (Filling.radial L r hr v)) = Nat.card (LinkComponent L) :=
  (Nat.card_congr (radialSheets r hr v)).symm

/-- Every sheet of a radial filling is homotopy equivalent to `S¹` and therefore has Euler number
`sheetEuler = 0` (F l.199–210; Ren–Willis equation (12)). -/
theorem sheetEuler_eq_zero (L : FramedLink) (r : ℝ) (hr : 0 < r) (v : Label L)
    (c : Sheet (Filling.radial L r hr v)) :
    sheetEuler (Filling.radial L r hr v) c = 0 := by
  have betti (j : ℕ) :
      TauCeti.bettiNumber ℚ
          {x : (Filling.radial L r hr v).surface.carrier // ConnectedComponents.mk x = c} j =
        (if j = 1 then 1 else 0) + if j = 0 then 1 else 0 :=
    LeeRadial.sheet_betti L r hr c j
  norm_num [sheetEuler, betti]

/-- Every sheet of a radial filling has exponent numerator equal to `0`
(F l.199–210; Ren–Willis equation (12)). -/
theorem exponentNumerator_eq_zero (L : FramedLink) (r : ℝ) (hr : 0 < r) (v : Label L)
    (e : EndRadius (Filling.radial L r hr v)) (c : Sheet (Filling.radial L r hr v)) :
    exponentNumerator (Filling.radial L r hr v) e.outputSheet c = 0 := by
  let B := Filling.radial L r hr v
  have hpair :
      {z : InputCircle B // inputSheet B z.1 z.2 = c} ≃
      {z : LinkComponent L // e.outputSheet z = c} :=
    { toFun := fun z => ⟨z.val.2, by
        rw [radial_outputSheet_eq r hr v e]
        have hi : z.val.1 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        change inputSheet B (0 : Fin 1) z.val.2 = c
        rw [← hi]
        exact z.property⟩
      invFun := fun z => ⟨⟨(0 : Fin 1), z.val⟩,
        (congrFun (radial_outputSheet_eq r hr v e) z.val).symm.trans z.property⟩
      left_inv := fun z => Subtype.ext (by
        obtain ⟨⟨i, x⟩, h⟩ := z
        have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst i
        rfl)
      right_inv := fun _ => rfl }
  rw [exponentNumerator, sheetEuler_eq_zero L r hr v c, Nat.card_congr hpair]
  simp

/-- Every sheet of a radial filling has Ren–Willis equation (12) exponent equal to `0`. -/
theorem exponent_eq_zero (L : FramedLink) (r : ℝ) (hr : 0 < r) (v : Label L)
    (e : EndRadius (Filling.radial L r hr v)) (c : Sheet (Filling.radial L r hr v)) :
    exponent (Filling.radial L r hr v) e.outputSheet c = 0 := by
  rw [exponent_eq_numerator_div_two, exponentNumerator_eq_zero L r hr v e c]
  norm_num

/-- Every orientation coloring of a radial filling carries weight `1` (Ren–Willis (12)). -/
theorem weight_eq_one (L : FramedLink) (r : ℝ) (hr : 0 < r) (v : Label L)
    (e : EndRadius (Filling.radial L r hr v)) (s : Sheet (Filling.radial L r hr v) → Bool) :
    weight (Filling.radial L r hr v) e.outputSheet s = 1 := by
  classical
  let := Fintype.ofFinite (Sheet (Filling.radial L r hr v))
  unfold weight
  simp [exponent_eq_zero L r hr v e]

/-- Every canonical radial filling satisfies `HasEvenExponents` (every numerator is `0`). -/
theorem hasEvenExponents (L : FramedLink) (r : ℝ) (hr : 0 < r) (v : Label L) :
    HasEvenExponents (Filling.radial L r hr v) := by
  intro c
  rw [exponentNumerator_eq_zero L r hr v (endRadius _) c]
  exact ⟨0, by norm_num⟩

/-- The cellular Euler characteristic of a radial filling's carrier is `0` (F l.199–210). -/
theorem eulerChar_carrier_eq_zero (L : FramedLink) (r : ℝ) (hr : 0 < r) (v : Label L) :
    letI := (finiteSurfaceType_carrier (Filling.radial L r hr v)).finiteCW
    eulerChar (Filling.radial L r hr v).surface.carrier = 0 := by
  classical
  let := (finiteSurfaceType_carrier (Filling.radial L r hr v)).finiteCW
  let := Fintype.ofFinite (Sheet (Filling.radial L r hr v))
  rw [eulerChar_carrier_eq_sum_sheetEuler]
  exact Finset.sum_eq_zero fun c _ => sheetEuler_eq_zero L r hr v c

/-- The cellular Euler characteristic of any conical core of a radial filling is `0`. -/
theorem eulerChar_core_eq_zero (L : FramedLink) (r : ℝ) (hr : 0 < r) (v : Label L)
    (e : EndRadius (Filling.radial L r hr v)) :
    letI := (finiteSurfaceType_core (Filling.radial L r hr v) e).finiteCW
    eulerChar (Core (Filling.radial L r hr v) e.radius) = 0 := by
  let := (finiteSurfaceType_carrier (Filling.radial L r hr v)).finiteCW
  let := (finiteSurfaceType_core (Filling.radial L r hr v) e).finiteCW
  exact e.coreHomotopyEquiv.symm.eulerChar_eq.trans (eulerChar_carrier_eq_zero L r hr v)

/-- **Full multilinear identity law for radial fillings:** for any input label tuple `w` on the
sole input ball, `operation (Filling.radial L r hr v) w = w 0` (MWW Example 5.6;
Ren–Willis equations (11)–(12)). -/
theorem operation_eq_id (L : FramedLink) (r : ℝ) (hr : 0 < r) (v : Label L)
    (w : ∀ i : Fin (Filling.radial L r hr v).n, Label ((Filling.radial L r hr v).link i)) :
    operation (Filling.radial L r hr v) w = w (0 : Fin 1) := by
  have hw : w = (Filling.radial L r hr (w (0 : Fin 1))).label := funext fun i => by
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    rfl
  have hsame : operation (Filling.radial L r hr v) =
      operation (Filling.radial L r hr (w (0 : Fin 1))) := rfl
  rw [hsame, hw]
  exact evaluate_radial r hr (w (0 : Fin 1))

end RadialFillingPackage

/-- Extract the trivial ambient isotopy from any `G.IsRadial label` certificate to the canonical
radial filling `Filling.radial L ρ hρ label` (F l.199–210). -/
theorem exists_isotopicAlong_of_isRadial {L : FramedLink} {G : BallFilling Label L}
    {label : Label L} (h : G.IsRadial label) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (e : Fin G.n ≃ Fin 1),
      G.IsotopicAlong (Filling.radial L ρ hρ label) (TauCeti.Diffeotopy.refl (𝓡 4) ∞ E4) e := by
  obtain ⟨hn, ρ, hρ, tag, chart, carrier, frame⟩ := h
  let i₀ : Fin G.n := ⟨0, by omega⟩
  have hi (i : Fin G.n) : i = i₀ := Fin.ext (by have := i.isLt; dsimp [i₀]; omega)
  refine ⟨ρ, hρ, finCongr hn,
    ⟨∅, isCompact_empty, fun _ _ _ => TauCeti.Diffeotopy.refl_apply _⟩, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hi i]; exact tag.symm
  · intro i; rw [hi i]; filter_upwards [chart] with y hy
    simpa [Filling.radial] using hy.symm
  · simpa [Filling.radial] using carrier.symm
  · filter_upwards [frame] with y hy; simpa [Filling.radial] using hy.symm

/-- Every filling satisfying `G.IsRadial label` has input link equal to `L` at every index. -/
theorem link_eq_of_isRadial {L : FramedLink} {G : BallFilling Label L}
    {label : Label L} (h : G.IsRadial label) (i : Fin G.n) : G.link i = L := by
  obtain ⟨hn, _, _, tag, _, _, _⟩ := h
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
  rw [hi]
  exact congrArg Sigma.fst tag

/-- Every filling satisfying `G.IsRadial label` has per-sheet exponent parity `HasEvenExponents`
(F l.199–210). -/
theorem hasEvenExponents_of_isRadial {L : FramedLink} {G : BallFilling Label L}
    {label : Label L} (h : G.IsRadial label) : HasEvenExponents G := by
  obtain ⟨ρ, hρ, e, motion⟩ := exists_isotopicAlong_of_isRadial h
  exact (hasEvenExponents_iff_of_isotopic motion).mpr
    (RadialFillingPackage.hasEvenExponents L ρ hρ label)

/-- Every sheet of a filling satisfying `G.IsRadial label` has Euler number `0` (F l.199–210). -/
theorem sheetEuler_of_isRadial {L : FramedLink} {G : BallFilling Label L}
    {label : Label L} (h : G.IsRadial label) (c : Sheet G) : sheetEuler G c = 0 := by
  obtain ⟨ρ, hρ, e, motion⟩ := exists_isotopicAlong_of_isRadial h
  exact (sheetEuler_eq (carrierIso motion) c).trans
    (RadialFillingPackage.sheetEuler_eq_zero L ρ hρ label _)

/-! #### Left and right radial unit laws for multi-sheet Lee grafting -/

/-- **Right radial unit graft law:** grafting a unit-ball radial filling `G` (`G.IsRadial
(B.label i)`) into input ball `i` of an arbitrary filling `B` with `HasEvenExponents B` preserves
per-sheet parity and leaves `evaluate` unchanged: `evaluate D = evaluate B`
(Ren–Willis Prop. 2.8(5); MWW Example 5.4 & 5.6). -/
theorem evaluate_graft_right_radial {L : FramedLink}
    {B D : BallFilling Label L} {i : Fin B.n} {G : BallFilling Label (B.link i)}
    {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (P : MultiGraftPackage B D i G a) (hB : HasEvenExponents B)
    (hGrad : G.IsRadial (B.label i)) :
    HasEvenExponents D ∧ evaluate D = evaluate B := by
  have hG : HasEvenExponents G := hasEvenExponents_of_isRadial hGrad
  refine ⟨hasEvenExponents_graft P.graft P.inUnitBall hB hG, ?_⟩
  rw [P.evaluate_graft hB hG, evaluate_of_isRadial G (B.label i) hGrad, Function.update_eq_self]
  rfl

/-- **Left radial unit graft law:** grafting an arbitrary unit-ball filling `G` with
`HasEvenExponents G` into a radial filling `B` (`B.IsRadial w`) preserves per-sheet parity and
evaluates to `evaluate G` up to the link equality `B.link i = L`
(Ren–Willis Prop. 2.8(5); MWW Example 5.4 & 5.6). -/
theorem evaluate_graft_left_radial {L : FramedLink}
    {B D : BallFilling Label L} {i : Fin B.n} {G : BallFilling Label (B.link i)}
    {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n} {w : Label L}
    (P : MultiGraftPackage B D i G a) (hBrad : B.IsRadial w) (hG : HasEvenExponents G) :
    HasEvenExponents D ∧
      evaluate D = castLabel (link_eq_of_isRadial hBrad i) (evaluate G) := by
  have hB : HasEvenExponents B := hasEvenExponents_of_isRadial hBrad
  refine ⟨hasEvenExponents_graft P.graft P.inUnitBall hB hG, ?_⟩
  obtain ⟨ρ, hρ, e, motion⟩ := exists_isotopicAlong_of_isRadial hBrad
  rw [P.evaluate_graft hB hG, operation_isotopic motion, RadialFillingPackage.operation_eq_id]
  have hi : e.symm (0 : Fin 1) = i := by
    obtain ⟨hn, _⟩ := hBrad
    exact Fin.ext (by have := (e.symm 0).isLt; have := i.isLt; omega)
  funext s
  unfold transportLabels castLabel
  have h1 : Function.update B.label i (evaluate G) (e.symm (0 : Fin 1)) =
      castLabel (congrArg B.link hi.symm) (evaluate G) := by
    subst hi
    rw [Function.update_self]
    rfl
  change Function.update B.label i (evaluate G) (e.symm (0 : Fin 1)) _ = _
  rw [h1]
  unfold castLabel
  apply congrArg (evaluate G)
  funext c
  have hlink : B.link i = L := link_eq_of_isRadial hBrad i
  have hlink' : B.link (e.symm 0) = L := link_eq_of_isRadial hBrad (e.symm 0)
  subst hi
  have heq : (congrArg Sigma.fst (motion.2.1 (e.symm 0)).symm : B.link (e.symm 0) = L) = hlink' :=
    rfl
  change s ((linkComponentCast (congrArg (Filling.radial L ρ hρ w).link (e.apply_symm_apply 0)))
    (inputEquivOfIsotopic motion (e.symm 0) c)) = s (linkComponentCast hlink' c)
  have h0 : e (e.symm (0 : Fin 1)) = (0 : Fin 1) := e.apply_symm_apply 0
  have hcast : ∀ (K₁ K₂ : FramedLink) (h : K₁ = K₂) (h' : K₁ = K₂),
      linkComponentCast h = linkComponentCast h' := fun _ _ _ _ => rfl
  rw [show linkComponentCast (congrArg (Filling.radial L ρ hρ w).link (e.apply_symm_apply 0)) =
      Equiv.refl _ from rfl]
  rfl

/-- Special case of the left radial unit law when `B` is the canonical radial filling
`Filling.radial L r hr w`: `evaluate D = evaluate G` directly without link casts
(Ren–Willis Prop. 2.8(5)). -/
theorem evaluate_graft_left_canonical_radial {L : FramedLink} (r : ℝ) (hr : 0 < r) (w : Label L)
    {D : BallFilling Label L} {G : BallFilling Label L}
    {a : Fin D.n ≃ {j : Fin 1 // j ≠ 0} ⊕ Fin G.n}
    (P : MultiGraftPackage (Filling.radial L r hr w) D (0 : Fin 1) G a)
    (hG : HasEvenExponents G) :
    HasEvenExponents D ∧ evaluate D = evaluate G := by
  have hB := RadialFillingPackage.hasEvenExponents L r hr w
  refine ⟨hasEvenExponents_graft P.graft P.inUnitBall hB hG, ?_⟩
  rw [P.evaluate_graft hB hG, RadialFillingPackage.operation_eq_id]
  exact Function.update_self (0 : Fin 1) (evaluate G) (Filling.radial L r hr w).label

end OrientationSumsAndRadialUnits

/-! ### Section 4: Relative Ball, Relative Shell, Lee Pants & Rounded-Core Transport -/

section RelativeShellAndRoundedCore

/-! #### Planar pair-of-pants topology & collar-relative isotopy on spherical cobordisms -/

/-- The standard compact planar pair of pants `planarSurface 2` is connected (F l.1294–1306). -/
theorem connectedSpace_planarSurface_two : ConnectedSpace (planarSurface 2) := by
  have h : IsPathConnected (({(-1 : ℂ), 1} : Set ℂ)ᶜ) :=
    ((Set.finite_singleton (1 : ℂ)).insert (-1)).countable.isPathConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
  let : PathConnectedSpace ↥(({(-1 : ℂ), 1} : Set ℂ)ᶜ) :=
    isPathConnected_iff_pathConnectedSpace.mp h
  exact planarPantsHomotopyEquiv.connectedSpace_iff.mpr inferInstance

/-- Any finite CW space homeomorphic to the compact planar pair of pants `planarSurface 2`
has Euler characteristic `−1` (F l.1294–1306; Ren–Willis equation (12)). -/
theorem eulerChar_of_homeomorph_planarSurface_two {X : Type} [TopologicalSpace X]
    [FiniteCWType X] (e : X ≃ₜ planarSurface 2) :
    eulerChar X = -1 := by
  have hfin : ({(-1 : ℂ), 1} : Set ℂ).Finite := by simp
  let tot := e.toHomotopyEquiv.trans planarPantsHomotopyEquiv
  let : FiniteCWType ↥(({(-1 : ℂ), 1} : Set ℂ)ᶜ) := tot.symm.finiteCWType
  rw [tot.eulerChar_eq,
    eulerChar_compl_of_finite (E := ℂ) (S := ({(-1 : ℂ), 1} : Set ℂ)) hfin,
    eulerChar_of_contractibleSpace (X := ℂ)]
  norm_num [Set.ncard_insert_of_notMem]

/-- A collar-relative isotopy `S.Isotopic T` of spherical cobordisms induces a strictly monotone
ambient isotopy on `S.labelled v` and `T.labelled v` for every label `v`
(F l.582–601, 1294–1306). -/
theorem sphericalCobordism_isotopic_labelled {H : FramedLink → Type}
    {source target : FramedLink} {S T : SphericalCobordism source target}
    (h : S.Isotopic T) (v : H source) :
    ∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4) (e : Fin (S.labelled v).n ≃ Fin (T.labelled v).n),
      (S.labelled v).IsotopicAlong (T.labelled v) Φ e ∧ StrictMono e := by
  obtain ⟨Φ, e, _, hs, _, hc, hcarrier, hnormal⟩ := h
  refine ⟨Φ, e, ⟨hs, fun _ => rfl, hc, hcarrier, hnormal⟩, fun i j hij => ?_⟩
  have hn : (S.labelled v).n = 1 := S.one
  omega

/-- Unfiltered Lee evaluation of a labelled spherical cobordism is invariant under collar-relative
ambient isotopy (F l.1294–1306). -/
theorem sphericalCobordism_isotopic_evaluate {source target : FramedLink}
    {S T : SphericalCobordism source target} (h : S.Isotopic T) (v : Label source) :
    evaluate (S.labelled v) = evaluate (T.labelled v) := by
  obtain ⟨Φ, e, motion, _⟩ := sphericalCobordism_isotopic_labelled h v
  exact evaluate_isotopic motion

/-- Per-sheet exponent parity `HasEvenExponents` of a labelled spherical cobordism is invariant
under collar-relative ambient isotopy (F l.1294–1306). -/
theorem sphericalCobordism_isotopic_hasEvenExponents {H : FramedLink → Type}
    {source target : FramedLink} {S T : SphericalCobordism source target}
    (h : S.Isotopic T) (v : H source) :
    HasEvenExponents (S.labelled v) ↔ HasEvenExponents (T.labelled v) := by
  obtain ⟨Φ, e, motion, _⟩ := sphericalCobordism_isotopic_labelled h v
  exact hasEvenExponents_iff_of_isotopic motion

/-- The cellular Euler characteristic of a spherical cobordism's surface carrier is invariant under
collar-relative ambient isotopy (F l.1294–1306). -/
theorem sphericalCobordism_isotopic_eulerChar {source target : FramedLink}
    {S T : SphericalCobordism source target} (h : S.Isotopic T) :
    letI := (finiteSurfaceType_carrier S.filling).finiteCW
    letI := (finiteSurfaceType_carrier T.filling).finiteCW
    eulerChar S.filling.surface.carrier = eulerChar T.filling.surface.carrier := by
  let := (finiteSurfaceType_carrier S.filling).finiteCW
  let := (finiteSurfaceType_carrier T.filling).finiteCW
  obtain ⟨Φ, e, _, hs, htag, hc, hcarrier, hnormal⟩ := h
  exact eulerChar_carrier_eq_of_isotopic ⟨hs, htag, hc, hcarrier, hnormal⟩

/-! #### Rounded split-saddle shell package & multi-sheet graft split coordinates -/

/-- Complete geometric and Lee-orientation package for a rounded split-saddle spherical cobordism
`S : SphericalCobordism source target`, bundling its three-region planar pants charts, circular
incoming seam, and physical two-circle ordering on the outgoing link (F l.1294–1306). -/
structure RoundedShellPackage {source target : FramedLink}
    (S : SphericalCobordism source target) where
  /-- Three closed regions on `Core S.filling 1` glued onto the compact planar pants model. -/
  charts : S.RoundedSplitCharts
  /-- Circular seam homeomorphism of the incoming link support. -/
  seam : linkSupport source ≃ₜ Circle
  /-- Physical ordering of the two outgoing link components. -/
  out : Bool ≃ LinkComponent target

namespace RoundedShellPackage

variable {source target : FramedLink} {S T : SphericalCobordism source target}

/-- Construct a `RoundedShellPackage` from a compact-core homeomorphism to `planarSurface 2`. -/
def ofCoreHomeomorph (e : Core S.filling 1 ≃ₜ planarSurface 2)
    (seam : linkSupport source ≃ₜ Circle) (out : Bool ≃ LinkComponent target) :
    RoundedShellPackage S where
  charts := SphericalCobordism.RoundedSplitCharts.ofCoreHomeomorph e
  seam := seam
  out := out

/-- Construct a `RoundedShellPackage` from injective continuous planar coordinates on
`Core S.filling 1` with image `planarSurface 2`. -/
def ofPlanarCoordinates (p : C(Core S.filling 1, ℂ)) (hinj : Injective p)
    (hrange : range p = planarSurface 2)
    (seam : linkSupport source ≃ₜ Circle) (out : Bool ≃ LinkComponent target) :
    RoundedShellPackage S where
  charts := SphericalCobordism.RoundedSplitCharts.ofPlanarCoordinates p hinj hrange
  seam := seam
  out := out

/-- Transport a `RoundedShellPackage` across a collar-relative shell isotopy `S.Isotopic T`
(F l.1299–1306). -/
def transport (pkg : RoundedShellPackage S) (h : S.Isotopic T) :
    RoundedShellPackage T where
  charts := pkg.charts.transport h
  seam := pkg.seam
  out := pkg.out

/-- The glued compact-core homeomorphism `Core S.filling 1 ≃ₜ planarSurface 2` (F l.1294–1306). -/
@[no_expose] def coreHomeomorph (pkg : RoundedShellPackage S) :
    Core S.filling 1 ≃ₜ planarSurface 2 :=
  pkg.charts.coreHomeomorph

/-- The carrier of a rounded split shell is connected (F l.1294–1306). -/
theorem connectedSpace_carrier (pkg : RoundedShellPackage S) :
    ConnectedSpace S.filling.surface.carrier :=
  pkg.charts.connectedSpace_carrier

/-- The incoming seam link has exactly one connected component (F l.1294–1306). -/
theorem source_card (pkg : RoundedShellPackage S) :
    Nat.card (LinkComponent source) = 1 := by
  let : ConnectedSpace (linkSupport source) := pkg.seam.connectedSpace_iff.mpr inferInstance
  let : Unique (LinkComponent source) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (pkg.seam.symm 1))
  exact Nat.card_unique

/-- The outgoing link has exactly two connected components (F l.1294–1306). -/
theorem target_card (pkg : RoundedShellPackage S) :
    Nat.card (LinkComponent target) = 2 :=
  (Nat.card_congr pkg.out).symm.trans (by rw [Nat.card_eq_fintype_card]; decide)

/-- Every labelled version of a rounded split shell has sheet Euler characteristic `−1`
(F l.1294–1306; Ren–Willis equation (12)). -/
theorem sheetEuler_eq_neg_one {H : FramedLink → Type} (pkg : RoundedShellPackage S)
    (v : H source) (c : Sheet (S.labelled v)) :
    sheetEuler (S.labelled v) c = -1 := by
  let : ConnectedSpace (S.labelled v).surface.carrier := pkg.connectedSpace_carrier
  exact sheetEuler_of_planarPants (S.labelled v) (unitEndRadius S.inUnitBall) c pkg.coreHomeomorph

/-- The cellular Euler characteristic of a rounded split shell's carrier is `−1` (F l.1294–1306). -/
theorem eulerChar_carrier_eq_neg_one (pkg : RoundedShellPackage S) :
    letI := (finiteSurfaceType_carrier S.filling).finiteCW
    eulerChar S.filling.surface.carrier = -1 := by
  classical
  let := (finiteSurfaceType_carrier S.filling).finiteCW
  let := Fintype.ofFinite (Sheet S.filling)
  let : ConnectedSpace S.filling.surface.carrier := pkg.connectedSpace_carrier
  let c₀ : Sheet S.filling := Classical.choice inferInstance
  let : Unique (Sheet S.filling) := uniqueOfSubsingleton c₀
  rw [eulerChar_carrier_eq_sum_sheetEuler, Fintype.sum_unique]
  exact sheetEuler_of_planarPants S.filling (unitEndRadius S.inUnitBall) default pkg.coreHomeomorph

/-- The cellular Euler characteristic of the unit compact core `Core S.filling 1` is `−1`
(F l.1294–1306). -/
theorem eulerChar_core_eq_neg_one (pkg : RoundedShellPackage S) :
    letI := (finiteSurfaceType_core S.filling (unitEndRadius S.inUnitBall)).finiteCW
    eulerChar (Core S.filling (unitEndRadius S.inUnitBall).radius) = -1 := by
  let := (finiteSurfaceType_carrier S.filling).finiteCW
  let := (finiteSurfaceType_core S.filling (unitEndRadius S.inUnitBall)).finiteCW
  exact (unitEndRadius S.inUnitBall).coreHomotopyEquiv.symm.eulerChar_eq.trans
    pkg.eulerChar_carrier_eq_neg_one

/-- On any labelled rounded split shell, the Ren–Willis equation (12) exponent numerator equals `2`
(F l.1294–1306; Ren–Willis equation (12)). -/
theorem exponentNumerator_eq_two {H : FramedLink → Type} (pkg : RoundedShellPackage S)
    (v : H source) (c : Sheet (S.labelled v)) :
    exponentNumerator (S.labelled v) (endRadius (S.labelled v)).outputSheet c = 2 := by
  let : ConnectedSpace (S.labelled v).surface.carrier := pkg.connectedSpace_carrier
  let : Unique (Fin (S.labelled v).n) := ⟨⟨S.inputIndex⟩, fun j =>
    Fin.ext (by have hn : (S.labelled v).n = 1 := S.one; change j.val = 0; omega)⟩
  have hin : Nat.card (InputCircle (S.labelled v)) = 1 :=
    (Nat.card_congr (Equiv.uniqueSigma _ : InputCircle (S.labelled v) ≃ LinkComponent source)).trans
      pkg.source_card
  rw [exponentNumerator, pkg.sheetEuler_eq_neg_one v c,
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)),
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)),
    pkg.target_card, hin]
  norm_num

/-- Every labelled rounded split shell has Ren–Willis equation (12) exponent equal to `1`
(F l.1294–1306; Ren–Willis equation (12)). -/
theorem exponent_eq_one {H : FramedLink → Type} (pkg : RoundedShellPackage S)
    (v : H source) (c : Sheet (S.labelled v)) :
    exponent (S.labelled v) (endRadius (S.labelled v)).outputSheet c = 1 := by
  rw [exponent_eq_numerator_div_two, pkg.exponentNumerator_eq_two v c]
  norm_num

/-- Given `pkg : RoundedShellPackage S`, every labelled rounded split shell `S.labelled v`
satisfies `HasEvenExponents` (F l.1294–1306; Ren–Willis (12)). -/
theorem hasEvenExponents {H : FramedLink → Type} (pkg : RoundedShellPackage S)
    (v : H source) : HasEvenExponents (S.labelled v) := by
  intro c
  rw [pkg.exponentNumerator_eq_two v c]
  exact ⟨1, by norm_num⟩

/-- Explicit `±2 / 0` split-coordinate formula for `operation (S.labelled v)` on any input label
tuple `w` (F l.1294–1306; Ren–Willis equations (11)–(12)). -/
theorem operation_split_formula (pkg : RoundedShellPackage S) (v : Label source)
    (w : ∀ j : Fin (S.labelled v).n, Label ((S.labelled v).link j)) (s : Bool → Bool) :
    operation (S.labelled v) w (s ∘ pkg.out.symm) =
      if s false = s true then
        (if s false then (-2 : ℚ) else 2) * w S.inputIndex (fun _ => s false)
      else 0 := by
  let : ConnectedSpace (S.labelled v).surface.carrier := pkg.connectedSpace_carrier
  let : Unique (Sheet (S.labelled v)) := uniqueOfSubsingleton (Classical.choice inferInstance)
  let : ConnectedSpace (linkSupport source) := pkg.seam.connectedSpace_iff.mpr inferInstance
  let : Unique (LinkComponent source) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (pkg.seam.symm 1))
  let : Unique (LinkComponent ((S.labelled v).link S.inputIndex)) :=
    inferInstanceAs (Unique (LinkComponent source))
  exact operation_split_coordinates (B := S.labelled v) (i := S.inputIndex)
    S.one (unitEndRadius S.inUnitBall) pkg.coreHomeomorph pkg.out w s

/-- Explicit `±2 / 0` split-coordinate formula for `evaluate (S.labelled v)`
(F l.1294–1306; Ren–Willis equations (11)–(12)). -/
theorem evaluate_split_formula (pkg : RoundedShellPackage S) (v : Label source) (s : Bool → Bool) :
    evaluate (S.labelled v) (s ∘ pkg.out.symm) =
      if s false = s true then
        (if s false then (-2 : ℚ) else 2) * v (fun _ => s false)
      else 0 :=
  pkg.operation_split_formula v (S.labelled v).label s

/-- On a rounded split shell, any mixed outgoing orientation (`s false ≠ s true`) evaluates to `0`
(Ren–Willis equations (11)–(12)). -/
theorem evaluate_split_mixed (pkg : RoundedShellPackage S) (v : Label source)
    {s : Bool → Bool} (hmix : s false ≠ s true) :
    evaluate (S.labelled v) (s ∘ pkg.out.symm) = 0 := by
  rw [pkg.evaluate_split_formula v s, ite_eq_right hmix]

/-- **Multi-sheet grafting into a rounded split shell:** grafting ANY (possibly disconnected!)
unit-ball Lee filling `F : BallFilling Label source` with `HasEvenExponents F` into `S.labelled v`
preserves per-sheet parity and yields the exact `±2 / 0` split-coordinate evaluation of
`evaluate F` (F l.1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)). -/
theorem graft_multiSheet_split_formula (pkg : RoundedShellPackage S) (v : Label source)
    {F : BallFilling Label source} {D : BallFilling Label target}
    {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    (P : MultiGraftPackage (S.labelled v) D S.inputIndex F a)
    (hF : HasEvenExponents F) :
    HasEvenExponents D ∧
      evaluate D = operation (S.labelled v)
        (Function.update (S.labelled v).label S.inputIndex (evaluate F)) ∧
      ∀ s : Bool → Bool,
        evaluate D (s ∘ pkg.out.symm) =
          if s false = s true then
            (if s false then (-2 : ℚ) else 2) * evaluate F (fun _ => s false)
          else 0 := by
  have hS := pkg.hasEvenExponents v
  refine ⟨hasEvenExponents_graft P.graft P.inUnitBall hS hF, P.evaluate_graft hS hF, fun s => ?_⟩
  have hupd : Function.update (S.labelled v).label S.inputIndex (evaluate F) S.inputIndex =
      evaluate F := Function.update_self S.inputIndex (evaluate F) (S.labelled v).label
  rw [P.evaluate_graft hS hF, pkg.operation_split_formula v _ s, hupd]
  rfl

/-- **Collar-relative isotopy comparison for multi-sheet grafts into rounded split shells:**
given `h : S.Isotopic T`, any unit-ball Lee filling `F` with `HasEvenExponents F`, and grafts `D`
(into `S`) and `E` (into `T`), both grafts preserve `HasEvenExponents`, have identical Lee
evaluations `evaluate D = evaluate E`, and satisfy the exact `±2 / 0` split-coordinate formula
(F l.1294–1306, 1351–1354). -/
theorem relative_isotopic_graft_split_formula (pkg : RoundedShellPackage S)
    (h : S.Isotopic T) (v : Label source)
    {F : BallFilling Label source} {D E : BallFilling Label target}
    {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    {b : Fin E.n ≃ {j : Fin T.filling.n // j ≠ T.inputIndex} ⊕ Fin F.n}
    (P : MultiGraftPackage (S.labelled v) D S.inputIndex F a)
    (Q : MultiGraftPackage (T.labelled v) E T.inputIndex F b)
    (hF : HasEvenExponents F) :
    HasEvenExponents D ∧ HasEvenExponents E ∧
      evaluate D = evaluate E ∧
      ∀ s : Bool → Bool,
        evaluate D (s ∘ pkg.out.symm) =
          if s false = s true then
            (if s false then (-2 : ℚ) else 2) * evaluate F (fun _ => s false)
          else 0 := by
  let pkgT := pkg.transport h
  obtain ⟨hD, _, hDsplit⟩ := pkg.graft_multiSheet_split_formula v P hF
  obtain ⟨hE, _, _⟩ := pkgT.graft_multiSheet_split_formula v Q hF
  exact ⟨hD, hE, h.evaluate_graft P.inUnitBall P.graft Q.graft, hDsplit⟩

/-- Grafting a unit-ball radial filling `F` (`F.IsRadial v`) into a rounded split shell
`S.labelled v` preserves per-sheet parity and reproduces `evaluate (S.labelled v)` identically
(F l.1294–1306; MWW Example 5.6). -/
theorem graft_radial_id (pkg : RoundedShellPackage S) (v : Label source)
    {F : BallFilling Label source} {D : BallFilling Label target}
    {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    (P : MultiGraftPackage (S.labelled v) D S.inputIndex F a)
    (hFrad : F.IsRadial v) :
    HasEvenExponents D ∧ evaluate D = evaluate (S.labelled v) :=
  evaluate_graft_right_radial P (pkg.hasEvenExponents v) hFrad

end RoundedShellPackage

/-! #### Relative ball marking & ordered graft coherence (`LeeRelativeBall` + `LeeRelativeShell`) -/

/-- Linking a `SphericalCobordism` to its `labelled` filling inside a `SignedBallMarking`:
`M.label target (S.eval L.algebra w) = M.evaluator.signed.cobordismMap S (M.label source w)`
(F l.1272–1306). -/
theorem signedBallMarking_eval_eq_cobordismMap {k : Type} [Field k] {T : Gl2DiskTheory k}
    {U : CoherentDiskAlgebra k T} {L : LasagnaTheory k} (M : SignedBallMarking U L)
    {source target : FramedLink} (S : SphericalCobordism source target) (w : L.algebra.H source) :
    M.label target (S.eval L.algebra w) =
      M.evaluator.signed.cobordismMap S (M.label source w) := by
  let v : ∀ i : Fin S.filling.n, L.algebra.H (S.filling.link i) :=
    fun i => (S.link_eq_source i).symm ▸ w
  let B₀ : BallFilling L.algebra.H target := { S.filling with label := v }
  have hiso : B₀.IsotopicAlong (S.labelled w)
      (TauCeti.Diffeotopy.refl (𝓡 4) ∞ E4) (Equiv.refl _) := by
    refine ⟨⟨∅, isCompact_empty, fun _ _ _ => TauCeti.Diffeotopy.refl_apply _⟩, ?_, ?_, ?_, ?_⟩
    · intro i
      have htag : ∀ (K : FramedLink) (h : K = source),
          (⟨source, w⟩ : Σ K', L.algebra.H K') = ⟨K, h.symm ▸ w⟩ := by
        rintro _ rfl
        rfl
      exact htag _ (S.link_eq_source i)
    · intro i
      exact Eventually.of_forall fun _ => by
        simp [B₀, SphericalCobordism.labelled, TauCeti.Diffeotopy.final_refl]
        rfl
    · simp [B₀, SphericalCobordism.labelled, TauCeti.Diffeotopy.final_refl]
    · exact Eventually.of_forall fun _ => by
        simp [B₀, SphericalCobordism.labelled, TauCeti.Diffeotopy.final_refl]
  have hev : L.algebra.ev B₀ = L.algebra.ev (S.labelled w) := by
    simpa only [Units.val_one, Int.cast_one, one_smul] using
      L.algebra.ev_isotopic B₀ (S.labelled w) (.ordered hiso strictMono_id)
  have hcyl := M.cylinder S v
  rw [hev] at hcyl
  have hrec : (S.input ▸ M.label (S.filling.link ⟨0, by have := S.one; omega⟩)
      (v ⟨0, by have := S.one; omega⟩) : M.evaluator.signed.linkHomology source) =
      M.label source w := by
    have haux : ∀ (K : FramedLink) (h₁ h₂ : K = source),
        (h₁ ▸ M.label K (h₂.symm ▸ w) : M.evaluator.signed.linkHomology source) =
          M.label source w := fun K h₁ h₂ => by
      subst h₁
      rfl
    exact haux _ S.input (S.link_eq_source _)
  rw [SphericalCobordism.eval_apply, ← hrec]
  exact hcyl

/-- The signed disk-to-face cobordism map `M.evaluator.signed.cobordismMap` is invariant under
collar-relative isotopy `S.Isotopic S'` (F l.1272–1306). -/
theorem signedBallMarking_cobordismMap_eq_of_isotopic {k : Type} [Field k] {T : Gl2DiskTheory k}
    {U : CoherentDiskAlgebra k T} {L : LasagnaTheory k} (M : SignedBallMarking U L)
    {source target : FramedLink} {S S' : SphericalCobordism source target}
    (h : S.Isotopic S') :
    M.evaluator.signed.cobordismMap S = M.evaluator.signed.cobordismMap S' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨w, rfl⟩ := (M.label source).surjective x
  rw [← signedBallMarking_eval_eq_cobordismMap M S w,
    ← signedBallMarking_eval_eq_cobordismMap M S' w,
    S.eval_eq_of_isotopic L.algebra h]

/-- Bundled comparison package for two ordered grafts of the same unit-ball filling `F` into
collar-relative isotopic spherical cobordisms `S.Isotopic S'`, inside a signed ball marking
`M : SignedBallMarking U L` (F l.203–210, 1294–1306). -/
structure RelativeOrderedGraftPackage {k : Type} [Field k] {T : Gl2DiskTheory k}
    {U : CoherentDiskAlgebra k T} {L : LasagnaTheory k} (M : SignedBallMarking U L)
    {source target : FramedLink} (S S' : SphericalCobordism source target)
    (F : BallFilling L.algebra.H source) (D E : BallFilling L.algebra.H target)
    (v : L.algebra.H source) where
  /-- Collar-relative ambient isotopy between the two shells. -/
  isotopic : S.Isotopic S'
  /-- Unit-ball collar certificate on the inserted filling `F`. -/
  inUnitBall : F.IsInUnitBall
  /-- Ordered substitution presenting `D` from `S` and `F`. -/
  leftSubst : (S.labelled v).IsOrderedSubst S.inputIndex F D
  /-- Ordered substitution presenting `E` from `S'` and `F`. -/
  rightSubst : (S'.labelled v).IsOrderedSubst S'.inputIndex F E

namespace RelativeOrderedGraftPackage

variable {k : Type} [Field k] {T : Gl2DiskTheory k}
  {U : CoherentDiskAlgebra k T} {L : LasagnaTheory k} {M : SignedBallMarking U L}
  {source target : FramedLink} {S S' : SphericalCobordism source target}
  {F : BallFilling L.algebra.H source} {D E : BallFilling L.algebra.H target}
  {v : L.algebra.H source}

/-- The two ordered grafts are related by a signed isotopy with Koszul sign `+1`
(F l.203–210, 1294–1306). -/
theorem signedIsotopy_one (R : RelativeOrderedGraftPackage M S S' F D E v) :
    D.SignedIsotopy L.algebra.grade E 1 :=
  R.isotopic.ordered_graft L.algebra.grade R.inUnitBall R.leftSubst R.rightSubst

/-- The two ordered grafts have identical lasagna evaluations `L.algebra.ev D = L.algebra.ev E`
(F l.1294–1306). -/
theorem ev_eq (R : RelativeOrderedGraftPackage M S S' F D E v) :
    L.algebra.ev D = L.algebra.ev E := by
  simpa only [Units.val_one, Int.cast_one, one_smul] using
    L.algebra.ev_isotopic D E R.signedIsotopy_one

/-- The two ordered grafts have identical signed ball readings on their ordered input tensors
(F l.203–210, 1294–1306). -/
theorem marking_op_eq (R : RelativeOrderedGraftPackage M S S' F D E v) :
    M.evaluator.toClosedDiskMovies.op D.geometry (⨂ₜ[k] i, M.label (D.link i) (D.label i)) =
      M.evaluator.toClosedDiskMovies.op E.geometry (⨂ₜ[k] i, M.label (E.link i) (E.label i)) :=
  M.ordered_graft_operation R.isotopic R.inUnitBall v R.leftSubst R.rightSubst

/-- When the shell label matches `L.algebra.ev F`, both ordered grafts' signed ball readings agree
with both shells' `eval` maps and with `M.evaluator.signed.cobordismMap S` and `S'`
(F l.203–210, 1272–1306). -/
theorem marking_op_eq_cobordismMap
    (R : RelativeOrderedGraftPackage M S S' F D E (L.algebra.ev F)) :
    M.evaluator.toClosedDiskMovies.op D.geometry (⨂ₜ[k] i, M.label (D.link i) (D.label i)) =
        M.evaluator.signed.cobordismMap S (M.label source (L.algebra.ev F)) ∧
      M.evaluator.toClosedDiskMovies.op E.geometry (⨂ₜ[k] i, M.label (E.link i) (E.label i)) =
        M.evaluator.signed.cobordismMap S' (M.label source (L.algebra.ev F)) ∧
      M.evaluator.signed.cobordismMap S (M.label source (L.algebra.ev F)) =
        M.evaluator.signed.cobordismMap S' (M.label source (L.algebra.ev F)) := by
  have hD : S.eval L.algebra (L.algebra.ev F) = L.algebra.ev D := by
    simpa only [Units.val_one, Int.cast_one, one_smul] using
      S.eval_signed_graft L.algebra F D R.inUnitBall (.ordered R.leftSubst)
  have hE : S'.eval L.algebra (L.algebra.ev F) = L.algebra.ev E := by
    simpa only [Units.val_one, Int.cast_one, one_smul] using
      S'.eval_signed_graft L.algebra F E R.inUnitBall (.ordered R.rightSubst)
  refine ⟨?_, ?_, ?_⟩
  · rw [← M.ball_eq, ← hD, signedBallMarking_eval_eq_cobordismMap M S (L.algebra.ev F)]
  · rw [← M.ball_eq, ← hE, signedBallMarking_eval_eq_cobordismMap M S' (L.algebra.ev F)]
  · exact LinearMap.congr_fun (signedBallMarking_cobordismMap_eq_of_isotopic M R.isotopic) _

end RelativeOrderedGraftPackage

/-- Chaining two collar-relative isotopies `S₁.Isotopic S₂` and `S₂.Isotopic S₃` propagates
signed-ball-marking equality across ordered grafts `D₁`, `D₂`, `D₃` (F l.203–210, 1294–1306). -/
theorem ordered_graft_chain_marking_eq {k : Type} [Field k] {T : Gl2DiskTheory k}
    {U : CoherentDiskAlgebra k T} {L : LasagnaTheory k} (M : SignedBallMarking U L)
    {source target : FramedLink} {S₁ S₂ S₃ : SphericalCobordism source target}
    {F : BallFilling L.algebra.H source} {D₁ D₂ D₃ : BallFilling L.algebra.H target}
    (v : L.algebra.H source)
    (R₁₂ : RelativeOrderedGraftPackage M S₁ S₂ F D₁ D₂ v)
    (R₂₃ : RelativeOrderedGraftPackage M S₂ S₃ F D₂ D₃ v) :
    M.evaluator.toClosedDiskMovies.op D₁.geometry (⨂ₜ[k] i, M.label (D₁.link i) (D₁.label i)) =
      M.evaluator.toClosedDiskMovies.op D₃.geometry (⨂ₜ[k] i, M.label (D₃.link i) (D₃.label i)) :=
  R₁₂.marking_op_eq.trans R₂₃.marking_op_eq

end RelativeShellAndRoundedCore

/-! ### Section 5: Master Lee Graft & Orientation Unifying Assembly -/

section MasterAssembly

/-- Top-level complete filling interface unifying `LeeFilling`, `LeeFiniteSurface`,
`LeeSurfaceParity`, and `LeeOrientationSum` for any collared ball filling `F`
(F l.590–598, 1294–1306; Ren–Willis equations (11)–(12)). -/
structure LeeFillingCompleteInterface {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) where
  /-- A strict conical cutoff package beyond every input ball. -/
  strictCore : StrictCorePackage F
  /-- Finiteness of the set of connected sheets. -/
  finiteSheets : Finite (Sheet F)
  /-- Finite surface type of the full punctured surface carrier. -/
  finiteCarrier : FiniteSurfaceType F.surface.carrier
  /-- Finite surface type of the strict cutoff compact core. -/
  finiteCore : FiniteSurfaceType (Core F strictCore.endRadius.radius)

namespace LeeFillingCompleteInterface

/-- Every collared ball filling canonically admits a `LeeFillingCompleteInterface`
(F l.590–598, 1294–1306). -/
theorem exists_interface {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L) :
    Nonempty (LeeFillingCompleteInterface F) := by
  obtain ⟨pkg⟩ := StrictCorePackage.exists_package F
  exact ⟨⟨pkg, LeeFilling.finite_sheet F, finiteSurfaceType_carrier F, pkg.finiteSurfaceType_core⟩⟩

open Classical in
/-- Within a `LeeFillingCompleteInterface`, the carrier Euler characteristic, the strict-core
Euler characteristic, and the sum of per-sheet Euler numbers all agree, and
`SurfaceCappingHypothesis` implies both per-sheet and global Euler parity
(F l.590–598, 1294–1306). -/
theorem summary {H : FramedLink → Type} {L : FramedLink} {F : BallFilling H L}
    (X : LeeFillingCompleteInterface F) (cap : SurfaceCappingHypothesis) :
    letI := X.finiteCarrier.finiteCW
    letI := X.finiteCore.finiteCW
    letI := Fintype.ofFinite (Sheet F)
    eulerChar F.surface.carrier = ∑ c : Sheet F, sheetEuler F c ∧
      eulerChar (Core F X.strictCore.endRadius.radius) = eulerChar F.surface.carrier ∧
      HasEvenExponents F ∧
      Even (-(eulerChar F.surface.carrier) + (Nat.card (LinkComponent L) : ℤ) -
        Nat.card (InputCircle F)) := by
  let := X.finiteCarrier.finiteCW
  let := X.finiteCore.finiteCW
  let := Fintype.ofFinite (Sheet F)
  have hEven := hasEvenExponents_of_surfaceCapping F cap
  refine ⟨eulerChar_carrier_eq_sum_sheetEuler F,
    (eulerChar_core_eq_sum_sheetEuler F X.strictCore.endRadius).trans
      (eulerChar_carrier_eq_sum_sheetEuler F).symm,
    hEven, even_global_exponentNumerator F hEven⟩

end LeeFillingCompleteInterface

/-- Top-level multi-graft interface unifying `LeeCollarCover`, `LeeGraftGeometry`,
`LeeMultiGraftGeometry`, `LeeMultiGraft`, `LeeSurfaceParity`, and `LeeIsotopy`
(F l.1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)). -/
structure LeeMultiGraftCompleteInterface {L : FramedLink}
    (B D : BallFilling Label L) (i : Fin B.n) (G : BallFilling Label (B.link i))
    (a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n) where
  /-- Core multi-graft geometric certificate. -/
  pkg : MultiGraftPackage B D i G a
  /-- Mayer–Vietoris thickened collar open cover of the graft. -/
  cover : GraftOpenCoverData (B := B) (D := D) (i := i) (G := G) pkg.inUnitBall (endRadius B)

namespace LeeMultiGraftCompleteInterface

/-- Every collared substitution `B.IsSubstAlong i G D a` with `G.IsInUnitBall` admits a
`LeeMultiGraftCompleteInterface` (F l.1294–1306, 1351–1354). -/
theorem exists_interface {L : FramedLink} {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall) :
    Nonempty (LeeMultiGraftCompleteInterface B D i G a) := by
  obtain ⟨cov⟩ := GraftOpenCoverData.exists_cover graft hG (endRadius B)
  exact ⟨⟨⟨graft, hG⟩, cov⟩⟩

end LeeMultiGraftCompleteInterface

open Classical in
/-- **General Multi-Sheet, Multi-Circle Lee Graft & Orientation Summary:**
Given `SurfaceCappingHypothesis`, a collared ball substitution `B.IsSubstAlong i G D a`
with `G.IsInUnitBall`, and an isotopy `D.Isotopic D'`, all of the following hold simultaneously:
1. Finite surface type holds on `B`, `G`, `D`, and `D'`, and `D` admits a Mayer–Vietoris collar
   open cover whose overlap has Euler characteristic zero;
2. The sheets of `D` are the pushout `Quot (GraftRel B i G) ≃ Sheet D`, and orientations of `D`
   biject with seam-compatible orientation pairs via `graftOrientations`;
3. Both componentwise Euler additivity (`sheetEuler_graft_component`) and global Euler additivity
   (`χ(D) = χ(B) + χ(G)`) hold;
4. Per-sheet parity `HasEvenExponents` holds on `B`, `G`, `D`, and `D'`, and componentwise
   Ren–Willis equation (12) exponent additivity holds on every sheet of `D`;
5. Both the arbitrary-label graft law `operation D (graftLabels graft vB vG) = operation B
   (Function.update vB i (operation G vG))` and the evaluated isotopy-invariant graft law
   `evaluate D' = evaluate D = operation B (Function.update B.label i (evaluate G))` hold
(F l.590–598, 1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)). -/
theorem master_lee_graft_orientation_assembly {L : FramedLink}
    {B D D' : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (hIso : D.Isotopic D') (cap : SurfaceCappingHypothesis) :
    letI := (finiteSurfaceType_carrier B).finiteCW
    letI := (finiteSurfaceType_carrier G).finiteCW
    letI := (finiteSurfaceType_carrier D).finiteCW
    letI := (finiteSurfaceType_carrier D').finiteCW
    letI := Fintype.ofFinite (Sheet B)
    letI := Fintype.ofFinite (Sheet G)
    FiniteSurfaceType B.surface.carrier ∧
      FiniteSurfaceType G.surface.carrier ∧
      FiniteSurfaceType D.surface.carrier ∧
      Nonempty (GraftOpenCoverData (B := B) (D := D) (i := i) (G := G) hG (endRadius B)) ∧
      Nonempty (Quot (GraftRel B i G) ≃ Sheet D) ∧
      (∀ d : Sheet D,
        sheetEuler D d =
          (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d), sheetEuler B b) +
          (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d), sheetEuler G g)) ∧
      eulerChar D.surface.carrier = eulerChar B.surface.carrier + eulerChar G.surface.carrier ∧
      eulerChar D'.surface.carrier = eulerChar D.surface.carrier ∧
      (HasEvenExponents B ∧ HasEvenExponents G ∧ HasEvenExponents D ∧ HasEvenExponents D') ∧
      (∀ d : Sheet D,
        exponent D (endRadius D).outputSheet d =
          (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d),
            exponent B (endRadius B).outputSheet b) +
          (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d),
            exponent G (endRadius G).outputSheet g)) ∧
      (∀ (vB : ∀ j, Label (B.link j)) (vG : ∀ k, Label (G.link k)),
        operation D (graftLabels graft vB vG) =
          operation B (Function.update vB i (operation G vG))) ∧
      evaluate D = operation B (Function.update B.label i (evaluate G)) ∧
      evaluate D' = evaluate D := by
  let := (finiteSurfaceType_carrier B).finiteCW
  let := (finiteSurfaceType_carrier G).finiteCW
  let := (finiteSurfaceType_carrier D).finiteCW
  let := (finiteSurfaceType_carrier D').finiteCW
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  have hB_even : HasEvenExponents B := hasEvenExponents_of_surfaceCapping B cap
  have hG_even : HasEvenExponents G := hasEvenExponents_of_surfaceCapping G cap
  have hD_even : HasEvenExponents D := hasEvenExponents_graft graft hG hB_even hG_even
  obtain ⟨Φ, e, motion⟩ := hIso
  have hD'_even : HasEvenExponents D' := (hasEvenExponents_iff_of_isotopic motion).mp hD_even
  refine ⟨finiteSurfaceType_carrier B, finiteSurfaceType_carrier G, finiteSurfaceType_carrier D,
    GraftOpenCoverData.exists_cover graft hG (endRadius B),
    ⟨sheetQuotientEquiv graft hG⟩,
    fun d => sheetEuler_graft_component graft hG d,
    eulerChar_graft_carrier graft hG,
    (eulerChar_carrier_eq_of_isotopic motion).symm,
    ⟨hB_even, hG_even, hD_even, hD'_even⟩,
    fun d => exponent_graft_component graft hG hB_even hG_even d,
    fun vB vG => operation_graft_labels graft hG hB_even hG_even vB vG,
    operation_graft graft hG hB_even hG_even,
    (evaluate_isotopic motion).symm⟩

/-- **Vacuum, Radial Unit Cylinder & Left/Right Radial Graft Unitality:**
Combines `LeeOrientationSum`, `LeeRadial`, `LeeRadialUnit`, `LeeMultiGraft`, and `LeeIsotopy`:
1. The empty ball filling has Euler characteristic `0`, satisfies `HasEvenExponents`, and evaluates
   to the rational vacuum `1`;
2. Every canonical radial filling `Filling.radial L r hr v` has polar decomposition,
   `sheetEuler = 0`, `exponentNumerator = 0`, `weight = 1`, `HasEvenExponents`, `χ = 0`, and
   acts as the identity `operation = id` and `evaluate = v`;
3. Every `G.IsRadial label` filling has `sheetEuler = 0`, `HasEvenExponents`, and `evaluate`
   equal to `label`;
4. Grafting a radial filling on the right into any `HasEvenExponents` filling preserves parity and
   evaluation, and grafting any `HasEvenExponents` filling on the left into a canonical radial
   filling preserves parity and evaluation
(MWW Example 5.4 & 5.6; Ren–Willis Prop. 2.8(1) & (5), equations (11)–(12)). -/
theorem master_lee_radial_unit_and_vacuum_laws (L : FramedLink) (r : ℝ) (hr : 0 < r) (v : Label L) :
    letI := (finiteSurfaceType_carrier (Filling.emptyBall Label)).finiteCW
    letI := (finiteSurfaceType_carrier (Filling.radial L r hr v)).finiteCW
    (evaluate (Filling.emptyBall Label) = 1 ∧
      HasEvenExponents (Filling.emptyBall Label) ∧
      eulerChar (Filling.emptyBall Label).surface.carrier = 0) ∧
    (Nonempty (Exterior L r ≃ₜ linkSupport L × Ici r) ∧
      Nat.card (Sheet (Filling.radial L r hr v)) = Nat.card (LinkComponent L) ∧
      (∀ c : Sheet (Filling.radial L r hr v), sheetEuler (Filling.radial L r hr v) c = 0) ∧
      (∀ c : Sheet (Filling.radial L r hr v),
        exponentNumerator (Filling.radial L r hr v) (endRadius _).outputSheet c = 0) ∧
      (∀ s, weight (Filling.radial L r hr v) (endRadius _).outputSheet s = 1) ∧
      HasEvenExponents (Filling.radial L r hr v) ∧
      eulerChar (Filling.radial L r hr v).surface.carrier = 0 ∧
      evaluate (Filling.radial L r hr v) = v) ∧
    (∀ (B D : BallFilling Label L) (i : Fin B.n) (G : BallFilling Label (B.link i))
      (a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n),
      B.IsSubstAlong i G D a → G.IsInUnitBall → HasEvenExponents B → G.IsRadial (B.label i) →
        HasEvenExponents D ∧ evaluate D = evaluate B) ∧
    (∀ (D G : BallFilling Label L) (a : Fin D.n ≃ {j : Fin 1 // j ≠ 0} ⊕ Fin G.n),
      (Filling.radial L r hr v).IsSubstAlong (0 : Fin 1) G D a → G.IsInUnitBall →
      HasEvenExponents G →
        HasEvenExponents D ∧ evaluate D = evaluate G) := by
  let := (finiteSurfaceType_carrier (Filling.emptyBall Label)).finiteCW
  let := (finiteSurfaceType_carrier (Filling.radial L r hr v)).finiteCW
  refine ⟨⟨evaluate_emptyBall, hasEvenExponents_emptyBall, eulerChar_emptyBall⟩,
    ⟨⟨LeeRadial.polar L r hr⟩, RadialFillingPackage.card_sheet L r hr v,
      RadialFillingPackage.sheetEuler_eq_zero L r hr v,
      RadialFillingPackage.exponentNumerator_eq_zero L r hr v (endRadius _),
      RadialFillingPackage.weight_eq_one L r hr v (endRadius _),
      RadialFillingPackage.hasEvenExponents L r hr v,
      RadialFillingPackage.eulerChar_carrier_eq_zero L r hr v,
      evaluate_radial r hr v⟩,
    fun B D i G a graft hG hB hGrad => evaluate_graft_right_radial ⟨graft, hG⟩ hB hGrad,
    fun D G a graft hG hGeven => evaluate_graft_left_canonical_radial r hr v ⟨graft, hG⟩ hGeven⟩

/-- **Relative Rounded Split-Shell Graft & Signed Ball Marking Summary:**
Given a collar-relative isotopy `h : S.Isotopic T` of rounded split-saddle shells, combines
`LeePants`, `LeeRoundedCore`, `LeeRelativeShell`, `LeeRelativeBall`, `LeeMultiGraft`, and
`LeeIsotopy`:
1. Both `S` and `T` have connected carriers, compact cores homeomorphic to `planarSurface 2`
   (and to each other), cellular Euler characteristic `−1`, sheet Euler number `−1`, exponent `1`,
   and `HasEvenExponents`;
2. Grafting any (possibly disconnected) unit-ball Lee filling `F` with `HasEvenExponents F` into
   `S.labelled v` and `T.labelled v` produces fillings `D` and `E` satisfying `HasEvenExponents`,
   `evaluate D = evaluate E`, and the explicit `±2 / 0` split-coordinate formula on `evaluate F`;
3. For any field `k`, `LasagnaTheory k`, and `SignedBallMarking U L`, ordered grafts `D_alg` and
   `E_alg` of a unit-ball filling `F_alg` into `S.labelled (L.algebra.ev F_alg)` and
   `T.labelled (L.algebra.ev F_alg)` are related by a signed isotopy of sign `+1` and have
   identical signed ball readings equal to both `M.evaluator.signed.cobordismMap S` and `T`
   evaluated on `M.label source (L.algebra.ev F_alg)`
(F l.203–210, 1272–1306, 1351–1354; Ren–Willis Prop. 2.6 & 2.8(5)). -/
theorem master_relative_rounded_shell_and_ball_marking {source target : FramedLink}
    {S T : SphericalCobordism source target}
    (pkg : RoundedShellPackage S) (h : S.Isotopic T) (v : Label source)
    {F : BallFilling Label source} {D E : BallFilling Label target}
    {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    {b : Fin E.n ≃ {j : Fin T.filling.n // j ≠ T.inputIndex} ⊕ Fin F.n}
    (graftL : (S.labelled v).IsSubstAlong S.inputIndex F D a)
    (graftR : (T.labelled v).IsSubstAlong T.inputIndex F E b)
    (hF : F.IsInUnitBall) (hF_even : HasEvenExponents F)
    {k : Type} [Field k] {DTh : Gl2DiskTheory k} {U : CoherentDiskAlgebra k DTh}
    {LTh : LasagnaTheory k} (M : SignedBallMarking U LTh)
    {F_alg : BallFilling LTh.algebra.H source} {D_alg E_alg : BallFilling LTh.algebra.H target}
    (hF_alg : F_alg.IsInUnitBall)
    (leftAlg : (S.labelled (LTh.algebra.ev F_alg)).IsOrderedSubst S.inputIndex F_alg D_alg)
    (rightAlg : (T.labelled (LTh.algebra.ev F_alg)).IsOrderedSubst T.inputIndex F_alg E_alg) :
    letI := (finiteSurfaceType_carrier S.filling).finiteCW
    letI := (finiteSurfaceType_carrier T.filling).finiteCW
    (Nonempty (Core S.filling 1 ≃ₜ Core T.filling 1) ∧
      Nonempty (Core S.filling 1 ≃ₜ planarSurface 2) ∧
      Nonempty (Core T.filling 1 ≃ₜ planarSurface 2) ∧
      ConnectedSpace S.filling.surface.carrier ∧
      ConnectedSpace T.filling.surface.carrier ∧
      eulerChar S.filling.surface.carrier = -1 ∧
      eulerChar T.filling.surface.carrier = -1 ∧
      HasEvenExponents (S.labelled v) ∧
      HasEvenExponents (T.labelled v) ∧
      evaluate (S.labelled v) = evaluate (T.labelled v)) ∧
    (HasEvenExponents D ∧ HasEvenExponents E ∧
      evaluate D = evaluate E ∧
      ∀ s : Bool → Bool,
        evaluate D (s ∘ pkg.out.symm) =
          if s false = s true then
            (if s false then (-2 : ℚ) else 2) * evaluate F (fun _ => s false)
          else 0) ∧
    (D_alg.SignedIsotopy LTh.algebra.grade E_alg 1 ∧
      M.evaluator.toClosedDiskMovies.op D_alg.geometry
        (⨂ₜ[k] i, M.label (D_alg.link i) (D_alg.label i)) =
        M.evaluator.toClosedDiskMovies.op E_alg.geometry
          (⨂ₜ[k] i, M.label (E_alg.link i) (E_alg.label i)) ∧
      M.evaluator.toClosedDiskMovies.op D_alg.geometry
        (⨂ₜ[k] i, M.label (D_alg.link i) (D_alg.label i)) =
        M.evaluator.signed.cobordismMap S (M.label source (LTh.algebra.ev F_alg)) ∧
      M.evaluator.signed.cobordismMap S = M.evaluator.signed.cobordismMap T) := by
  let := (finiteSurfaceType_carrier S.filling).finiteCW
  let := (finiteSurfaceType_carrier T.filling).finiteCW
  let pkgT := pkg.transport h
  let R : RelativeOrderedGraftPackage M S T F_alg D_alg E_alg (LTh.algebra.ev F_alg) :=
    ⟨h, hF_alg, leftAlg, rightAlg⟩
  refine ⟨⟨h.nonempty_coreHomeomorph, ⟨pkg.coreHomeomorph⟩, ⟨pkgT.coreHomeomorph⟩,
      pkg.connectedSpace_carrier, pkgT.connectedSpace_carrier,
      pkg.eulerChar_carrier_eq_neg_one, pkgT.eulerChar_carrier_eq_neg_one,
      pkg.hasEvenExponents v, pkgT.hasEvenExponents v,
      sphericalCobordism_isotopic_evaluate h v⟩,
    pkg.relative_isotopic_graft_split_formula h v ⟨graftL, hF⟩ ⟨graftR, hF⟩ hF_even,
    ⟨R.signedIsotopy_one, R.marking_op_eq, R.marking_op_eq_cobordismMap.1,
      signedBallMarking_cobordismMap_eq_of_isotopic M h⟩⟩

end MasterAssembly

end ExoticS4.Movie.LeeGraftOrientationAssembly
