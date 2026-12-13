/-
Intrinsic closed-manifold Lee evaluation, descent to the skein lasagna module,
and the exact isomorphism `S₀(S⁴) ≃ₗ[ℚ] ℚ` (`finrank = 1`) for the Lee lasagna
theory (MWW Definitions 5.1–5.3, Example 5.4; Ren–Willis Proposition 2.8,
equations (11)–(12); F l.199–210, 590–598, 1294–1306, 1351–1354; X l.62–64).
-/
module

public import ExoticS4.Lib.Movie.LeeLasagnaTheory
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MayerVietoris
import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Orientation
import TauCeti.Topology.CWComplex.Classical.PathComponent
import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Intrinsic closed-manifold Lee evaluation and exact `S₀(S⁴) ≃ₗ[ℚ] ℚ`

For any compact oriented smooth four-manifold `(W, o)` (without boundary) and
any lasagna filling `F : Filling Label W o c` with labels in the Lee label
spaces `Label ℓ = (LinkComponent ℓ → Bool) → ℚ`, the punctured surface carrier
`F.surface.carrier` is a compact oriented smooth surface with boundary given by
the input spheres. We define the intrinsic closed-manifold Lee evaluation
`evaluateClosed F : ℚ` directly on `W` by summing over orientations of the
connected components of `F.surface.carrier`, weighted by the Ren–Willis
equation (12) powers `(±2) ^ ((-χ(s) - #in(s)) / 2)`, with no choice of ball
chart.

We prove:

* **Multilinearity** in the input labels (`evaluateClosed_update_add`,
  `evaluateClosed_update_smul`).
* **Finite surface type and per-sheet Euler parity** on every compact oriented
  four-manifold (`finiteSurfaceType_closedCarrier`,
  `even_closedExponentNumerator`), using the intrinsic half-space atlas and
  oriented surface capping (`External.DiffTop.exists_cappedSurface`).
* **Signed isotopy invariance** (`evaluateClosed_isotopic`,
  `evaluateClosed_signedIsotopy`) and **diffeomorphism invariance**
  (`evaluateClosed_map`).
* **Compatibility with ball pullback** (`evaluateClosed_eq_evaluate_pullback`),
  showing directly that pullback evaluation inside any oriented ball chart
  equals the chart-independent closed-manifold evaluation.
* **Signed ball substitution** (`evaluateClosed_substAlong`,
  `evaluateClosed_signedSubst`) for arbitrary multi-sheet, multi-input,
  multi-circle grafts `F.IsSubstAlong i G F' a`.
* **Descent through `Skein.Rel` (`leeSkeinEval`)**: a well-defined `ℚ`-linear
  map `Skein leeLasagnaAlgebra W o c →ₗ[ℚ] ℚ` sending the class of the empty
  filling to `1 ≠ 0`, proving nontriviality (`Nontrivial`) and `1 ≤ rank` of
  `leeLasagnaTheory.S X o` for every closed oriented smooth four-manifold `X`.
* **Exact calculation of `S₀(S⁴)`**: explicit linear equivalences
  `leeLasagnaSphereEquiv : leeLasagnaTheory.S standardS4 o ≃ₗ[ℚ] ℚ` and
  `leeLasagnaSphereEquivOfSurfaceData : Skein leeLasagnaAlgebra S4 o c ≃ₗ[ℚ] ℚ`,
  together with `leeLasagna_sphere_finrank_eq_one` (`finrank = 1`),
  `leeLasagna_sphere_rank_eq_one` (`rank = 1`), and the four-ball evaluation
  equivalences `leeLasagnaBallEquiv` (MWW Example 5.4).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Metric Filter Module Set Function Topology TauCeti
open scoped BigOperators ContinuousMap Manifold ContDiff Topology unitInterval

section ClosedOrientationSum

variable {H : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- Connected components of the punctured surface carrier of a filling in a
closed oriented four-manifold (Ren–Willis Proposition 2.8; F l.1294–1306). -/
abbrev ClosedSheet (F : Filling H W o c) := ConnectedComponents F.surface.carrier

/-- Incoming link components across all input balls of a filling in a closed
oriented four-manifold (Ren–Willis equation (12), HTML l.428–438). -/
abbrev ClosedInputCircle (F : Filling H W o c) :=
  (i : Fin F.n) × LinkComponent (F.link i)

/-- The image of a point of the `i`-th input link on the punctured surface
carrier (F l.199–209). -/
def closedInputPoint (F : Filling H W o c) (i : Fin F.n)
    (z : linkSupport (F.link i)) : F.surface.carrier :=
  ⟨F.chart i z, (((subset_of_mem_nhdsSet (F.collar i)) z.property.2).2
    (mem_sphere_zero_iff_norm.mp z.property.2).ge).mpr z.property.1⟩

omit [T2Space W] [CompactSpace W] in
theorem continuous_closedInputPoint (F : Filling H W o c) (i : Fin F.n) :
    Continuous (closedInputPoint F i) :=
  Continuous.subtype_mk ((F.isBallChart i).continuousOn.comp_continuous continuous_subtypeVal
    fun z => sphere_subset_closedBall z.property.2) _

/-- Restriction of surface component orientations to the `i`-th input sphere
(F l.199–209, 1294–1306). -/
def closedInputSheet (F : Filling H W o c) (i : Fin F.n) :
    LinkComponent (F.link i) → ClosedSheet F :=
  (continuous_closedInputPoint F i).connectedComponentsMap

/-- Every filling surface carrier in a compact four-manifold is locally
connected, via its half-space manifold atlas (F l.590–598). -/
theorem locallyConnected_closedCarrier (F : Filling H W o c) :
    LocallyConnectedSpace F.surface.carrier := by
  let : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact E4 W
  let := (exists_fillingSurfaceAtlas F).choose
  exact ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F.surface.carrier

omit [T2Space W] in
/-- The punctured surface carrier of a filling in a compact four-manifold is
compact (being closed in a compact ambient manifold). -/
theorem compactSpace_closedCarrier (F : Filling H W o c) :
    CompactSpace F.surface.carrier :=
  isCompact_iff_compactSpace.mp F.isFramedSurface.isClosed.isCompact

/-- The punctured surface of a filling in a compact four-manifold has finitely
many connected components (F l.199–209, 1294–1306). -/
theorem finite_closedSheet (F : Filling H W o c) : Finite (ClosedSheet F) := by
  let := locallyConnected_closedCarrier F
  let := compactSpace_closedCarrier F
  apply Finite.of_finite_univ
  have hcomp : IsCompact (univ : Set F.surface.carrier) := isCompact_univ
  have hfin : (ConnectedComponents.mk '' (univ : Set F.surface.carrier)).Finite :=
    (hcomp.image ConnectedComponents.continuous_coe).finite_of_discrete
  refine hfin.subset fun s _ => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
  exact ⟨x, mem_univ x, rfl⟩

/-- Euler number of a connected component of `F.surface.carrier`, computed from
its rational Betti numbers in degrees `0`, `1`, and `2`
(Ren–Willis equation (12), HTML l.433–438). -/
def closedSheetEuler (F : Filling H W o c) (s : ClosedSheet F) : ℤ :=
  let X := {x : F.surface.carrier // ConnectedComponents.mk x = s}
  (bettiNumber ℚ X 0 : ℤ) - bettiNumber ℚ X 1 + bettiNumber ℚ X 2

/-- Integer numerator of the Ren–Willis equation (12) exponent on component `s`
of a filling in a closed four-manifold (no outgoing boundary circles)
(Ren–Willis equation (12), HTML l.433–438; F l.1294–1306). -/
def closedExponentNumerator (F : Filling H W o c) (s : ClosedSheet F) : ℤ :=
  -(closedSheetEuler F s) -
    Nat.card {z : ClosedInputCircle F // closedInputSheet F z.1 z.2 = s}

/-- The Ren–Willis equation (12) exponent on component `s` of a filling in a
closed four-manifold (HTML l.433–438; F l.1294–1306). -/
def closedExponent (F : Filling H W o c) (s : ClosedSheet F) : ℤ :=
  closedExponentNumerator F s / 2

attribute [local instance] finite_closedSheet

open Classical in
/-- Weight of a single orientation choice on all components of a filling in a
closed four-manifold (Ren–Willis equations (11)–(12), HTML l.428–438). -/
def closedWeight (F : Filling H W o c) (v : ClosedSheet F → Bool) : ℚ :=
  letI := Fintype.ofFinite (ClosedSheet F)
  ∏ s, (if v s then (-2 : ℚ) else 2) ^ closedExponent F s

open Classical in
/-- Multilinear Lee operation on the input labels of a filling in a closed
oriented four-manifold (Ren–Willis Proposition 2.8, equations (11)–(12);
F l.199–210, 1294–1306). -/
def closedOperation (F : Filling H W o c) :
    ((i : Fin F.n) → Label (F.link i)) →ₘₗ[ℚ] ℚ :=
  letI := Fintype.ofFinite (ClosedSheet F)
  ∑ v : ClosedSheet F → Bool,
    (MultilinearMap.mkPiRing ℚ (Fin F.n) (closedWeight F v)).compLinearMap
      fun i => LinearMap.proj (v ∘ closedInputSheet F i)

open Classical in
/-- Explicit orientation-sum formula for `closedOperation`
(Ren–Willis equations (11)–(12), HTML l.428–438). -/
theorem closedOperation_apply (F : Filling H W o c) (u : ∀ i, Label (F.link i)) :
    letI := Fintype.ofFinite (ClosedSheet F)
    closedOperation F u = ∑ v : ClosedSheet F → Bool,
      (∏ i, u i (v ∘ closedInputSheet F i)) * closedWeight F v := by
  classical
  let := Fintype.ofFinite (ClosedSheet F)
  simp [closedOperation, MultilinearMap.mkPiRing_apply]

/-- Intrinsic closed-manifold Lee evaluation of a labelled lasagna filling
(MWW Definition 5.2–5.3; Ren–Willis Proposition 2.8, equations (11)–(12);
F l.199–210, 1294–1306). -/
def evaluateClosed (F : Filling Label W o c) : ℚ :=
  closedOperation F F.label

theorem evaluateClosed_update_add (F : Filling Label W o c) (i : Fin F.n)
    (u v : Label (F.link i)) :
    evaluateClosed (F.updateLabel i (u + v)) =
      evaluateClosed (F.updateLabel i u) + evaluateClosed (F.updateLabel i v) :=
  (closedOperation F).map_update_add F.label i u v

theorem evaluateClosed_update_smul (F : Filling Label W o c) (i : Fin F.n)
    (a : ℚ) (v : Label (F.link i)) :
    evaluateClosed (F.updateLabel i (a • v)) = a • evaluateClosed (F.updateLabel i v) :=
  (closedOperation F).map_update_smul F.label i a v

theorem evaluateClosed_eq_zero_of_label_eq_zero (F : Filling Label W o c) {i : Fin F.n}
    (hi : F.label i = 0) : evaluateClosed F = 0 :=
  (closedOperation F).map_coord_zero i hi

/-- The empty filling in any compact oriented four-manifold evaluates to `1`
(Ren–Willis Proposition 2.8(1), HTML l.406–410; X l.62–64). -/
theorem evaluateClosed_empty
    (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier) :
    evaluateClosed (Filling.empty Label o c hc) = 1 := by
  classical
  let F := Filling.empty Label o c hc
  have hempty : IsEmpty (ClosedSheet F) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr (inferInstanceAs (IsEmpty (∅ : Set W)))
  change closedOperation F F.label = 1
  rw [closedOperation_apply F]
  let := Fintype.ofFinite (ClosedSheet F)
  have : IsEmpty (Fin F.n) := inferInstanceAs (IsEmpty (Fin 0))
  let : Unique (ClosedSheet F → Bool) := uniqueOfSubsingleton (fun _ => false)
  simp [closedWeight]

end ClosedOrientationSum

section ClosedSurfaceTopology

variable {H : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

private theorem finiteSurfaceType_of_compactRegularSublevel {M : Type} [TopologicalSpace M]
    [T2Space M] [SigmaCompactSpace M] [ChartedSpace (Fin 2 → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M] {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) f 0)
    (hK : IsCompact {x | f x ≤ 0}) : FiniteSurfaceType {x | f x ≤ 0} := by
  let IM := 𝓘(ℝ, Fin 2 → ℝ)
  let K : Set M := {x | f x ≤ 0}
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IM
  let A := CompactExhaustion.choice M
  obtain ⟨j, hj⟩ := A.exists_superset_of_isCompact hK
  let N := interior (A (j + 1))
  have hKN : K ⊆ N := hj.trans (A.subset_interior_succ j)
  have hN : IsCompact (closure N) := (A.isCompact _).of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset (A.isCompact _).isClosed)
  obtain ⟨q, hqP, hq₀, hqN⟩ :=
    (exists_contMDiffMap_isProperMap_nonneg_eqOn_zero_iff_isCompact_closure IM).mpr hN
  obtain ⟨l, hl⟩ := (hK.image hf.continuous).bddBelow
  let lb := min l 0
  have hlb (x : M) : lb ≤ f x := by
    by_cases hx : x ∈ K
    · exact (min_le_left _ _).trans (hl (mem_image_of_mem _ hx))
    · exact (min_le_right _ _).trans (le_of_not_ge hx)
  let F : M → ℝ := fun x => f x + q x
  have hF : ContMDiff IM 𝓘(ℝ) ∞ F := hf.add q.contMDiff
  have hFP : IsProperMap F := isProperMap_iff_isCompact_preimage.mpr
    ⟨hF.continuous, fun S hS => by
      obtain ⟨u, hu⟩ := hS.bddAbove
      exact (hqP.isCompact_preimage (isCompact_Icc (a := 0) (b := u - lb))).of_isClosed_subset
        (hS.isClosed.preimage hF.continuous) fun x hx =>
          ⟨hq₀ x, by linarith [hlb x, show F x ≤ u from hu hx]⟩⟩
  have hFK : {x | F x ≤ 0} = K := by
    ext x
    change F x ≤ 0 ↔ f x ≤ 0
    exact ⟨fun h => le_trans (le_add_of_nonneg_right (hq₀ x)) h,
      fun h => by simpa [F, hqN (hKN h)] using h⟩
  have hFreg : IsRegularValue IM 𝓘(ℝ) F 0 := isRegularValue_iff.mpr fun x hx => by
    have hxK : x ∈ K := hFK ▸ hx.le
    have he : F =ᶠ[𝓝 x] f := by
      filter_upwards [isOpen_interior.mem_nhds (hKN hxK)] with y hy
      simp [F, hqN hy]
    have hx₀ : f x = 0 := he.eq_of_nhds.symm.trans hx
    rw [isRegularPoint_iff_mvfderiv_ne_zero, he.mvfderiv_eq]
    exact isRegularPoint_iff_mvfderiv_ne_zero.mp (isRegularValue_iff.mp hreg x hx₀)
  obtain ⟨g, hg, hFg, hsub⟩ :=
    exists_isMorse_isRegularValue_sublevel_eq hF hFP one_pos {0} (by simpa using hFreg)
  obtain ⟨hg₀, hgK⟩ := hsub 0 (by simp)
  let a := lb - 2
  have ha (x : M) : a < g x := by
    have h := (abs_lt.mp (hFg x)).1
    change -1 < g x - (f x + q x) at h
    dsimp [a]
    linarith [hlb x, hq₀ x]
  have ha₀ : a ≤ 0 := by dsimp [a, lb]; linarith [min_le_right l (0 : ℝ)]
  have hag : IsRegularValue IM 𝓘(ℝ) g a :=
    isRegularValue_of_notMem_range (fun ⟨x, hx⟩ => (ha x).ne' hx)
  let : IsEmpty {x | g x ≤ a} := ⟨fun x => (ha x).not_ge x.property⟩
  have hband : IsCompact (g ⁻¹' Icc a 0) :=
    (hFP.isCompact_preimage (isCompact_Icc (a := a - 1) (b := 1))).of_isClosed_subset
      (isClosed_Icc.preimage hg.contMDiff.continuous) fun x hx => by
        obtain ⟨h₁, h₂⟩ := abs_lt.mp (hFg x)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨Z, _, _, _, hZ, ⟨e⟩, hcells⟩ := hg.exists_cwComplex_homotopyEquiv_sublevel
    ha₀ hband hag hg₀ PEmpty.{1} Homeomorph.empty.toHomotopyEquiv
  let : RelCWComplex.Finite (univ : Set Z) := hZ
  let model := ((Homeomorph.setCongr (hgK.trans hFK).symm).toHomotopyEquiv.trans e.symm).trans
    (Homeomorph.Set.univ Z).symm.toHomotopyEquiv
  refine ⟨model.finiteCWType, fun n hn => ?_⟩
  have hcrit : {x ∈ criticalPoints IM g ∩ g ⁻¹' Ioc a 0 | manifoldMorseIndex IM g x = n} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => by
      have hindex : manifoldMorseIndex IM g x ≤ 2 :=
        manifoldMorseIndex_le_finrank.trans_eq (Module.finrank_fin_fun ℝ)
      exact (not_le_of_gt (lt_of_lt_of_le (by decide : 2 < 3) hn)) (hx.2 ▸ hindex)
  have : IsEmpty (RelCWComplex.cell (univ : Set PEmpty.{1}) n) :=
    ⟨fun c => (RelCWComplex.map n c 0).elim⟩
  have : IsEmpty (RelCWComplex.cell (univ : Set Z) n) := (ENat.card_eq_zero_iff_empty _).mp (by
    rw [hcells, hcrit, encard_empty, (ENat.card_eq_zero_iff_empty _).mpr inferInstance, zero_add])
  rw [bettiNumber_def]
  exact ModuleCat.finrank_eq_zero_of_isZero
    (model.isZero_singularHomology_of_isEmpty_cell (ModuleCat.of ℚ ℚ) n)

/-- The punctured surface carrier of any filling in a compact oriented smooth
four-manifold has finite surface type (finite CW type and vanishing rational
Betti numbers above degree two) (F l.1294–1306). -/
theorem finiteSurfaceType_closedCarrier (F : Filling H W o c) :
    FiniteSurfaceType F.surface.carrier := by
  let : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact E4 W
  obtain ⟨C⟩ := exists_regularContinuation F.isFramedSurface
  let g := fun i => (exists_inputBallFunction (F.isBallChart i)).some
  let := C.chartedSpace
  let := C.isManifold
  let : LocallyCompactSpace C.sheet.carrier :=
    Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, Fin 2 → ℝ)
  let : SigmaCompactSpace C.sheet.carrier := inferInstance
  let homeo := FillingCut.carrierHomeomorph F g C
  let := compactSpace_closedCarrier F
  have hK : IsCompact {x : C.sheet.carrier | FillingCut.cut F g C x ≤ 0} :=
    isCompact_iff_compactSpace.mpr homeo.compactSpace
  exact FiniteSurfaceType.of_equiv homeo.toHomotopyEquiv
    (finiteSurfaceType_of_compactRegularSublevel (FillingCut.smooth_cut F g C)
      (FillingCut.regular_cut F g C) hK)

private theorem isClopen_closedSheetUnion (F : Filling H W o c) (p : ClosedSheet F → Prop) :
    IsClopen {x : F.surface.carrier | p (ConnectedComponents.mk x)} := by
  let := locallyConnected_closedCarrier F
  exact (isClopen_discrete {s : ClosedSheet F | p s}).preimage ConnectedComponents.continuous_coe

/-- Any union of connected components of a filling surface in a compact
four-manifold has finite surface type (F l.1294–1306). -/
theorem finiteSurfaceType_closedSheetUnion (F : Filling H W o c) (p : ClosedSheet F → Prop) :
    FiniteSurfaceType {x : F.surface.carrier // p (ConnectedComponents.mk x)} :=
  finiteSurfaceType_of_isClopen (finiteSurfaceType_closedCarrier F)
    (isClopen_closedSheetUnion F p)

private theorem eulerChar_eq_euler012_closed {X : Type} [TopologicalSpace X]
    (h : FiniteSurfaceType X) :
    letI := h.finiteCW
    eulerChar X = (bettiNumber ℚ X 0 : ℤ) - bettiNumber ℚ X 1 + bettiNumber ℚ X 2 := by
  let := h.finiteCW
  rw [eulerChar_eq_finsum_finrank_singularHomology X ℚ]
  simp only [← bettiNumber_def]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 3) _ (fun n hn => by
    by_contra hlt
    exact hn (by simp [h.betti_vanish n (Nat.le_of_not_lt (by simpa using hlt))]))]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

attribute [local instance] finite_closedSheet

open Classical in
/-- The Euler characteristic of a union of components of a filling surface in a
compact four-manifold is the sum of `closedSheetEuler` over the selected
components (F l.1294–1306, 1351–1354). -/
theorem eulerChar_closedSheetUnion (F : Filling H W o c) (p : ClosedSheet F → Prop) :
    letI := (finiteSurfaceType_closedSheetUnion F p).finiteCW
    letI := Fintype.ofFinite (ClosedSheet F)
    eulerChar {x : F.surface.carrier // p (ConnectedComponents.mk x)} =
      ∑ s ∈ Finset.univ.filter p, closedSheetEuler F s := by
  let := locallyConnected_closedCarrier F
  let hS := finiteSurfaceType_closedSheetUnion F p
  let := hS.finiteCW
  let := Fintype.ofFinite (ClosedSheet F)
  let Q := {x : F.surface.carrier // p (ConnectedComponents.mk x)}
  let idx := {s : ClosedSheet F // p s}
  let u : idx → TopologicalSpace.Opens Q := fun s =>
    ⟨{x : Q | ConnectedComponents.mk x.val = s.val},
      (isClopen_discrete {s.val}).2.preimage
        (ConnectedComponents.continuous_coe.comp continuous_subtypeVal)⟩
  have hdisj : Pairwise (Disjoint on u) := by
    intro a b hab
    rw [Function.onFun, Disjoint]
    intro U hUa hUb x hx
    exact hab (Subtype.ext ((hUa hx).symm.trans (hUb hx)))
  have hsup : ⨆ s, u s = ⊤ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_iSup, mem_iUnion, TopologicalSpace.Opens.coe_top,
      mem_univ, iff_true]
    exact ⟨⟨ConnectedComponents.mk x.val, x.property⟩, rfl⟩
  have hpiece (s : idx) :
      (u s : Set Q) ≃ₜ {x : F.surface.carrier // ConnectedComponents.mk x = s.val} :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.symm ▸ s.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  have hbetti (k : ℕ) :
      bettiNumber ℚ Q k = ∑ s ∈ Finset.univ.filter p,
        bettiNumber ℚ {x : F.surface.carrier // ConnectedComponents.mk x = s} k := by
    have := finite_singularHomology_of_finiteCWType Q (ModuleCat.of ℚ ℚ) k
    rw [bettiNumber_eq_sum (k := ℚ) u hdisj hsup k]
    calc ∑ s : idx, bettiNumber ℚ (u s) k
        = ∑ s : idx,
            bettiNumber ℚ {x : F.surface.carrier // ConnectedComponents.mk x = s.val} k :=
          Finset.sum_congr rfl fun s _ => (hpiece s).toHomotopyEquiv.bettiNumber_eq ℚ k
      _ = ∑ s ∈ Finset.univ.filter p,
            bettiNumber ℚ {x : F.surface.carrier // ConnectedComponents.mk x = s} k :=
          (Finset.sum_subtype (Finset.univ.filter p) (fun _ => by simp)
            (fun s => bettiNumber ℚ
              {x : F.surface.carrier // ConnectedComponents.mk x = s} k)).symm
  rw [eulerChar_eq_euler012_closed hS, hbetti 0, hbetti 1, hbetti 2]
  simp only [Nat.cast_sum, closedSheetEuler, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The boundary of the punctured carrier of a filling in a closed four-manifold:
precisely the union of the input link circles (F l.590–598). -/
abbrev ClosedInputBoundary (F : Filling H W o c) :=
  {x : F.surface.carrier // (x : W) ∈ ⋃ i, F.chart i '' sphere (0 : E4) 1}

private def closedBoundaryPoint (F : Filling H W o c) :
    ((i : Fin F.n) × linkSupport (F.link i)) → ClosedInputBoundary F :=
  fun p => ⟨closedInputPoint F p.1 p.2, mem_iUnion.mpr ⟨p.1, mem_image_of_mem _ p.2.property.2⟩⟩

@[no_expose] private def closedBoundaryHomeomorph (F : Filling H W o c) :
    ((i : Fin F.n) × linkSupport (F.link i)) ≃ₜ ClosedInputBoundary F := by
  let g := closedBoundaryPoint F
  have hinj : Injective g := by
    rintro ⟨i, z⟩ ⟨j, w⟩ h
    have he : F.chart i z.val = F.chart j w.val :=
      congrArg (fun x : ClosedInputBoundary F => x.val.val) h
    have hij : i = j := by
      by_contra hn
      exact disjoint_left.mp (F.disjoint hn)
        (mem_image_of_mem _ (sphere_subset_closedBall z.property.2))
        (he.symm ▸ mem_image_of_mem _ (sphere_subset_closedBall w.property.2))
    subst j
    obtain ⟨U, _, hU, hInjective, _⟩ := F.isBallChart i
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (hInjective
      (hU (sphere_subset_closedBall z.property.2))
      (hU (sphere_subset_closedBall w.property.2)) he)))
  have hsurj : Surjective g := by
    intro x
    obtain ⟨i, y, hy, hey⟩ := mem_iUnion.mp x.property
    have hl : y ∈ (F.link i).cone :=
      (((subset_of_mem_nhdsSet (F.collar i)) hy).2 (mem_sphere_zero_iff_norm.mp hy).ge).mp
        (hey.symm ▸ x.val.property)
    exact ⟨⟨i, ⟨y, hl, hy⟩⟩, Subtype.ext (Subtype.ext hey)⟩
  let : ∀ i, CompactSpace (linkSupport (F.link i)) := fun i => Movie.compactSpace_linkSupport _
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩)
    (continuous_sigma fun i => (continuous_closedInputPoint F i).subtype_mk _)

private def componentsOfDiscreteFibresClosed {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology B] {q : A → B} (hq : Continuous q)
    (fibres : ∀ b : B, IsConnected (q ⁻¹' {b})) : ConnectedComponents A ≃ B := by
  refine Equiv.ofBijective hq.connectedComponentsLift ⟨?_, ?_⟩
  · intro a b eq
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    change q x = q y at eq
    exact (ConnectedComponents.coe_eq_coe'.mpr
      ((fibres (q x)).isPreconnected.subset_connectedComponent rfl eq.symm)).symm
  · intro b
    obtain ⟨x, hx⟩ := (fibres b).nonempty
    exact ⟨.mk x, hx⟩

private theorem isConnected_linkFibreClosed (ℓ : FramedLink) (j : LinkComponent ℓ) :
    IsConnected (ConnectedComponents.mk ⁻¹' {j} : Set (linkSupport ℓ)) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe j
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

@[no_expose] private def closedBoundaryComponents (F : Filling H W o c) (s : ClosedSheet F) :
    ConnectedComponents {x : ClosedInputBoundary F // ConnectedComponents.mk x.val = s} ≃
      {z : ClosedInputCircle F // closedInputSheet F z.1 z.2 = s} := by
  let Points := (i : Fin F.n) × linkSupport (F.link i)
  let Circles := ClosedInputCircle F
  let proj : Points → Circles := Sigma.map id fun _ => ConnectedComponents.mk
  let sheet : Circles → ClosedSheet F := fun z => closedInputSheet F z.1 z.2
  let p := closedBoundaryHomeomorph F
  have hproj : Continuous proj :=
    continuous_sigma_map.mpr fun _ => ConnectedComponents.continuous_coe
  have hsheet (x : Points) : sheet (proj x) = ConnectedComponents.mk (p x).val := rfl
  have hfibres (z : Circles) : IsConnected (proj ⁻¹' {z}) := by
    rcases z with ⟨i, j⟩
    let ins : linkSupport (F.link i) → Points := fun w => ⟨i, w⟩
    have hset : proj ⁻¹' {⟨i, j⟩} = ins '' (ConnectedComponents.mk ⁻¹' {j}) := by
      ext ⟨k, w⟩
      constructor
      · intro h
        change (⟨k, ConnectedComponents.mk w⟩ : Circles) = ⟨i, j⟩ at h
        have hki : k = i := congrArg Sigma.fst h
        subst k
        have hj := Sigma.mk.inj h
        exact ⟨w, eq_of_heq hj.2, rfl⟩
      · rintro ⟨v, hv, he⟩
        change ConnectedComponents.mk v = j at hv
        have hki : i = k := congrArg Sigma.fst he
        subst k
        have hv' : v = w := eq_of_heq (Sigma.mk.inj he).2
        subst hv'
        exact Sigma.ext rfl (heq_of_eq hv)
    rw [hset]
    have hins : Continuous ins :=
      @continuous_sigmaMk (Fin F.n) (fun k => ↥(linkSupport (F.link k))) _ i
    exact (isConnected_linkFibreClosed (F.link i) j).image ins hins.continuousOn
  let region : Set Points := {x | sheet (proj x) = s}
  let Region := ↥region
  let Index := {z : Circles // sheet z = s}
  let q : Region → Index := fun x => ⟨proj x.val, x.property⟩
  have qcont : Continuous q := (hproj.comp continuous_subtypeVal).subtype_mk _
  have qfibres (z : Index) : IsConnected (q ⁻¹' {z}) := by
    have hset : (Subtype.val : Region → Points) '' (q ⁻¹' {z}) = proj ⁻¹' {z.val} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact congrArg Subtype.val (show q y = z from hy)
      · intro hx
        refine ⟨⟨x, (congrArg sheet (show proj x = z.val from hx)).trans z.property⟩,
          Subtype.ext hx, rfl⟩
    exact IsInducing.subtypeVal.isConnected_image.mp (hset.symm ▸ hfibres z.val)
  let p' : Region ≃ₜ {x : ClosedInputBoundary F // ConnectedComponents.mk x.val = s} :=
    p.subtype (fun x => (hsheet x).symm ▸ Iff.rfl)
  have hp_connected : Bijective p'.symm.continuous.connectedComponentsMap :=
    p'.symm.isQuotientMap.isCoinducing.connectedComponentsMap_bijective fun x => by
      rw [show p'.symm ⁻¹' {x} = {p' x} by ext y; simp [Homeomorph.symm_apply_eq]]
      exact isConnected_singleton
  exact (Equiv.ofBijective _ hp_connected).trans (componentsOfDiscreteFibresClosed qcont qfibres)

/-- **Per-sheet Euler parity on closed four-manifolds:** for every component `s`
of a filling in a compact oriented smooth four-manifold, the numerator
`-(closedSheetEuler F s) - #in(s)` is even (F l.590–598, 1294–1306;
Ren–Willis equation (12)). -/
theorem even_closedExponentNumerator (F : Filling H W o c) (s : ClosedSheet F) :
    Even (closedExponentNumerator F s) := by
  let : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact E4 W
  obtain ⟨atlas, hMan, _, _, _, hBdry, ⟨oSurf⟩⟩ := exists_fillingSurfaceAtlas F
  let := atlas
  let := hMan
  let := compactSpace_closedCarrier F
  let : LocallyConnectedSpace F.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F.surface.carrier
  let Q : Set F.surface.carrier := {x | ConnectedComponents.mk x = s}
  have hQ : IsClopen Q := (isClopen_discrete {s}).preimage ConnectedComponents.continuous_coe
  let N : TopologicalSpace.Opens F.surface.carrier := ⟨Q, hQ.2⟩
  let : CompactSpace N := isCompact_iff_compactSpace.mp hQ.1.isCompact
  have hconn : ConnectedSpace N := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
    have hQx : Q = connectedComponent x := Set.ext fun _ => ConnectedComponents.coe_eq_coe'
    change ConnectedSpace ↥Q
    rw [hQx]
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨M, _, _, _, _, _, _, P, hP, ⟨orient⟩, ⟨retract⟩, ⟨centres⟩⟩ :=
    External.DiffTop.exists_cappedSurface N (oSurf.restrict N)
  have hNbdry (x : N) :
      x ∈ (𝓡∂ 2).boundary N ↔ (x.val : W) ∈ ⋃ i, F.chart i '' sphere (0 : E4) 1 := by
    rw [ModelWithCorners.boundary_open]
    exact hBdry x.val
  let edge : ↥((𝓡∂ 2).boundary N) ≃ₜ
      {x : ClosedInputBoundary F // ConnectedComponents.mk x.val = s} :=
    { toFun := fun x => ⟨⟨x.val.val, (hNbdry x.val).mp x.property⟩, x.val.property⟩
      invFun := fun x =>
        ⟨⟨x.val.val, x.property⟩, (hNbdry ⟨x.val.val, x.property⟩).mpr x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  have hedge : Bijective edge.continuous.connectedComponentsMap :=
    edge.isQuotientMap.isCoinducing.connectedComponentsMap_bijective fun x => by
      have hfib : edge ⁻¹' {x} = {edge.symm x} := by
        ext y
        change edge y = x ↔ y = edge.symm x
        exact ⟨fun h => edge.injective (h.trans (edge.apply_symm_apply x).symm),
          fun h => (congrArg edge h).trans (edge.apply_symm_apply x)⟩
      rw [hfib]
      exact isConnected_singleton
  let points : P ≃ {z : ClosedInputCircle F // closedInputSheet F z.1 z.2 = s} :=
    (centres.trans (Equiv.ofBijective _ hedge)).trans (closedBoundaryComponents F s)
  let := FiniteCWType.of_isManifold M 𝓘(ℝ, Fin 2 → ℝ)
  let := hP.finiteCWType_compl_of_isManifold 𝓘(ℝ, Fin 2 → ℝ)
  let O : TopologicalSpace.Opens M := ⟨Pᶜ, hP.isClosed.isOpen_compl⟩
  let : ChartedSpace (Fin 2 → ℝ) ↥Pᶜ := inferInstanceAs (ChartedSpace (Fin 2 → ℝ) O)
  have hc := eulerChar_compl_of_finite (E := Fin 2 → ℝ) hP
  rw [show finrank ℝ (Fin 2 → ℝ) = 2 by simp] at hc
  change eulerChar ↥Pᶜ = eulerChar M - (1 : ℤ) * P.ncard at hc
  have he := eulerChar_eq_sum_range_finrank_singularHomology (E := Fin 2 → ℝ) (↥Pᶜ) ℚ
  simp only [finrank_fin_fun, ← bettiNumber_def, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, pow_one, neg_one_sq, one_mul, neg_one_mul] at he
  have hsheet : closedSheetEuler F s = eulerChar ↥Pᶜ := by
    dsimp only [closedSheetEuler]
    change (bettiNumber ℚ N 0 : ℤ) - bettiNumber ℚ N 1 + bettiNumber ℚ N 2 = _
    rw [retract.bettiNumber_eq ℚ 0, retract.bettiNumber_eq ℚ 1, retract.bettiNumber_eq ℚ 2, he]
    ring
  have hcard : P.ncard = Nat.card {z : ClosedInputCircle F // closedInputSheet F z.1 z.2 = s} := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr points
  obtain ⟨d, hd⟩ := even_eulerChar_capped orient
  unfold closedExponentNumerator
  rw [hsheet, hc, ← hcard]
  refine ⟨-d, ?_⟩
  omega

end ClosedSurfaceTopology

section ClosedIsotopyAndTransport

variable {H : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- Transport the components of a closed-manifold filling surface along a
homeomorphism of carriers. -/
def closedSheetEquiv {W' : Type} [TopologicalSpace W']
    [ChartedSpace E4 W'] [IsManifold (𝓡 4) ∞ W']
    {o' : TauCeti.Manifold.Orientation (𝓡 4) W' (Fin 4)} {c' : SurfaceData W'}
    {F : Filling H W o c} {F' : Filling H W' o' c'}
    (d : F.surface.carrier ≃ₜ F'.surface.carrier) : ClosedSheet F ≃ ClosedSheet F' where
  toFun := d.continuous.connectedComponentsMap
  invFun := d.symm.continuous.connectedComponentsMap
  left_inv s := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
    exact congrArg ConnectedComponents.mk (d.symm_apply_apply x)
  right_inv s := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
    exact congrArg ConnectedComponents.mk (d.apply_symm_apply x)

omit [T2Space W] [CompactSpace W] in
/-- Euler numbers are invariant under carrier homeomorphisms
(Ren–Willis equation (12), HTML l.433–438). -/
theorem closedSheetEuler_eq {W' : Type} [TopologicalSpace W']
    [ChartedSpace E4 W'] [IsManifold (𝓡 4) ∞ W']
    {o' : TauCeti.Manifold.Orientation (𝓡 4) W' (Fin 4)} {c' : SurfaceData W'}
    {F : Filling H W o c} {F' : Filling H W' o' c'}
    (d : F.surface.carrier ≃ₜ F'.surface.carrier) (s : ClosedSheet F) :
    closedSheetEuler F s = closedSheetEuler F' (closedSheetEquiv d s) := by
  let ds := d.subtype (p := fun x => ConnectedComponents.mk x = s)
    (q := fun y => ConnectedComponents.mk y = closedSheetEquiv d s)
    (fun x => (closedSheetEquiv d).injective.eq_iff.symm)
  simp only [closedSheetEuler, ds.toHomotopyEquiv.bettiNumber_eq ℚ 0,
    ds.toHomotopyEquiv.bettiNumber_eq ℚ 1, ds.toHomotopyEquiv.bettiNumber_eq ℚ 2]

private theorem closedIncidence_count {A A' S S' : Type} (a : A ≃ A') (s : S ≃ S')
    (f : A → S) (g : A' → S') (h : ∀ x, s (f x) = g (a x)) (c : S) :
    Nat.card {x // f x = c} = Nat.card {y // g y = s c} :=
  Nat.card_congr (a.subtypeEquiv fun x => by rw [← h, s.injective.eq_iff])

private theorem closedTag_apply_eq {t u : Σ K, Label K} (h : t = u)
    (v : LinkComponent u.1 → Bool) :
    t.2 (v ∘ linkComponentCast (congrArg Sigma.fst h)) = u.2 v := by
  subst u
  rfl

attribute [local instance] finite_closedSheet finite_sheet

open Classical in
/-- General invariance of `evaluateClosed` under any carrier homeomorphism and
input-ball correspondence preserving tags and input-sphere incidences. -/
private theorem evaluateClosed_eq_of_homeo
    {W' : Type} [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
    [ChartedSpace E4 W'] [IsManifold (𝓡 4) ∞ W']
    {o' : TauCeti.Manifold.Orientation (𝓡 4) W' (Fin 4)} {c' : SurfaceData W'}
    {F : Filling Label W o c} {F' : Filling Label W' o' c'}
    (d : F.surface.carrier ≃ₜ F'.surface.carrier) (e : Fin F.n ≃ Fin F'.n)
    (htag : ∀ i, F'.tag (e i) = F.tag i)
    (hchart : ∀ i (z : linkSupport (F.link i)) (w : linkSupport (F'.link (e i))),
      w.val = z.val →
        d (closedInputPoint F i z) = closedInputPoint F' (e i) w) :
    evaluateClosed F = evaluateClosed F' := by
  let := Fintype.ofFinite (ClosedSheet F)
  let := Fintype.ofFinite (ClosedSheet F')
  let s := closedSheetEquiv d
  let inEq (i : Fin F.n) : LinkComponent (F.link i) ≃ LinkComponent (F'.link (e i)) :=
    linkComponentCast (congrArg Sigma.fst (htag i).symm)
  have hin (i : Fin F.n) (z : LinkComponent (F.link i)) :
      s (closedInputSheet F i z) = closedInputSheet F' (e i) (inEq i z) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    let h : F.link i = F'.link (e i) := congrArg Sigma.fst (htag i).symm
    change s (closedInputSheet F i (.mk x)) =
      closedInputSheet F' (e i) (linkComponentCast h (.mk x))
    rw [linkComponentCast_mk h x]
    exact congrArg ConnectedComponents.mk (hchart i x _ rfl)
  have hexp (u : ClosedSheet F) : closedExponent F u = closedExponent F' (s u) := by
    let a := Equiv.sigmaCongr (β₁ := fun i => LinkComponent (F.link i))
      (β₂ := fun j => LinkComponent (F'.link j)) e inEq
    have hi := closedIncidence_count a s
      (fun x : ClosedInputCircle F => closedInputSheet F x.1 x.2)
      (fun y : ClosedInputCircle F' => closedInputSheet F' y.1 y.2)
      (fun x => hin x.1 x.2) u
    rw [closedExponent, closedExponent, closedExponentNumerator, closedExponentNumerator,
      closedSheetEuler_eq d u, hi]
  have hwt (v : ClosedSheet F' → Bool) : closedWeight F (v ∘ s) = closedWeight F' v := by
    unfold closedWeight
    apply Fintype.prod_equiv s
    intro u
    rw [hexp u]
    rfl
  let orient := Equiv.arrowCongr s.symm (Equiv.refl Bool)
  rw [evaluateClosed, evaluateClosed, closedOperation_apply F, closedOperation_apply F']
  symm
  apply Fintype.sum_equiv orient
  intro v
  symm
  change (∏ i, F.label i ((v ∘ s) ∘ closedInputSheet F i)) * closedWeight F (v ∘ s) = _
  rw [hwt v]
  congr 1
  apply Fintype.prod_equiv e
  intro i
  have hcomp : (v ∘ s) ∘ closedInputSheet F i = (v ∘ closedInputSheet F' (e i)) ∘ inEq i :=
    funext fun z => congrArg v (hin i z)
  rw [hcomp]
  exact closedTag_apply_eq (htag i).symm _

/-- **Isotopy invariance of closed-manifold Lee evaluation**
(MWW Definition 5.3; F l.199–209, 1302–1306). -/
theorem evaluateClosed_isotopic {F F' : Filling Label W o c}
    {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ W} {e : Fin F.n ≃ Fin F'.n}
    (motion : F.IsotopicAlong F' Φ e) :
    evaluateClosed F = evaluateClosed F' := by
  let d : F.surface.carrier ≃ₜ F'.surface.carrier :=
    (Φ.final.toHomeomorph.image F.surface.carrier).trans
      (Homeomorph.setCongr motion.2.2.2.1.symm)
  refine evaluateClosed_eq_of_homeo d e motion.2.1 fun i z w hw => ?_
  apply Subtype.ext
  change Φ.final (F.chart i z.val) = F'.chart (e i) w.val
  rw [hw]
  exact ((subset_of_mem_nhdsSet (motion.2.2.1 i)) (sphere_subset_closedBall z.property.2)).symm

/-- **Signed isotopy invariance of closed-manifold Lee evaluation**
(MWW Definition 5.3; F l.203–207, 1302–1306). -/
theorem evaluateClosed_signedIsotopy (F F' : Filling Label W o c) {ε : ℤˣ}
    (h : F.SignedIsotopy grade F' ε) :
    evaluateClosed F = ((ε : ℤ) : ℚ) • evaluateClosed F' := by
  cases h with
  | ordered hiso _ =>
    simpa using evaluateClosed_isotopic hiso
  | homogeneous hiso degree hd =>
    have heq : evaluateClosed F = evaluateClosed F' := evaluateClosed_isotopic hiso
    by_cases hall : ∀ j, degree j = 0
    · rw [signOfPositions_eq_one_of_even (fun j => by simp [hall j])]
      simpa using heq
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hzero : F.label j = 0 := by
        have hmem := hd j
        rw [grade, ite_eq_right hj, Submodule.mem_bot] at hmem
        exact hmem
      have hF0 : evaluateClosed F = 0 := evaluateClosed_eq_zero_of_label_eq_zero F hzero
      have hF'0 : evaluateClosed F' = 0 := heq.symm.trans hF0
      rw [hF0, hF'0, smul_zero]

/-- **Diffeomorphism invariance of closed-manifold Lee evaluation**
(MWW Definition 5.3; X l.62–64). -/
theorem evaluateClosed_map
    {W' : Type} [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
    [ChartedSpace E4 W'] [IsManifold (𝓡 4) ∞ W']
    {o' : TauCeti.Manifold.Orientation (𝓡 4) W' (Fin 4)} {c' : SurfaceData W'}
    (F : Filling Label W o c) (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W')
    (hφ : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o' φ x)
    (hc : c'.IsMapOf φ.toEquiv c) :
    evaluateClosed (F.map φ hφ hc) = evaluateClosed F := by
  symm
  let d : F.surface.carrier ≃ₜ (F.map φ hφ hc).surface.carrier :=
    φ.toHomeomorph.image F.surface.carrier
  refine evaluateClosed_eq_of_homeo d (Equiv.refl _) (fun _ => rfl) fun i z w hw => ?_
  apply Subtype.ext
  change φ (F.chart i z.val) = φ (F.chart i w.val)
  rw [hw]

open Classical in
/-- **Ball-chart compatibility:** for any filling `F` of a compact oriented
four-manifold lying inside an oriented ball chart `β`, the intrinsic
closed-manifold evaluation `evaluateClosed F` agrees with the ball-filling
evaluation of `F.pullback β` on the empty boundary link. In particular,
pullback evaluation is independent of the choice of ball chart
(X l.62–64; Ren–Willis Proposition 2.8). -/
theorem evaluateClosed_eq_evaluate_pullback (F : Filling Label W o c)
    {β : E4 → W} (hβ : IsBallChart o β) {ρ : ℝ} (hρ : ρ < 1)
    (hsurf : F.surface.carrier ⊆ β '' ball (0 : E4) ρ) (γ : Fin F.n → E4 → E4)
    (hγ : ∀ i, IsBallChart stdOrientation (γ i))
    (hγρ : ∀ i, γ i '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) ρ)
    (hγβ : ∀ i, ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), F.chart i y = β (γ i y)) :
    evaluateClosed F =
      evaluate (F.pullback hβ hρ hsurf γ hγ hγρ hγβ) (fun _ => false) := by
  let B := F.pullback hβ hρ hsurf γ hγ hγρ hγβ
  let := Fintype.ofFinite (ClosedSheet F)
  let := Fintype.ofFinite (Sheet B)
  have ⟨U, hUo, hBU, hinj, hloc⟩ := hβ
  have hρU : ball (0 : E4) ρ ⊆ U :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρ.le)).trans hBU
  have hβloc : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ β (ball (0 : E4) ρ) :=
    fun y => (hloc y (hρU y.property)).1
  let Φ := hβloc.partialDiffeomorphOfInjOn isOpen_ball (hinj.mono hρU)
  let E := Φ.toOpenPartialHomeomorph
  have hEsrc : E.source = ball (0 : E4) ρ := by
    change Φ.source = _
    exact IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _ _
  have hEeq (y : E4) (_hy : y ∈ ball (0 : E4) ρ) : E y = β y :=
    congrFun (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _) y
  have himg : E '' B.surface.carrier = F.surface.carrier := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyF, hyρ⟩, rfl⟩
      rwa [hEeq y hyρ]
    · intro hx
      obtain ⟨y, hyρ, rfl⟩ := hsurf hx
      exact ⟨y, ⟨hx, hyρ⟩, hEeq y hyρ⟩
  let d : B.surface.carrier ≃ₜ F.surface.carrier :=
    E.homeomorphOfImageSubsetSource (fun _ hy => hEsrc ▸ hy.2) himg
  let s : Sheet B ≃ ClosedSheet F :=
    { toFun := d.continuous.connectedComponentsMap
      invFun := d.symm.continuous.connectedComponentsMap
      left_inv b := by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe b
        exact congrArg ConnectedComponents.mk (d.symm_apply_apply x)
      right_inv b := by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe b
        exact congrArg ConnectedComponents.mk (d.apply_symm_apply x) }
  have hEuler (b : Sheet B) : sheetEuler B b = closedSheetEuler F (s b) := by
    let db := d.subtype (p := fun x => ConnectedComponents.mk x = b)
      (q := fun y => ConnectedComponents.mk y = s b)
      (fun x => s.injective.eq_iff.symm)
    simp only [sheetEuler, closedSheetEuler, db.toHomotopyEquiv.bettiNumber_eq ℚ 0,
      db.toHomotopyEquiv.bettiNumber_eq ℚ 1, db.toHomotopyEquiv.bettiNumber_eq ℚ 2]
  have hin (i : Fin F.n) (z : LinkComponent (F.link i)) :
      s (inputSheet B i z) = closedInputSheet F i z := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    apply congrArg ConnectedComponents.mk
    apply Subtype.ext
    have hγx : γ i x.val ∈ ball (0 : E4) ρ :=
      hγρ i ⟨x.val, sphere_subset_closedBall x.property.2, rfl⟩
    have hEq := (hγβ i).self_of_nhdsSet x.val (sphere_subset_closedBall x.property.2)
    change E (γ i x.val) = F.chart i x.val
    rw [hEeq (γ i x.val) hγx, ← hEq]
  have houtEmpty : IsEmpty (LinkComponent FramedLink.empty) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr ⟨fun z => z.property.1⟩
  have hexp (b : Sheet B) :
      exponent B (endRadius B).outputSheet b = closedExponent F (s b) := by
    have hout0 :
        Nat.card {z : LinkComponent FramedLink.empty // (endRadius B).outputSheet z = b} = 0 :=
      Nat.card_of_isEmpty
    have hinCard :
        Nat.card {z : InputCircle B // inputSheet B z.1 z.2 = b} =
          Nat.card {z : ClosedInputCircle F // closedInputSheet F z.1 z.2 = s b} :=
      closedIncidence_count (Equiv.refl _) s
        (fun z : InputCircle B => inputSheet B z.1 z.2)
        (fun z : ClosedInputCircle F => closedInputSheet F z.1 z.2)
        (fun z => hin z.1 z.2) b
    rw [exponent, closedExponent, closedExponentNumerator, hEuler b, hout0, hinCard]
    simp
  have hwt (v : ClosedSheet F → Bool) :
      weight B (endRadius B).outputSheet (v ∘ s) = closedWeight F v := by
    unfold weight closedWeight
    apply Fintype.prod_equiv s
    intro b
    rw [hexp b]
    rfl
  let orient := Equiv.arrowCongr s.symm (Equiv.refl Bool)
  rw [evaluateClosed, evaluate, closedOperation_apply F, operation_apply B (endRadius B)]
  apply Fintype.sum_equiv orient
  intro v
  change (∏ i, F.label i (v ∘ closedInputSheet F i)) * closedWeight F v =
    (∏ i, F.label i ((v ∘ s) ∘ inputSheet B i)) *
      (if (v ∘ s) ∘ (endRadius B).outputSheet = fun _ => false then
        weight B (endRadius B).outputSheet (v ∘ s) else 0)
  have houtEq : (v ∘ s) ∘ (endRadius B).outputSheet = fun _ => false :=
    funext fun z => houtEmpty.elim z
  rw [ite_eq_left houtEq, hwt v]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  apply congrArg (F.label i)
  funext z
  exact (congrArg v (hin i z)).symm

end ClosedIsotopyAndTransport

section ClosedBallSubstitution

variable {H : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

section ClosedGraftGeometry

variable {F F' : Filling H W o c} {i : Fin F.n} {G : BallFilling H (F.link i)}
  {a : Fin F'.n ≃ {j : Fin F.n // j ≠ i} ⊕ Fin G.n}

private def cUnitScale (x : E4) : ℝ := 1 / max 1 ‖x‖

private theorem cUnitScale_eq_one {x : E4} (hx : ‖x‖ ≤ 1) : cUnitScale x = 1 := by
  simp [cUnitScale, max_eq_left hx]

private theorem cUnitScale_pos (x : E4) : 0 < cUnitScale x :=
  div_pos one_pos (one_pos.trans_le (le_max_left _ _))

private theorem norm_cUnitScale_smul (x : E4) : ‖cUnitScale x • x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · simpa [cUnitScale_eq_one hx] using hx
  · have hn : 0 < ‖x‖ := one_pos.trans (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (cUnitScale_pos x).le,
      cUnitScale, max_eq_right (le_of_not_ge hx), div_mul_cancel₀ _ hn.ne']

private def cUnitCutoffHomotopy (t : I) (x : E4) : E4 :=
  (cUnitScale x + (t : ℝ) * (1 - cUnitScale x)) • x

omit [T2Space W] [CompactSpace W] in
private theorem cUnitCutoffHomotopy_mem (hG : G.IsInUnitBall) (t : I) (x : G.surface.carrier) :
    cUnitCutoffHomotopy t x.val ∈ G.surface.carrier := by
  let e := unitEndRadius hG
  by_cases hx : ‖x.val‖ ≤ 1
  · simp [cUnitCutoffHomotopy, cUnitScale_eq_one hx, x.property]
  · have hle : 1 ≤ ‖x.val‖ := le_of_not_ge hx
    have hnorm : 0 < ‖x.val‖ := one_pos.trans_le hle
    have hq : cUnitScale x.val ≤ 1 :=
      (div_le_one (one_pos.trans_le (le_max_left _ _))).2 (le_max_left _ _)
    have ht : 0 ≤ (t : ℝ) * (1 - cUnitScale x.val) :=
      mul_nonneg t.property.1 (sub_nonneg.mpr hq)
    have hp : 0 < cUnitScale x.val + (t : ℝ) * (1 - cUnitScale x.val) :=
      (cUnitScale_pos x.val).trans_le (le_add_of_nonneg_right ht)
    have hn : 1 ≤ ‖cUnitCutoffHomotopy t x.val‖ := by
      rw [cUnitCutoffHomotopy, norm_smul, Real.norm_of_nonneg hp.le, add_mul]
      have hqval : cUnitScale x.val * ‖x.val‖ = 1 := by
        rw [cUnitScale, max_eq_right hle, div_mul_cancel₀ _ hnorm.ne']
      rw [hqval]
      exact le_add_of_nonneg_right (mul_nonneg ht (norm_nonneg _))
    exact (e.cone _ hn).mpr (((F.link i).smul_mem_cone _ hp _).mpr ((e.cone _ hle).mp x.property))

private theorem continuous_cUnitCutoffHomotopy : Continuous (uncurry cUnitCutoffHomotopy) := by
  have hq : Continuous cUnitScale :=
    continuous_const.div (continuous_const.max continuous_norm)
      fun _ => (one_pos.trans_le (le_max_left _ _)).ne'
  exact ((hq.comp continuous_snd).add (continuous_subtypeVal.comp continuous_fst |>.mul
    (continuous_const.sub (hq.comp continuous_snd)))).smul continuous_snd

private def cUnitCoreEquiv (hG : G.IsInUnitBall) :
    G.surface.carrier ≃ₕ Core G (unitEndRadius hG).radius where
  toFun := ⟨fun x => ⟨⟨cUnitCutoffHomotopy 0 x.val, cUnitCutoffHomotopy_mem hG 0 x⟩,
    by
      change ‖cUnitCutoffHomotopy 0 x.val‖ ≤ 1
      simpa [cUnitCutoffHomotopy] using norm_cUnitScale_smul x.val⟩,
    ((continuous_cUnitCutoffHomotopy.comp
        (continuous_const.prodMk continuous_subtypeVal)).subtype_mk
      (cUnitCutoffHomotopy_mem hG 0)).subtype_mk (fun x => by
        change ‖cUnitCutoffHomotopy 0 x.val‖ ≤ 1
        simpa [cUnitCutoffHomotopy] using norm_cUnitScale_smul x.val)⟩
  invFun := ⟨Subtype.val, continuous_subtypeVal⟩
  left_inv := ⟨{
    toFun := fun p => ⟨cUnitCutoffHomotopy p.1 p.2.val, cUnitCutoffHomotopy_mem hG p.1 p.2⟩
    continuous_toFun := (continuous_cUnitCutoffHomotopy.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun x => Subtype.ext (by simp [cUnitCutoffHomotopy]) }⟩
  right_inv := by
    refine ⟨{
      toContinuousMap := ContinuousMap.snd
      map_zero_left := ?_
      map_one_left := fun _ => rfl }⟩
    intro x
    exact Subtype.ext (Subtype.ext (by simp [cUnitCutoffHomotopy, cUnitScale_eq_one x.property]))

omit [T2Space W] [CompactSpace W] in
private theorem cLocallyConnected_ball (B : BallFilling H (F.link i)) :
    LocallyConnectedSpace B.surface.carrier :=
  letI := (exists_fillingSurfaceAtlas B).choose
  ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) B.surface.carrier

omit [T2Space W] [CompactSpace W] in
private theorem cUnitCoreEquiv_component (hG : G.IsInUnitBall) (y : G.surface.carrier) :
    ConnectedComponents.mk (cUnitCoreEquiv hG y).val = ConnectedComponents.mk y := by
  let := cLocallyConnected_ball G
  have hcont : Continuous (fun t : I =>
      ConnectedComponents.mk (⟨cUnitCutoffHomotopy t y.val,
        cUnitCutoffHomotopy_mem hG t y⟩ : G.surface.carrier)) :=
    ConnectedComponents.continuous_coe.comp
      ((continuous_cUnitCutoffHomotopy.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  calc ConnectedComponents.mk (cUnitCoreEquiv hG y).val
      = ConnectedComponents.mk (⟨cUnitCutoffHomotopy 0 y.val,
          cUnitCutoffHomotopy_mem hG 0 y⟩ : G.surface.carrier) := rfl
    _ = ConnectedComponents.mk (⟨cUnitCutoffHomotopy 1 y.val,
          cUnitCutoffHomotopy_mem hG 1 y⟩ : G.surface.carrier) :=
        hcont.isConst_of_preconnectedSpace 0 1
    _ = ConnectedComponents.mk y := congrArg ConnectedComponents.mk (Subtype.ext
        (by simp [cUnitCutoffHomotopy]))

omit [T2Space W] [CompactSpace W] in
private theorem closedGraft_intersection (hG : G.IsInUnitBall) :
    F.surface.carrier ∩ F.chart i '' (G.surface.carrier ∩ closedBall 0 1) =
      F.chart i '' linkSupport (F.link i) := by
  obtain ⟨r, hr, hcone⟩ := hG.2
  ext x
  constructor
  · rintro ⟨hx, y, ⟨hGy, hy⟩, rfl⟩
    have hy₁ : 1 ≤ ‖y‖ := le_of_not_gt fun h =>
      Set.disjoint_left.mp F.isFramedSurface.disjoint hx
        (mem_iUnion.mpr ⟨i, mem_image_of_mem _ (mem_ball_zero_iff.mpr h)⟩)
    exact ⟨y, ⟨((hcone y (hr.le.trans hy₁)).2.mp hGy),
      mem_sphere_zero_iff_norm.mpr (hy₁.antisymm' (mem_closedBall_zero_iff.mp hy))⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    let z : linkSupport (F.link i) := ⟨y, hy⟩
    have hy₁ : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp z.property.2
    exact ⟨(closedInputPoint F i z).property, y,
      ⟨(hcone y (hy₁ ▸ hr.le)).2.mpr z.property.1, sphere_subset_closedBall z.property.2⟩, rfl⟩

omit [T2Space W] [CompactSpace W] in
private theorem closedOuter_subset (graft : F.IsSubstAlong i G F' a) :
    F.surface.carrier ⊆ F'.surface.carrier :=
  graft.2.2.1.symm ▸ subset_union_left

omit [T2Space W] [CompactSpace W] in
private theorem closedInner_subset (graft : F.IsSubstAlong i G F' a) :
    F.chart i '' (G.surface.carrier ∩ closedBall 0 1) ⊆ F'.surface.carrier :=
  graft.2.2.1.symm ▸ subset_union_right

/-- Map the components of the exterior filling `F` into those of the graft `F'`
(F l.1294–1306; Ren–Willis Proposition 2.8(5)). -/
@[no_expose] def closedGraftSheetF (graft : F.IsSubstAlong i G F' a) :
    ClosedSheet F → ClosedSheet F' :=
  (continuous_inclusion (closedOuter_subset graft)).connectedComponentsMap

private def closedGraftPointG (graft : F.IsSubstAlong i G F' a) (hG : G.IsInUnitBall)
    (y : G.surface.carrier) : F'.surface.carrier :=
  let z := cUnitCoreEquiv hG y
  ⟨F.chart i z.val.val,
    closedInner_subset graft ⟨z.val.val, ⟨z.val.property, mem_closedBall_zero_iff.mpr z.property⟩,
      rfl⟩⟩

omit [T2Space W] [CompactSpace W] in
private theorem continuous_closedGraftPointG (graft : F.IsSubstAlong i G F' a)
    (hG : G.IsInUnitBall) :
    Continuous (closedGraftPointG graft hG) := by
  let e := cUnitCoreEquiv hG
  have h1 : Continuous (fun y : G.surface.carrier => (e y).val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp e.continuous)
  exact ((F.isBallChart i).continuousOn.comp_continuous h1 fun y =>
    mem_closedBall_zero_iff.mpr (e y).property).subtype_mk _

omit [T2Space W] [CompactSpace W] in
private theorem closedGraftPointG_of_norm_le_one (graft : F.IsSubstAlong i G F' a)
    (hG : G.IsInUnitBall) (y : G.surface.carrier) (hy : ‖y.val‖ ≤ 1) :
    (closedGraftPointG graft hG y).val = F.chart i y.val := by
  simp [closedGraftPointG, cUnitCoreEquiv, cUnitCutoffHomotopy, cUnitScale_eq_one hy]

/-- Map the components of the inserted unit-ball filling `G` into those of the
graft `F'` (F l.1294–1306; Ren–Willis Proposition 2.8(5)). -/
@[no_expose] def closedGraftSheetG (graft : F.IsSubstAlong i G F' a) (hG : G.IsInUnitBall) :
    Sheet G → ClosedSheet F' :=
  (continuous_closedGraftPointG graft hG).connectedComponentsMap

omit [T2Space W] [CompactSpace W] in
private theorem closedGraftSheetF_inputSheet_eq_closedGraftSheetG_outputSheet
    (graft : F.IsSubstAlong i G F' a) (hG : G.IsInUnitBall)
    (k : LinkComponent (F.link i)) :
    closedGraftSheetF graft (closedInputSheet F i k) =
      closedGraftSheetG graft hG ((endRadius G).outputSheet k) := by
  rw [(endRadius G).outputSheet_eq (unitEndRadius hG)]
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe k
  change ConnectedComponents.mk (inclusion (closedOuter_subset graft) (closedInputPoint F i z)) =
    ConnectedComponents.mk (closedGraftPointG graft hG ((unitEndRadius hG).point z))
  apply congrArg ConnectedComponents.mk
  apply Subtype.ext
  have hz : ‖((unitEndRadius hG).point z).val‖ ≤ 1 := by
    change ‖(1 : ℝ) • z.val‖ ≤ 1
    rw [one_smul, mem_sphere_zero_iff_norm.mp z.property.2]
  rw [closedGraftPointG_of_norm_le_one graft hG _ hz]
  change F.chart i z.val = F.chart i ((1 : ℝ) • z.val)
  rw [one_smul]

omit [T2Space W] [CompactSpace W] in
private theorem closedGraft_inputSheet_inl (graft : F.IsSubstAlong i G F' a)
    (j : {j : Fin F.n // j ≠ i}) (k : LinkComponent (F.link j.val)) :
    closedInputSheet F' (a.symm (.inl j))
        (linkComponentCast (congrArg Sigma.fst (graft.1 j).1.symm) k) =
      closedGraftSheetF graft (closedInputSheet F j.val k) := by
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe k
  let h : F.link j.val = F'.link (a.symm (.inl j)) := congrArg Sigma.fst (graft.1 j).1.symm
  change closedInputSheet F' (a.symm (.inl j)) (linkComponentCast h (.mk z)) = _
  rw [linkComponentCast_mk h z]
  change ConnectedComponents.mk (closedInputPoint F' (a.symm (.inl j)) _) =
    ConnectedComponents.mk (inclusion (closedOuter_subset graft) (closedInputPoint F j.val z))
  apply congrArg ConnectedComponents.mk
  apply Subtype.ext
  exact (subset_of_mem_nhdsSet (graft.1 j).2) (sphere_subset_closedBall z.property.2)

omit [T2Space W] [CompactSpace W] in
private theorem closedGraft_inputSheet_inr (graft : F.IsSubstAlong i G F' a) (hG : G.IsInUnitBall)
    (j : Fin G.n) (k : LinkComponent (G.link j)) :
    closedInputSheet F' (a.symm (.inr j))
        (linkComponentCast (congrArg Sigma.fst (graft.2.1 j).1.symm) k) =
      closedGraftSheetG graft hG (inputSheet G j k) := by
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe k
  let h : G.link j = F'.link (a.symm (.inr j)) := congrArg Sigma.fst (graft.2.1 j).1.symm
  change closedInputSheet F' (a.symm (.inr j)) (linkComponentCast h (.mk z)) = _
  rw [linkComponentCast_mk h z]
  change ConnectedComponents.mk (closedInputPoint F' (a.symm (.inr j)) _) =
    ConnectedComponents.mk (closedGraftPointG graft hG (inputPoint G j z))
  apply congrArg ConnectedComponents.mk
  apply Subtype.ext
  have hz : ‖(inputPoint G j z).val‖ ≤ 1 :=
    (mem_ball_zero_iff.mp (hG.1 j (mem_image_of_mem _ (sphere_subset_closedBall z.property.2)))).le
  rw [closedGraftPointG_of_norm_le_one graft hG _ hz]
  exact (subset_of_mem_nhdsSet (graft.2.1 j).2) (sphere_subset_closedBall z.property.2)

/-- The generating seam-gluing relation on `ClosedSheet F ⊕ Sheet G`
(F l.1294–1306; Ren–Willis Proposition 2.8(5)). -/
def ClosedGraftRel (F : Filling H W o c) (i : Fin F.n) (G : BallFilling H (F.link i)) :
    ClosedSheet F ⊕ Sheet G → ClosedSheet F ⊕ Sheet G → Prop
  | .inl b, .inr g =>
      ∃ k : LinkComponent (F.link i), closedInputSheet F i k = b ∧ (endRadius G).outputSheet k = g
  | _, _ => False

omit [T2Space W] [CompactSpace W] in
private theorem closedGraftSheetG_core_eq (graft : F.IsSubstAlong i G F' a) (hG : G.IsInUnitBall)
    (y : Core G (unitEndRadius hG).radius) :
    closedGraftSheetG graft hG (ConnectedComponents.mk y.val) =
      ConnectedComponents.mk ⟨F.chart i y.val.val,
        closedInner_subset graft ⟨y.val.val,
          ⟨y.val.property, mem_closedBall_zero_iff.mpr y.property⟩, rfl⟩⟩ := by
  change ConnectedComponents.mk (closedGraftPointG graft hG y.val) = _
  apply congrArg ConnectedComponents.mk
  exact Subtype.ext (closedGraftPointG_of_norm_le_one graft hG y.val y.property)

omit [CompactSpace W] in
private theorem closedInnerImage_isClosed (F : Filling H W o c) (i : Fin F.n)
    (G : BallFilling H (F.link i)) :
    IsClosed (F.chart i '' (G.surface.carrier ∩ closedBall 0 1)) :=
  ((isCompact_closedBall (0 : E4) 1).inter_left G.isFramedSurface.isClosed |>.image_of_continuousOn
    ((F.isBallChart i).continuousOn.mono inter_subset_right)).isClosed

@[no_expose] private def closedInnerCoreHomeomorph (hG : G.IsInUnitBall) :
    Core G (unitEndRadius hG).radius ≃ₜ ↥(F.chart i '' (G.surface.carrier ∩ closedBall 0 1)) := by
  let f : Core G (unitEndRadius hG).radius → W := fun y => F.chart i y.val.val
  let := compactSpace_core G (unitEndRadius hG).radius
  have hc : Continuous f := (F.isBallChart i).continuousOn.comp_continuous
    (continuous_subtypeVal.comp continuous_subtypeVal)
    fun y => mem_closedBall_zero_iff.mpr y.property
  have hj : Injective f := by
    obtain ⟨U, -, hU, hinj, -⟩ := F.isBallChart i
    exact fun x y h => Subtype.ext (Subtype.ext
      (hinj (hU (mem_closedBall_zero_iff.mpr x.property))
        (hU (mem_closedBall_zero_iff.mpr y.property)) h))
  have hr : range f = F.chart i '' (G.surface.carrier ∩ closedBall 0 1) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val.val, ⟨y.val.property, mem_closedBall_zero_iff.mpr y.property⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hball⟩, rfl⟩
      exact ⟨⟨⟨y, hy⟩, mem_closedBall_zero_iff.mp hball⟩, rfl⟩
  exact (hc.isClosedEmbedding hj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)

@[no_expose] private def closedSheetQuotientEquiv (graft : F.IsSubstAlong i G F' a)
    (hG : G.IsInUnitBall) : Quot (ClosedGraftRel F i G) ≃ ClosedSheet F' := by
  classical
  let := locallyConnected_closedCarrier F
  let := cLocallyConnected_ball G
  let Q := Quot (ClosedGraftRel F i G)
  let : TopologicalSpace Q := ⊥
  let : DiscreteTopology Q := ⟨rfl⟩
  let toD : Q → ClosedSheet F' :=
    Quot.lift (Sum.elim (closedGraftSheetF graft) (closedGraftSheetG graft hG)) (by
      rintro (b | g) (b' | g') h
      · exact h.elim
      · obtain ⟨k, rfl, rfl⟩ := h
        exact closedGraftSheetF_inputSheet_eq_closedGraftSheetG_outputSheet graft hG k
      · exact h.elim
      · exact h.elim)
  let A : Set F'.surface.carrier := Subtype.val ⁻¹' F.surface.carrier
  let J : Set F'.surface.carrier :=
    Subtype.val ⁻¹' (F.chart i '' (G.surface.carrier ∩ closedBall 0 1))
  have hA : IsClosed A := F.isFramedSurface.isClosed.preimage continuous_subtypeVal
  have hJ : IsClosed J := (closedInnerImage_isClosed F i G).preimage continuous_subtypeVal
  have hAJ : A ∪ J = univ := eq_univ_of_forall fun x =>
    show x.val ∈ F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall 0 1) from
      graft.2.2.1 ▸ x.property
  have hAr : F.surface.carrier ⊆ range (Subtype.val : F'.surface.carrier → W) := by
    rw [Subtype.range_coe]
    exact closedOuter_subset graft
  have hJr : F.chart i '' (G.surface.carrier ∩ closedBall 0 1) ⊆
      range (Subtype.val : F'.surface.carrier → W) := by
    rw [Subtype.range_coe]
    exact closedInner_subset graft
  let eA : A ≃ₜ F.surface.carrier := IsEmbedding.subtypeVal.homeomorphOfSubsetRange hAr
  let eJ : J ≃ₜ Core G (unitEndRadius hG).radius :=
    (IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr).trans
      (closedInnerCoreHomeomorph (F := F) (i := i) hG).symm
  let φF : A → Q := fun x => Quot.mk _ (Sum.inl (ConnectedComponents.mk (eA x)))
  let φG : J → Q := fun x => Quot.mk _ (Sum.inr (ConnectedComponents.mk (eJ x).val))
  have hφF : Continuous φF :=
    (continuous_of_discreteTopology
      (f := fun b : ClosedSheet F => Quot.mk (ClosedGraftRel F i G) (Sum.inl b))).comp
      (ConnectedComponents.continuous_coe.comp eA.continuous)
  have hφG : Continuous φG :=
    (continuous_of_discreteTopology
      (f := fun g : Sheet G => Quot.mk (ClosedGraftRel F i G) (Sum.inr g))).comp
      (ConnectedComponents.continuous_coe.comp (continuous_subtypeVal.comp eJ.continuous))
  have hagree (x : F'.surface.carrier) (hxA : x ∈ A) (hxJ : x ∈ J) :
      φF ⟨x, hxA⟩ = φG ⟨x, hxJ⟩ := by
    have hxI : x.val ∈ F.chart i '' linkSupport (F.link i) :=
      closedGraft_intersection hG ▸ ⟨hxA, hxJ⟩
    obtain ⟨y, hy, hyx⟩ := hxI
    let z : linkSupport (F.link i) := ⟨y, hy⟩
    have heA : eA ⟨x, hxA⟩ = closedInputPoint F i z := Subtype.ext hyx.symm
    have heJ : (eJ ⟨x, hxJ⟩).val = (unitEndRadius hG).point z := by
      have h1 : F.chart i (eJ ⟨x, hxJ⟩).val.val = x.val := by
        have h := (closedInnerCoreHomeomorph (F := F) (i := i) hG).apply_symm_apply
          ((IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr) ⟨x, hxJ⟩)
        exact congrArg Subtype.val h
      obtain ⟨U, -, hU, hinj, -⟩ := F.isBallChart i
      have hy_eq : (eJ ⟨x, hxJ⟩).val.val = y :=
        hinj (hU (mem_closedBall_zero_iff.mpr (eJ ⟨x, hxJ⟩).property))
          (hU (sphere_subset_closedBall z.property.2)) (h1.trans hyx.symm)
      apply Subtype.ext
      change (eJ ⟨x, hxJ⟩).val.val = (1 : ℝ) • y
      rw [one_smul, hy_eq]
    change Quot.mk (ClosedGraftRel F i G) (Sum.inl (ConnectedComponents.mk (eA ⟨x, hxA⟩))) =
      Quot.mk (ClosedGraftRel F i G) (Sum.inr (ConnectedComponents.mk (eJ ⟨x, hxJ⟩).val))
    rw [heA, heJ]
    exact Quot.sound ⟨.mk z, rfl, ((endRadius G).outputSheet_eq (unitEndRadius hG)).symm ▸ rfl⟩
  let φ : F'.surface.carrier → Q := fun x =>
    if hx : x ∈ A then φF ⟨x, hx⟩ else φG ⟨x, (hAJ ▸ mem_univ x).resolve_left hx⟩
  have hφ_onA (x : F'.surface.carrier) (hx : x ∈ A) : φ x = φF ⟨x, hx⟩ :=
    dite_eq_left hx
  have hφ_onJ (x : F'.surface.carrier) (hx : x ∈ J) : φ x = φG ⟨x, hx⟩ := by
    by_cases hxa : x ∈ A
    · exact (dite_eq_left hxa).trans (hagree x hxa hx)
    · exact dite_eq_right hxa
  have hφ : Continuous φ := by
    rw [← continuousOn_univ, ← hAJ, continuousOn_union_iff_of_isClosed hA hJ]
    constructor
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hφF.congr fun x => (hφ_onA x.val x.property).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hφG.congr fun x => (hφ_onJ x.val x.property).symm
  let fromD : ClosedSheet F' → Q := hφ.connectedComponentsLift
  refine { toFun := toD, invFun := fromD, left_inv := ?_, right_inv := ?_ }
  · intro q
    refine Quot.inductionOn q ?_
    rintro (b | g)
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe b
      change φ (inclusion (closedOuter_subset graft) x) = Quot.mk _ (Sum.inl (.mk x))
      rw [hφ_onA (inclusion (closedOuter_subset graft) x) x.property]
      rfl
    · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe g
      let z := cUnitCoreEquiv hG y
      have hz_sheet : ConnectedComponents.mk z.val = ConnectedComponents.mk y :=
        cUnitCoreEquiv_component hG y
      change φ (closedGraftPointG graft hG y) = Quot.mk _ (Sum.inr (.mk y))
      have hmem : closedGraftPointG graft hG y ∈ J :=
        ⟨z.val.val, ⟨z.val.property, mem_closedBall_zero_iff.mpr z.property⟩, rfl⟩
      rw [hφ_onJ (closedGraftPointG graft hG y) hmem]
      have heJ : eJ ⟨closedGraftPointG graft hG y, hmem⟩ = z := by
        apply (closedInnerCoreHomeomorph (F := F) (i := i) hG).injective
        apply Subtype.ext
        have h := (closedInnerCoreHomeomorph (F := F) (i := i) hG).apply_symm_apply
          ((IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr)
            ⟨closedGraftPointG graft hG y, hmem⟩)
        exact congrArg Subtype.val h
      change Quot.mk _ (Sum.inr (ConnectedComponents.mk
        (eJ ⟨closedGraftPointG graft hG y, hmem⟩).val)) = _
      rw [heJ, hz_sheet]
  · intro d
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe d
    change toD (φ x) = ConnectedComponents.mk x
    by_cases hxa : x ∈ A
    · rw [hφ_onA x hxa]
      change ConnectedComponents.mk (inclusion (closedOuter_subset graft) (eA ⟨x, hxa⟩)) = _
      apply congrArg ConnectedComponents.mk
      exact Subtype.ext rfl
    · have hxj : x ∈ J := (hAJ ▸ mem_univ x).resolve_left hxa
      rw [hφ_onJ x hxj]
      change closedGraftSheetG graft hG (ConnectedComponents.mk (eJ ⟨x, hxj⟩).val) =
        ConnectedComponents.mk x
      rw [closedGraftSheetG_core_eq graft hG (eJ ⟨x, hxj⟩)]
      apply congrArg ConnectedComponents.mk
      apply Subtype.ext
      have h := (closedInnerCoreHomeomorph (F := F) (i := i) hG).apply_symm_apply
        ((IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr) ⟨x, hxj⟩)
      exact congrArg (Subtype.val : ↥(F.chart i '' (G.surface.carrier ∩ closedBall 0 1)) → W) h

@[no_expose] private def closedGraftOrientations (graft : F.IsSubstAlong i G F' a)
    (hG : G.IsInUnitBall) :
    (ClosedSheet F' → Bool) ≃
      {p : (ClosedSheet F → Bool) × (Sheet G → Bool) //
        ∀ k : LinkComponent (F.link i),
          p.1 (closedInputSheet F i k) = p.2 ((endRadius G).outputSheet k)} where
  toFun sD :=
    ⟨(sD ∘ closedGraftSheetF graft, sD ∘ closedGraftSheetG graft hG), fun k =>
      congrArg sD (closedGraftSheetF_inputSheet_eq_closedGraftSheetG_outputSheet graft hG k)⟩
  invFun p :=
    (Quot.lift (Sum.elim p.val.1 p.val.2) (by
      rintro (b | g) (b' | g') h
      · exact h.elim
      · obtain ⟨k, rfl, rfl⟩ := h
        exact p.property k
      · exact h.elim
      · exact h.elim)) ∘ (closedSheetQuotientEquiv graft hG).symm
  left_inv sD := by
    funext d
    obtain ⟨q, rfl⟩ := (closedSheetQuotientEquiv graft hG).surjective d
    refine Quot.inductionOn q ?_
    rintro (b | g)
    · change Quot.lift _ _ ((closedSheetQuotientEquiv graft hG).symm
        (closedSheetQuotientEquiv graft hG (Quot.mk _ (Sum.inl b)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · change Quot.lift _ _ ((closedSheetQuotientEquiv graft hG).symm
        (closedSheetQuotientEquiv graft hG (Quot.mk _ (Sum.inr g)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · funext b
      change Quot.lift _ _ ((closedSheetQuotientEquiv graft hG).symm
        (closedSheetQuotientEquiv graft hG (Quot.mk _ (Sum.inl b)))) = p.val.1 b
      rw [Equiv.symm_apply_apply]
      rfl
    · funext g
      change Quot.lift _ _ ((closedSheetQuotientEquiv graft hG).symm
        (closedSheetQuotientEquiv graft hG (Quot.mk _ (Sum.inr g)))) = p.val.2 g
      rw [Equiv.symm_apply_apply]
      rfl

private abbrev cRadialBand (r R : ℝ) : Set E4 := {y | ‖y‖ ∈ Ioo r R}

private theorem cNorm_direction {y : E4} (hy : 0 < ‖y‖) : ‖‖y‖⁻¹ • y‖ = 1 := by
  simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy.le), hy.ne']

@[no_expose] private def cRadialProduct (K : FramedLink) {r R : ℝ} (hr : 0 ≤ r) :
    (linkSupport K × Ioo r R) ≃ₜ ↥(K.cone ∩ cRadialBand r R) where
  toFun p :=
    have ht := hr.trans_lt p.2.property.1
    ⟨p.2.val • p.1.val, (K.smul_mem_cone _ ht _).mpr p.1.property.1,
      by simpa only [cRadialBand, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg ht.le,
        mem_sphere_zero_iff_norm.mp p.1.property.2, mul_one] using p.2.property⟩
  invFun y :=
    have hy := hr.trans_lt y.property.2.1
    (⟨‖y.val‖⁻¹ • y.val, (K.smul_mem_cone _ (inv_pos.mpr hy) _).mpr y.property.1,
      mem_sphere_zero_iff_norm.mpr (cNorm_direction hy)⟩, ⟨‖y.val‖, y.property.2⟩)
  left_inv p := by
    have ht := hr.trans_lt p.2.property.1
    have hn : ‖p.2.val • p.1.val‖ = p.2.val := by
      simp [norm_smul, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.mp p.1.property.2]
    exact Prod.ext (Subtype.ext (by simp [hn, smul_smul, ht.ne'])) (Subtype.ext hn)
  right_inv y := Subtype.ext (by simp [smul_smul, (hr.trans_lt y.property.2.1).ne'])
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_snd).smul
      (continuous_subtypeVal.comp continuous_fst)).subtype_mk _
  continuous_invFun :=
    (((continuous_norm.comp continuous_subtypeVal).inv₀
      (fun y => (hr.trans_lt y.property.2.1).ne')).smul continuous_subtypeVal
      |>.subtype_mk _).prodMk ((continuous_norm.comp continuous_subtypeVal).subtype_mk _)

private theorem norm_cRadialProduct (K : FramedLink) {r R : ℝ} (hr : 0 ≤ r)
    (p : linkSupport K × Ioo r R) : ‖(cRadialProduct K hr p).val‖ = p.2.val := by
  simp [cRadialProduct, norm_smul, Real.norm_of_nonneg (hr.trans p.2.property.1.le),
    mem_sphere_zero_iff_norm.mp p.1.property.2]

private theorem cRadialBand_subset_thickening {δ : ℝ} (hr : 0 ≤ 1 - δ) :
    cRadialBand (1 - δ) (1 + δ) ⊆ thickening δ (sphere (0 : E4) 1) := by
  intro y hy
  have hy₀ := hr.trans_lt hy.1
  let z := ‖y‖⁻¹ • y
  have hz : z ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.mpr (cNorm_direction hy₀)
  have he : ‖y‖ • z = y := by simp [z, smul_smul, hy₀.ne']
  have hd : dist y z = |‖y‖ - 1| := by
    calc dist y z = ‖‖y‖ • z - (1 : ℝ) • z‖ := by rw [dist_eq_norm, he, one_smul]
      _ = |‖y‖ - 1| := by
        rw [← sub_smul, norm_smul, mem_sphere_zero_iff_norm.mp hz, mul_one, Real.norm_eq_abs]
  exact mem_thickening_iff.mpr ⟨z, hz, hd.symm ▸ abs_lt.mpr
    ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

@[no_expose] private def cCollarExtension {X : Type} [TopologicalSpace X]
    {A B U : Set X} (hB : IsClosed B) (hU : IsOpen U) (hAB : A ∪ B = univ)
    (hseam : A ∩ B ⊆ U) (H : C(I × U, U))
    (hzero : ∀ x : U, (H (0, x)).val ∈ A)
    (hone : ∀ x : U, H (1, x) = x)
    (hfix : ∀ (t : I) (x : U), x.val ∈ A → H (t, x) = x) :
    ↥(Bᶜ ∪ U) ≃ₕ A := by
  classical
  let S := Bᶜ ∪ U
  have hAS : A ⊆ S := fun x hx => by
    by_cases hb : x ∈ B
    · exact Or.inr (hseam ⟨hx, hb⟩)
    · exact Or.inl hb
  have hBA (x : X) (hx : x ∉ B) : x ∈ A :=
    (show x ∈ A ∪ B from hAB ▸ mem_univ x).resolve_right hx
  let f : I × S → X := fun p =>
    if h : p.2.val ∈ U then (H (p.1, ⟨p.2.val, h⟩)).val else p.2.val
  let v : I × S → X := fun p => p.2.val
  have hv : Continuous v := continuous_subtypeVal.comp continuous_snd
  have hf : Continuous f := by
    rw [← continuousOn_univ]
    have hcover : v ⁻¹' Bᶜ ∪ v ⁻¹' U = univ := eq_univ_of_forall fun p => p.2.property
    rw [← hcover, continuousOn_union_iff_of_isOpen (hB.isOpen_compl.preimage hv) (hU.preimage hv)]
    constructor
    · apply hv.continuousOn.congr
      intro p hp
      by_cases h : p.2.val ∈ U
      · exact (dite_eq_left h).trans (congrArg Subtype.val (hfix p.1 ⟨p.2.val, h⟩ (hBA _ hp)))
      · exact dite_eq_right h
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtypeVal.comp (H.continuous.comp
        ((continuous_fst.comp continuous_subtypeVal).prodMk
          ((hv.comp continuous_subtypeVal).subtype_mk fun p => p.property)))).congr
        fun p => by
          change (H (p.val.1, ⟨p.val.2.val, p.property⟩)).val = f p.val
          simp [f, show p.val.2.val ∈ U from p.property]
  have fS (p : I × S) : f p ∈ S := by
    by_cases h : p.2.val ∈ U
    · simpa only [f, dite_eq_left h] using (show _ ∈ S from Or.inr (H (p.1, ⟨p.2.val, h⟩)).property)
    · simpa only [f, dite_eq_right h] using p.2.property
  have fA (x : S) : f (0, x) ∈ A := by
    by_cases h : x.val ∈ U
    · simpa only [f, dite_eq_left h] using hzero ⟨x.val, h⟩
    · simpa only [f, dite_eq_right h] using hBA _ (x.property.resolve_right h)
  have ffix (t : I) (x : S) (hx : x.val ∈ A) : f (t, x) = x.val := by
    by_cases h : x.val ∈ U
    · exact (dite_eq_left h).trans (congrArg Subtype.val (hfix t ⟨x.val, h⟩ hx))
    · exact dite_eq_right h
  have fone (x : S) : f (1, x) = x.val := by
    by_cases h : x.val ∈ U
    · exact (dite_eq_left h).trans (congrArg Subtype.val (hone ⟨x.val, h⟩))
    · exact dite_eq_right h
  exact {
    toFun := ⟨fun x => ⟨f (0, x), fA x⟩,
      (hf.comp (continuous_const.prodMk continuous_id)).subtype_mk fA⟩
    invFun := ⟨Set.inclusion hAS, continuous_inclusion hAS⟩
    left_inv := ⟨{
      toFun := fun p => ⟨f p, fS p⟩
      continuous_toFun := hf.subtype_mk fS
      map_zero_left := fun _ => rfl
      map_one_left := fun x => Subtype.ext (fone x) }⟩
    right_inv := ⟨{
      toContinuousMap := ContinuousMap.snd
      map_zero_left := fun x => Subtype.ext (ffix 0 (Set.inclusion hAS x) x.property).symm
      map_one_left := fun _ => rfl }⟩ }

private theorem cCollarExtension_comp {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
    {A B U : Set X} (hB : IsClosed B) (hU : IsOpen U) (hAB : A ∪ B = univ)
    (hseam : A ∩ B ⊆ U) (H : C(I × U, U))
    (hzero : ∀ x : U, (H (0, x)).val ∈ A)
    (hone : ∀ x : U, H (1, x) = x)
    (hfix : ∀ (t : I) (x : U), x.val ∈ A → H (t, x) = x)
    (x : ↥(Bᶜ ∪ U)) :
    ConnectedComponents.mk (cCollarExtension hB hU hAB hseam H hzero hone hfix x).val =
      ConnectedComponents.mk x.val := by
  let e := cCollarExtension hB hU hAB hseam H hzero hone hfix
  obtain ⟨K⟩ := e.left_inv
  have hcont : Continuous (fun t : I => ConnectedComponents.mk (K (t, x)).val) :=
    ConnectedComponents.continuous_coe.comp
      (continuous_subtypeVal.comp (K.continuous.comp (continuous_id.prodMk continuous_const)))
  calc ConnectedComponents.mk (e x).val
      = ConnectedComponents.mk (e.invFun (e x)).val := rfl
    _ = ConnectedComponents.mk (K (0, x)).val := congrArg (fun u => ConnectedComponents.mk u.val)
        (K.apply_zero x).symm
    _ = ConnectedComponents.mk (K (1, x)).val := hcont.isConst_of_preconnectedSpace 0 1
    _ = ConnectedComponents.mk x.val := congrArg (fun u => ConnectedComponents.mk u.val)
        (K.apply_one x)

@[no_expose] private def cBandHomotopy {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (q : C(Ioo r R, Ioo r R)) : C(I × X, X) :=
  let f := fun p : I × X =>
    AffineMap.lineMap (q (e.symm p.2).2).val (e.symm p.2).2.val p.1.val
  have hf : Continuous f := by
    simp only [f, AffineMap.lineMap_apply_module, smul_eq_mul]
    fun_prop
  ⟨fun p => e ((e.symm p.2).1, ⟨f p, (convex_Ioo r R).lineMap_mem
      (q (e.symm p.2).2).property (e.symm p.2).2.property p.1.property⟩),
    e.continuous.comp ((e.symm.continuous.comp continuous_snd).fst.prodMk (hf.subtype_mk _))⟩

private theorem cBandHomotopy_zero {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (q : C(Ioo r R, Ioo r R)) (x : X) :
    cBandHomotopy e q (0, x) = e ((e.symm x).1, q (e.symm x).2) :=
  congrArg e (Prod.ext rfl (Subtype.ext (by simp)))

private theorem cBandHomotopy_one {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (q : C(Ioo r R, Ioo r R)) (x : X) :
    cBandHomotopy e q (1, x) = x := by
  conv_rhs => rw [← e.apply_symm_apply x]
  exact congrArg e (Prod.ext rfl (Subtype.ext (by simp)))

private theorem cBandHomotopy_fixed {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (q : C(Ioo r R, Ioo r R))
    (t : I) (x : X) (hx : q (e.symm x).2 = (e.symm x).2) :
    cBandHomotopy e q (t, x) = x := by
  conv_rhs => rw [← e.apply_symm_apply x]
  refine congrArg e (Prod.ext rfl (Subtype.ext ?_))
  change AffineMap.lineMap (q (e.symm x).2).val (e.symm x).2.val t.val = (e.symm x).2.val
  simp [hx]

@[no_expose] private def cBandOverlap {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (u : Ioo r R) : X ≃ₕ S where
  toFun := ⟨fun x => (e.symm x).1, e.symm.continuous.fst⟩
  invFun := ⟨fun z => e (z, u), e.continuous.comp (continuous_id.prodMk continuous_const)⟩
  left_inv := ⟨{
    toContinuousMap := cBandHomotopy e ⟨fun _ => u, continuous_const⟩
    map_zero_left := cBandHomotopy_zero e _
    map_one_left := cBandHomotopy_one e _ }⟩
  right_inv := by
    have heq :
        (⟨fun x => (e.symm x).1, e.symm.continuous.fst⟩ : C(X, S)).comp
          ⟨fun z => e (z, u), e.continuous.comp (continuous_id.prodMk continuous_const)⟩ =
          ContinuousMap.id S := by
      ext z
      exact congrArg Prod.fst (e.symm_apply_apply (z, u))
    rw [heq]

omit [T2Space W] [CompactSpace W] in
private theorem exists_closedGraftBand (graft : F.IsSubstAlong i G F' a) (hG : G.IsInUnitBall) :
    ∃ (r R : ℝ) (hr : r < 1) (hR : 1 < R) (S : Set F'.surface.carrier) (_ : IsOpen S)
      (e : (linkSupport (F.link i) × Ioo r R) ≃ₜ S),
      (Subtype.val ⁻¹' F.surface.carrier ∩
        Subtype.val ⁻¹' (F.chart i '' (G.surface.carrier ∩ closedBall 0 1)) :
          Set F'.surface.carrier) ⊆ S ∧
      (∀ p, (e p).val.val ∈ F.surface.carrier ↔ 1 ≤ p.2.val) ∧
      (∀ p, (e p).val.val ∈ F.chart i '' (G.surface.carrier ∩ closedBall 0 1) ↔ p.2.val ≤ 1) ∧
      (∀ z : linkSupport (F.link i), (e (z, ⟨1, hr, hR⟩)).val.val = F.chart i z.val) := by
  obtain ⟨Φ, hΦ, heq⟩ := exists_inputPartialDiffeomorph (F.isBallChart i)
  let E := Φ.toOpenPartialHomeomorph
  obtain ⟨V, hV, hSV, hmodel⟩ := eventually_nhdsSet_iff_exists.mp (F.collar i)
  obtain ⟨δ, hδ, hband⟩ := (isCompact_sphere (0 : E4) 1).exists_thickening_subset_open
    (hV.inter E.open_source) (fun y hy => ⟨hSV hy, hΦ (sphere_subset_closedBall hy)⟩)
  obtain ⟨g, hg, hcone⟩ := hG.2
  let ε := min δ ((1 - max 0 g) / 2)
  have hε : 0 < ε := lt_min hδ (by linarith [max_lt (show (0 : ℝ) < 1 by norm_num) hg])
  let r := 1 - ε
  let R := 1 + ε
  have hr : max 0 g ≤ r := by
    dsimp [r, ε]
    linarith [min_le_right δ ((1 - max 0 g) / 2), max_lt (show (0 : ℝ) < 1 by norm_num) hg]
  have hr₀ : 0 ≤ r := (le_max_left _ _).trans hr
  let T := cRadialBand r R
  have hopen : IsOpen T := isOpen_Ioo.preimage continuous_norm
  have hTV : T ⊆ V ∩ E.source := fun y hy =>
    hband (thickening_mono (min_le_left _ _) _ (cRadialBand_subset_thickening hr₀ hy))
  let P := (F.link i).cone ∩ T
  let S := (Subtype.val : F'.surface.carrier → W) ⁻¹' (E '' T)
  have houter (y : E4) (hy : y ∈ T) :
      E y ∈ F.surface.carrier ↔ y ∈ (F.link i).cone ∧ 1 ≤ ‖y‖ := by
    rw [show E y = F.chart i y from heq (hTV hy).2]
    by_cases h : 1 ≤ ‖y‖
    · simp only [h, and_true, (hmodel y (hTV hy).1).2 h]
    · exact iff_of_false (fun hx => Set.disjoint_left.mp F.isFramedSurface.disjoint hx
        (mem_iUnion.mpr ⟨i, mem_image_of_mem _ (mem_ball_zero_iff.mpr (lt_of_not_ge h))⟩))
        (fun hx => h hx.2)
  have hinner (y : E4) (hy : y ∈ T) :
      E y ∈ F.chart i '' (G.surface.carrier ∩ closedBall 0 1) ↔ y ∈ (F.link i).cone ∧ ‖y‖ ≤ 1 := by
    constructor
    · rintro ⟨z, ⟨hz, hz₁⟩, hzy⟩
      have hzΦ : z ∈ E.source := hΦ hz₁
      have h : z = y := E.injOn hzΦ (hTV hy).2 ((heq hzΦ).trans hzy)
      subst z
      exact ⟨(hcone y ((le_max_right _ _).trans (hr.trans hy.1.le))).2.mp hz,
        mem_closedBall_zero_iff.mp hz₁⟩
    · rintro ⟨hc, h₁⟩
      exact ⟨y, ⟨(hcone y ((le_max_right _ _).trans (hr.trans hy.1.le))).2.mpr hc,
        mem_closedBall_zero_iff.mpr h₁⟩, (heq (hTV hy).2).symm⟩
  have hgraft (y : E4) (hy : y ∈ T) : E y ∈ F'.surface.carrier ↔ y ∈ (F.link i).cone := by
    rw [graft.2.2.1, mem_union, houter y hy, hinner y hy, ← and_or_left]
    simp [le_total 1 ‖y‖]
  have himage : E '' P = F'.surface.carrier ∩ E '' T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hgraft y hy.2).mpr hy.1, ⟨y, hy.2, rfl⟩⟩
    · rintro ⟨hx, y, hy, rfl⟩
      exact ⟨y, ⟨(hgraft y hy).mp hx, hy⟩, rfl⟩
  let toImg : P ≃ₜ ↥(F'.surface.carrier ∩ E '' T) :=
    E.homeomorphOfImageSubsetSource (inter_subset_right.trans fun _ hy => (hTV hy).2) himage
  let fromImg : ↥(F'.surface.carrier ∩ E '' T) ≃ₜ S :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  let e := (cRadialProduct (F.link i) hr₀).trans (toImg.trans fromImg)
  have hcoe (p : linkSupport (F.link i) × Ioo r R) :
      (e p).val.val = E (cRadialProduct (F.link i) hr₀ p).val := rfl
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hR1 : 1 < R := by dsimp [R]; linarith
  refine ⟨r, R, hr1, hR1, S,
    (E.isOpen_image_of_subset_source hopen fun _ hy => (hTV hy).2).preimage continuous_subtypeVal,
    e, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change x.val ∈ E '' T
    obtain ⟨y, hy, hyx⟩ := show x.val ∈ F.chart i '' linkSupport (F.link i) from
      closedGraft_intersection hG ▸ hx
    have hn := mem_sphere_zero_iff_norm.mp hy.2
    have hyT : y ∈ T := by change r < ‖y‖ ∧ ‖y‖ < R; rw [hn]; exact ⟨hr1, hR1⟩
    exact ⟨y, hyT, (heq (hTV hyT).2).trans hyx⟩
  · intro p
    let y := cRadialProduct (F.link i) hr₀ p
    rw [hcoe, houter _ y.property.2, norm_cRadialProduct]
    exact and_iff_right y.property.1
  · intro p
    let y := cRadialProduct (F.link i) hr₀ p
    rw [hcoe, hinner _ y.property.2, norm_cRadialProduct]
    exact and_iff_right y.property.1
  · intro z
    let y := cRadialProduct (F.link i) hr₀ (z, ⟨1, hr1, hR1⟩)
    rw [hcoe, show E y.val = F.chart i y.val from heq (hTV y.property.2).2]
    change F.chart i ((1 : ℝ) • z.val) = F.chart i z.val
    rw [one_smul]

private theorem exists_closedGraft_fiber_openCover (graft : F.IsSubstAlong i G F' a)
    (hG : G.IsInUnitBall) :
    ∃ (U V : Set F'.surface.carrier), IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      (∃ eU : U ≃ₕ F.surface.carrier,
        ∀ x : U,
          closedGraftSheetF graft (ConnectedComponents.mk (eU x)) =
            ConnectedComponents.mk x.val) ∧
      (∃ eV : V ≃ₕ G.surface.carrier,
        ∀ x : V,
          closedGraftSheetG graft hG (ConnectedComponents.mk (eV x)) =
            ConnectedComponents.mk x.val) ∧
      (∃ eS : ↥(U ∩ V) ≃ₕ linkSupport (F.link i),
        ∀ x : ↥(U ∩ V),
          closedGraftSheetF graft (closedInputSheet F i (ConnectedComponents.mk (eS x))) =
            ConnectedComponents.mk x.val) := by
  let := locallyConnected_closedCarrier F'
  obtain ⟨r, R, hr, hR, S, hS, e, hseam, houter, hinner, hone⟩ := exists_closedGraftBand graft hG
  let A : Set F'.surface.carrier := Subtype.val ⁻¹' F.surface.carrier
  let J : Set F'.surface.carrier :=
    Subtype.val ⁻¹' (F.chart i '' (G.surface.carrier ∩ closedBall 0 1))
  let U := Jᶜ ∪ S
  let V := Aᶜ ∪ S
  have hA : IsClosed A := F.isFramedSurface.isClosed.preimage continuous_subtypeVal
  have hJ : IsClosed J := (closedInnerImage_isClosed F i G).preimage continuous_subtypeVal
  have hAJ : A ∪ J = univ := eq_univ_of_forall fun x =>
    show x.val ∈ F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall 0 1) from
      graft.2.2.1 ▸ x.property
  have hcover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases ha : x ∈ A
    · by_cases hj : x ∈ J
      · exact Or.inl (Or.inr (hseam ⟨ha, hj⟩))
      · exact Or.inl (Or.inl hj)
    · exact Or.inr (Or.inl ha)
  have hOverlap : U ∩ V = S := by
    ext x
    have hx : x ∈ A ∪ J := hAJ ▸ mem_univ x
    change ((x ∉ J ∨ x ∈ S) ∧ (x ∉ A ∨ x ∈ S)) ↔ x ∈ S
    change x ∈ A ∨ x ∈ J at hx
    tauto
  let qA : C(Ioo r R, Ioo r R) := ⟨fun u => ⟨max 1 u.val,
    lt_max_of_lt_left hr, max_lt hR u.property.2⟩,
    (continuous_const.max continuous_subtypeVal).subtype_mk _⟩
  let qJ : C(Ioo r R, Ioo r R) := ⟨fun u => ⟨min 1 u.val,
    lt_min hr u.property.1, min_lt_of_left_lt hR⟩,
    (continuous_const.min continuous_subtypeVal).subtype_mk _⟩
  have hA0 (x : S) : (cBandHomotopy e qA (0, x)).val ∈ A := by
    rw [cBandHomotopy_zero]
    exact (houter ((e.symm x).1, qA (e.symm x).2)).mpr (le_max_left _ _)
  have hJ0 (x : S) : (cBandHomotopy e qJ (0, x)).val ∈ J := by
    rw [cBandHomotopy_zero]
    exact (hinner ((e.symm x).1, qJ (e.symm x).2)).mpr (min_le_left _ _)
  have hAf (t : I) (x : S) (hx : x.val ∈ A) : cBandHomotopy e qA (t, x) = x := by
    have hx' : (e (e.symm x)).val.val ∈ F.surface.carrier := by
      simpa only [e.apply_symm_apply] using show x.val.val ∈ F.surface.carrier from hx
    exact cBandHomotopy_fixed e qA t x (Subtype.ext (max_eq_right ((houter (e.symm x)).mp hx')))
  have hJf (t : I) (x : S) (hx : x.val ∈ J) : cBandHomotopy e qJ (t, x) = x := by
    have hx' : (e (e.symm x)).val.val ∈ F.chart i '' (G.surface.carrier ∩ closedBall 0 1) := by
      simpa only [e.apply_symm_apply] using
        show x.val.val ∈ F.chart i '' (G.surface.carrier ∩ closedBall 0 1) from hx
    exact cBandHomotopy_fixed e qJ t x (Subtype.ext (min_eq_right ((hinner (e.symm x)).mp hx')))
  have hAr : F.surface.carrier ⊆ range (Subtype.val : F'.surface.carrier → W) := by
    rw [Subtype.range_coe]; exact closedOuter_subset graft
  have hJr : F.chart i '' (G.surface.carrier ∩ closedBall 0 1) ⊆
      range (Subtype.val : F'.surface.carrier → W) := by
    rw [Subtype.range_coe]; exact closedInner_subset graft
  let eA : A ≃ₜ F.surface.carrier := IsEmbedding.subtypeVal.homeomorphOfSubsetRange hAr
  let eJ : J ≃ₜ Core G (unitEndRadius hG).radius :=
    (IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr).trans
      (closedInnerCoreHomeomorph (F := F) (i := i) hG).symm
  let cU := cCollarExtension hJ hS hAJ hseam _ hA0 (cBandHomotopy_one e qA) hAf
  let cV := cCollarExtension hA hS ((union_comm J A).trans hAJ) (inter_comm A J ▸ hseam) _
    hJ0 (cBandHomotopy_one e qJ) hJf
  let eU : U ≃ₕ F.surface.carrier := cU.trans eA.toHomotopyEquiv
  let eV : V ≃ₕ G.surface.carrier :=
    cV.trans (eJ.toHomotopyEquiv.trans (cUnitCoreEquiv hG).symm)
  let eS : ↥(U ∩ V) ≃ₕ linkSupport (F.link i) :=
    (Homeomorph.setCongr hOverlap).toHomotopyEquiv.trans (cBandOverlap e ⟨1, hr, hR⟩)
  refine ⟨U, V, hJ.isOpen_compl.union hS, hA.isOpen_compl.union hS, hcover,
    ⟨eU, ?_⟩, ⟨eV, ?_⟩, ⟨eS, ?_⟩⟩
  · intro x
    have h1 : closedGraftSheetF graft (ConnectedComponents.mk (eA (cU x))) =
        ConnectedComponents.mk (cU x).val := by
      change ConnectedComponents.mk (inclusion (closedOuter_subset graft) (eA (cU x))) = _
      apply congrArg ConnectedComponents.mk
      exact Subtype.ext rfl
    exact h1.trans (cCollarExtension_comp hJ hS hAJ hseam _ hA0 (cBandHomotopy_one e qA) hAf x)
  · intro x
    have h1 : closedGraftSheetG graft hG (ConnectedComponents.mk (eJ (cV x)).val) =
        ConnectedComponents.mk (cV x).val := by
      rw [closedGraftSheetG_core_eq graft hG (eJ (cV x))]
      apply congrArg ConnectedComponents.mk
      apply Subtype.ext
      have h := (closedInnerCoreHomeomorph (F := F) (i := i) hG).apply_symm_apply
        ((IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr) (cV x))
      exact congrArg (Subtype.val : ↥(F.chart i '' (G.surface.carrier ∩ closedBall 0 1)) → W) h
    exact h1.trans (cCollarExtension_comp hA hS ((union_comm J A).trans hAJ)
      (inter_comm A J ▸ hseam) _ hJ0 (cBandHomotopy_one e qJ) hJf x)
  · intro x
    let w : S := Homeomorph.setCongr hOverlap x
    have h1 : closedGraftSheetF graft (closedInputSheet F i (ConnectedComponents.mk (e.symm w).1)) =
        ConnectedComponents.mk (e ((e.symm w).1, ⟨1, hr, hR⟩)).val := by
      change ConnectedComponents.mk
        (inclusion (closedOuter_subset graft) (closedInputPoint F i (e.symm w).1)) = _
      apply congrArg ConnectedComponents.mk
      exact Subtype.ext (hone (e.symm w).1).symm
    have h2 : ConnectedComponents.mk (e ((e.symm w).1, ⟨1, hr, hR⟩)).val =
        ConnectedComponents.mk w.val := by
      let : PreconnectedSpace (Ioo r R) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
      have hcont : Continuous (fun t : Ioo r R =>
          ConnectedComponents.mk (e ((e.symm w).1, t)).val) :=
        ConnectedComponents.continuous_coe.comp
          (continuous_subtypeVal.comp
            (e.continuous.comp (continuous_const.prodMk continuous_id)))
      calc ConnectedComponents.mk (e ((e.symm w).1, ⟨1, hr, hR⟩)).val
          = ConnectedComponents.mk (e ((e.symm w).1, (e.symm w).2)).val :=
            hcont.isConst_of_preconnectedSpace ⟨1, hr, hR⟩ (e.symm w).2
        _ = ConnectedComponents.mk w.val := by
            congr 2
            exact e.apply_symm_apply w
    exact h1.trans h2

attribute [local instance] finite_closedSheet finite_sheet

open Classical in
/-- **Componentwise Euler additivity for ball substitution in a closed
four-manifold** (F l.1294–1306, 1351–1354; Ren–Willis Proposition 2.8(5)). -/
theorem closedSheetEuler_graft_component (graft : F.IsSubstAlong i G F' a)
    (hG : G.IsInUnitBall) (d : ClosedSheet F') :
    letI := Fintype.ofFinite (ClosedSheet F)
    letI := Fintype.ofFinite (Sheet G)
    closedSheetEuler F' d =
      (∑ b ∈ Finset.univ.filter (fun b => closedGraftSheetF graft b = d), closedSheetEuler F b) +
      (∑ g ∈ Finset.univ.filter (fun g => closedGraftSheetG graft hG g = d), sheetEuler G g) := by
  let := locallyConnected_closedCarrier F
  let := cLocallyConnected_ball G
  let := locallyConnected_closedCarrier F'
  let := Movie.locallyConnectedSpace_linkSupport (F.link i)
  let := Fintype.ofFinite (ClosedSheet F)
  let := Fintype.ofFinite (Sheet G)
  let := Fintype.ofFinite (ClosedSheet F')
  obtain ⟨U, V, hU, hV, hUV, ⟨eU, hcommU⟩, ⟨eV, hcommV⟩, ⟨eS, hcommS⟩⟩ :=
    exists_closedGraft_fiber_openCover graft hG
  let Dd := {x : F'.surface.carrier // ConnectedComponents.mk x = d}
  let Ud : Set Dd := Subtype.val ⁻¹' U
  let Vd : Set Dd := Subtype.val ⁻¹' V
  have hUd : IsOpen Ud := hU.preimage continuous_subtypeVal
  have hVd : IsOpen Vd := hV.preimage continuous_subtypeVal
  have hUVd : Ud ∪ Vd = univ := by
    ext x
    have hx : x.val ∈ U ∪ V := hUV ▸ mem_univ x.val
    simpa [Ud, Vd] using hx
  let rU : Ud ≃ₜ {x : U // ConnectedComponents.mk x.val = d} :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  let rV : Vd ≃ₜ {x : V // ConnectedComponents.mk x.val = d} :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  let rS : ↥(Ud ∩ Vd) ≃ₜ {x : ↥(U ∩ V) // ConnectedComponents.mk x.val = d} :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  let fU : Ud ≃ₕ
      {y : F.surface.carrier // closedGraftSheetF graft (ConnectedComponents.mk y) = d} :=
    rU.toHomotopyEquiv.trans (restrictFiber eU
      (fun x : U => ConnectedComponents.mk x.val)
      (fun y : F.surface.carrier => closedGraftSheetF graft (ConnectedComponents.mk y))
      (ConnectedComponents.continuous_coe.comp continuous_subtypeVal)
      (continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe)
      hcommU d)
  let fV : Vd ≃ₕ
      {y : G.surface.carrier // closedGraftSheetG graft hG (ConnectedComponents.mk y) = d} :=
    rV.toHomotopyEquiv.trans (restrictFiber eV
      (fun x : V => ConnectedComponents.mk x.val)
      (fun y : G.surface.carrier => closedGraftSheetG graft hG (ConnectedComponents.mk y))
      (ConnectedComponents.continuous_coe.comp continuous_subtypeVal)
      (continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe)
      hcommV d)
  let fS : ↥(Ud ∩ Vd) ≃ₕ
      {z : linkSupport (F.link i) //
        closedGraftSheetF graft (closedInputSheet F i (ConnectedComponents.mk z)) = d} :=
    rS.toHomotopyEquiv.trans (restrictFiber eS
      (fun x : ↥(U ∩ V) => ConnectedComponents.mk x.val)
      (fun z : linkSupport (F.link i) =>
        closedGraftSheetF graft (closedInputSheet F i (ConnectedComponents.mk z)))
      (ConnectedComponents.continuous_coe.comp continuous_subtypeVal)
      ((continuous_of_discreteTopology
        (f := fun k : LinkComponent (F.link i) =>
          closedGraftSheetF graft (closedInputSheet F i k))).comp
        ConnectedComponents.continuous_coe)
      hcommS d)
  let := (finiteSurfaceType_closedSheetUnion F' (fun s => s = d)).finiteCW
  let := (finiteSurfaceType_closedSheetUnion F (fun b => closedGraftSheetF graft b = d)).finiteCW
  let := (finiteSurfaceType_sheetUnion G (fun g => closedGraftSheetG graft hG g = d)).finiteCW
  obtain ⟨_, hSzero⟩ := eulerChar_linkSupport_clopen (F.link i)
    (fun k => closedGraftSheetF graft (closedInputSheet F i k) = d)
  let := fU.finiteCWType
  let := fV.finiteCWType
  let := fS.finiteCWType
  have hMV := eulerChar_add_eulerChar_inter_of_union_eq_univ hUd hVd hUVd
  rw [fS.eulerChar_eq, hSzero, add_zero, fU.eulerChar_eq, fV.eulerChar_eq] at hMV
  have hF' := eulerChar_closedSheetUnion F' (fun s => s = d)
  have hF := eulerChar_closedSheetUnion F (fun b => closedGraftSheetF graft b = d)
  have hG' := eulerChar_sheetUnion G (fun g => closedGraftSheetG graft hG g = d)
  rw [hF', hF, hG'] at hMV
  have hsing :
      ∑ s ∈ Finset.univ.filter (fun s => s = d), closedSheetEuler F' s = closedSheetEuler F' d := by
    rw [Finset.sum_eq_single d]
    · intro s hs hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact (hne hs).elim
    · simp
  rwa [hsing] at hMV

end ClosedGraftGeometry

section ClosedGraftAlgebra

attribute [local instance] finite_closedSheet finite_sheet
  Movie.finite_connectedComponents_linkSupport

open Classical in
private theorem card_fiber_comp_closed {A S T : Type} [Finite A] [Finite S]
    (f : A → S) (g : S → T) (t : T) :
    letI := Fintype.ofFinite S
    Nat.card {x : A // g (f x) = t} =
      ∑ s ∈ Finset.univ.filter (fun s => g s = t), Nat.card {x : A // f x = s} := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite A
  let e : {x : A // g (f x) = t} ≃ Σ s : {s : S // g s = t}, {x : A // f x = s.val} :=
    { toFun := fun x => ⟨⟨f x.val, x.property⟩, ⟨x.val, rfl⟩⟩
      invFun := fun p => ⟨p.2.val, p.2.property.symm ▸ p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨s, hs⟩, ⟨x, hx⟩⟩
        cases hx
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc ∑ s : {s : S // g s = t}, Fintype.card {x : A // f x = s.val}
      = ∑ s : {s : S // g s = t}, Nat.card {x : A // f x = s.val} :=
        Finset.sum_congr rfl fun s _ => (Nat.card_eq_fintype_card).symm
    _ = ∑ s ∈ Finset.univ.filter (fun s => g s = t), Nat.card {x : A // f x = s} :=
        (Finset.sum_subtype (Finset.univ.filter (fun s => g s = t)) (fun _ => by simp)
          (fun s => Nat.card {x : A // f x = s})).symm

private theorem even_sum_closed {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private theorem sum_ediv_two_of_even_closed {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ x ∈ s, Even (f x)) :
    (∑ x ∈ s, f x) / 2 = ∑ x ∈ s, f x / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ← ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
    obtain ⟨m, hm⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨n, hn⟩ := even_sum_closed s f (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    omega

private theorem prod_zpow_of_ne_zero_closed {ι : Type*} (s : Finset ι) {q : ℚ} (hq : q ≠ 0)
    (f : ι → ℤ) :
    ∏ x ∈ s, q ^ f x = q ^ (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq]

variable {F F' : Filling Label W o c} {i : Fin F.n} {G : BallFilling Label (F.link i)}
  {a : Fin F'.n ≃ {j : Fin F.n // j ≠ i} ⊕ Fin G.n}

private abbrev ClosedInputCircleNe (F : Filling Label W o c) (i : Fin F.n) :=
  (j : {j : Fin F.n // j ≠ i}) × LinkComponent (F.link j.val)

omit [T2Space W] [CompactSpace W] in
open Classical in
private theorem card_closedInputF_split (b : ClosedSheet F) :
    Nat.card {z : ClosedInputCircle F // closedInputSheet F z.1 z.2 = b} =
      Nat.card {k : LinkComponent (F.link i) // closedInputSheet F i k = b} +
        Nat.card {z : ClosedInputCircleNe F i // closedInputSheet F z.1.val z.2 = b} := by
  let e : {z : ClosedInputCircle F // closedInputSheet F z.1 z.2 = b} ≃
      {k : LinkComponent (F.link i) // closedInputSheet F i k = b} ⊕
        {z : ClosedInputCircleNe F i // closedInputSheet F z.1.val z.2 = b} :=
    { toFun := fun z =>
        if h : z.val.1 = i then
          .inl ⟨linkComponentCast (congrArg F.link h) z.val.2, by cases h; exact z.property⟩
        else
          .inr ⟨⟨⟨z.val.1, h⟩, z.val.2⟩, z.property⟩
      invFun := Sum.elim
        (fun k => ⟨⟨i, k.val⟩, k.property⟩)
        (fun z => ⟨⟨z.val.1.val, z.val.2⟩, z.property⟩)
      left_inv := by
        rintro ⟨⟨j, k⟩, hk⟩
        by_cases h : j = i
        · subst h; simp [linkComponentCast]
        · simp [h]
      right_inv := by
        rintro (⟨k, hk⟩ | ⟨⟨⟨j, hj⟩, k⟩, hk⟩)
        · simp [linkComponentCast]; rfl
        · simp [hj] }
  rw [Nat.card_congr e, Nat.card_sum]

omit [T2Space W] [CompactSpace W] in
open Classical in
private theorem card_closedInputF'_split (graft : F.IsSubstAlong i G F' a) (hG : G.IsInUnitBall)
    (d : ClosedSheet F') :
    Nat.card {z : ClosedInputCircle F' // closedInputSheet F' z.1 z.2 = d} =
      Nat.card {z : ClosedInputCircleNe F i //
          closedGraftSheetF graft (closedInputSheet F z.1.val z.2) = d} +
        Nat.card {z : InputCircle G // closedGraftSheetG graft hG (inputSheet G z.1 z.2) = d} := by
  let eInl (j : {j : Fin F.n // j ≠ i}) :=
    linkComponentCast (congrArg Sigma.fst (graft.1 j).1.symm)
  let eInr (k : Fin G.n) :=
    linkComponentCast (congrArg Sigma.fst (graft.2.1 k).1.symm)
  let eCircle : ClosedInputCircleNe F i ⊕ InputCircle G ≃ ClosedInputCircle F' :=
    ((Equiv.sigmaCongrRight eInl).sumCongr (Equiv.sigmaCongrRight eInr)).trans
      ((Equiv.sumSigmaDistrib (fun p => LinkComponent (F'.link (a.symm p)))).symm.trans
        (Equiv.sigmaCongr a.symm fun _ => Equiv.refl _))
  have hsheet (x : ClosedInputCircleNe F i ⊕ InputCircle G) :
      closedInputSheet F' (eCircle x).1 (eCircle x).2 =
        Sum.elim (fun z => closedGraftSheetF graft (closedInputSheet F z.1.val z.2))
          (fun z => closedGraftSheetG graft hG (inputSheet G z.1 z.2)) x := by
    rcases x with ⟨j, k⟩ | ⟨k, m⟩
    · exact closedGraft_inputSheet_inl graft j k
    · exact closedGraft_inputSheet_inr graft hG k m
  let q : ClosedInputCircleNe F i ⊕ InputCircle G → Prop :=
    fun x => Sum.elim (fun z => closedGraftSheetF graft (closedInputSheet F z.1.val z.2))
      (fun z => closedGraftSheetG graft hG (inputSheet G z.1 z.2)) x = d
  let eSub : {z : ClosedInputCircle F' // closedInputSheet F' z.1 z.2 = d} ≃
      {z : ClosedInputCircleNe F i //
          closedGraftSheetF graft (closedInputSheet F z.1.val z.2) = d} ⊕
        {z : InputCircle G // closedGraftSheetG graft hG (inputSheet G z.1 z.2) = d} :=
    ((eCircle.symm.subtypeEquiv (q := q) fun z => by
      have h := hsheet (eCircle.symm z)
      rw [eCircle.apply_symm_apply] at h
      exact h ▸ Iff.rfl).trans Equiv.subtypeSum)
  rw [Nat.card_congr eSub, Nat.card_sum]

open Classical in
private theorem closedExponentNumerator_graft_component (graft : F.IsSubstAlong i G F' a)
    (hG : G.IsInUnitBall) (d : ClosedSheet F') :
    letI := Fintype.ofFinite (ClosedSheet F)
    letI := Fintype.ofFinite (Sheet G)
    closedExponentNumerator F' d =
      (∑ b ∈ Finset.univ.filter (fun b => closedGraftSheetF graft b = d),
        closedExponentNumerator F b) +
      (∑ g ∈ Finset.univ.filter (fun g => closedGraftSheetG graft hG g = d),
        exponentNumerator G (endRadius G).outputSheet g) := by
  let := Fintype.ofFinite (ClosedSheet F)
  let := Fintype.ofFinite (Sheet G)
  have hIn :
      Nat.card {z : ClosedInputCircle F' // closedInputSheet F' z.1 z.2 = d} +
        Nat.card {k : LinkComponent (F.link i) //
          closedGraftSheetF graft (closedInputSheet F i k) = d} =
      (∑ b ∈ Finset.univ.filter (fun b => closedGraftSheetF graft b = d),
        Nat.card {z : ClosedInputCircle F // closedInputSheet F z.1 z.2 = b}) +
      (∑ g ∈ Finset.univ.filter (fun g => closedGraftSheetG graft hG g = d),
        Nat.card {z : InputCircle G // inputSheet G z.1 z.2 = g}) := by
    rw [card_closedInputF'_split graft hG d,
      card_fiber_comp_closed (fun z : ClosedInputCircleNe F i => closedInputSheet F z.1.val z.2)
        (closedGraftSheetF graft) d,
      card_fiber_comp_closed (fun z : InputCircle G => inputSheet G z.1 z.2)
        (closedGraftSheetG graft hG) d,
      card_fiber_comp_closed (closedInputSheet F i) (closedGraftSheetF graft) d]
    have hF : ∑ b ∈ Finset.univ.filter (fun b => closedGraftSheetF graft b = d),
        Nat.card {z : ClosedInputCircle F // closedInputSheet F z.1 z.2 = b} =
        (∑ b ∈ Finset.univ.filter (fun b => closedGraftSheetF graft b = d),
          Nat.card {k : LinkComponent (F.link i) // closedInputSheet F i k = b}) +
        (∑ b ∈ Finset.univ.filter (fun b => closedGraftSheetF graft b = d),
          Nat.card {z : ClosedInputCircleNe F i // closedInputSheet F z.1.val z.2 = b}) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => card_closedInputF_split b
    rw [hF]
    omega
  have hSeam :
      Nat.card {k : LinkComponent (F.link i) //
        closedGraftSheetF graft (closedInputSheet F i k) = d} =
      ∑ g ∈ Finset.univ.filter (fun g => closedGraftSheetG graft hG g = d),
        Nat.card {k : LinkComponent (F.link i) // (endRadius G).outputSheet k = g} := by
    have heq :
        {k : LinkComponent (F.link i) //
            closedGraftSheetF graft (closedInputSheet F i k) = d} ≃
          {k : LinkComponent (F.link i) //
            closedGraftSheetG graft hG ((endRadius G).outputSheet k) = d} :=
      Equiv.subtypeEquivRight fun k => by
        rw [closedGraftSheetF_inputSheet_eq_closedGraftSheetG_outputSheet graft hG k]
    rw [Nat.card_congr heq]
    exact card_fiber_comp_closed (endRadius G).outputSheet (closedGraftSheetG graft hG) d
  have hInZ := congrArg (Nat.cast (R := ℤ)) hIn
  have hSeamZ := congrArg (Nat.cast (R := ℤ)) hSeam
  have hEuler := closedSheetEuler_graft_component graft hG d
  simp only [Nat.cast_add, Nat.cast_sum] at hInZ hSeamZ
  unfold closedExponentNumerator exponentNumerator
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

open Classical in
private theorem closedExponent_graft_component (graft : F.IsSubstAlong i G F' a)
    (hG : G.IsInUnitBall) (d : ClosedSheet F') :
    letI := Fintype.ofFinite (ClosedSheet F)
    letI := Fintype.ofFinite (Sheet G)
    closedExponent F' d =
      (∑ b ∈ Finset.univ.filter (fun b => closedGraftSheetF graft b = d), closedExponent F b) +
      (∑ g ∈ Finset.univ.filter (fun g => closedGraftSheetG graft hG g = d),
        exponent G (endRadius G).outputSheet g) := by
  let := Fintype.ofFinite (ClosedSheet F)
  let := Fintype.ofFinite (Sheet G)
  have hG_even : HasEvenExponents G := fun g =>
    even_exponentNumerator_of_surfaceCapping G g
      (fun N _ _ _ _ _ _ _ oN => External.DiffTop.exists_cappedSurface N oN)
  have hF_even : ∀ b : ClosedSheet F, Even (closedExponentNumerator F b) :=
    even_closedExponentNumerator F
  simp only [closedExponent, exponent_eq_numerator_div_two]
  rw [closedExponentNumerator_graft_component graft hG d]
  have hEF := even_sum_closed (Finset.univ.filter (fun b => closedGraftSheetF graft b = d))
    (closedExponentNumerator F) (fun b _ => hF_even b)
  have hEG := even_sum_closed (Finset.univ.filter (fun g => closedGraftSheetG graft hG g = d))
    (exponentNumerator G (endRadius G).outputSheet) (fun g _ => hG_even g)
  rw [← sum_ediv_two_of_even_closed _ _ (fun b _ => hF_even b),
    ← sum_ediv_two_of_even_closed _ _ (fun g _ => hG_even g)]
  obtain ⟨m, hm⟩ := hEF
  obtain ⟨n, hn⟩ := hEG
  omega

open Classical in
private theorem closedWeight_graft (graft : F.IsSubstAlong i G F' a) (hG : G.IsInUnitBall)
    (sD : ClosedSheet F' → Bool) :
    closedWeight F (sD ∘ closedGraftSheetF graft) *
        weight G (endRadius G).outputSheet (sD ∘ closedGraftSheetG graft hG) =
      closedWeight F' sD := by
  let := Fintype.ofFinite (ClosedSheet F)
  let := Fintype.ofFinite (Sheet G)
  let := Fintype.ofFinite (ClosedSheet F')
  unfold closedWeight weight
  have hprodF :
      ∏ b : ClosedSheet F,
        (if (sD ∘ closedGraftSheetF graft) b then (-2 : ℚ) else 2) ^ closedExponent F b =
      ∏ d : ClosedSheet F',
        (if sD d then (-2 : ℚ) else 2) ^
          (∑ b ∈ Finset.univ.filter (fun b => closedGraftSheetF graft b = d),
            closedExponent F b) := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := closedGraftSheetF graft)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun d _ => ?_
    have hbase : (if sD d then (-2 : ℚ) else 2) ≠ 0 := by cases sD d <;> norm_num
    rw [← prod_zpow_of_ne_zero_closed _ hbase]
    refine Finset.prod_congr rfl fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp [hb]
  have hprodG :
      ∏ g : Sheet G,
        (if (sD ∘ closedGraftSheetG graft hG) g then (-2 : ℚ) else 2) ^
          exponent G (endRadius G).outputSheet g =
      ∏ d : ClosedSheet F',
        (if sD d then (-2 : ℚ) else 2) ^
          (∑ g ∈ Finset.univ.filter (fun g => closedGraftSheetG graft hG g = d),
            exponent G (endRadius G).outputSheet g) := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := closedGraftSheetG graft hG)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun d _ => ?_
    have hbase : (if sD d then (-2 : ℚ) else 2) ≠ 0 := by cases sD d <;> norm_num
    rw [← prod_zpow_of_ne_zero_closed _ hbase]
    refine Finset.prod_congr rfl fun g hg => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp [hg]
  rw [hprodF, hprodG, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => ?_
  have hbase : (if sD d then (-2 : ℚ) else 2) ≠ 0 := by cases sD d <;> norm_num
  rw [← zpow_add₀ hbase, ← closedExponent_graft_component graft hG d]

private def closedLinkCastInl (graft : F.IsSubstAlong i G F' a) (j : {j : Fin F.n // j ≠ i}) :
    LinkComponent (F.link j.val) ≃ LinkComponent (F'.link (a.symm (.inl j))) :=
  linkComponentCast (congrArg Sigma.fst (graft.1 j).1.symm)

private def closedLinkCastInr (graft : F.IsSubstAlong i G F' a) (k : Fin G.n) :
    LinkComponent (G.link k) ≃ LinkComponent (F'.link (a.symm (.inr k))) :=
  linkComponentCast (congrArg Sigma.fst (graft.2.1 k).1.symm)

omit [T2Space W] [CompactSpace W] in
private theorem closedLabelProduct_graft (graft : F.IsSubstAlong i G F' a) (hG : G.IsInUnitBall)
    (sD : ClosedSheet F' → Bool) :
    (∏ m : Fin F'.n, F'.label m (sD ∘ closedInputSheet F' m)) =
      (∏ j : {j : Fin F.n // j ≠ i},
          F.label j.val ((sD ∘ closedGraftSheetF graft) ∘ closedInputSheet F j.val)) *
      (∏ k : Fin G.n, G.label k ((sD ∘ closedGraftSheetG graft hG) ∘ inputSheet G k)) := by
  rw [← a.symm.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hcomp :
        (sD ∘ closedGraftSheetF graft) ∘ closedInputSheet F j.val =
          (sD ∘ closedInputSheet F' (a.symm (.inl j))) ∘ closedLinkCastInl graft j :=
      funext fun k => congrArg sD (closedGraft_inputSheet_inl graft j k).symm
    rw [hcomp]
    exact (closedTag_apply_eq (graft.1 j).1.symm _).symm
  · refine Finset.prod_congr rfl fun k _ => ?_
    have hcomp :
        (sD ∘ closedGraftSheetG graft hG) ∘ inputSheet G k =
          (sD ∘ closedInputSheet F' (a.symm (.inr k))) ∘ closedLinkCastInr graft k :=
      funext fun m => congrArg sD (closedGraft_inputSheet_inr graft hG k m).symm
    rw [hcomp]
    exact (closedTag_apply_eq (graft.2.1 k).1.symm _).symm

open Classical in
/-- **Multi-sheet, multi-circle ball substitution law for closed-manifold Lee
evaluation** (MWW Definition 5.3; Ren–Willis Proposition 2.8(5);
F l.1294–1306, 1351–1354). -/
theorem closedOperation_graft (graft : F.IsSubstAlong i G F' a) (hG : G.IsInUnitBall) :
    closedOperation F' F'.label =
      closedOperation F (Function.update F.label i (operation G G.label)) := by
  let := Fintype.ofFinite (ClosedSheet F)
  let := Fintype.ofFinite (Sheet G)
  let := Fintype.ofFinite (ClosedSheet F')
  rw [closedOperation_apply F', closedOperation_apply F]
  have hRHS :
      (∑ sF : ClosedSheet F → Bool,
        (∏ j : Fin F.n, Function.update F.label i (operation G G.label) j
          (sF ∘ closedInputSheet F j)) * closedWeight F sF) =
      ∑ p : (ClosedSheet F → Bool) × (Sheet G → Bool),
        if ∀ k : LinkComponent (F.link i),
            p.1 (closedInputSheet F i k) = p.2 ((endRadius G).outputSheet k) then
          ((∏ j : {j : Fin F.n // j ≠ i}, F.label j.val (p.1 ∘ closedInputSheet F j.val)) *
            (∏ k : Fin G.n, G.label k (p.2 ∘ inputSheet G k))) *
          (closedWeight F p.1 * weight G (endRadius G).outputSheet p.2)
        else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun sF _ => ?_
    have hprodF :
        (∏ j : Fin F.n, Function.update F.label i (operation G G.label) j
          (sF ∘ closedInputSheet F j)) =
          operation G G.label (sF ∘ closedInputSheet F i) *
            ∏ j : {j : Fin F.n // j ≠ i}, F.label j.val (sF ∘ closedInputSheet F j.val) := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Function.update_of_ne j.property]
    rw [hprodF, operation_apply G (endRadius G), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun sG _ => ?_
    have hcompat : sG ∘ (endRadius G).outputSheet = sF ∘ closedInputSheet F i ↔
        ∀ k : LinkComponent (F.link i),
          sF (closedInputSheet F i k) = sG ((endRadius G).outputSheet k) := by
      constructor
      · intro h k; exact (congrFun h k).symm
      · intro h; funext k; exact (h k).symm
    by_cases hc : ∀ k : LinkComponent (F.link i),
        sF (closedInputSheet F i k) = sG ((endRadius G).outputSheet k)
    · have hceq : sG ∘ (endRadius G).outputSheet = sF ∘ closedInputSheet F i := hcompat.mpr hc
      rw [ite_eq_left hc, ite_eq_left hceq]
      ring
    · have hceq : sG ∘ (endRadius G).outputSheet ≠ sF ∘ closedInputSheet F i := fun h =>
        hc (hcompat.mp h)
      rw [ite_eq_right hc, ite_eq_right hceq]
      ring
  rw [hRHS]
  let P : (ClosedSheet F → Bool) × (Sheet G → Bool) → Prop := fun p =>
    ∀ k : LinkComponent (F.link i),
      p.1 (closedInputSheet F i k) = p.2 ((endRadius G).outputSheet k)
  have hsub :
      (∑ p : (ClosedSheet F → Bool) × (Sheet G → Bool),
        if P p then
          ((∏ j : {j : Fin F.n // j ≠ i}, F.label j.val (p.1 ∘ closedInputSheet F j.val)) *
            (∏ k : Fin G.n, G.label k (p.2 ∘ inputSheet G k))) *
          (closedWeight F p.1 * weight G (endRadius G).outputSheet p.2)
        else 0) =
      ∑ p : {p : (ClosedSheet F → Bool) × (Sheet G → Bool) // P p},
        ((∏ j : {j : Fin F.n // j ≠ i}, F.label j.val (p.val.1 ∘ closedInputSheet F j.val)) *
          (∏ k : Fin G.n, G.label k (p.val.2 ∘ inputSheet G k))) *
        (closedWeight F p.val.1 * weight G (endRadius G).outputSheet p.val.2) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp) _
  rw [hsub]
  refine Fintype.sum_equiv (closedGraftOrientations graft hG) _ _ fun sD => ?_
  change (∏ m : Fin F'.n, F'.label m (sD ∘ closedInputSheet F' m)) * closedWeight F' sD =
    ((∏ j : {j : Fin F.n // j ≠ i},
        F.label j.val ((sD ∘ closedGraftSheetF graft) ∘ closedInputSheet F j.val)) *
      (∏ k : Fin G.n, G.label k ((sD ∘ closedGraftSheetG graft hG) ∘ inputSheet G k))) *
    (closedWeight F (sD ∘ closedGraftSheetF graft) *
      weight G (endRadius G).outputSheet (sD ∘ closedGraftSheetG graft hG))
  rw [closedLabelProduct_graft graft hG sD, closedWeight_graft graft hG sD]

/-- Ball substitution for `evaluateClosed` along any index bijection `e`, given
`hG : G.IsInUnitBall`, `h : F.IsSubstAlong i G F' e`, and `hv : evaluate G = F.label i`
(using intrinsic surface capping for sheet-exponent parity; MWW Definition 5.3;
F l.1294–1306, 1351–1354). -/
theorem evaluateClosed_substAlong (F : Filling Label W o c) (i : Fin F.n)
    (G : BallFilling Label (F.link i)) (F' : Filling Label W o c)
    {e : Fin F'.n ≃ {j : Fin F.n // j ≠ i} ⊕ Fin G.n}
    (hG : G.IsInUnitBall) (h : F.IsSubstAlong i G F' e) (hv : evaluate G = F.label i) :
    evaluateClosed F = evaluateClosed F' := by
  have hgraft := closedOperation_graft h hG
  change closedOperation F F.label = closedOperation F' F'.label
  rw [hgraft]
  change closedOperation F F.label = closedOperation F (Function.update F.label i (evaluate G))
  rw [hv, Function.update_eq_self]

/-- **Signed ball substitution for closed-manifold Lee evaluation**
(MWW Definition 5.3; F l.207–210, 1294–1306, 1351–1354). -/
theorem evaluateClosed_signedSubst (F : Filling Label W o c) (i : Fin F.n)
    (G : BallFilling Label (F.link i)) (F' : Filling Label W o c) {ε : ℤˣ}
    (hG : G.IsInUnitBall) (h : F.SignedSubst grade i G F' ε) (hv : evaluate G = F.label i) :
    evaluateClosed F = ((ε : ℤ) : ℚ) • evaluateClosed F' := by
  cases h with
  | ordered hord =>
    obtain ⟨e, _, hs⟩ := hord
    simpa using evaluateClosed_substAlong F i G F' hG hs hv
  | homogeneous hs outer inner ho hi =>
    have heq : evaluateClosed F = evaluateClosed F' :=
      evaluateClosed_substAlong F i G F' hG hs hv
    by_cases hall : (∀ j, outer j = 0) ∧ (∀ k, inner k = 0)
    · rw [signOfPositions_eq_one_of_even (fun x => by
        cases x with
        | inl j => simp [hall.1 j.val]
        | inr k => simp [hall.2 k])]
      simpa using heq
    · have hF0 : evaluateClosed F = 0 := by
        rw [not_and_or] at hall
        rcases hall with houter | hinner
        · push Not at houter
          obtain ⟨j, hj⟩ := houter
          have hmem := ho j
          rw [grade, ite_eq_right hj, Submodule.mem_bot] at hmem
          exact evaluateClosed_eq_zero_of_label_eq_zero F hmem
        · push Not at hinner
          obtain ⟨k, hk⟩ := hinner
          have hmem := hi k
          rw [grade, ite_eq_right hk, Submodule.mem_bot] at hmem
          have hG0 : evaluate G = 0 := evaluate_eq_zero_of_label_eq_zero G hmem
          exact evaluateClosed_eq_zero_of_label_eq_zero F (hv.symm.trans hG0)
      have hF'0 : evaluateClosed F' = 0 := heq.symm.trans hF0
      rw [hF0, hF'0, smul_zero]

end ClosedGraftAlgebra

end ClosedBallSubstitution

end ExoticS4.Movie.LeeFilling

namespace ExoticS4

open Movie.LeeFilling
open scoped Manifold ContDiff Topology

section ClosedSkeinEvaluation

variable (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W)

/-- **Closed-manifold Lee skein evaluation:** the intrinsic Lee orientation-sum
evaluation descends through all skein relations of `Skein leeLasagnaAlgebra W o c`
for every compact oriented smooth four-manifold `(W, o)`
(MWW Definition 5.3; Ren–Willis Proposition 2.8; F l.199–210, 1294–1306). -/
def leeSkeinEval : Skein leeLasagnaAlgebra W o c →ₗ[ℚ] ℚ :=
  Skein.lift evaluateClosed
    (fun F F' _ h => evaluateClosed_signedIsotopy F F' h)
    (fun F i G F' _ hG h hv => evaluateClosed_signedSubst F i G F' hG h hv)
    (fun F i u v => evaluateClosed_update_add F i u v)
    (fun F i a v => evaluateClosed_update_smul F i a v)

@[simp] theorem leeSkeinEval_mk (F : Filling leeLasagnaAlgebra.H W o c) :
    leeSkeinEval W o c (Skein.mk F) = evaluateClosed F :=
  Skein.lift_mk (A := leeLasagnaAlgebra) _ _ _ _ _ F

theorem leeSkeinEval_empty
    (hc : ∀ᶠ x in Filter.cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier) :
    leeSkeinEval W o c (Skein.mk (Filling.empty leeLasagnaAlgebra.H o c hc)) = 1 :=
  (leeSkeinEval_mk W o c _).trans (evaluateClosed_empty hc)

/-- The class of the empty filling is nonzero in the Lee skein lasagna module
of every compact oriented smooth four-manifold (MWW Definition 5.3; X l.62–64). -/
theorem leeSkein_empty_ne_zero
    (hc : ∀ᶠ x in Filter.cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier) :
    Skein.mk (A := leeLasagnaAlgebra) (Filling.empty leeLasagnaAlgebra.H o c hc) ≠ 0 := by
  intro h
  have h1 : (1 : ℚ) = 0 := by
    calc (1 : ℚ) = leeSkeinEval W o c (Skein.mk (Filling.empty leeLasagnaAlgebra.H o c hc)) :=
          (leeSkeinEval_empty W o c hc).symm
      _ = leeSkeinEval W o c 0 := congrArg (leeSkeinEval W o c) h
      _ = 0 := map_zero _
  exact one_ne_zero h1

/-- The Lee skein lasagna module of every compact oriented smooth four-manifold
is nontrivial. -/
theorem leeSkein_nontrivial : Nontrivial (Skein leeLasagnaAlgebra W o c) := by
  have hc : ∀ᶠ x in Filter.cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier := by simp
  exact ⟨⟨Skein.mk (Filling.empty leeLasagnaAlgebra.H o c hc), 0, leeSkein_empty_ne_zero W o c hc⟩⟩

/-- Naturality of the closed-manifold Lee skein evaluation under
orientation-preserving diffeomorphisms (MWW Definition 5.3; X l.62–64). -/
theorem leeSkeinEval_map
    {W' : Type} [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
    [ChartedSpace E4 W'] [IsManifold (𝓡 4) ∞ W']
    {o' : TauCeti.Manifold.Orientation (𝓡 4) W' (Fin 4)} {c' : SurfaceData W'}
    (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W')
    (hφ : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o' φ x)
    (hc : c'.IsMapOf φ.toEquiv c) (x : Skein leeLasagnaAlgebra W o c) :
    leeSkeinEval W' o' c' (Skein.map φ hφ hc x) = leeSkeinEval W o c x := by
  have hlin : (leeSkeinEval W' o' c').comp (Skein.map φ hφ hc) = leeSkeinEval W o c := by
    apply Skein.hom_ext
    intro F
    simp only [LinearMap.comp_apply, Skein.map_mk, leeSkeinEval_mk]
    exact evaluateClosed_map F φ hφ hc
  exact congrArg (fun f => f x) hlin

end ClosedSkeinEvaluation

section ClosedSmooth4Corollaries

/-- The intrinsic closed-manifold Lee evaluation on `leeLasagnaTheory.S X o` for
any closed oriented smooth four-manifold `X` (MWW Definition 5.3). -/
def leeLasagnaClosedEval (X : ClosedSmooth4) (o : X.Orientation) :
    leeLasagnaTheory.S X o →ₗ[ℚ] ℚ :=
  leeSkeinEval X o (SurfaceData.empty X)

@[simp] theorem leeLasagnaClosedEval_cls (X : ClosedSmooth4) (o : X.Orientation)
    (F : Filling leeLasagnaAlgebra.H X o (SurfaceData.empty X)) :
    leeLasagnaClosedEval X o (leeLasagnaTheory.cls F) = evaluateClosed F :=
  leeSkeinEval_mk X o (SurfaceData.empty X) F

theorem leeLasagnaClosedEval_empty (X : ClosedSmooth4) (o : X.Orientation) :
    leeLasagnaClosedEval X o
      (leeLasagnaTheory.cls
        (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty X) (by simp))) = 1 :=
  leeSkeinEval_empty X o (SurfaceData.empty X) (by simp)

/-- The empty-filling class is nonzero in `leeLasagnaTheory.S X o` for every
closed oriented smooth four-manifold `X`. -/
theorem leeLasagna_closed_empty_ne_zero (X : ClosedSmooth4) (o : X.Orientation) :
    leeLasagnaTheory.cls
      (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty X) (by simp)) ≠ 0 :=
  leeSkein_empty_ne_zero X o (SurfaceData.empty X) (by simp)

/-- `leeLasagnaTheory.S X o` is nontrivial for every closed oriented smooth
four-manifold `X`. -/
theorem leeLasagna_closed_nontrivial (X : ClosedSmooth4) (o : X.Orientation) :
    Nontrivial (leeLasagnaTheory.S X o) :=
  leeSkein_nontrivial X o (SurfaceData.empty X)

/-- Every closed oriented smooth four-manifold has Lee skein lasagna module of
rank at least `1` over `ℚ`. -/
theorem leeLasagna_closed_one_le_rank (X : ClosedSmooth4) (o : X.Orientation) :
    1 ≤ Module.rank ℚ (leeLasagnaTheory.S X o) := by
  have hne := leeLasagna_closed_empty_ne_zero X o
  have hli : LinearIndependent ℚ
      (fun _ : Unit =>
        leeLasagnaTheory.cls
          (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty X) (by simp))) :=
    linearIndependent_unique_iff.mpr hne
  simpa using hli.cardinal_le_rank

end ClosedSmooth4Corollaries

section SphereExact

/-- **Nontriviality of `S₀(S⁴)` for Lee homology:** `leeLasagnaTheory.S standardS4 o`
is nontrivial (X l.62–64). -/
theorem leeLasagna_sphere_ne_zero (o : standardS4.Orientation) :
    Nontrivial (leeLasagnaTheory.S standardS4 o) :=
  leeLasagna_closed_nontrivial standardS4 o

/-- The empty-filling class in `leeLasagnaTheory.S standardS4 o` is nonzero
(X l.62–64). -/
theorem leeLasagna_sphere_empty_ne_zero (o : standardS4.Orientation) :
    leeLasagnaTheory.cls
      (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty standardS4) (by simp)) ≠ 0 :=
  leeLasagna_closed_empty_ne_zero standardS4 o

/-- **Exact evaluation isomorphism `S₀(S⁴; c) ≃ₗ[ℚ] ℚ`:** for any orientation `o`
and any boundary condition `c` on `S⁴`, the closed-manifold Lee evaluation is a
`ℚ`-linear equivalence with inverse `a ↦ a • [∅]` (MWW Definition 5.3; X l.62–64). -/
def leeLasagnaSphereEquivOfSurfaceData
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) (c : SurfaceData S4) :
    Skein leeLasagnaAlgebra S4 o c ≃ₗ[ℚ] ℚ := by
  have hc : ∀ᶠ x in Filter.cocompact S4, (0 : E2) = c.f x ∧ x ∉ c.carrier := by simp
  refine LinearEquiv.ofLinearMap (leeSkeinEval S4 o c)
    (LinearMap.toSpanSingleton ℚ (Skein leeLasagnaAlgebra S4 o c)
      (Skein.mk (Filling.empty leeLasagnaAlgebra.H o c hc))) ?_ ?_
  · apply LinearMap.ext
    intro a
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.toSpanSingleton_apply,
      map_smul, leeSkeinEval_empty, smul_eq_mul, mul_one]
  · apply Skein.hom_ext
    intro F
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.toSpanSingleton_apply]
    obtain ⟨p, hp, hpB⟩ := F.exists_notMem
    have hKc : IsCompact (F.surface.carrier ∪ ⋃ i, F.chart i '' Metric.closedBall (0 : E4) 1) :=
      F.isFramedSurface.isClosed.isCompact.union (isCompact_iUnion fun i =>
        (isCompact_closedBall 0 1).image_of_continuousOn (F.isBallChart i).continuousOn)
    obtain ⟨β, hβ, hKβ⟩ := exists_isBallChart_sphere o hKc (p := p) (by
      rintro (h | h)
      · exact hp h
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
        exact hpB i hi)
    obtain ⟨a, ha⟩ := Skein.exists_mk_eq_smul_mk_empty (A := leeLasagnaAlgebra)
      leeLasagnaTheory.span_empty hc F hβ (by norm_num : (1 / 2 : ℝ) < 1)
      (Set.subset_union_left.trans hKβ)
      (fun i => ((Set.subset_iUnion _ i).trans Set.subset_union_right).trans hKβ)
    have heval : leeSkeinEval S4 o c (Skein.mk F) = a := by
      rw [ha, map_smul, leeSkeinEval_empty, smul_eq_mul, mul_one]
    rw [heval, ← ha]

/-- **Exact isomorphism `S₀(S⁴) ≃ₗ[ℚ] ℚ` for `leeLasagnaTheory`**
(MWW Definition 5.3; X l.62–64). -/
def leeLasagnaSphereEquiv (o : standardS4.Orientation) :
    leeLasagnaTheory.S standardS4 o ≃ₗ[ℚ] ℚ :=
  leeLasagnaSphereEquivOfSurfaceData o (SurfaceData.empty standardS4)

@[simp] theorem leeLasagnaSphereEquiv_cls (o : standardS4.Orientation)
    (F : Filling leeLasagnaAlgebra.H standardS4 o (SurfaceData.empty standardS4)) :
    leeLasagnaSphereEquiv o (leeLasagnaTheory.cls F) = evaluateClosed F :=
  leeSkeinEval_mk standardS4 o (SurfaceData.empty standardS4) F

theorem leeLasagnaSphereEquiv_empty (o : standardS4.Orientation) :
    leeLasagnaSphereEquiv o
      (leeLasagnaTheory.cls
        (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty standardS4) (by simp))) = 1 :=
  leeSkeinEval_empty standardS4 o (SurfaceData.empty standardS4) (by simp)

@[simp] theorem leeLasagnaSphereEquiv_symm_apply (o : standardS4.Orientation) (a : ℚ) :
    (leeLasagnaSphereEquiv o).symm a =
      a • leeLasagnaTheory.cls
        (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty standardS4) (by simp)) :=
  rfl

/-- **Exact dimension `finrank ℚ (S₀(S⁴)) = 1` for `leeLasagnaTheory`**
(MWW Definition 5.3; X l.62–64). -/
theorem leeLasagna_sphere_finrank_eq_one (o : standardS4.Orientation) :
    Module.finrank ℚ (leeLasagnaTheory.S standardS4 o) = 1 := by
  rw [(leeLasagnaSphereEquiv o).finrank_eq, Module.finrank_self]

/-- **Exact rank `rank ℚ (S₀(S⁴)) = 1` for `leeLasagnaTheory`**
(MWW Definition 5.3; X l.62–64). -/
theorem leeLasagna_sphere_rank_eq_one (o : standardS4.Orientation) :
    Module.rank ℚ (leeLasagnaTheory.S standardS4 o) = 1 := by
  rw [(leeLasagnaSphereEquiv o).rank_eq, Module.rank_self]

end SphereExact

section BallCorollaries

/-- **Exact four-ball isomorphism `S₀(B⁴; ℓ) ≃ₗ[ℚ] Label ℓ`** for the Lee
lasagna algebra (MWW Example 5.4, sweeparound.tex l.1791–1804). -/
def leeLasagnaBallEquiv (ℓ : FramedLink) :
    Skein leeLasagnaAlgebra E4 stdOrientation ℓ.toSurfaceData ≃ₗ[ℚ] Label ℓ :=
  Skein.ballEquiv leeLasagnaAlgebra ℓ

@[simp] theorem leeLasagnaBallEquiv_mk {ℓ : FramedLink} (G : BallFilling leeLasagnaAlgebra.H ℓ) :
    leeLasagnaBallEquiv ℓ (Skein.mk G) = evaluate G :=
  Skein.ballEquiv_mk (A := leeLasagnaAlgebra) G

/-- **Exact four-ball empty-link isomorphism `S₀(B⁴; ∅) ≃ₗ[ℚ] ℚ`** for the Lee
lasagna algebra (MWW Example 5.4; Ren–Willis Proposition 2.8(1)). -/
def leeLasagnaBallEmptyEquiv :
    Skein leeLasagnaAlgebra E4 stdOrientation FramedLink.empty.toSurfaceData ≃ₗ[ℚ] ℚ :=
  (leeLasagnaBallEquiv FramedLink.empty).trans
    { toFun := fun v => v (fun _ => false)
      invFun := fun a _ => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        have hempty : IsEmpty (LinkComponent FramedLink.empty) :=
          ConnectedComponents.isEmpty_iff_isEmpty.mpr ⟨fun z => z.property.1⟩
        funext s
        apply congrArg v
        funext k
        exact hempty.elim k
      right_inv := fun _ => rfl }

@[simp] theorem leeLasagnaBallEmptyEquiv_emptyBall :
    leeLasagnaBallEmptyEquiv (Skein.mk (Filling.emptyBall leeLasagnaAlgebra.H)) = 1 := by
  simp only [leeLasagnaBallEmptyEquiv, LinearEquiv.trans_apply, leeLasagnaBallEquiv_mk]
  change evaluate (Filling.emptyBall Label) (fun _ => false) = 1
  rw [evaluate_emptyBall]
  rfl

/-- `S₀(B⁴; ∅)` has dimension `1` over `ℚ` for the Lee lasagna algebra
(MWW Example 5.4). -/
theorem leeLasagna_ball_finrank_empty :
    Module.finrank ℚ
      (Skein leeLasagnaAlgebra E4 stdOrientation FramedLink.empty.toSurfaceData) = 1 := by
  rw [leeLasagnaBallEmptyEquiv.finrank_eq, Module.finrank_self]

end BallCorollaries

end ExoticS4
