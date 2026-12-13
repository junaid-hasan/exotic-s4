module

public import ExoticS4.Paper.Manifold.SeamSevenCable
public import ExoticS4.Paper.Manifold.BarSelfTransport
public import TauCeti.Analysis.Convex.SimplyConnected
import all Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# The filled cable seam and its interval product

X l.619–623 makes bar 67 the interval product of the filled cable seam. In the
coordinates of `SeamSevenCable`, the seam is the slice `‖β‖ = 1`. Radial
normalization preserves the weighted orbit coordinate `α²β`, including at the
exceptional core. The interval gluing uses two supplied tapered collars. The
untapered C chart provides the coordinates of the section.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

/-- The orbit coordinate at unit radius. -/
def sectionOrbit (p : ℂ × Circle) : ℂ := p.1 ^ 2 * (p.2 : ℂ)

theorem continuous_sectionOrbit : Continuous sectionOrbit :=
  (continuous_fst.pow 2).mul (continuous_subtypeVal.comp continuous_snd)

/-- The geometric three-dimensional cable seam, with its ordinary hole removed
and its order-two fiber retained (X l.514–523, 619–623). -/
def Section : TopologicalSpace.Opens (ℂ × Circle) :=
  ⟨{p | ‖sectionOrbit p - 1‖ < 3 / 2 ∧ sectionOrbit p ≠ 2},
    (isOpen_lt (continuous_sectionOrbit.sub continuous_const).norm continuous_const).inter
      (isOpen_ne_fun continuous_sectionOrbit continuous_const)⟩

/-- The positive normal radius of the chart from the filled C collar. -/
noncomputable abbrev Band := Ioo (1 / 2 : ℝ) 2

/-- The band equipped with its open-subset smooth structure. -/
noncomputable abbrev bandOpens : TopologicalSpace.Opens ℝ := ⟨Band, isOpen_Ioo⟩

noncomputable instance : ChartedSpace ℝ Band :=
  inferInstanceAs (ChartedSpace ℝ bandOpens)

private theorem radius_pos (r : Band) : 0 < (r : ℝ) :=
  lt_trans (by norm_num) r.property.1

private theorem cable_radius_pos (q : seamSevenCableBlock) : 0 < ‖(q : ℂ × ℂ).2‖ :=
  lt_trans (by norm_num) q.property.1

private noncomputable def chartSplit (q : seamSevenCableBlock) : ℂ × Circle :=
  ((Real.sqrt ‖(q : ℂ × ℂ).2‖ : ℂ) * (q : ℂ × ℂ).1,
    PantsShear.circlePhase (q : ℂ × ℂ).2 (norm_pos_iff.mp (cable_radius_pos q)))

private theorem sectionOrbit_chartSplit (q : seamSevenCableBlock) :
    sectionOrbit (chartSplit q) = seamSevenOrbitValue q := by
  simp only [sectionOrbit, chartSplit, seamSevenOrbitValue, PantsShear.circlePhase,
    PantsShear.phase, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (cable_radius_pos q).le]
  field_simp [Complex.ofReal_ne_zero.mpr (cable_radius_pos q).ne']

private noncomputable def coordinates (p : Section × Band) : ℂ × ℂ :=
  ((p.1 : ℂ × Circle).1 / (Real.sqrt (p.2 : ℝ) : ℂ), (p.2 : ℝ) * ((p.1 : ℂ × Circle).2 : ℂ))

private theorem coordinates_radius (p : Section × Band) : ‖(coordinates p).2‖ = p.2 := by
  simp [coordinates, Real.norm_of_nonneg (radius_pos p.2).le]

private theorem coordinates_orbit (p : Section × Band) :
    seamSevenOrbitValue (coordinates p) = sectionOrbit p.1 := by
  simp only [seamSevenOrbitValue, coordinates, sectionOrbit, div_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (radius_pos p.2).le]
  field_simp [Complex.ofReal_ne_zero.mpr (radius_pos p.2).ne']

/-- Normalize the filled C cable chart to its unit-radius slice and radial interval.
The homeomorphism leaves the orbit coordinate intact. -/
noncomputable def seamSevenProduct : seamSevenCableBlock ≃ₜ Section × Band where
  toFun q := (⟨chartSplit q, by
    exact ⟨by rw [sectionOrbit_chartSplit]; exact q.property.2.2.1,
      by rw [sectionOrbit_chartSplit]; exact q.property.2.2.2⟩⟩,
    ⟨‖(q : ℂ × ℂ).2‖, q.property.1, q.property.2.1⟩)
  invFun p := ⟨coordinates p, by
    change 1 / 2 < ‖(coordinates p).2‖ ∧ ‖(coordinates p).2‖ < 2 ∧
      ‖seamSevenOrbitValue (coordinates p) - 1‖ < 3 / 2 ∧ seamSevenOrbitValue (coordinates p) ≠ 2
    rw [coordinates_radius, coordinates_orbit]
    exact ⟨p.2.property.1, p.2.property.2, p.1.property.1, p.1.property.2⟩⟩
  left_inv := by
    intro q
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (cable_radius_pos q)).ne')
    · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (cable_radius_pos q).ne')
  right_inv := by
    intro p
    have hr := coordinates_radius p
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · change (Real.sqrt ‖(coordinates p).2‖ : ℂ) *
          ((p.1 : ℂ × Circle).1 / (Real.sqrt (p.2 : ℝ) : ℂ)) = (p.1 : ℂ × Circle).1
        rw [hr]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr (radius_pos p.2)).ne')
      · apply Circle.ext
        change (p.2 : ℂ) * ((p.1 : ℂ × Circle).2 : ℂ) / (‖(coordinates p).2‖ : ℂ) =
          ((p.1 : ℂ × Circle).2 : ℂ)
        rw [hr]
        exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (radius_pos p.2).ne')
    · exact Subtype.ext hr
  continuous_toFun := by
    have hw : Continuous (fun q : seamSevenCableBlock ↦ (q : ℂ × ℂ).2) :=
      continuous_snd.comp continuous_subtypeVal
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      refine ((Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp hw.norm)).mul
        (continuous_fst.comp continuous_subtypeVal)).prodMk ?_
      exact (PantsShear.contDiffOn_phase.continuousOn.comp_continuous hw
        (fun q ↦ norm_pos_iff.mp (cable_radius_pos q))).subtype_mk _
    · exact hw.norm.subtype_mk _
  continuous_invFun := by
    have hr : Continuous (fun p : Section × Band ↦ (p.2 : ℝ)) :=
      continuous_subtypeVal.comp continuous_snd
    have hq : Continuous (fun p : Section × Band ↦ (p.1 : ℂ × Circle)) :=
      continuous_subtypeVal.comp continuous_fst
    apply Continuous.subtype_mk
    refine ((continuous_fst.comp hq).div
      (Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp hr)) (fun p ↦ ?_)).prodMk
      ((Complex.ofRealCLM.continuous.comp hr).mul
        (continuous_subtypeVal.comp (continuous_snd.comp hq)))
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (radius_pos p.2)).ne'

/-- The section obtained from the filled chart has the same orbit value. In particular,
normalization does not remove or displace the special orbit at `α = 0` (X l.514–523). -/
theorem seamSevenProduct_orbit (q : seamSevenCableBlock) :
    sectionOrbit (seamSevenProduct q).1 = seamSevenOrbitValue q :=
  sectionOrbit_chartSplit q

/-- Coordinates for the actual filled C attaching region in `OSpace`. -/
noncomputable def rightCollar : Section × Band → OSpace :=
  fun p ↦ seamSevenCableChart.symm (seamSevenProduct.symm p : ℂ × ℂ)

theorem isOpenEmbedding_rightCollar : IsOpenEmbedding rightCollar := by
  let j := seamSevenCableChart.symm
  let v := (Homeomorph.setCongr seamSevenCableChart_target.symm).trans j.toHomeomorphSourceTarget
  have hv : IsOpenEmbedding (fun q : seamSevenCableBlock ↦ j (q : ℂ × ℂ)) :=
    j.open_target.isOpenEmbedding_subtypeVal.comp v.isOpenEmbedding
  exact hv.comp seamSevenProduct.symm.isOpenEmbedding

private theorem exceptionalAxis_mem (u : Circle) : (0, u) ∈ Section := by
  change ‖sectionOrbit (0, u) - 1‖ < 3 / 2 ∧ sectionOrbit (0, u) ≠ 2
  norm_num [sectionOrbit]

/-- The exceptional circle in the unit-radius C section (X l.514–523, 786–787). -/
def exceptionalAxis : C(Circle, Section) :=
  ⟨fun u ↦ ⟨(0, u), exceptionalAxis_mem u⟩,
    (continuous_const.prodMk continuous_id).subtype_mk exceptionalAxis_mem⟩

/-- The normalized C collar preserves the exceptional circle and its annular
phase (X l.514–523, 786–787). -/
theorem rightCollar_exceptionalAxis (u : Circle) (r : Band) :
    let q : fillBlock := ⟨(0, (r.val : ℂ) * (u : ℂ)), by
      have hr : ‖(r.val : ℂ) * (u : ℂ)‖ = r.val := by
        simp [Real.norm_of_nonneg (radius_pos r).le]
      exact ⟨by norm_num, hr.symm ▸ r.property⟩⟩
    rightCollar (exceptionalAxis u, r) = OpenGlue.inr fillGlue q := by
  intro q
  change seamSevenCableChart.symm (coordinates (exceptionalAxis u, r)) = _
  rw [show coordinates (exceptionalAxis u, r) = q.val by
    simp [coordinates, exceptionalAxis, q]]
  exact seamSevenCableChart_symm_axis q rfl

/-- The open interval of the cable bar. The two ends occupy the negative and
positive copies of the collar band. -/
abbrev Height := Ioo (-2 : ℝ) 2

/-- The interval product used for bar 67 (X l.619–623). -/
abbrev Cylinder := Section × Height

private def leftHeight (r : Band) : Height :=
  ⟨-(r : ℝ), by constructor <;> linarith [r.property.1, r.property.2]⟩

private def rightHeight (r : Band) : Height :=
  ⟨r, by exact ⟨by linarith [r.property.1], r.property.2⟩⟩

private theorem isOpenEmbedding_leftHeight : IsOpenEmbedding leftHeight :=
  (isOpen_Ioo.isOpenEmbedding_subtypeVal (s := (Ioo (-2 : ℝ) 2))).of_comp leftHeight
    ((Homeomorph.neg ℝ).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)

private theorem isOpenEmbedding_rightHeight : IsOpenEmbedding rightHeight :=
  (isOpen_Ioo.isOpenEmbedding_subtypeVal (s := (Ioo (-2 : ℝ) 2))).of_comp rightHeight
    isOpen_Ioo.isOpenEmbedding_subtypeVal

/-- The negative end of the filled seam collar inside the cable product. -/
def leftEnd : Section × Band → Cylinder := Prod.map id leftHeight

/-- The positive end of the filled seam collar inside the cable product. -/
def rightEnd : Section × Band → Cylinder := Prod.map id rightHeight

theorem isOpenEmbedding_leftEnd : IsOpenEmbedding leftEnd :=
  IsOpenEmbedding.id.prodMap isOpenEmbedding_leftHeight

theorem isOpenEmbedding_rightEnd : IsOpenEmbedding rightEnd :=
  IsOpenEmbedding.id.prodMap isOpenEmbedding_rightHeight

theorem disjoint_ends : Disjoint (range leftEnd) (range rightEnd) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, h⟩
  have he : (q.2 : ℝ) = -(p.2 : ℝ) := congrArg (fun x : Cylinder ↦ (x.2 : ℝ)) h
  linarith [radius_pos p.2, radius_pos q.2]

/-- The two open collars for the cable attachment. The left marking reads the
Table 2 matches into the coordinates of the filled C seam. The collars used
for the Hausdorff gluing also need suitable tapering (X l.619–623). -/
structure EndCollars where
  /-- The B-end seam collar with the transported product parameters. -/
  left : Section × Band → OSpace
  /-- The C-end seam collar with the product parameters. -/
  right : Section × Band → OSpace
  left_open : IsOpenEmbedding left
  right_open : IsOpenEmbedding right
  disjoint : Disjoint (range left) (range right)

instance : Nonempty Section :=
  ⟨⟨(0, 1), by
    change ‖sectionOrbit (0, 1) - 1‖ < 3 / 2 ∧ sectionOrbit (0, 1) ≠ 2
    norm_num [sectionOrbit]⟩⟩

instance : Nonempty Band := ⟨⟨1, by constructor <;> norm_num⟩⟩

private noncomputable def pair {X : Type*} [TopologicalSpace X] (f g : Section × Band → X)
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hd : Disjoint (range f) (range g)) :
    OpenPartialHomeomorph ((Section × Band) ⊕ (Section × Band)) X :=
  (hf.sumElim hg (Sum.elim_injective.mpr
    ⟨hf.injective, hg.injective, Set.disjoint_range_iff.mp hd⟩)).toOpenPartialHomeomorph
      (Sum.elim f g)

/-- Attach the same cable product simultaneously at its two supplied ends. -/
noncomputable def attachment (L : EndCollars) : OpenPartialHomeomorph OSpace Cylinder :=
  (pair L.left L.right L.left_open L.right_open L.disjoint).symm.trans
    (pair leftEnd rightEnd isOpenEmbedding_leftEnd isOpenEmbedding_rightEnd disjoint_ends)

/-- The topological open cable attachment with the chosen end charts. -/
abbrev Space (L : EndCollars) := OpenGlue (attachment L)

/-- The two supplied attaching collars parametrize exactly the source of the
cable attachment (X l.619–623). -/
noncomputable def endPairHomeomorph (L : EndCollars) :
    ((Section × Band) ⊕ (Section × Band)) ≃ₜ (attachment L).source := by
  let A := pair L.left L.right L.left_open L.right_open L.disjoint
  have h : (attachment L).source = A.target := by
    rw [attachment, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact inter_univ _
  exact ((Homeomorph.Set.univ _).symm.trans A.toHomeomorphSourceTarget).trans
    (Homeomorph.setCongr h.symm)

/-- On the seam-6 collar the attaching map is the negative end of the product. -/
theorem attachment_left (L : EndCollars) (p : Section × Band) :
    attachment L (L.left p) = leftEnd p := by
  let A := pair L.left L.right L.left_open L.right_open L.disjoint
  change (pair leftEnd rightEnd isOpenEmbedding_leftEnd isOpenEmbedding_rightEnd disjoint_ends)
    (A.symm (A (.inl p))) = leftEnd p
  rw [A.left_inv (show Sum.inl p ∈ A.source from trivial)]
  rfl

/-- On the filled seam-7 collar the attaching map is the positive end of the product. -/
theorem attachment_right (L : EndCollars) (p : Section × Band) :
    attachment L (L.right p) = rightEnd p := by
  let A := pair L.left L.right L.left_open L.right_open L.disjoint
  change (pair leftEnd rightEnd isOpenEmbedding_leftEnd isOpenEmbedding_rightEnd disjoint_ends)
    (A.symm (A (.inr p))) = rightEnd p
  rw [A.left_inv (show Sum.inr p ∈ A.source from trivial)]
  rfl

/-- The attachment graph consists of the joint parametrizations of the two collars. -/
theorem attachment_graph (L : EndCollars) :
    OpenGlue.graph (attachment L) =
      range (fun p ↦ (L.left p, leftEnd p)) ∪ range (fun p ↦ (L.right p, rightEnd p)) := by
  let A := pair L.left L.right L.left_open L.right_open L.disjoint
  let B := pair leftEnd rightEnd isOpenEmbedding_leftEnd isOpenEmbedding_rightEnd disjoint_ends
  have hsource : (attachment L).source = A.target := by
    rw [attachment, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact inter_univ _
  have htarget (p : (Section × Band) ⊕ (Section × Band)) : A p ∈ (attachment L).source :=
    hsource.symm ▸ A.map_source (mem_univ p)
  ext q
  constructor
  · rintro ⟨hx, hy⟩
    have hA := A.right_inv (hsource ▸ hx)
    change B (A.symm q.1) = q.2 at hy
    cases h : A.symm q.1 with
    | inl p => exact Or.inl ⟨p, Prod.ext (by rwa [h] at hA) (by rwa [h] at hy)⟩
    | inr p => exact Or.inr ⟨p, Prod.ext (by rwa [h] at hA) (by rwa [h] at hy)⟩
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨htarget (.inl p), attachment_left L p⟩
    · exact ⟨htarget (.inr p), attachment_right L p⟩

/-- The constant-height inclusion of the filled seam into the cylinder. -/
abbrev slice (r : Height) : C(Section, Cylinder) :=
  ⟨fun x ↦ (x, r), continuous_id.prodMk continuous_const⟩

private instance : SimplyConnectedSpace Height :=
  (convex_Ioo (-2 : ℝ) 2).isSimplyConnected ⟨0, by norm_num⟩

/-- Either end of the cylinder generates the whole bar group, even over the
filled exceptional fiber (X l.840–841). -/
theorem slice_surjective (p : Section) (r : Height) :
    Function.Surjective (PathGroup.map (slice r) p) := by
  intro g
  obtain ⟨γ, rfl⟩ := pathClass_surjective (slice r p) g
  refine ⟨pathClass (γ.map continuous_fst), ?_⟩
  rw [PathGroup.map_pathClass, pathClass_eq_iff]
  obtain ⟨h⟩ := SimplyConnectedSpace.paths_homotopic (Path.refl r) (γ.map continuous_snd)
  exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.refl _) h⟩

/-- Change height at a fixed point of the filled seam. -/
noncomputable def across (p : Section) (r s : Height) :
    Path (slice r p) (slice s p) :=
  (Path.refl p).prod (PathConnectedSpace.joined r s).somePath

/-- Every seam loop is carried unchanged through the product cylinder
(X l.786–792). This applies also to loops at the exceptional core. -/
theorem across_conjPath (p : Section) (r s : Height) (g : PathGroup Section p) :
    PathGroup.conjPath (across p r s) (PathGroup.map (slice s) p g) =
      PathGroup.map (slice r) p g := by
  obtain ⟨γ, rfl⟩ := pathClass_surjective p g
  rw [PathGroup.map_pathClass, PathGroup.map_pathClass]
  apply conjPath_eq_of_homotopic
  let η := (PathConnectedSpace.joined r s).somePath
  refine homotopic_of_square
    ⟨fun st ↦ (γ st.1, η st.2),
      (γ.continuous.comp continuous_fst).prodMk (η.continuous.comp continuous_snd)⟩
    _ _ _ _ ?_ ?_ ?_ ?_
  · intro t
    exact Prod.ext rfl η.source.symm
  · intro t
    exact Prod.ext γ.target.symm rfl
  · intro t
    exact Prod.ext γ.source.symm rfl
  · intro t
    exact Prod.ext rfl η.target.symm

/-- Inclusion of the product cylinder into the open cable attachment. -/
noncomputable def cylinderMap (L : EndCollars) : C(Cylinder, Space L) :=
  ⟨OpenGlue.inr (attachment L), OpenGlue.continuous_inr⟩

/-- Inclusion of the core into the open cable attachment. -/
noncomputable def coreMap (L : EndCollars) : C(OSpace, Space L) :=
  ⟨OpenGlue.inl (attachment L), OpenGlue.continuous_inl⟩

theorem core_left_eq_cylinder (L : EndCollars) (p : Section × Band) :
    coreMap L (L.left p) = cylinderMap L (leftEnd p) := by
  apply (OpenGlue.inl_eq_inr_iff (e := attachment L)).mpr
  refine ⟨?_, attachment_left L p⟩
  let A := pair L.left L.right L.left_open L.right_open L.disjoint
  exact ⟨A.map_source (show Sum.inl p ∈ A.source from trivial), trivial⟩

theorem core_right_eq_cylinder (L : EndCollars) (p : Section × Band) :
    coreMap L (L.right p) = cylinderMap L (rightEnd p) := by
  apply (OpenGlue.inl_eq_inr_iff (e := attachment L)).mpr
  refine ⟨?_, attachment_right L p⟩
  let A := pair L.left L.right L.left_open L.right_open L.disjoint
  exact ⟨A.map_source (show Sum.inr p ∈ A.source from trivial), trivial⟩

/-- The B attaching section at a fixed collar radius. -/
def leftCoreSlice (L : EndCollars) (r : Band) : C(Section, OSpace) :=
  ⟨fun p ↦ L.left (p, r), L.left_open.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The C attaching section at a fixed collar radius. -/
def rightCoreSlice (L : EndCollars) (r : Band) : C(Section, OSpace) :=
  ⟨fun p ↦ L.right (p, r), L.right_open.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Cross the product at a fixed seam point, with both endpoints read in the
core's attaching charts (X l.787–788). -/
noncomputable def coreAcross (L : EndCollars) (p : Section) (r : Band) :
    Path (coreMap L (leftCoreSlice L r p)) (coreMap L (rightCoreSlice L r p)) :=
  ((across p (leftHeight r) (rightHeight r)).map (cylinderMap L).continuous).cast
    (core_left_eq_cylinder L (p, r)) (core_right_eq_cylinder L (p, r))

/-- A turn in either actual core collar is transported through the bar to the
same turn in the other collar's common section parameters (X l.787–788). -/
theorem coreAcross_conjPath (L : EndCollars) (p : Section) (r : Band) (g : PathGroup Section p) :
    PathGroup.conjPath (coreAcross L p r)
      (PathGroup.map ((coreMap L).comp (rightCoreSlice L r)) p g) =
      PathGroup.map ((coreMap L).comp (leftCoreSlice L r)) p g := by
  obtain ⟨γ, rfl⟩ := pathClass_surjective p g
  rw [PathGroup.map_pathClass, PathGroup.map_pathClass]
  apply conjPath_eq_of_homotopic
  let η := (PathConnectedSpace.joined (leftHeight r) (rightHeight r)).somePath
  refine homotopic_of_square
    ⟨fun st ↦ cylinderMap L (γ st.1, η st.2), (cylinderMap L).continuous.comp
      ((γ.continuous.comp continuous_fst).prodMk (η.continuous.comp continuous_snd))⟩
    _ _ _ _ ?_ ?_ ?_ ?_
  · intro t
    exact (core_left_eq_cylinder L (γ t, r)).trans
      (congrArg (fun s ↦ cylinderMap L (γ t, s)) η.source.symm)
  · intro t
    exact congrArg (fun x ↦ cylinderMap L (x, η t)) γ.target.symm
  · intro t
    exact congrArg (fun x ↦ cylinderMap L (x, η t)) γ.source.symm
  · intro t
    exact (core_right_eq_cylinder L (γ t, r)).trans
      (congrArg (fun s ↦ cylinderMap L (γ t, s)) η.target.symm)

/-- The cylinder transports all loops across the attached cable product, expressed
in the common cable-section parameters of its end charts (X l.786–792). -/
theorem space_conjPath (L : EndCollars) (p : Section) (r : Band) (g : PathGroup Section p) :
    PathGroup.conjPath ((across p (leftHeight r) (rightHeight r)).map (cylinderMap L).continuous)
      (PathGroup.map ((cylinderMap L).comp (slice (rightHeight r))) p g) =
      PathGroup.map ((cylinderMap L).comp (slice (leftHeight r))) p g := by
  rw [PathGroup.map_comp, PathGroup.map_comp, MonoidHom.comp_apply, MonoidHom.comp_apply,
    ← PathGroup.map_conjPath, across_conjPath]

/-- The cable vertex group dies in any target in which the core group dies
(X l.840–843). The C-end collar already contains a slice generating the whole
cylinder group. -/
theorem cylinder_image_eq_one_of_core {G : Type*} [Group G] (L : EndCollars)
    (p : Section) (r : Band)
    (φ : PathGroup (Space L) (cylinderMap L (rightEnd (p, r))) →* G)
    (hcore : ∀ u : PathGroup OSpace (L.right (p, r)),
      φ (PathGroup.mapOfEq (coreMap L) (core_right_eq_cylinder L (p, r)) u) = 1)
    (g : PathGroup Cylinder (rightEnd (p, r))) :
    φ (PathGroup.map (cylinderMap L) (rightEnd (p, r)) g) = 1 := by
  obtain ⟨u, rfl⟩ := slice_surjective p (rightHeight r) g
  obtain ⟨γ, rfl⟩ := pathClass_surjective p u
  let f : C(Section, OSpace) := ⟨fun x ↦ L.right (x, r),
    L.right_open.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have h := hcore (pathClass (γ.map f.continuous))
  rw [PathGroup.mapOfEq_pathClass] at h
  rw [PathGroup.map_pathClass]
  change φ (PathGroup.map (cylinderMap L) (slice (rightHeight r) p)
    (pathClass (γ.map (slice (rightHeight r)).continuous))) = 1
  rw [PathGroup.map_pathClass]
  convert h using 2
  apply congrArg φ
  apply congrArg pathClass
  exact Path.ext (funext fun t ↦ (core_right_eq_cylinder L (γ t, r)).symm)

end ExoticS4.KnotBar.CableBar
