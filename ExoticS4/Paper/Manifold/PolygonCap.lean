/-
The actual product cap and its attachment along a marked exterior annulus.
-/
module

public import ExoticS4.Paper.Manifold.OpenGlueMap
public import ExoticS4.Paper.Manifold.PathSquare
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Topology.Circle.Degree

/-!
# A polygon cap with its meridian retained

Attach the interior of `T² × D²` on the outer annulus, in the common
four-dimensional model of `BarFourModel`. The coordinate loop at constant
`T²` is the curve that becomes nullhomotopic. The same coordinates give a
radial parallel from a torus in the overlap to the core (X l.692–715).
-/

public section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.PolygonCap

local notation "Four" => EuclideanSpace ℝ (Fin 4)

attribute [local instance] finrank_real_complex_fact'

/-- The open disk in the cap. -/
@[expose] noncomputable def disk : TopologicalSpace.Opens ℂ :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The actual torus in the cap. -/
abbrev Torus := Circle × Circle

/-- The cap interior, with its product topology. -/
abbrev Cap := Torus × disk

/-- The native model of the product cap. -/
abbrev Native := (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℂ

/-- The product model used by the two circle factors and disk. -/
noncomputable abbrev nativeModel := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)

private theorem finrank_native : Module.finrank ℝ Native = Module.finrank ℝ Four := by
  simp [Native, Module.finrank_prod]

private noncomputable def capLinearModel : Native ≃L[ℝ] Four :=
  ContinuousLinearEquiv.ofFinrankEq finrank_native

/-- Identify the native product model with the common four-dimensional one. -/
noncomputable def capModelDiffeomorph :
    ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) ℂ
      ≃ₘ⟮nativeModel, 𝓡 4⟯ Four where
  toEquiv := capLinearModel.toEquiv
  contMDiff_toFun := by
    simp only [nativeModel, ← modelWithCornersSelf_prod]
    exact capLinearModel.contDiff.contMDiff
  contMDiff_invFun := by
    simp only [nativeModel, ← modelWithCornersSelf_prod]
    exact capLinearModel.symm.contDiff.contMDiff

/-- The product atlas transported to the same model as the bars and `O`. -/
@[instance_reducible] noncomputable def capChartedSpace : ChartedSpace Four Cap :=
  capModelDiffeomorph.toHomeomorph.chartedSpaceComp Cap

/-- The cap is smooth including the central torus. -/
theorem capIsManifold :
    letI := capChartedSpace
    IsManifold (𝓡 4) ∞ Cap :=
  capModelDiffeomorph.isManifold_chartedSpaceComp Cap

/-- The identity compares the two atlases on the actual cap. -/
noncomputable def capBridge :
    letI := capChartedSpace
    Cap ≃ₘ⟮𝓡 4, nativeModel⟯ Cap :=
  capModelDiffeomorph.chartedSpaceCompDiffeomorph Cap

/-- `capBridge.symm` is the identity on underlying points of `Cap`. -/
theorem capBridge_symm_apply (p : Cap) :
    (letI := capChartedSpace; capBridge.symm p) = p :=
  congrFun (capModelDiffeomorph.coe_chartedSpaceCompDiffeomorph_symm Cap) p

/-- The cap collar uses the open annulus of disk radii between `1/2` and `1`. -/
@[expose] def annulus : Set Cap := {p | (1 / 2 : ℝ) < ‖(p.2 : ℂ)‖}

/-- An exact marked annular chart at the boundary of an exterior (X l.701–711). -/
structure Collar (W : Type) [TopologicalSpace W] where
  /-- The attaching chart sending exterior points to the cap collar. -/
  chart : OpenPartialHomeomorph W Cap
  /-- The chart fills the whole attaching annulus. -/
  chart_target : chart.target = annulus

/-- Glue the cap along its attaching annulus. -/
abbrev Attached {W : Type} [TopologicalSpace W] (C : Collar W) := OpenGlue C.chart

/-- The cap gluing is Hausdorff when the exterior attachment has closed graph. -/
theorem attached_t2Space {W : Type} [TopologicalSpace W] [T2Space W] (C : Collar W)
    (h : IsClosed (OpenGlue.graph C.chart)) : T2Space (Attached C) := OpenGlue.t2Space h

/-- The open-gluing atlas on a cap attachment in the common model. -/
@[expose, instance_reducible] noncomputable def attachedChartedSpace {W : Type} [TopologicalSpace W]
    [ChartedSpace Four W] (C : Collar W) : ChartedSpace Four (Attached C) :=
  letI := capChartedSpace
  OpenGlue.chartedSpace C.chart

/-- Smooth attaching maps give the smooth filled manifold in the common atlas. -/
theorem attached_isManifold {W : Type} [TopologicalSpace W] [ChartedSpace Four W]
    [IsManifold (𝓡 4) ∞ W] (C : Collar W)
    (h : letI := capChartedSpace; ContMDiffOn (𝓡 4) (𝓡 4) ∞ C.chart C.chart.source)
    (h' : letI := capChartedSpace; ContMDiffOn (𝓡 4) (𝓡 4) ∞ C.chart.symm C.chart.target) :
    letI := attachedChartedSpace C
    IsManifold (𝓡 4) ∞ (Attached C) :=
  letI := capChartedSpace
  letI := capIsManifold
  OpenGlue.isManifold h h'

/-- The path circling the disk once with its positive complex orientation. -/
@[expose] noncomputable def diskLoop (z : disk) : Path z z where
  toFun t := ⟨(Circle.expLoop t : ℂ) * (z : ℂ), by
    change dist ((Circle.expLoop t : ℂ) * (z : ℂ)) 0 < 1
    rw [dist_zero_right, norm_mul, Circle.norm_coe, one_mul]
    have hz : (z : ℂ) ∈ Metric.ball 0 1 := z.property
    simpa only [Metric.mem_ball, dist_zero_right] using hz⟩
  continuous_toFun := (((continuous_subtypeVal.comp Circle.expLoop.continuous).mul
    continuous_const).subtype_mk _)
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The meridian in the cap at a point of a torus in its boundary collar. -/
@[expose] noncomputable def meridian (p : Cap) : Path p p :=
  (diskLoop p.2).map (continuous_const.prodMk continuous_id)

/-- The meridian keeps both torus coordinates and the disk radius fixed. -/
theorem meridian_annulus {p : Cap} (hp : p ∈ annulus) (t : I) : meridian p t ∈ annulus := by
  change 1 / 2 < ‖(Circle.expLoop t : ℂ) * (p.2 : ℂ)‖
  rwa [norm_mul, Circle.norm_coe, one_mul]

/-- The cap meridian bounds in the disk while its torus coordinates stay fixed. -/
theorem meridian_null (p : Cap) : (meridian p).Homotopic (Path.refl p) := by
  let _ : ContractibleSpace disk := Metric.contractibleSpace_ball (by norm_num : (0 : ℝ) < 1)
  have h := SimplyConnectedSpace.paths_homotopic (diskLoop p.2) (Path.refl p.2)
  let f : C(disk, Cap) := ⟨fun q ↦ (p.1, q), continuous_const.prodMk continuous_id⟩
  have hr : (Path.refl p.2).map f.continuous = Path.refl p :=
    Path.ext (funext (fun _ ↦ rfl))
  exact hr ▸ h.map f

/-- The exterior loop read by keeping the torus point fixed in its marked chart. -/
@[expose] noncomputable def exteriorMeridian {W : Type} [TopologicalSpace W] (C : Collar W)
    (p : Cap) (hp : p ∈ annulus) : Path (C.chart.symm p) (C.chart.symm p) :=
  pathOn (meridian p) C.chart.continuousOn_symm fun t ↦ C.chart_target ▸ meridian_annulus hp t

/-- In the glued space, the exterior loop agrees pointwise with the disk meridian. -/
theorem exteriorMeridian_attached {W : Type} [TopologicalSpace W] (C : Collar W)
    (p : Cap) (hp : p ∈ annulus) (t : I) :
    OpenGlue.inl C.chart (exteriorMeridian C p hp t) = OpenGlue.inr C.chart (meridian p t) := by
  rw [exteriorMeridian, pathOn_apply]
  exact (OpenGlue.inr_eq_inl (C.chart_target ▸ meridian_annulus hp t)).symm

/-- The oriented peripheral loop of the exterior becomes nullhomotopic after capping. -/
theorem exteriorMeridian_null {W : Type} [TopologicalSpace W] (C : Collar W)
    (p : Cap) (hp : p ∈ annulus) :
    ((exteriorMeridian C p hp).map OpenGlue.continuous_inl).Homotopic
      (Path.refl (OpenGlue.inl C.chart (C.chart.symm p))) := by
  have hb : OpenGlue.inl C.chart (C.chart.symm p) = OpenGlue.inr C.chart p :=
    (OpenGlue.inr_eq_inl (C.chart_target ▸ hp)).symm
  let f : C(Cap, OpenGlue C.chart) := ⟨OpenGlue.inr C.chart, OpenGlue.continuous_inr⟩
  have h := ((meridian_null p).map f).pathCast hb hb
  have he : (exteriorMeridian C p hp).map OpenGlue.continuous_inl =
      ((meridian p).map OpenGlue.continuous_inr).cast hb hb := by
    ext t
    exact exteriorMeridian_attached C p hp t
  rw [he]
  have hr : ((Path.refl p).map f.continuous).cast hb hb =
      Path.refl (OpenGlue.inl C.chart (C.chart.symm p)) := by
    ext t
    exact hb.symm
  exact hr ▸ h

/-- The radius from a point of an attaching torus to the core torus (X l.692–696). -/
noncomputable def radialParallel (z : disk) : C(Torus × I, Cap) :=
  ⟨fun q ↦ (q.1, ⟨(q.2.val : ℂ) * (z : ℂ), by
    have hz : ‖(z : ℂ)‖ < 1 := by simpa [disk, Metric.mem_ball, dist_zero_right] using z.property
    change dist ((q.2.val : ℂ) * (z : ℂ)) 0 < 1
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg q.2.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) q.2.property.2).trans_lt hz⟩),
    continuous_fst.prodMk ((Complex.continuous_ofReal.comp
      (continuous_subtypeVal.comp continuous_snd)).mul continuous_const |>.subtype_mk _)⟩

/-- Distinct points of a radial parallel have distinct cap coordinates. -/
theorem radialParallel_injective (z : disk) (hz : (z : ℂ) ≠ 0) :
    Function.Injective (radialParallel z) := by
  intro p q h
  refine Prod.ext (congrArg (fun v : Cap ↦ v.1) h) (Subtype.ext ?_)
  have h' : (p.2.val : ℂ) * (z : ℂ) = (q.2.val : ℂ) * (z : ℂ) :=
    congrArg (fun v : Cap ↦ (v.2 : ℂ)) h
  exact Complex.ofReal_injective (mul_right_cancel₀ hz h')


/-- The inner solid cap lies outside the attaching annulus. -/
theorem inner_disjoint {W : Type} [TopologicalSpace W] (C : Collar W) {p : Cap}
    (hp : ‖(p.2 : ℂ)‖ ≤ 1 / 2) :
    OpenGlue.inr C.chart p ∉ Set.range (OpenGlue.inl C.chart) := by
  rintro ⟨q, hq⟩
  obtain ⟨hx, he⟩ := OpenGlue.inl_eq_inr_iff.mp hq
  have ht : p ∈ annulus := C.chart_target ▸ he ▸ C.chart.map_source hx
  exact (not_lt_of_ge hp) ht

/-- The core is disjoint from the exterior in the attached space. -/
theorem core_disjoint {W : Type} [TopologicalSpace W] (C : Collar W) (p : Torus)
    {z : disk} (hz : (z : ℂ) = 0) :
    OpenGlue.inr C.chart (p, z) ∉ Set.range (OpenGlue.inl C.chart) :=
  inner_disjoint C (by change ‖(z : ℂ)‖ ≤ 1 / 2; rw [hz]; norm_num)

/-- A second polygon chart can be lifted across a previous cap attachment. -/
@[expose] noncomputable def liftCollar {W : Type} [TopologicalSpace W] (A B : Collar W)
    [Nonempty W] :
    Collar (Attached A) where
  chart := (OpenGlue.inlHomeomorph A.chart).symm.trans B.chart
  chart_target := by
    have h : (OpenGlue.inlHomeomorph A.chart).source = univ := rfl
    simpa only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, h,
      preimage_univ, inter_univ] using B.chart_target


/-- Smoothness of a polygon attaching chart in the common four-dimensional model. -/
@[expose] def Collar.IsSmooth {W : Type} [TopologicalSpace W] [ChartedSpace Four W]
    (C : Collar W) : Prop :=
  letI := capChartedSpace
  ContMDiffOn (𝓡 4) (𝓡 4) ∞ C.chart C.chart.source ∧
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ C.chart.symm C.chart.target

/-- Lifting a smooth chart across a previous cap attachment preserves smoothness. -/
theorem liftCollar_isSmooth {W : Type} [TopologicalSpace W] [Nonempty W]
    [ChartedSpace Four W] [IsManifold (𝓡 4) ∞ W] (A B : Collar W)
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    letI := attachedChartedSpace A
    (liftCollar A B).IsSmooth := by
  let _ := capChartedSpace
  let _ := capIsManifold
  let _ := attachedChartedSpace A
  let e := OpenGlue.inlHomeomorph A.chart
  have hi := OpenGlue.isLocalDiffeomorph_inl hA.1 hA.2
  have hs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e.symm e.target := by
    rintro _ ⟨x, -, rfl⟩
    refine (OpenGlue.contMDiffAt_of_comp_isLocalDiffeomorphAt (hi x) ?_).contMDiffWithinAt
    exact contMDiffAt_id.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ OpenGlue.inlHomeomorph_symm_inl y)
  exact ⟨hB.1.comp' hs, hi.contMDiff.contMDiffOn.comp' hB.2⟩

/-- The exterior enters each cap attachment. -/
instance attachedNonempty {W : Type} [TopologicalSpace W] [Nonempty W] (C : Collar W) :
    Nonempty (Attached C) := ⟨OpenGlue.inl C.chart (Classical.arbitrary W)⟩

section FourCaps

variable {W : Type} [TopologicalSpace W] [Nonempty W] (C : Fin 4 → Collar W)

/-- The chart of polygon 1 after attaching polygon 0. -/
@[expose] noncomputable def secondCollar : Collar (Attached (C 0)) := liftCollar (C 0) (C 1)

/-- The chart of polygon 2 after attaching polygons 0 and 1. -/
@[expose] noncomputable def thirdCollar : Collar (Attached (secondCollar C)) :=
  liftCollar (secondCollar C) (liftCollar (C 0) (C 2))

/-- The chart of polygon 3 after attaching polygons 0 through 2. -/
@[expose] noncomputable def fourthCollar : Collar (Attached (thirdCollar C)) :=
  liftCollar (thirdCollar C) (liftCollar (secondCollar C) (liftCollar (C 0) (C 3)))

/-- The exterior with all four cap attachments, in polygon order. -/
noncomputable abbrev AttachedFour := Attached (fourthCollar C)

/-- The iterated cap atlas uses the common four-dimensional model at every stage. -/
@[expose, instance_reducible] noncomputable def attachedFourChartedSpace [ChartedSpace Four W] :
    ChartedSpace Four (AttachedFour C) :=
  letI := attachedChartedSpace (C 0)
  letI := attachedChartedSpace (secondCollar C)
  letI := attachedChartedSpace (thirdCollar C)
  attachedChartedSpace (fourthCollar C)

/-- Four smooth annular charts give the smooth structure of the four-cap attachment. -/
theorem attachedFour_isManifold [ChartedSpace Four W] [IsManifold (𝓡 4) ∞ W]
    (h : ∀ j, (C j).IsSmooth) :
    letI := attachedFourChartedSpace C
    IsManifold (𝓡 4) ∞ (AttachedFour C) := by
  let _ := attachedChartedSpace (C 0)
  let _ := attached_isManifold (C 0) (h 0).1 (h 0).2
  have h₁ (j : Fin 4) := liftCollar_isSmooth (C 0) (C j) (h 0) (h j)
  let _ := attachedChartedSpace (secondCollar C)
  let _ := attached_isManifold (secondCollar C) (h₁ 1).1 (h₁ 1).2
  have h₂ (j : Fin 4) := liftCollar_isSmooth (secondCollar C) (liftCollar (C 0) (C j))
    (h₁ 1) (h₁ j)
  let _ := attachedChartedSpace (thirdCollar C)
  let _ := attached_isManifold (thirdCollar C) (h₂ 2).1 (h₂ 2).2
  have h₃ := liftCollar_isSmooth (thirdCollar C)
    (liftCollar (secondCollar C) (liftCollar (C 0) (C 3))) (h₂ 2) (h₂ 3)
  exact attached_isManifold (fourthCollar C) h₃.1 h₃.2

/-- The four-cap space is Hausdorff when the four successive attaching graphs are closed. -/
theorem attachedFour_t2Space [T2Space W]
    (h₀ : IsClosed (OpenGlue.graph (C 0).chart))
    (h₁ : IsClosed (OpenGlue.graph (secondCollar C).chart))
    (h₂ : IsClosed (OpenGlue.graph (thirdCollar C).chart))
    (h₃ : IsClosed (OpenGlue.graph (fourthCollar C).chart)) : T2Space (AttachedFour C) := by
  let _ := attached_t2Space (C 0) h₀
  let _ := attached_t2Space (secondCollar C) h₁
  let _ := attached_t2Space (thirdCollar C) h₂
  exact attached_t2Space (fourthCollar C) h₃

/-- The original exterior inside the space with four caps. -/
@[expose] noncomputable def includeExterior : W → AttachedFour C :=
  OpenGlue.inl (fourthCollar C).chart ∘ OpenGlue.inl (thirdCollar C).chart ∘
    OpenGlue.inl (secondCollar C).chart ∘ OpenGlue.inl (C 0).chart

/-- The exterior is an open subspace after all four caps are attached. -/
theorem isOpenEmbedding_includeExterior : IsOpenEmbedding (includeExterior C) :=
  (OpenGlue.isOpenEmbedding_inl (e := (fourthCollar C).chart)).comp
    ((OpenGlue.isOpenEmbedding_inl (e := (thirdCollar C).chart)).comp
      ((OpenGlue.isOpenEmbedding_inl (e := (secondCollar C).chart)).comp
        (OpenGlue.isOpenEmbedding_inl (e := (C 0).chart))))

/-- The cap in each of the four polygons enters by its original product coordinates. -/
@[expose] noncomputable def includeCap (j : Fin 4) : Cap → AttachedFour C :=
  ![OpenGlue.inl (fourthCollar C).chart ∘ OpenGlue.inl (thirdCollar C).chart ∘
      OpenGlue.inl (secondCollar C).chart ∘ OpenGlue.inr (C 0).chart,
    OpenGlue.inl (fourthCollar C).chart ∘ OpenGlue.inl (thirdCollar C).chart ∘
      OpenGlue.inr (secondCollar C).chart,
    OpenGlue.inl (fourthCollar C).chart ∘ OpenGlue.inr (thirdCollar C).chart,
    OpenGlue.inr (fourthCollar C).chart] j

/-- Each attached cap is an open subspace. -/
theorem isOpenEmbedding_includeCap (j : Fin 4) : IsOpenEmbedding (includeCap C j) := by
  have h₁ := OpenGlue.isOpenEmbedding_inl (e := (secondCollar C).chart)
  have h₂ := OpenGlue.isOpenEmbedding_inl (e := (thirdCollar C).chart)
  have h₃ := OpenGlue.isOpenEmbedding_inl (e := (fourthCollar C).chart)
  fin_cases j
  · exact h₃.comp (h₂.comp (h₁.comp (OpenGlue.isOpenEmbedding_inr (e := (C 0).chart))))
  · exact h₃.comp (h₂.comp (OpenGlue.isOpenEmbedding_inr (e := (secondCollar C).chart)))
  · exact h₃.comp (OpenGlue.isOpenEmbedding_inr (e := (thirdCollar C).chart))
  · exact OpenGlue.isOpenEmbedding_inr (e := (fourthCollar C).chart)

/-- The exterior and four cap images cover the attached space. -/
theorem attachedFour_cover (p : AttachedFour C) :
    p ∈ Set.range (includeExterior C) ∨ ∃ j, p ∈ Set.range (includeCap C j) := by
  obtain ⟨y | y, rfl⟩ := OpenGlue.mk_surjective (e := (fourthCollar C).chart) p
  · obtain ⟨x | x, rfl⟩ := OpenGlue.mk_surjective (e := (thirdCollar C).chart) y
    · obtain ⟨w | w, rfl⟩ := OpenGlue.mk_surjective (e := (secondCollar C).chart) x
      · obtain ⟨v | v, rfl⟩ := OpenGlue.mk_surjective (e := (C 0).chart) w
        · exact .inl ⟨v, rfl⟩
        · exact .inr ⟨0, v, rfl⟩
      · exact .inr ⟨1, w, rfl⟩
    · exact .inr ⟨2, x, rfl⟩
  · exact .inr ⟨3, y, rfl⟩

/-- Compact truncations of the exterior and cap pieces give compactness of the filled space. -/
theorem attachedFour_compactSpace (K : Set W) (D : Fin 4 → Set Cap) (hK : IsCompact K)
    (hD : ∀ j, IsCompact (D j))
    (hcover : includeExterior C '' K ∪ ⋃ j, includeCap C j '' D j = univ) :
    CompactSpace (AttachedFour C) :=
  ⟨hcover ▸ (hK.image (isOpenEmbedding_includeExterior C).continuous).union
    (isCompact_iUnion fun j ↦ (hD j).image (isOpenEmbedding_includeCap C j).continuous)⟩

/-- Inner solid caps in distinct polygons are disjoint in the four-cap attachment. -/
theorem disjoint_innerCaps (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (includeCap C i '' {p | ‖(p.2 : ℂ)‖ ≤ 1 / 2})
      (includeCap C j '' {p | ‖(p.2 : ℂ)‖ ≤ 1 / 2}) := by
  wlog hlt : i < j generalizing i j
  · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Set.disjoint_left.2 ?_
  rintro p ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  fin_cases i <;> fin_cases j <;> simp at hlt
  · exact inner_disjoint (secondCollar C) hy
      ⟨_, OpenGlue.inl_injective (e := (thirdCollar C).chart)
        (OpenGlue.inl_injective (e := (fourthCollar C).chart) he.symm)⟩
  · exact inner_disjoint (thirdCollar C) hy
      ⟨_, OpenGlue.inl_injective (e := (fourthCollar C).chart) he.symm⟩
  · exact inner_disjoint (fourthCollar C) hy ⟨_, he.symm⟩
  · exact inner_disjoint (thirdCollar C) hy
      ⟨_, OpenGlue.inl_injective (e := (fourthCollar C).chart) he.symm⟩
  · exact inner_disjoint (fourthCollar C) hy ⟨_, he.symm⟩
  · exact inner_disjoint (fourthCollar C) hy ⟨_, he.symm⟩

end FourCaps

/-- Every point of a cap's annulus is identified with its original marked
exterior point, including after the other three attachments (X l.705–712). -/
theorem includeCap_eq_exterior {W : Type} [TopologicalSpace W] [Nonempty W]
    (C : Fin 4 → Collar W) (j : Fin 4) {p : Cap} (hp : p ∈ annulus) :
    includeCap C j p = includeExterior C ((C j).chart.symm p) := by
  fin_cases j
  · exact congrArg (OpenGlue.inl (fourthCollar C).chart ∘ OpenGlue.inl (thirdCollar C).chart ∘
      OpenGlue.inl (secondCollar C).chart) (OpenGlue.inr_eq_inl ((C 0).chart_target.symm ▸ hp))
  · exact congrArg (OpenGlue.inl (fourthCollar C).chart ∘ OpenGlue.inl (thirdCollar C).chart)
      (OpenGlue.inr_eq_inl ((secondCollar C).chart_target.symm ▸ hp))
  · exact congrArg (OpenGlue.inl (fourthCollar C).chart)
      (OpenGlue.inr_eq_inl ((thirdCollar C).chart_target.symm ▸ hp))
  · exact OpenGlue.inr_eq_inl ((fourthCollar C).chart_target.symm ▸ hp)

end ExoticS4.KnotBar.PolygonCap
