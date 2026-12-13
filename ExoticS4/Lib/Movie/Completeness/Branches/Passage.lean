module

public import ExoticS4.Lib.Movie.Completeness.Branches.ExtraSheet
public import ExoticS4.Lib.Movie.Completeness.Transversality.DoubleHeight

/-! # The triple curve and double height at MM8 (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchJet

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "Ambient" => FlagAmbientSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets MixedFlagSites

local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest FlagFamily

local notation "T" => (S × ℝ)
variable {f : S → Q} {b : Bool} {x : T} {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
local notation "north" => ((0, 1) : V)
variable {l : ℕ}

/-! ## Lifting the boundary incidence to fixed atlas coordinates -/

section

namespace Contact

local notation "Base" => (T × V)
variable {l y : M} {R : Resolved B s p j b r}

/-- Coordinates of the separate sheet in a second source chart (F l.587–601). -/
def site (y l : M) (v : V) := c l ((c y).symm (c y y + v))

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
@[simp] theorem site_zero (y l : M) : site y l 0 = c l y := by
  simp only [site, add_zero, (c y).left_inv (mem_chart_source _ _)]

theorem site_derivative (hm : y ∈ (c l).source) :
    HasFDerivAt (site y l) (transitionD y l) 0 := by
  have hs : ContDiffAt ℝ ∞ (c l ∘ (c y).symm) (c y y + 0) := by
    rw [add_zero]
    exact EndpointWhitney.smooth_reading_transition (mem_chart_source _ _) hm
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt.comp (f := fun v => c y y + v) 0
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : V)).const_add (c y y))
  simp only [add_zero] at hd
  exact hd

/-- The boundary curve together with a point of the separate sheet (F l.587–601). -/
def placeBoundary (R : Resolved B s p j b r) (y l : M) (x : S) : Base :=
  (R.curve x.1, site y l x.2)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
@[simp] theorem boundary_zero (R : Resolved B s p j b r) (y l : M) :
    placeBoundary R y l 0 = (((s, c j p), r), c l y) :=
  Prod.ext R.curve_zero (site_zero _ _)

theorem place_derivative (R : Resolved B s p j b r) (hm : y ∈ (c l).source) :
    HasFDerivAt (placeBoundary R y l)
      (((fderiv ℝ R.curve 0).comp (fst ℝ ℝ V)).prod ((transitionD y l).comp (snd ℝ ℝ V))) 0 :=
  (((R.curve_smooth.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.fst)
    (0 : S) hasFDerivAt_fst).prodMk
    ((site_derivative hm).comp (f := Prod.snd) (0 : S) hasFDerivAt_snd))

theorem place_immersion (R : Resolved B s p j b r) (hm : y ∈ (c l).source) :
    Injective (fderiv ℝ (placeBoundary R y l) 0) := by
  rw [(place_derivative R hm).fderiv]
  refine (injective_iff_map_eq_zero _).mpr fun v hv => Prod.ext ?_ ?_
  · have h : fderiv ℝ R.curve 0 v.1 = 0 := congrArg Prod.fst hv
    have e : v.1 • R.speed = 0 := by
      unfold Resolved.speed
      rw [← map_smul, smul_eq_mul, mul_one, h]
    exact (smul_eq_zero.mp e).resolve_right R.speed_ne
  · exact (change_bijective hm).1 ((show transitionD y l v.2 = 0 from
      congrArg Prod.snd hv).trans (map_zero _).symm)

end Contact

end

/-! ## Invertibility of the MM8 boundary matrix -/

section

namespace Contact

local notation "Base" => (T × V)
variable {l y : M} {R : Resolved B s p j b r}

theorem equation_germ (R : Resolved B s p j b r) (hm : y ∈ (c l).source) :
    contactMap B j l b ∘ placeBoundary R y l =ᶠ[𝓝 0]
      fun x => (R.chart.sheetIncidence y R.γ (x, 0), 0) := by
  have ht : Tendsto (fun x : S => (x.1, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.prodMk_nhds tendsto_const_nhds
  have hv : Tendsto (fun x : S => c y y + x.2) (𝓝 0) (𝓝 (c y y)) := by
    have hh : Continuous (fun x : S => c y y + x.2) := continuous_const.add continuous_snd
    simpa using (hh.continuousAt (x := 0)).tendsto
  have ha : (c y).symm (c y y) ∈ (c l).source := by
    rwa [(c y).left_inv (mem_chart_source _ _)]
  filter_upwards [continuousAt_fst.tendsto.eventually R.curve_level,
    continuousAt_fst.tendsto.eventually R.curve_time, ht.eventually R.signed_projection,
    (((c y).symm.continuousAt (mem_chart_target _ _)).tendsto.comp hv).eventually
      ((c l).open_source.eventually_mem ha)] with x he ht hp hy
  have hγ : Confluence.position B j (R.curve x.1).1 = R.γ (x.1, 0) := by
    have e : R.located (x.1, 0) = (R.curve x.1).1 := by
      simp only [Resolved.located, shift, zero_smul, add_zero]
      rfl
    simpa [squareSep, e] using hp
  refine Prod.ext (congrArg₂ (· - ·) hγ ?_) he
  change B.projection (time (R.curve x.1)) ((c l).symm (site y l x.2)) = _
  change (c y).symm (c y y + x.2) ∈ (c l).source at hy
  rw [site, (c l).left_inv hy, ← show R.chart.reduced.time (x.1, 0) = time (R.curve x.1) from ht]

theorem boundary_matrix (R : Resolved B s p j b r) (hm : y ∈ (c l).source)
    (h : Tests B j l (s, c j p) (c l y)) (hp : B.projection s p = B.projection s y) :
    (fderiv ℝ (fun x => R.chart.sheetIncidence y R.γ (x, 0)) 0).IsInvertible := by
  let f := contactMap B j l b
  let g := placeBoundary R y l
  have hi : Injective (fderiv ℝ f (g 0)) := by
    rw [show g 0 = _ from boundary_zero R y l]
    apply h.contact b r
    refine Prod.ext (sub_eq_zero.mpr ?_) R.zero
    change B.projection s ((c j).symm (c j p)) = B.projection s ((c l).symm (c l y))
    rwa [(c j).left_inv R.mem, (c l).left_inv hm]
  have hd : DifferentiableAt ℝ f (g 0) := by
    by_contra hn
    rw [fderiv_zero_of_not_differentiableAt hn] at hi
    obtain ⟨v, hv⟩ := exists_ne (0 : Base)
    exact hv (hi rfl)
  have hg : DifferentiableAt ℝ g 0 := (place_derivative R hm).differentiableAt
  have he := equation_germ R hm
  have h₁ : (fst ℝ Q Q) ∘ (f ∘ g) =ᶠ[𝓝 0] fun x =>
      R.chart.sheetIncidence y R.γ (x, 0) := he.fun_comp (fst ℝ Q Q)
  have h₂ : (snd ℝ Q Q) ∘ (f ∘ g) =ᶠ[𝓝 0] fun _ => 0 := he.fun_comp (snd ℝ Q Q)
  have hc := hd.comp 0 hg
  have hf := h₂.fderiv_eq (𝕜 := ℝ)
  rw [(snd ℝ Q Q).fderiv_comp_left hc, fderiv_fun_const] at hf
  rw [← h₁.fderiv_eq, (fst ℝ Q Q).fderiv_comp_left hc]
  apply (isInvertible_iff_injective_of_finrank_eq
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod])).mpr
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have e : fderiv ℝ (f ∘ g) 0 v = 0 := Prod.ext hv (DFunLike.congr_fun hf v)
  rw [fderiv_comp _ hd hg] at e
  exact (place_immersion R hm) ((hi (e.trans (map_zero _).symm)).trans (map_zero _).symm)

end Contact

end

/-! ## The inward triple curve is transverse to time at MM8 -/

section

namespace Contact

variable {l y : M} {R : Resolved B s p j b r}

/-- Outer time and the projective slope (F l.587–601). -/
def timePair : T →L[ℝ] V := time.prod (snd ℝ S ℝ)

theorem incidence_derivative (hr : R.Timed) (y : M) :
    HasFDerivAt (R.chart.sheetIncidence y R.γ)
      ((fderiv ℝ R.γ 0).comp timePair -
        (fderiv ℝ (Confluence.position B y) (s, c y y)).comp (fst ℝ S ℝ)) 0 := by
  have hi : DifferentiableAt ℝ R.γ (timePair 0) := R.projects.1.differentiable (by simp) _
  have h₁ := hi.hasFDerivAt.comp 0 timePair.hasFDerivAt
  rw [map_zero] at h₁
  have hg : ContDiffAt ℝ ∞ (Confluence.position B y) (s, c y y) :=
    (contDiffOn_family_chart B.smooth y).fst.contDiffAt
      ((isOpen_univ.prod (c y).open_target).mem_nhds ⟨trivial, mem_chart_target _ _⟩)
  let g (x : T) : S := (s, c y y) + x.1
  have hd : HasFDerivAt g (fst ℝ S ℝ) 0 := hasFDerivAt_fst.const_add _
  have hs : DifferentiableAt ℝ (Confluence.position B y) (g 0) := by
    simp only [g, Prod.fst_zero, add_zero]
    exact hg.differentiableAt (by simp)
  have h₂ := hs.hasFDerivAt.comp 0 hd
  rw [show g 0 = (s, c y y) from add_zero _] at h₂
  have he : R.chart.sheetIncidence y R.γ =
      R.γ ∘ timePair - Confluence.position B y ∘ g := by
    funext x
    rw [FlagBranchChart.sheetIncidence, hr.2.1]
    rfl
  rw [he]
  exact h₁.sub h₂

theorem transverse_sheet (hr : R.Timed) (hm : y ∈ (c l).source)
    (h : Tests B j l (s, c j p) (c l y)) (hp : B.projection s p = B.projection s y) :
    R.chart.IsTransverseSheet y := by
  obtain ⟨L, hL⟩ := boundary_matrix R hm h hp
  let I := R.chart.sheetIncidence y R.γ
  refine ⟨R.γ, R.projects.1.contDiffAt, R.projects.2, L, hL.symm, ?_⟩
  let v := L.symm (-(fderiv ℝ I 0 (0, 1)))
  rw [hr.time_derivative]
  change v.1 ≠ 0
  intro hv
  have e : L v = -fderiv ℝ I 0 (0, 1) := L.apply_symm_apply _
  have hd := incidence_derivative hr y
  have eq : (L : S →L[ℝ] Q) = (fderiv ℝ I 0).comp (inl ℝ S ℝ) :=
    hL.trans (fderiv_slice_left hd.differentiableAt)
  have e' : fderiv ℝ I 0 (v, 0) = -fderiv ℝ I 0 (0, 1) :=
    (DFunLike.congr_fun eq v).symm.trans e
  have hh : timePair (v, 0) = 0 := Prod.ext hv rfl
  unfold I at e'
  rw [hd.fderiv, sub_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hh, map_zero, show fst ℝ S ℝ (0, 1) = 0 from rfl, map_zero, sub_zero, zero_sub, neg_inj] at e'
  apply transverse_ray hr h (transitionD y l v.2)
  have hg : ContDiffAt ℝ ∞ (Confluence.position B y) (s, c y y) :=
    (contDiffOn_family_chart B.smooth y).fst.contDiffAt
      ((isOpen_univ.prod (c y).open_target).mem_nhds ⟨trivial, mem_chart_target _ _⟩)
  have hv' : fst ℝ S ℝ (v, 0) = (0, v.2) := Prod.ext hv rfl
  rw [hv'] at e'
  exact e'.symm.trans ((DFunLike.congr_fun (fderiv_slice_right
    (hg.differentiableAt (by simp))) v.2).symm.trans
      ((DFunLike.congr_fun (slope_center B y s) v.2).trans (first_change B s hm v.2)))

end Contact

end

/-! ## Height Morse regularity on the mixed double curve -/

section

namespace Contact

variable {l : M} {R : Resolved B s p j b r}

open Confluence FlagNormals FrozenSheets

variable {q : B.multiple 2}

theorem double_velocity (D : FlagDoubleTimeChart B q)
    (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2)
    {w : V} (hw : w ≠ 0) (hz : B.projectedTangent q.val.1 (q.val.2 0) w = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ velocity D.chart north = a • ![w, (0 : V)] := by
  let u := ![w, (0 : V)]
  have hu : u ≠ 0 := fun he => hw (congrFun he 0)
  have hk : B.fixedD q.val.1 q.val.2 u = 0 := by
    funext i
    rw [fixedD_apply]
    fin_cases i
    change B.projectedTangent _ _ 0 - B.projectedTangent _ _ w = 0
    rw [hz, map_zero, sub_zero]
  have hv : velocity D.chart north ∈ (B.fixedD q.val.1 q.val.2).ker := vertical_kernel D
  rw [kernel_line («T» := B.fixedD q.val.1 q.val.2) hr (by simp [FlagProjectionSpace,
    FlagSourcePlane, Module.finrank_prod, Module.finrank_pi_fintype]) hu hk] at hv
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨a, fun e => vertical_velocity D (ha.symm.trans (by rw [e, zero_smul])), ha.symm⟩

theorem morse (D : FlagDoubleTimeChart B q) (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2)
    (hc : ∀ i, ¬B.IsHeightCritical q.val.1 (q.val.2 i))
    (R : Resolved B q.val.1 (q.val.2 0) j b r) (hm : q.val.2 1 ∈ (c l).source)
    (h : Tests B j l (q.val.1, c j (q.val.2 0)) (c l (q.val.2 1))) :
    FlagConfiguration.IsMorseDoubleHeight (D.chart.height B 0) := by
  obtain ⟨w, hw⟩ := (change_bijective R.mem).2 (dir b r)
  have hn : w ≠ 0 := fun e => dir_ne b r (hw.symm.trans (by rw [e, map_zero]))
  have hz : B.projectedTangent q.val.1 (q.val.2 0) w = 0 := by
    rw [first_change B q.val.1 R.mem w]
    change (atChart _ _ _ _).2.1 (transitionD _ _ w) = _
    rw [hw]
    exact R.zero
  obtain ⟨a, ha, he⟩ := double_velocity D hr hn hz
  have hf : fibre (D.chart.height B 0) 0 = 0 := by
    rw [fibre_center, he, map_smul]
    change a • ht (B.projectedTangent _ _ w) = 0
    rw [hz, map_zero, smul_zero]
  obtain ⟨x, hx⟩ := height_normals_of_singular hr (fun hd => (still_iff_fibre_ne D hr).mp hd hf)
  have hx₀ := conormal_change R.mem (hx 0)
  have hx₁ := conormal_change hm (hx 1)
  refine ⟨hf, ?_⟩
  rw [double_second D hx, he, normalHessian, Fin.sum_univ_two]
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero,
    map_zero, add_zero, map_smul, smul_apply]
  intro h₀
  have h₂ := (smul_eq_zero.mp ((smul_eq_zero.mp h₀).resolve_left ha)).resolve_left ha
  have hn₀ := height_normals_ne hc hx
  apply h.curvature b r x ⟨hn₀ 0, hn₀ 1⟩
  refine Prod.ext R.zero (Prod.ext (DFunLike.congr_fun hx₀ _) (Prod.ext hx₁ ?_))
  have eq := (second_change R.mem hx₀ w w).symm.trans
    (hess _ _ _ _ (mem_chart_target _ _) w w)
  change heightNormals x 0 ((atChart _ _ _ _).2.2 (dir b r) (dir b r)) = 0
  rw [← hw]
  exact eq.trans h₂

end Contact

end

/-! ## Constructing the actual branch-through-sheet passage -/

section

namespace Contact

variable {l : M} {R : Resolved B s p j b r}

open FlagNormals FlagConfiguration

theorem passage {q : B.multiple 2} (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2)
    (hc : ∀ i, ¬B.IsHeightCritical q.val.1 (q.val.2 i))
    (R : Resolved B q.val.1 (q.val.2 0) j b r) (hm : q.val.2 1 ∈ (c l).source)
    (h : Tests B j l (q.val.1, c j (q.val.2 0)) (c l (q.val.2 1))) :
    ordinaryMixedPassage (A := B) q.val.1 (q.val.2 0) (q.val.2 1) := by
  obtain ⟨D, hD⟩ := timed R h
  obtain ⟨ht₀, hj⟩ := ordinary hD h
  have hf := D.transverse_height (hc 0) D.chart ht₀
  refine ⟨⟨hc 0, hc 1⟩, hf, ⟨D.chart, transverse_sheet hD hm h (q.property.2 _ _), ht₀, hj⟩, ?_⟩
  obtain ⟨C⟩ := double_chart (p := q) hr
  have he : ![q.val.2 0, q.val.2 1] = q.val.2 := by funext i; fin_cases i <;> rfl
  rw [he]
  exact ⟨q, rfl, hr, C, morse C hr hc R hm h⟩

theorem ae_passage (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 11 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e cut a 1 fun B q =>
      B.IsBranch q.val.1 (q.val.2 0) → ¬B.IsBranch q.val.1 (q.val.2 1) ∧
        ordinaryMixedPassage (A := B) q.val.1 (q.val.2 0) (q.val.2 1) := by
  have h₅ : 5 ≤ d := by omega
  filter_upwards [ae_tests F e hb hd, ae_resolved F e hb (d := d) (by omega),
    ae_morse_sheet F e hb h₅, Confluence.ae_pair F e hb h₅] with a ha hb' hm hp
  intro hu B q hc act br
  obtain ⟨j, hj, mj⟩ := covers F (hc 0)
  obtain ⟨l, hl, ml⟩ := covers F (hc 1)
  obtain ⟨b, r, ⟨R⟩⟩ := hb' hu _ _ (hc 0) (act 0) br j hj mj
  have h := ha hu q hc act j hj l hl mj ml
  have hr : B.IsRegularMultipleAtTime q.val.1 q.val.2 :=
    by_contra fun hf => ((hp hu q hc act hf).1 0).1 br
  refine ⟨separate R ml h, passage hr ?_ R ml h⟩
  intro i hi
  let ρ := Equiv.swap (0 : Fin 2) i
  let p : B.multiple 2 := ⟨(q.val.1, q.val.2 ∘ ρ), q.property.1.comp ρ.injective,
    fun _ _ => q.property.2 _ _⟩
  have h₀ : B.IsHeightCritical p.val.1 (p.val.2 0) := by
    change B.IsHeightCritical q.val.1 (q.val.2 (ρ 0))
    rwa [show ρ 0 = i from Equiv.swap_apply_left _ _]
  have hn := (hm hu p (fun i => hc (ρ i)) (fun i => act (ρ i)) h₀).2.1 i
  exact hn (by change B.IsBranch q.val.1 (q.val.2 (ρ i))
               rwa [show ρ i = 0 from Equiv.swap_apply_right _ _])

end Contact

end

end ExoticS4.Movie.BranchJet

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M}

open MeasureTheory SpatialJets

local notation "V" => FlagAmbientSpace
variable {Φ : Diffeotopy 𝓘(ℝ, V) ∞ V} {h : m.surface.RealizesIsotopyRelEnds n.surface Φ}
  (w : (ofIsotopy Φ h).Window)

open BranchJet FlagConfiguration FlagNormals

/-! ## Branch and separate-sheet coincidences in the supported motion -/

section

/-- Transverse passage of a branch through a separate sheet (F l.587–601). -/
structure RegularContacts (B : FlagFamily M) : Prop where
  passage : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ B.core, ∀ q ∈ B.core, p ≠ q → B.IsBranch s p →
    B.projection s p = B.projection s q → s ∈ Ioo (0 : ℝ) 1 ∧ ¬B.IsBranch s q ∧
      ordinaryMixedPassage (A := B) s p q

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
theorem RegularContacts.ordinary {B : FlagFamily M} (h : RegularContacts B)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ho : B.IsNonexceptional s)
    (q : B.multiple 2) (ht : q.val.1 = s) (hc : ∀ i, q.val.2 i ∈ B.core) (i : Fin 2) :
    ¬B.IsBranch s (q.val.2 i) := by
  subst s
  intro hb
  obtain ⟨j, hj⟩ := exists_ne i
  have ne := q.property.1.ne hj.symm
  obtain ⟨hi, hn, hp⟩ := h.passage _ hs _ (hc i) _ (hc j) ne hb (q.property.2 _ _)
  apply no_exception (a := configuration q hc) hi ho .branchThroughSheet
  refine ⟨q.val.2 i, q.val.2 j, ?_, ne, q.property.2 _ _, hb, hn, hp⟩
  rw [(configuration_lists q hc).1]
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    rcases (show l = i ∨ l = j by omega) with e | e
    · exact Or.inl (congrArg q.val.2 e)
    · exact Or.inr (congrArg q.val.2 e)
  · rintro (h | h)
    · exact ⟨i, h.symm⟩
    · exact ⟨j, Eq.symm h⟩

theorem Window.ae_contacts {ι : Type*} [Fintype ι] {d : ℕ} (hd : 11 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        RegularContacts ((ofIsotopy Φ h).perturb hu).family := by
  filter_upwards [Contact.ae_passage (ofIsotopy Φ h).family e hb hd] with a ha
  intro hu hf
  constructor
  intro s ht p hp q hq hn hbr he
  let B := ((ofIsotopy Φ h).perturb hu).family
  have inj : Injective ![p, q] := by
    intro i j hi
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hn hi).elim | exact (hn hi.symm).elim
  have eq (i j : Fin 2) : B.projection s (![p, q] i) = B.projection s (![p, q] j) := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact he | exact he.symm
  let u : B.multiple 2 := ⟨(s, ![p, q]), inj, eq⟩
  have core (i : Fin 2) : u.val.2 i ∈ B.core := by
    fin_cases i
    · exact hp
    · exact hq
  have act := (w.active_or_ordinaryTangents hu hf u ht core).resolve_right
    fun h₀ => (h₀.regular_pair 0).1 hbr
  exact ⟨w.time_interior (act 0), ha hu u core
    (fun i => show _ ∈ support (b ∘ e) from hs.symm ▸ act i) hbr⟩

theorem Window.ae_movingBranches {ι : Type*} [Fintype ι] {d : ℕ} (hd : 5 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        let B := ((ofIsotopy Φ h).perturb hu).family
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ B.core, B.IsBranch s p →
          w.Moving s (B.height s p) → Classified B s p := by
  filter_upwards [ae_classified (ofIsotopy Φ h).family e hb hd,
    w.ae_morseBranchRegular (d := d) (by omega) e hb hs] with a ha hr
  intro hu hf B s ht p hp hbr hmv
  have act := (w.moving_iff hu hf ht hp).mp hmv
  exact ha hu s p hp (show _ ∈ support (b ∘ e) from hs.symm ▸ act) hbr
    (fun hc => (hr hu hf s ht p hp hc hbr).1)

end

/-! ## All local tests away from protected branch points -/

section

/-- All contact tests are global. Only the single-site branch charts
and classification still need a separate argument in the fixed region. -/
structure LocalTests (B : FlagFamily M) (active : ℝ → ℝ → Prop) : Prop extends
    RegularProjection B, RegularContacts B where
  critical_points : ∀ s ∈ Icc (0 : ℝ) 1, B.IsNonexceptional s → CriticalSlice B s
  double_curve : ∀ s ∈ Icc (0 : ℝ) 1, B.IsNonexceptional s → DoubleSlice B s
  branches : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ B.core, B.IsBranch s p →
    active s (B.height s p) → Classified B s p

theorem Window.ae_localTests {ι : Type*} [Fintype ι] {d : ℕ} (hd : 11 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        LocalTests ((ofIsotopy Φ h).perturb hu).family w.Moving := by
  filter_upwards [w.ae_regularProjection (d := d) (by omega) e hb hs,
    w.ae_contacts hd e hb hs, w.ae_criticalSlice (d := d) (by omega) e hb hs,
    w.ae_doubleSlice (d := d) (by omega) e hb hs, w.ae_movingBranches (d := d) (by omega) e hb hs]
    with a hr hc hm hd hb
  exact fun hu hf => ⟨hr hu hf, hc hu hf, hm hu hf, hd hu hf, hb hu hf⟩

end

/-! ## From the local tests to a generic comparison -/

section

variable {B : FlagFamily M} {active : ℝ → ℝ → Prop}

/-- At frozen branch points the remaining local test only asks for a
single actual ordinary chart. It imposes no raw Whitney rank at the ends. -/
def ProtectedBranches (B : FlagFamily M) (active : ℝ → ℝ → Prop) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ B.core, B.IsBranch s p → ¬active s (B.height s p) →
    ∃ β : FlagBranchChart B s p, Change.Ordinary β.reduced

/-- Ordinary configurations of equal height have the same support at regular times (F l.587–601).
-/
def DistinctLevels (B : FlagFamily M) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, B.IsNonexceptional s → ∀ a d : FlagConfiguration B,
    a.parameter = s → d.parameter = s → a.IsOrdinary → d.IsOrdinary →
    a.height = d.height → a.sources = d.sources

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
theorem frozen_classified {s : ℝ} {p : M} {β : FlagBranchChart B s p}
    (h : Change.Ordinary β.reduced) : Classified B s p := by
  have ho (α : FlagBranchChart B s p) : Change.Ordinary α.reduced := by
    obtain ⟨e⟩ := change α β
    exact e.ordinary h
  exact ⟨⟨β⟩, fun α => .inl (ho α), fun α hf => ((ho α).1 hf.1).elim,
    fun _ α hh => ((ho α).2 hh.2.1).elim⟩

theorem LocalTests.ordinary (h : LocalTests B active)
    (hp : ProtectedBranches B active) (ha : ∀ s t, active s t → s ∈ Ioo (0 : ℝ) 1)
    (hl : DistinctLevels B) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ho : B.IsNonexceptional s) :
    RegularFlagSlice B s := by
  have h₁ := h.critical_points s hs ho
  have h₂ := h.slice s hs ho
  refine ⟨?_, fun _ hq hc => (h₁.ordinary hq hc).2, ?_, h₂.triple, h₂.fixed_rank,
    h₂.no_quadruple, hl s hs ho⟩
  · intro p hcore he
    by_cases hc : B.IsHeightCritical s p
    · exact (h₁.ordinary hcore hc).1
    have hb := he.resolve_right hc
    by_cases hm : active s (B.height s p)
    · exact (h.branches s hs p hcore hb hm).ordinary (ha _ _ hm) hcore hb hc ho
    obtain ⟨β, hβ⟩ := hp s hs p hcore hb hm
    exact Or.inr ⟨hb, hc, β, hβ⟩
  · intro q ht hcore
    have hi := h.toRegularContacts.ordinary hs ho q ht hcore
    have hr : B.IsRegularMultipleAtTime q.val.1 q.val.2 := by
      rw [ht]
      exact h₂.fixed_rank 1 le_rfl (by decide) q ht hcore
    obtain ⟨D⟩ := double_chart (p := q) hr
    exact ⟨fun i => ⟨hi i, h₁.double q ht hcore i⟩, D, h.double_curve s hs ho q ht hcore hi D⟩

theorem LocalTests.generic (h : LocalTests B active)
    (hp : ProtectedBranches B active) (ha : ∀ s t, active s t → s ∈ Ioo (0 : ℝ) 1)
    (hl : DistinctLevels B) (hf : (univ : Set (ExceptionalPoint B)).Finite)
    (hi : Injective (fun q : ExceptionalPoint B => q.parameter)) : FlagGeneric B := by
  have branches (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : M) (hc : p ∈ B.core)
      (hb : B.IsBranch s p) : Classified B s p := by
    by_cases hm : active s (B.height s p)
    · exact h.branches s hs p hc hb hm
    obtain ⟨_, ht⟩ := hp s hs p hc hb hm
    exact frozen_classified ht
  obtain ⟨hd, ht, hr, hq, hs, hn, htp⟩ := h.multiples
  obtain ⟨hb, hm, hc⟩ := h.critical
  exact ⟨h.ordinary hp ha hl, fun s hs p hp he => (branches s hs p hp he).charts,
    hd, ht, hr, hq, hs, hn, fun s hs p hp β => (branches s hs p hp (actual_branch β)).typical β,
    fun s hs p hp q hq ne br _ eq => (h.passage s hs p hp q hq ne br eq).2.2,
    h.mm6_passage, fun s hs p hp β => (branches s hs p hp (actual_branch β)).fold β,
    htp, hb, hm, fun s hs p hp he β => (branches s hs p hp (actual_branch β)).horizontal he β,
    hc, h.confluence_height_tangent, hf, hi⟩

end

end ExoticS4.Movie.SmoothDiagramMovie.Motion
