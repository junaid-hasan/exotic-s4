module

public import ExoticS4.Lib.Movie.Completeness.Limits.Parameters
public import ExoticS4.Lib.Movie.MM11CriticalHeights
public import ExoticS4.Lib.Movie.FlagMorseSheetCollision

/-! # Separation at mixed Morse events (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "DMap" => (V →L[ℝ] Q)
local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {j p : M} {r : ℝ}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## A common projective coordinate for kernels along converging sheets -/

section

namespace Approach

variable {A : Approach G} {D L : Test} {a e : A.Sheet}

theorem kernel_coordinate {D : V →L[ℝ] Y} {v : Bool} {n : Y →L[ℝ] ℝ}
    (hn : n (D (basis (!v))) ≠ 0) (hd : ¬Injective D) :
    D (dir v (-n (D (basis v)) / n (D (basis (!v))))) = 0 := by
  let r := -n (D (basis v)) / n (D (basis (!v)))
  have h₀ : n (D (dir v r)) = 0 := by
    rw [dir, map_add, map_smul, map_add, map_smul, smul_eq_mul]
    unfold r
    rw [div_mul_cancel₀ _ hn, add_neg_cancel]
  rw [injective_iff_map_eq_zero] at hd
  push Not at hd
  obtain ⟨w, hw, ne⟩ := hd
  have h := expand v r w
  rw [h, map_add, map_smul, map_smul] at hw
  have hz := congrArg n hw
  rw [map_add, map_smul, map_smul, h₀, smul_zero, zero_add, map_zero] at hz
  rw [(smul_eq_zero.mp hz).resolve_right hn, zero_smul, add_zero] at h
  have hi : axis v w ≠ 0 := fun e => ne (h.trans (by rw [e, zero_smul]))
  rw [(smul_eq_zero.mp hz).resolve_right hn, zero_smul, add_zero] at hw
  exact (smul_eq_zero.mp hw).resolve_left hi

theorem kernel_limit {D : V →L[ℝ] Y} {f : ℕ → V →L[ℝ] Y}
    (hf : Tendsto f A.along (𝓝 D)) (hd : D ≠ 0)
    (hi : ∀ᶠ k in A.along, ¬Injective (f k)) :
    ∃ (v : Bool) (r : ℝ) (u : ℕ → ℝ), Tendsto u A.along (𝓝 r) ∧ D (dir v r) = 0 ∧
      ∀ᶠ k in A.along, f k (dir v (u k)) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, D (basis (!v)) ≠ 0 := by
    by_contra! h
    apply hd
    refine ContinuousLinearMap.ext fun w => ?_
    have he : w = w.1 • basis (!false) + w.2 • basis (!true) := by ext <;> simp [basis]
    rw [he, map_add, map_smul, map_smul, h, h, smul_zero, smul_zero, zero_add, zero_apply]
  obtain ⟨n, _, he⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hv)
  have hn : n (D (basis (!v))) ≠ 0 := he.symm ▸ norm_ne_zero_iff.mpr hv
  let R (L : V →L[ℝ] Y) := -n (L (basis v)) / n (L (basis (!v)))
  have ht (w : V) : Tendsto (fun k => n (f k w)) A.along (𝓝 (n (D w))) :=
    (n.continuous.tendsto _).comp (((ContinuousLinearMap.apply ℝ Y w).continuous.tendsto _).comp hf)
  have hu : Tendsto (R ∘ f) A.along (𝓝 (R D)) := (ht _).neg.div (ht _) hn
  have hz : ∀ᶠ k in A.along, f k (dir v (R (f k))) = 0 :=
    (((ht _).eventually_ne hn).and hi).mono fun _ h => kernel_coordinate h.1 h.2
  refine ⟨v, _, _, hu, ?_, hz⟩
  have hc : Continuous (fun z : (V →L[ℝ] Y) × V => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hv' := (hc.tendsto _).comp
    (hf.prodMk_nhds (((smooth_dir v).continuous.tendsto _).comp hu))
  exact tendsto_nhds_unique (hv'.congr' hz) tendsto_const_nhds

theorem Sheet.slope_limit (a : A.Sheet) (hm : a.center ∈ (c j).source) :
    Tendsto (fun n => slope B j (A.time n, c j (a.point n))) A.along
      (𝓝 (slope B j (A.t, c j a.center))) :=
  (smooth_slope B j (x := (A.t, c j a.center)) ((c j).map_source hm)).continuousAt.tendsto.comp
    (A.tends.prodMk_nhds (a.chart hm))

end Approach

end

/-! ## Closure of the source critical and projection branch conditions -/

section

namespace Approach

variable {A : Approach G} {D : Test} {a : A.Sheet}

/-- An approaching critical point of the physical height (F l.587–601). -/
def Critical (a : A.Sheet) : Prop :=
  ∀ᶠ n in A.along, B.IsHeightCritical (A.time n) (a.point n)

/-- An approaching branch of the spatial projection (F l.587–601). -/
def Branch (a : A.Sheet) : Prop :=
  ∀ᶠ n in A.along, B.IsBranch (A.time n) (a.point n)

theorem Critical.limit (h : Critical a) : B.IsHeightCritical A.t a.center := by
  have hm := mem_chart_source V a.center
  have hc : Continuous (fun D : DMap => ht.comp D) := continuous_const.clm_comp continuous_id
  have he : ∀ᶠ n in A.along, ht.comp (slope B a.center (A.time n, c a.center (a.point n))) = 0 :=
    ((a.source hm).and h).mono fun _ h => SpatialJets.critical h.1 h.2
  rw [critical_iff, ← slope_center]
  exact tendsto_nhds_unique (((hc.tendsto _).comp (a.slope_limit hm)).congr' he) tendsto_const_nhds

theorem Branch.kernel (h : Branch a) (hm : a.center ∈ (c j).source) :
    ∃ (v : Bool) (r : ℝ) (u : ℕ → ℝ), Tendsto u A.along (𝓝 r) ∧
      slope B j (A.t, c j a.center) (dir v r) = 0 ∧
      ∀ᶠ k in A.along, slope B j (A.time k, c j (a.point k)) (dir v (u k)) = 0 :=
  kernel_limit (a.slope_limit hm) (slope_ne B A.t hm)
    (((a.source hm).and h).mono fun _ h => slope_singular h.1 h.2)

theorem Branch.limit (h : Branch a) : B.IsBranch A.t a.center := by
  obtain ⟨v, r, _, _, hz, _⟩ := h.kernel (mem_chart_source V _)
  rw [slope_center] at hz
  exact fun hi => dir_ne v r (injective_mvfderiv_iff.mpr hi (hz.trans (map_zero _).symm))

theorem Branch.fits (h : Branch a) (ha : G.active A.t a.center) : Fits a {a.center} := by
  obtain ⟨j, hj, hm⟩ := G.covers _ a.core
  obtain ⟨v, r, u, hu, _, hz⟩ := h.kernel hm
  let w : A.Track (branch v) := ⟨fun _ => a, fun _ => j, u, r, hu,
    fun _ => hj, fun _ => hm, fun (i l : Fin 1) _ => Subsingleton.elim i l,
    fun _ => ha, mem_univ _, hz⟩
  exact ⟨.ramification v, w, rfl, (Setup.range_one (fun _ => a.center)).symm⟩

theorem no_critical_branch (h : Critical a) (hb : Branch a) : False := by
  let p := a.center
  obtain ⟨_, y, _, hr⟩ := G.tests.critical.2.1 _ A.interval _ a.core h.limit hb.limit
  let F (x : S) := ((morseRows y (slope B p x)).1,
    (ht (slope B p x east), ht (slope B p x north)))
  have hs : ContDiffAt ℝ ∞ F (A.t, c p p) := by
    have sm := smooth_slope B p (x := (A.t, c p p)) (mem_chart_target _ _)
    exact ((smooth_morseRows y).contDiffAt.comp _ sm).fst.prodMk
      ((ht.contDiff.contDiffAt.comp _ (sm.clm_apply contDiffAt_const)).prodMk
        (ht.contDiff.contDiffAt.comp _ (sm.clm_apply contDiffAt_const)))
  have hi : Injective (fderiv ℝ F (A.t, c p p)) :=
    ((isInvertible_iff_surjective_of_finrank_eq rfl).mpr hr).injective
  have zero (t : ℝ) (q : M) (hq : q ∈ (c p).source) (hc : B.IsHeightCritical t q)
      (he : B.IsBranch t q) : F (t, c p q) = 0 := by
    have hh := SpatialJets.critical hq hc
    exact Prod.ext (congrArg (@Prod.fst ℝ ℝ) (morseRows_zero y (slope_singular hq he)))
      (Prod.ext (DFunLike.congr_fun hh east) (DFunLike.congr_fun hh north))
  have hm := mem_chart_source V p
  have hx := A.tends.prodMk_nhds (a.chart hm)
  have hz : ∀ᶠ n in A.along, F (A.time n, c p (a.point n)) = F (A.t, c p p) :=
    ((a.source hm).and (h.and hb)).mono fun n hn => (zero _ _ hn.1 hn.2.1 hn.2.2).trans
      (zero _ _ hm h.limit hb.limit).symm
  obtain ⟨n, hn, he⟩ := (A.avoids.and (A.no_injective_limit hx hs hi hz)).exists
  exact hn (congrArg Prod.fst he)

end Approach

end

/-! ## Birth–death points cannot accumulate on the source -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet}

open BirthDeath

theorem Critical.classify (h : Critical a) :
    MorseHeight B A.t a.center ∨ B.IsHeightBirthDeath A.t a.center := by
  by_cases hp : G.active A.t a.center
  · exact A.controls.height _ _ hp h.limit
  · exact .inl ((G.frozen _ A.interval _ hp).morse a.core h.limit)

theorem Critical.nonzero (h : Critical a) (hm : a.center ∈ (c j).source) :
    fderiv ℝ (fderiv ℝ (B.heightInChart j A.t)) (c j a.center) ≠ 0 := by
  intro hz
  have h₀ (v w : V) :
      fderiv ℝ (fderiv ℝ (B.heightInChart a.center A.t)) (c a.center a.center) v w = 0 := by
    refine (second_change hm (SpatialJets.critical hm h.limit) v w).trans ?_
    refine (hess ht B j A.t ((c j).map_source hm) _ _).symm.trans ?_
    exact DFunLike.congr_fun (DFunLike.congr_fun hz _) _
  rcases h.classify with ⟨_, _, hi⟩ | ⟨_, v, w, _, hw, _⟩
  · exact one_ne_zero (congrArg Prod.fst (isInvertible_iff_separatingLeft.mp hi east (h₀ east)))
  · apply hw
    rw [flagHessian, iteratedFDeriv_two_apply]
    exact h₀ _ _

theorem no_birth (h : ∀ᶠ n in A.along, B.IsHeightBirthDeath (A.time n) (a.point n)) :
    False := by
  have hc : Critical a := h.mono fun _ h => h.1
  obtain ⟨j, hj, hm⟩ := G.covers _ a.core
  let H (z : S) := fderiv ℝ (fderiv ℝ (B.heightInChart j z.1)) z.2
  have hs : ContDiffAt ℝ ∞ H (A.t, c j a.center) :=
    (smooth_gradient (smooth_height B j ((c j).map_source hm))).fderiv_slice (by simp)
  have hi : ∀ᶠ n in A.along, ¬Injective (H (A.time n, c j (a.point n))) := by
    filter_upwards [h, a.source hm] with n hn hv
    obtain ⟨v, hv', hz⟩ := Setup.null_vector hn
    intro hinj
    apply change_nonzero hv hv'
    apply hinj
    rw [map_zero]
    have h' := null_change hv ((critical_iff B _ _).mp hn.1) hz
    exact ContinuousLinearMap.ext fun w => (hess ht B _ _ ((c j).map_source hv) _ w).trans
      (DFunLike.congr_fun h' w)
  obtain ⟨b, r, u, hu, h₀, hk⟩ := kernel_limit
    (hs.continuousAt.tendsto.comp (A.tends.prodMk_nhds (a.chart hm))) (hc.nonzero hm) hi
  have ha : G.active A.t a.center := by
    by_contra hn
    obtain ⟨_, _, hr⟩ := (G.frozen _ A.interval _ hn).morse a.core hc.limit
    obtain ⟨w, hw⟩ := (change_bijective hm).2 (dir b r)
    apply dir_ne b r
    rw [← hw]
    suffices w = 0 by rw [this, map_zero]
    apply isInvertible_iff_separatingLeft.mp hr
    intro v
    refine (second_change hm (SpatialJets.critical hm hc.limit) w v).trans ?_
    change ht ((atChart B.projection j A.t (c j a.center)).2.2
      (transitionD a.center j w) (transitionD a.center j v)) = 0
    rw [hw]
    exact (hess ht B _ _ ((c j).map_source hm) _ _).symm.trans (DFunLike.congr_fun h₀ _)
  have hz : ∀ᶠ n in A.along, BirthDeath.rows (dir b (u n)) (fun _ =>
      atChart B.projection j (A.time n) (c j (a.point n))) = 0 := by
    filter_upwards [a.source hm, hc, hk] with n hv hg hh
    exact Prod.ext (SpatialJets.critical hv hg) (ContinuousLinearMap.ext fun w =>
      (hess ht B _ _ ((c j).map_source hv) _ w).symm.trans (DFunLike.congr_fun hh w))
  let v : A.Track (birth b) := ⟨fun _ => a, fun _ => j, u, r, hu,
    fun _ => hj, fun _ => hm, fun (i l : Fin 1) _ => Subsingleton.elim i l,
    fun _ => ha, mem_univ _, hz⟩
  exact v.exclude (count_birth b) (A.transverse.regular (.inl (.birth b)))

end Approach

end

/-! ## Separating the critical values of one sheet -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet}

open BirthDeath

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]

theorem equal_of_immersion {F : X → Y} {x y : ℕ → X} {z : X}
    (hx : Tendsto x A.along (𝓝 z)) (hy : Tendsto y A.along (𝓝 z))
    (hs : ContDiffAt ℝ ∞ F z) (hi : Injective (fderiv ℝ F z))
    (he : ∀ᶠ n in A.along, F (x n) = F (y n)) :
    ∀ᶠ n in A.along, x n = y n := by
  obtain ⟨ρ, _, hr⟩ := exists_smooth_local_leftInverse hs hi
  filter_upwards [hx.eventually hr, hy.eventually hr, he] with n h₁ h₂ en
  exact h₁.symm.trans ((congrArg ρ en).trans h₂)

theorem equal_in_fibre {F : X × Y → Z} {t : ℕ → X} {x y : ℕ → Y} {z : X × Y}
    (ht : Tendsto t A.along (𝓝 z.1)) (hx : Tendsto x A.along (𝓝 z.2))
    (hy : Tendsto y A.along (𝓝 z.2)) (hs : ContDiffAt ℝ ∞ F z)
    (hi : Injective (fderiv ℝ (fun w => F (z.1, w)) z.2))
    (he : ∀ᶠ n in A.along, F (t n, x n) = F (t n, y n)) :
    ∀ᶠ n in A.along, x n = y n := by
  let K (w : X × Y) := (w.1, F w)
  have hk : ContDiffAt ℝ ∞ K z := contDiffAt_fst.prodMk hs
  have hd : Injective (fderiv ℝ K z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h := (hasFDerivAt_fst.prodMk (hs.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (fun w => (w.1, F w)) z = _ at h
    rw [show fderiv ℝ K z = _ from h] at hv
    have h₁ : v.1 = 0 := congrArg Prod.fst hv
    refine Prod.ext h₁ (hi ?_)
    rw [Prod.snd_zero, map_zero, fderiv_slice_right (hs.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,
      show inr ℝ X Y v.2 = v from Prod.ext h₁.symm rfl]
    exact congrArg Prod.snd hv
  exact (equal_of_immersion (ht.prodMk_nhds hx) (ht.prodMk_nhds hy) hk hd
    (he.mono fun n h => Prod.ext rfl h)).mono fun _ h => congrArg Prod.snd h

theorem critical_tie (ha : Critical a) (hb : Critical b)
    (hc : b.center = a.center) (he : Tie a b) :
    ∀ᶠ n in A.along, a.point n = b.point n := by
  let p := a.center
  have hm := mem_chart_source V p
  have hm' : b.center ∈ (c p).source := hc.symm ▸ hm
  have h₁ := a.chart hm
  have h₂ : Tendsto (fun n => c p (b.point n)) A.along (𝓝 (c p p)) := by
    simpa only [hc] using b.chart hm'
  have hz (q : A.Sheet) (hq : q.center ∈ (c p).source) (h : Critical q) :
      ∀ᶠ n in A.along, gradient (B.heightInChart p) (A.time n, c p (q.point n)) = 0 := by
    filter_upwards [q.source hq, h] with n hn he
    exact (grad B p _ ((c p).map_source hn)).trans (SpatialJets.critical hn he)
  have hg := hz a hm ha
  have hh := hz b hm' hb
  suffices h : ∀ᶠ n in A.along, c p (a.point n) = c p (b.point n) by
    filter_upwards [h, a.source hm, b.source hm'] with n hn ha hb
    exact (c p).injOn ha hb hn
  rcases ha.classify with ⟨_, _, hr⟩ | h
  · exact equal_in_fibre (z := (A.t, c p p)) A.tends h₁ h₂
      (smooth_gradient (smooth_height B p (mem_chart_target _ _))) hr.injective
      ((hg.and hh).mono fun n h => h.1.trans h.2.symm)
  · obtain ⟨W', hW, hi⟩ := h.eventually_injOn_critical_height
    filter_upwards [h₁.eventually_mem hW, h₂.eventually_mem hW, A.tends.eventually hi, hg, hh,
      a.source hm, b.source hm', he] with n h₁ h₂ hi hg hh hu hv he
    apply hi ⟨h₁, hg⟩ ⟨h₂, hh⟩
    rwa [heightInChart, heightInChart, (c p).left_inv hu, (c p).left_inv hv]

end Approach

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest FlagFamily BranchJet

variable {B : FlagFamily M} {p : M} {r : ℝ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m l : ℕ}

open FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## Rolle estimates on a shrinking segment in the source plane -/

section

namespace Approach

variable {A : Approach G}

omit [NormedSpace ℝ X] in
theorem uniform {K : Set X} (hk : IsCompact K) {f : ℕ → X → Prop}
    (h : ∀ x ∈ K, ∀ u : ℕ → X, Tendsto u A.along (𝓝 x) → ∀ᶠ n in A.along, f n (u n)) :
    ∀ᶠ n in A.along, ∀ x ∈ K, f n x := by
  by_contra hn
  have hf := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  simp only [not_forall, exists_prop] at hf
  obtain ⟨u, hu⟩ := choose_near hf
  obtain ⟨x, hx, ht⟩ := compact_limit hk (hu.mono fun _ hu => hu.1)
  obtain ⟨n, hn, he⟩ := (hu.and (h x hx u ht)).exists
  exact hn.2 he

theorem between {x y : ℕ → X} {p : X} (hx : Tendsto x A.along (𝓝 p))
    (hy : Tendsto y A.along (𝓝 p)) {r : ℕ → ℝ}
    (hr : ∀ᶠ n in A.along, r n ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => x n + r n • (y n - x n)) A.along (𝓝 p) := by
  obtain ⟨t, _, ht⟩ := compact_limit isCompact_Icc hr
  simpa only [sub_self, smul_zero, add_zero] using hx.add (ht.smul (hy.sub hx))

theorem rolle_segment {F : X → ℝ} {x y : ℕ → X} {p : X}
    (hf : ContDiffAt ℝ ∞ F p) (hx : Tendsto x A.along (𝓝 p))
    (hy : Tendsto y A.along (𝓝 p)) (he : ∀ᶠ n in A.along, F (x n) = F (y n)) :
    ∃ r : ℕ → ℝ, (∀ᶠ n in A.along, r n ∈ Ioo (0 : ℝ) 1) ∧
      ∀ᶠ n in A.along, fderiv ℝ F (x n + r n • (y n - x n)) (y n - x n) = 0 := by
  let z n (t : ℝ) := x n + t • (y n - x n)
  have hd : ∀ᶠ n in A.along, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F (z n t) := by
    apply uniform isCompact_Icc
    intro t _ u hu
    have ht : Tendsto (fun n => z n (u n)) A.along (𝓝 p) := by
      simpa only [z, sub_self, smul_zero, add_zero] using hx.add (hu.smul (hy.sub hx))
    have hc : ContDiffAt ℝ 1 F p := hf.of_le (by simp)
    exact ht.eventually ((hc.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero)
  have h : ∀ᶠ n in A.along, ∃ t ∈ Ioo (0 : ℝ) 1, fderiv ℝ F (z n t) (y n - x n) = 0 := by
    filter_upwards [hd, he] with n hn he
    have hD (t) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun t => F (z n t)) (fderiv ℝ F (z n t) (y n - x n)) t := by
      have hz : HasDerivAt (z n) (y n - x n) t := by
        simpa [z] using ((hasDerivAt_id' t).smul_const (y n - x n)).const_add (x n)
      exact (hn _ ht).hasFDerivAt.comp_hasDerivAt t hz
    exact exists_hasDerivAt_eq_zero zero_lt_one
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (by simpa [z] using he) (fun t h => hD _ (Ioo_subset_Icc_self h))
  obtain ⟨r, hr⟩ := choose_near h
  exact ⟨r, hr.mono fun _ h => h.1, hr.mono fun _ h => h.2⟩

end Approach

end

/-! ## Limiting direction of an equal-height chord -/

section

namespace Approach

variable {A : Approach G} {L : Test} {a b e : A.Sheet}

open BirthDeath

theorem chord_limit {F : X → ℝ} {x y v : ℕ → X} {p w : X} {l : ℕ → ℝ}
    (hf : ContDiffAt ℝ ∞ F p) (hx : Tendsto x A.along (𝓝 p))
    (hy : Tendsto y A.along (𝓝 p)) (hv : Tendsto v A.along (𝓝 w))
    (hl : ∀ᶠ n in A.along, l n ≠ 0 ∧ y n - x n = l n • v n)
    (he : ∀ᶠ n in A.along, F (x n) = F (y n)) : fderiv ℝ F p w = 0 := by
  obtain ⟨r, hr, h⟩ := rolle_segment hf hx hy he
  have ht := between hx hy (r := r) (hr.mono fun _ h => Ioo_subset_Icc_self h)
  have hs : ContDiffAt ℝ ∞ (fun z : X × X => fderiv ℝ F z.1 z.2) (p, w) :=
    ((hf.fderiv_right (m := ∞) (by simp)).comp (f := Prod.fst) _ contDiffAt_fst).clm_apply
      contDiffAt_snd
  apply tendsto_nhds_unique (hs.continuousAt.tendsto.comp (ht.prodMk_nhds hv))
  apply tendsto_const_nhds.congr'
  filter_upwards [hl, h] with n hn he
  nth_rw 2 [hn.2] at he
  rw [map_smul] at he
  exact ((smul_eq_zero.mp he).resolve_left hn.1).symm

theorem chord_gradient {f : ℝ → V → ℝ} {x y v w : ℕ → V} {p u z : V} {l : ℕ → ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry f) (A.t, p)) (hx : Tendsto x A.along (𝓝 p))
    (hy : Tendsto y A.along (𝓝 p)) (hv : Tendsto v A.along (𝓝 u))
    (hw : Tendsto w A.along (𝓝 z))
    (hl : ∀ᶠ n in A.along, l n ≠ 0 ∧ y n - x n = l n • v n)
    (he : ∀ᶠ n in A.along, fderiv ℝ (f (A.time n)) (x n) (w n) =
      fderiv ℝ (f (A.time n)) (y n) (w n)) :
    fderiv ℝ (fderiv ℝ (f A.t)) p u z = 0 := by
  let F (b : S × V) := gradient f b.1 b.2
  let J' : V →L[ℝ] S × V := (inl ℝ S V).comp (inr ℝ ℝ V)
  have hs : ContDiffAt ℝ ∞ F ((A.t, p), z) :=
    ((smooth_gradient (f := f) hf).comp (f := Prod.fst) ((A.t, p), z) contDiffAt_fst).clm_apply
      contDiffAt_snd
  have hh := chord_limit (A := A) hs ((A.tends.prodMk_nhds hx).prodMk_nhds hw)
    ((A.tends.prodMk_nhds hy).prodMk_nhds hw) ((J'.continuous.tendsto _).comp hv)
    (l := l) (by
      filter_upwards [hl] with n hn
      exact ⟨hn.1, Prod.ext (Prod.ext (by simp [J']) hn.2) (by simp [J'])⟩) he
  let g (a : V) := ((A.t, a), z)
  have hd : HasFDerivAt g J' p := by
    have h := ((hasFDerivAt_const A.t p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p)).prodMk
      (hasFDerivAt_const z p)
    exact h
  have h₁ := (hs.differentiableAt (by simp)).hasFDerivAt.comp p hd
  have h₂ := (((smooth_gradient (f := f) hf).comp (f := fun a => (A.t, a)) p
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
  have e := h₁.unique (h₂.clm_apply (hasFDerivAt_const z p))
  have ew := DFunLike.congr_fun e u
  rw [ContinuousLinearMap.comp_apply, hh] at ew
  simpa [BirthDeath.gradient, Function.comp_def, g] using ew.symm

end Approach

end

/-! ## An equal critical value cannot approach a non-null tangent -/

section

namespace Approach

variable {A : Approach G}

open Metric

theorem unit_limit [FiniteDimensional ℝ X] {x : ℕ → X}
    (h : ∀ᶠ n in A.along, x n ≠ 0) :
    ∃ (u : X) (v : ℕ → X) (l : ℕ → ℝ), ‖u‖ = 1 ∧ Tendsto v A.along (𝓝 u) ∧
      ∀ᶠ n in A.along, l n ≠ 0 ∧ x n = l n • v n := by
  let v n := ‖x n‖⁻¹ • x n
  have hv : ∀ᶠ n in A.along, v n ∈ sphere 0 1 := h.mono fun n hn => by
    simpa [v] using norm_smul_inv_norm (𝕜 := ℝ) hn
  obtain ⟨u, hu, ht⟩ := compact_limit (isCompact_sphere _ _) hv
  refine ⟨u, v, fun n => ‖x n‖, by simpa using hu, ht, ?_⟩
  exact h.mono fun n hn => ⟨norm_ne_zero_iff.mpr hn,
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) (x n)).symm⟩

theorem null_chord {f : ℝ → V → ℝ} {x y v : ℕ → V} {p u : V} {l : ℕ → ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry f) (A.t, p)) (hx : Tendsto x A.along (𝓝 p))
    (hy : Tendsto y A.along (𝓝 p)) (hv : Tendsto v A.along (𝓝 u))
    (hl : ∀ᶠ n in A.along, l n ≠ 0 ∧ y n - x n = l n • v n)
    (hc : ∀ᶠ n in A.along, fderiv ℝ (f (A.time n)) (x n) = 0)
    (he : ∀ᶠ n in A.along, f (A.time n) (x n) = f (A.time n) (y n)) :
    fderiv ℝ (fderiv ℝ (f A.t)) p u u = 0 := by
  obtain ⟨r, hr, h⟩ := rolle_segment hf (A.tends.prodMk_nhds hx) (A.tends.prodMk_nhds hy) he
  let z n := x n + r n • (y n - x n)
  have ht : Tendsto z A.along (𝓝 p) :=
    between hx hy (r := r) (hr.mono fun _ h => Ioo_subset_Icc_self h)
  apply chord_gradient hf hx ht hv hv (l := fun n => r n * l n)
  · filter_upwards [hr, hl] with n hn hv
    exact ⟨mul_ne_zero hn.1.ne' hv.1, by simp [z, hv.2, mul_smul]⟩
  have hF : ContDiffAt ℝ 1 (uncurry f) (A.t, p) := hf.of_le (by simp)
  have hd := (A.tends.prodMk_nhds ht).eventually (hF.eventually (by simp))
  filter_upwards [h, hc, hl, hd] with n hn hc hl hd
  have h₁ : (A.time n, x n) + r n • ((A.time n, y n) - (A.time n, x n)) =
      (A.time n, z n) := Prod.ext (by simp) rfl
  have h₂ : (A.time n, y n) - (A.time n, x n) = l n • ((0, v n) : S) :=
    Prod.ext (by simp) hl.2
  rw [h₁, h₂, map_smul] at hn
  rw [hc, zero_apply]
  exact (((DFunLike.congr_fun (fderiv_slice_right (hd.differentiableAt one_ne_zero)) (v n))).trans
    ((smul_eq_zero.mp hn).resolve_left hl.1)).symm

end Approach

end

/-! ## Exclusion of mixed critical-height exchanges -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet}

open BirthDeath

theorem separates {F : V → ℝ} {p u z : V}
    (hf : IsNondegenerateCriticalPoint F p)
    (hu : u ≠ 0) (hz : flagHessian F p z ≠ 0)
    (he : fderiv ℝ (fderiv ℝ F) p u u = 0)
    (he' : fderiv ℝ (fderiv ℝ F) p u z = 0) : False := by
  obtain ⟨_, _, hi⟩ := hf
  let H := fderiv ℝ (fderiv ℝ F) p
  have hn : H u ≠ 0 := fun h => hu (hi.injective (h.trans (map_zero _).symm))
  have hw : z ∈ (H u).ker := he'
  rw [kernel_line (surjective_iff_ne_zero.mpr hn)
    (by simp [FlagSourcePlane, Module.finrank_prod]) hu he] at hw
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
  apply hz
  rw [flagHessian, iteratedFDeriv_two_apply]
  simp [he]

/-- Two different sources in each approaching configuration (F l.587–601). -/
def Different (a b : A.Sheet) : Prop := ∀ᶠ n in A.along, a.point n ≠ b.point n

theorem Different.symm (h : Different a b) : Different b a := h.mono fun _ h => h.symm

theorem Critical.gap (h : Critical a) (hm : MorseHeight B A.t a.center)
    (hc : b.center = a.center) (hne : Different a b) (he : Tie a b)
    {v : ℕ → V} {z : V} (hv : Tendsto v A.along (𝓝 z))
    (hz : flagHessian (B.heightInChart a.center A.t) (c a.center a.center) z ≠ 0)
    (hd : ∀ᶠ n in A.along, ht (slope B a.center (A.time n, c a.center (b.point n)) (v n)) = 0) :
    False := by
  let p := a.center
  have hp := mem_chart_source V p
  have hp' : b.center ∈ (c p).source := hc.symm ▸ hp
  let f := B.heightInChart p
  let x n := c p (a.point n)
  let y n := c p (b.point n)
  have hx : Tendsto x A.along (𝓝 (c p p)) := a.chart hp
  have hy : Tendsto y A.along (𝓝 (c p p)) := by simpa only [hc] using b.chart hp'
  have hn : ∀ᶠ n in A.along, y n - x n ≠ 0 := by
    filter_upwards [hne, a.source hp, b.source hp'] with n hn ha hb
    exact sub_ne_zero.mpr fun h => hn ((c p).injOn ha hb h.symm)
  obtain ⟨u, w, l, hu, hw, hl⟩ := unit_limit (x := fun n => y n - x n) hn
  have hf : ContDiffAt ℝ ∞ (uncurry f) (A.t, c p p) := smooth_height B p (mem_chart_target _ _)
  have hg : ∀ᶠ n in A.along, fderiv ℝ (f (A.time n)) (x n) = 0 := by
    filter_upwards [h, a.source hp] with n hh ht
    exact (grad B p _ ((c p).map_source ht)).trans (SpatialJets.critical ht hh)
  apply separates hm (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)) hz
  · apply null_chord hf hx hy hw hl hg
    filter_upwards [he, a.source hp, b.source hp'] with n hh ha hb
    simpa only [f, heightInChart, x, y, (c p).left_inv ha, (c p).left_inv hb] using hh
  · apply chord_gradient hf hx hy hw hv hl
    filter_upwards [hd, hg, b.source hp'] with n hn hz hb
    rw [hz, zero_apply]
    exact ((DFunLike.congr_fun (grad B p _ ((c p).map_source hb)) _).trans hn).symm

end Approach

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ} {l : ℕ}

open SmoothDiagramMovie.Motion Confluence EventEquations

variable {G : Setup B}

/-! ## Critical points and branches converging to one source -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet}

open BirthDeath

theorem kernel_nonnull (h : B.MorseBranchKernelRegular s p) {v : V}
    (hv : v ≠ 0) (hz : B.projectedTangent s p v = 0) :
    flagHessian (B.heightInChart p s) (c p p) v ≠ 0 := by
  let F (z : S) := B.projection z.1 ((c p).symm z.2)
  have hs : ContDiffAt ℝ ∞ F (s, c p p) :=
    ((contDiffOn_family_chart B.smooth p).contDiffAt
      ((isOpen_univ.prod (c p).open_target).mem_nhds (x := (s, c p p))
        ⟨trivial, mem_chart_target _ _⟩)).fst
  have he : fderiv ℝ F (s, c p p) (0, v) = 0 :=
    (DFunLike.congr_fun (fderiv_slice_right (hs.differentiableAt (by simp))).symm v).trans
      ((DFunLike.congr_fun (slope_center B p s) v).trans hz)
  let w := ‖v‖⁻¹ • v
  have hw : fderiv ℝ F (s, c p p) (0, w) = 0 := by
    rw [show ((0, w) : S) = ‖v‖⁻¹ • ((0, v) : S) from Prod.ext (smul_zero _).symm rfl,
      map_smul, he, smul_zero]
  have ht := h w (norm_smul_inv_norm (𝕜 := ℝ) hv) hw
  let H := uncurry (B.heightInChart p)
  have eq : iteratedFDeriv ℝ 2 H (s, c p p) (fun _ => (0, w)) =
      flagHessian (B.heightInChart p s) (c p p) w := by
    rw [flagHessian, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    have hh : ContDiffAt ℝ ∞ H (s, c p p) := smooth_height _ _ (mem_chart_target _ _)
    have hd := acc_slice hh w 0
    simp only [acc, show ((0, (0 : V)) : S) = 0 from rfl, map_zero, add_zero] at hd
    exact hd
  intro hn
  apply ht
  apply eq.trans
  rw [flagHessian, iteratedFDeriv_two_apply] at hn ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hn ⊢
  simp [w, hn]

theorem Critical.no_branch_tie (h : Critical a) (hb : Branch b)
    (hc : b.center = a.center) (hne : Different a b) (he : Tie a b) : False := by
  have h₀ : B.IsBranch A.t a.center := hc ▸ hb.limit
  have hm := h.classify.resolve_right fun hd => G.tests.critical.1 _ A.interval _ a.core hd h₀
  have hk := (G.tests.critical.2.1 _ A.interval _ a.core h.limit h₀).1
  obtain ⟨l, r, u, hu, hz, hu'⟩ := hb.kernel
    (j := a.center) (hc.symm ▸ mem_chart_source _ _)
  rw [hc, slope_center] at hz
  exact h.gap hm hc hne he (((smooth_dir l).continuous.tendsto _).comp hu)
    (kernel_nonnull hk (dir_ne l r) hz)
    (hu'.mono fun _ h => (congrArg ht h).trans (map_zero _))

end Approach

end

/-! ## Two approaching sheets and their possible collision -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet}

/-- A pair of distinct sheets with a common projection (F l.587–601). -/
structure Cross (a b : A.Sheet) : Prop where
  different : Different a b
  same : Same a b

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem pair_mem {q : M} (hn : p ≠ q) (he : B.projection s p = B.projection s q) :
    (s, ![p, q]) ∈ B.multiple 2 := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hn h).elim | exact (hn h.symm).elim
  · intro i j
    fin_cases i <;> fin_cases j <;> first | exact he | exact he.symm | rfl

theorem Cross.symm (h : Cross a b) : Cross b a := ⟨h.different.symm, h.same.symm⟩

theorem Cross.member (h : Cross a b) :
    ∀ᶠ n in A.along, (A.time n, ![a.point n, b.point n]) ∈ B.multiple 2 :=
  (h.different.and h.same).mono fun _ h => pair_mem h.1 h.2

theorem pair_tends (a b : A.Sheet) :
    Tendsto (fun n => (A.time n, ![a.point n, b.point n])) A.along
      (𝓝 (A.t, ![a.center, b.center])) := by
  refine A.tends.prodMk_nhds (tendsto_pi_nhds.mpr ?_)
  intro i
  fin_cases i
  · exact a.tends
  · exact b.tends

theorem Cross.branch (h : Cross a b) (h₀ : b.center = a.center) :
    B.IsBranch A.t a.center :=
  B.isBranch_of_mem_closure_multiple_of_collision
    (mem_closure_of_tendsto (pair_tends a b) h.member) Fin.zero_ne_one h₀.symm

theorem Cross.core {q : B.multiple 2} (he : q.val = (A.t, ![a.center, b.center])) :
    ∀ i, q.val.2 i ∈ B.core := by
  intro i
  rw [he]
  fin_cases i
  · exact a.core
  · exact b.core

theorem frozen_tangents {q : B.multiple (k + 1)}
    (hs : q.val.1 = A.t) (hc : ∀ i, q.val.2 i ∈ B.core)
    (hn : ¬G.active A.t (q.val.2 0)) : B.OrdinaryTangents q.val.1 q.val.2 :=
  Setup.tangents (by rw [hs]; exact G.frozen _ A.interval _ hn) hc

theorem Cross.moving (h : Cross a b) (hn : b.center ≠ a.center)
    (ha : B.IsBranch A.t a.center ∨ B.IsHeightCritical A.t a.center) :
    G.active A.t a.center := by
  by_contra hm
  let q : B.multiple 2 := ⟨_, pair_mem hn.symm h.same.limit⟩
  have ht := (frozen_tangents (q := q) (A := A) rfl (Cross.core (a := a) (b := b) rfl)
    hm).regular_pair 0
  exact ha.elim ht.1 ht.2

theorem no_critical_cross (ha : Critical a) (h : Cross a b) : False := by
  by_cases hc : b.center = a.center
  · have hk := (G.tests.critical.2.1 _ A.interval _ a.core ha.limit (h.branch hc)).1
    have ht := MorseBranchKernelRegular.eventually_no_distinct_morseSheet
      (q := (A.t, ![a.center, b.center])) hc hk
    obtain ⟨n, hn, h₁, h₂, h₃⟩ := (h.different.and ((pair_tends a b).eventually ht |>.and
      (h.same.and ha))).exists
    exact hn (h₁ ⟨h₂.symm, h₃⟩).symm
  · exact hc ((fits_critical (h.moving hc (.inr ha.limit)) ha).full h.same)

theorem branch_cross_center (ha : Branch a) (h : Cross a b) : b.center = a.center := by
  by_contra hn
  exact hn ((ha.fits (h.moving hn (.inl ha.limit))).full h.same)

end Approach

end

end ExoticS4.Movie.EventLimits
