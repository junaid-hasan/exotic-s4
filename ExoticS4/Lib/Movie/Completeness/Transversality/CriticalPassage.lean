module

public import ExoticS4.Lib.Movie.Completeness.Transversality.CriticalBranch
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
public import ExoticS4.Lib.Movie.Completeness.Transversality.Projection

/-! # Regularity of Morse passages (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.CriticalProjection

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets MixedFlagSites

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)
local notation "Bilin" => (V →L[ℝ] V →L[ℝ] Q)
local notation "c" => chartAt V (M := M)
local notation "Rows" => (Dual × Dual)

/-! ## The four equations for a moving critical branch -/

section

/-- The spatial derivative in a chart along the family. -/
def slope (B : FlagFamily M) (j : M) (x : S) : DMap :=
  fderiv ℝ (B.projection x.1 ∘ (c j).symm) x.2

/-- The critical branch equations in a local chart (F l.587–601). -/
def system (B : FlagFamily M) (j : M) (b : Bool) (x : S × ℝ) : Rows :=
  equations b x.2 (slope B j x.1)

theorem smooth_slope (B : FlagFamily M) (j : M) {x : S} (hx : x.2 ∈ (c j).target) :
    ContDiffAt ℝ ∞ (slope B j) x := by
  have h := ((contDiffOn_family_chart B.smooth j).contDiffAt
    ((isOpen_univ.prod (c j).open_target).mem_nhds (x := x) ⟨trivial, hx⟩)).fst
  have h₁ : ContDiffAt ℝ ∞ (uncurry (fun z : S => B.projection z.1 ∘ (c j).symm)) (x, x.2) :=
    h.comp (x, x.2) (f := fun q : S × V => (q.1.1, q.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact h₁.fderiv (f := fun z : S => B.projection z.1 ∘ (c j).symm) contDiffAt_snd (by simp)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem slope_center (B : FlagFamily M) (p : M) (s : ℝ) :
    slope B p (s, c p p) = B.projectedTangent s p :=
  fderiv_comp_chartAt_symm

theorem smooth_system (B : FlagFamily M) (j : M) (b : Bool) {x : S × ℝ}
    (hx : x.1.2 ∈ (c j).target) :
    ContDiffAt ℝ ∞ (system B j b) x := by
  have hs := (smooth_slope B j (x := x.1) hx).comp x (f := Prod.fst) contDiffAt_fst
  exact ((contDiffAt_const.sub
    (contDiffAt_snd.smul contDiffAt_const)).clm_comp hs).prodMk
    (contDiffAt_const.clm_comp hs)

theorem slope_change (B : FlagFamily M) (s : ℝ) {j l : M} {w : V}
    (hj : w ∈ (c j).target) (hl : (c j).symm w ∈ (c l).source) :
    slope B j (s, w) =
      (slope B l (s, c l ((c j).symm w))).comp (fderiv ℝ (c l ∘ (c j).symm) w) := by
  have h := (c j).map_target hj
  have germ := EndpointWhitney.reading_chart_germ (B.projection s) h hl
  have sm := EndpointWhitney.smooth_reading_transition h hl
  rw [(c j).right_inv hj] at germ sm
  exact germ.fderiv_eq.trans (fderiv_comp (𝕜 := ℝ) (g := B.projection s ∘ (c l).symm)
    (f := c l ∘ (c j).symm) w
    ((smooth_projection B l s ((c l).map_source hl)).differentiableAt (by simp))
    (sm.differentiableAt (by simp)))

theorem GoodHessian.no_birth {B : FlagFamily M} {p : M} {s : ℝ} {b : Bool} {a : ℝ}
    (h : GoodHessian b a (B.projectedTangent s p) (second B s p)) :
    ¬B.IsHeightBirthDeath s p := by
  rintro ⟨_, v, _, hv, _, cubic, _⟩
  have hv₀ : v ≠ 0 := fun he => cubic (by simp [iteratedFDeriv_three_apply, he])
  apply h.1 v hv₀
  apply ContinuousLinearMap.ext
  intro w
  have hw := hv w
  rw [iteratedFDeriv_two_apply] at hw
  exact (hess ht B p s (mem_chart_target _ _) v w).symm.trans hw

end

/-! ## Physical projection minors in a nonzero pivot coordinate -/

section

/-- A vector spanning the kernel of the pivot differential. -/
def direction (b : Bool) (D : DMap) : V :=
  (-pivot b (D (0, 1)), pivot b (D (1, 0)))

/-- Sign of the planar coordinate permutation (F l.587–601). -/
def parity (b : Bool) : ℝ →L[ℝ] ℝ :=
  if b then -(ContinuousLinearMap.id ℝ ℝ) else ContinuousLinearMap.id ℝ ℝ

/-- The two components of a spatial covector (F l.587–601). -/
def components : Dual →L[ℝ] V :=
  (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : V)).prod
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : V))

theorem parity_involutive (b : Bool) (r : ℝ) : parity b (parity b r) = r := by
  cases b <;> simp [parity]

theorem onto_components : Surjective components := by
  rintro ⟨x, y⟩
  exact ⟨x • fst ℝ ℝ ℝ + y • snd ℝ ℝ ℝ, by simp [components]⟩

theorem smooth_direction (b : Bool) : ContDiff ℝ ∞ (direction b) := by
  unfold direction
  fun_prop

theorem direction_ne {b : Bool} {D : DMap} (h : (pivot b).comp D ≠ 0) :
    direction b D ≠ 0 := by
  intro he
  have hx : pivot b (D (1, 0)) = 0 := congrArg Prod.snd he
  have hy : pivot b (D (0, 1)) = 0 := neg_eq_zero.mp (congrArg Prod.fst he)
  apply h
  refine ContinuousLinearMap.ext fun v => ?_
  change pivot b (D v) = 0
  rw [← spatial_columns D v, map_add, map_smul, map_smul, hx, hy, smul_zero, smul_zero, add_zero]

theorem direction_kernel (b : Bool) (D : DMap) : pivot b (D (direction b D)) = 0 := by
  rw [← spatial_columns D, map_add, map_smul, map_smul]
  simp only [direction, smul_eq_mul]
  ring

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem minors (B : FlagFamily M) (p : M) (b : Bool) (s a : ℝ) (w : V) :
    let D := slope B p (s, w)
    let u := direction b D
    let L := equations b a D
    B.morseBranchMinors p b s w =
      ((parity b (L.1 u), L.2 u), components L.2) := by
  let D := slope B p (s, w)
  have h₁ : (transverse b a) (D (direction b D)) = other b (D (direction b D)) := by
    simp only [transverse, sub_apply, smul_apply, direction_kernel, smul_zero, sub_zero]
  have h₂ := spatial_columns D (direction b D)
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change (D (1, 0)).1 * (D (0, 1)).2.1 - (D (0, 1)).1 * (D (1, 0)).2.1 =
      parity b (transverse b a (D (direction b D)))
    rw [h₁, ← h₂, map_add, map_smul, map_smul]
    cases b <;> simp [direction, pivot, other, parity, flagCoordinate] <;> ring
  · have h₃ : pivot b (D (1, 0)) * ht (D (0, 1)) - pivot b (D (0, 1)) * ht (D (1, 0)) =
        ht (D (direction b D)) := by
      rw [← h₂, map_add, map_smul, map_smul]
      simp only [direction, smul_eq_mul]
      ring
    cases b <;> exact h₃

end

/-! ## The full moving critical gradient test in the preferred chart -/

section

/-- Transfer regularity of the four equations to the preferred source
chart. Both covectors transform with the same derivative (F l.599–601). -/
theorem system_rank (B : FlagFamily M) {s : ℝ} {p j : M} {b : Bool} {a : ℝ}
    (hj : p ∈ (c j).source) (hz : equations b a (B.projectedTangent s p) = 0)
    (h : Surjective (fderiv ℝ (fun q : (ℝ × (Fin 1 → V)) × ℝ =>
      equations b q.2 (slope B j (q.1.1, q.1.2 0))) ((s, fun _ => c j p), a))) :
    Surjective (fderiv ℝ (system B p b) ((s, c p p), a)) := by
  let X := (ℝ × (Fin 1 → V)) × ℝ
  let x : X := ((s, fun _ => c j p), a)
  let φ := c p ∘ (c j).symm
  let node (q : X) := q.1.2 0
  let g (q : X) : S × ℝ := ((q.1.1, φ (node q)), q.2)
  let R (q : X) (y : Rows) : Rows :=
    (y.1.comp (fderiv ℝ φ (node q)), y.2.comp (fderiv ℝ φ (node q)))
  have ex : g x = ((s, c p p), a) := by
    simp [g, x, φ, node, (c j).left_inv hj]
  have sm : ContDiffAt ℝ ∞ φ (node x) :=
    EndpointWhitney.smooth_reading_transition hj (mem_chart_source _ _)
  have hn : ContDiffAt ℝ ∞ node x :=
    ((proj (R := ℝ) (φ := fun _ : Fin 1 => V) 0).contDiff.comp contDiff_fst.snd).contDiffAt
  have hg : ContDiffAt ℝ ∞ g x :=
    (contDiffAt_fst.fst.prodMk (sm.comp x hn)).prodMk contDiffAt_snd
  have hf : ContDiffAt ℝ ∞ (system B p b) (g x) := by
    rw [ex]
    exact smooth_system B p b (mem_chart_target _ _)
  have zero : system B p b (g x) = 0 := by
    rw [ex]
    change equations b a (slope B p (s, c p p)) = 0
    rw [slope_center, hz]
  have smooth : ContDiffAt ℝ ∞ (uncurry R) (x, 0) := by
    have d := (sm.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).comp x hn
    have d' := d.comp (x, (0 : Rows)) (f := Prod.fst) contDiffAt_fst
    exact (contDiffAt_snd.fst.clm_comp d').prodMk (contDiffAt_snd.snd.clm_comp d')
  have eq : (fun q : X => equations b q.2 (slope B j (q.1.1, node q))) =ᶠ[𝓝 x]
      fun q => R q (system B p b (g q)) := by
    have mem : node x ∈ (c j).target := (c j).map_source hj
    have hp : (c j).symm (node x) ∈ (c p).source := by
      change (c j).symm (c j p) ∈ _
      rw [(c j).left_inv hj]
      exact mem_chart_source _ _
    filter_upwards [hn.continuousAt.eventually_mem ((c j).open_target.mem_nhds mem),
      (((c j).symm.continuousAt mem).comp (f := node) hn.continuousAt).eventually_mem
        ((c p).open_source.mem_nhds hp)] with q hq hq'
    rw [slope_change B _ hq hq']
    rfl
  have hr := rank_of_change (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp))
    zero (smooth.differentiableAt (by simp)) (fun _ => by simp [R]) eq h
  rwa [ex] at hr

theorem ae_system (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : 2 ≤ d) (sw : Bool) :
    ∀ᵐ a : P ∂Measure.addHaar, Active F e b a fun B s p =>
      ∀ t, equations sw t (B.projectedTangent s p) = 0 →
        Surjective (fderiv ℝ (system B p sw) ((s, c p p), t)) := by
  filter_upwards [ae_rank_atlas F e hb (k := 0) hd _ _ (smooth_slopeRows sw)
    (full_slopeRows sw).lift] with a ha
  intro hu B s p hp act t he
  obtain ⟨j, mem, rank⟩ := ha hu s (fun _ => p) (fun i k _ => by omega)
    (fun _ => hp) (fun _ => act)
  have hj : j = fun _ => j 0 := funext fun i => congrArg j (by omega)
  rw [hj] at rank
  exact system_rank B (mem 0) he (rank t trivial (equations_change (mem 0) he))

end

/-! ## Eliminating the pivot coefficient from the moving branch equations -/

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem differential_eval {x : X} {f : X → Dual} {L : X →L[ℝ] Dual}
    {v : X → V} (h : HasFDerivAt f L x) (hz : f x = 0) (hv : DifferentiableAt ℝ v x) :
    HasFDerivAt (fun w => f w (v w)) (L.flip (v x)) x := by
  simpa only [hz, zero_comp, zero_add] using h.clm_apply hv.hasFDerivAt

/-- Evaluating the first covector on a nonzero direction and retaining
the second preserves surjectivity at a simultaneous zero (F l.599–601). -/
theorem moving_submersion (b : Bool) {x : X} {g : X → Rows} {u : X → V}
    (hg : DifferentiableAt ℝ g x) (hz : g x = 0)
    (hu : DifferentiableAt ℝ u x) (hne : u x ≠ 0) (hr : Surjective (fderiv ℝ g x)) :
    let f (q : X) := (parity b ((g q).1 (u q)), components (g q).2)
    DifferentiableAt ℝ f x ∧ Surjective (fderiv ℝ f x) := by
  have h₁ := differential_eval hg.hasFDerivAt.fst (congrArg Prod.fst hz) hu
  have h₂ := ((parity b).hasFDerivAt.comp x h₁).prodMk
    (components.hasFDerivAt.comp x hg.hasFDerivAt.snd)
  refine ⟨h₂.differentiableAt, ?_⟩
  rintro ⟨r, v⟩
  obtain ⟨L, hL⟩ := unit_form hne
  obtain ⟨T, hT⟩ := onto_components v
  obtain ⟨w, hw⟩ := hr ((parity b r) • L, T)
  refine ⟨w, (DFunLike.congr_fun h₂.fderiv w).trans ?_⟩
  change (parity b ((fderiv ℝ g x w).1 (u x)), components (fderiv ℝ g x w).2) = (r, v)
  rw [hw]
  simp only [smul_apply, hL, smul_eq_mul, mul_one, parity_involutive, hT]

theorem moving_rank {B : FlagFamily M} {p : M} {s : ℝ} {b : Bool} {a : ℝ}
    (hp : (pivot b).comp (B.projectedTangent s p) ≠ 0)
    (hz : equations b a (B.projectedTangent s p) = 0)
    (hr : Surjective (fderiv ℝ (system B p b) ((s, c p p), a))) :
    let minor := B.morseBranchMinors p b
    Surjective (fderiv ℝ (fun z : S => ((minor z.1 z.2).1.1, (minor z.1 z.2).2)) (s, c p p)) := by
  let x : S × ℝ := ((s, c p p), a)
  let g := system B p b
  let u (q : S × ℝ) := direction b (slope B p q.1)
  let minor := B.morseBranchMinors p b
  let f (z : S) := ((minor z.1 z.2).1.1, (minor z.1 z.2).2)
  have sg : ContDiffAt ℝ ∞ g x := smooth_system B p b (mem_chart_target _ _)
  have su : ContDiffAt ℝ ∞ u x := (smooth_direction b).contDiffAt.comp _
    ((smooth_slope B p (x := x.1) (mem_chart_target _ _)).comp x (f := Prod.fst) contDiffAt_fst)
  have zero : g x = 0 := by
    change equations b a (slope B p (s, c p p)) = 0
    rw [slope_center, hz]
  have hne : u x ≠ 0 := by
    change direction b (slope B p (s, c p p)) ≠ 0
    rw [slope_center]
    exact direction_ne hp
  have eq : f ∘ Prod.fst = fun q : S × ℝ =>
      (parity b ((g q).1 (u q)), components (g q).2) := by
    funext q
    exact congrArg (fun z : V × V => (z.1.1, z.2)) (minors B p b q.1.1 q.2 q.1.2)
  have h := moving_submersion b (sg.differentiableAt (by simp)) zero
    (su.differentiableAt (by simp)) hne hr
  change DifferentiableAt ℝ (fun q => (parity b ((g q).1 (u q)), components (g q).2)) x ∧
    Surjective (fderiv ℝ (fun q => (parity b ((g q).1 (u q)), components (g q).2)) x) at h
  rw [← eq] at h
  have df : DifferentiableAt ℝ f x.1 := h.1.comp x.1
    (f := fun w => (w, a)) (differentiableAt_id.prodMk (differentiableAt_const a))
  have onto := h.2
  rw [fderiv_comp x df differentiableAt_fst] at onto
  exact Surjective.of_comp (f := ⇑(fderiv ℝ f x.1)) (g := ⇑(fderiv ℝ Prod.fst x)) onto

end

/-! ## Spatial Whitney rank at a critical source -/

section

theorem GoodHessian.independent {D : DMap} {H : Bilin} {b : Bool} {a : ℝ}
    (h : GoodHessian b a D H) (hp : (pivot b).comp D ≠ 0) :
    let v := direction b D
    Surjective ((ht.comp (H v)).prod ((transverse b a).comp (H v))) := by
  let v := direction b D
  let L := ht.comp (H v)
  let R := (transverse b a).comp (H v)
  have hv := direction_ne hp
  have hi : Injective (L.prod R) := by
    by_contra he
    obtain ⟨t, ht'⟩ := dependent (h.1 v hv) he
    apply h.2 t v hv (direction_kernel _ _)
    rw [sub_comp, smul_comp]
    exact sub_eq_zero.mpr ht'
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L.prod R).toLinearMap) rfl).mp hi

theorem spatial_derivative {B : FlagFamily M} {s : ℝ} {p : M} {b : Bool}
    (ℓ : Q →L[ℝ] ℝ) (h : ℓ.comp (B.projectedTangent s p) = 0) :
    let D (w : V) := slope B p (s, w)
    let v := direction b (B.projectedTangent s p)
    HasFDerivAt (fun w => (ℓ.comp (D w)) (direction b (D w)))
      (ℓ.comp (second B s p v)) (c p p) := by
  let D (w : V) := slope B p (s, w)
  let u (w : V) := direction b (D w)
  let L := compL ℝ V Q ℝ ℓ
  have hd : HasFDerivAt D (second B s p) (c p p) :=
    ((smooth_projection B p s (mem_chart_target _ _)).fderiv_right
      (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).differentiableAt (by simp) |>.hasFDerivAt
  have hu : DifferentiableAt ℝ u (c p p) :=
    ((smooth_direction b).differentiable (by simp) _).comp _ hd.differentiableAt
  have eqn : D (c p p) = B.projectedTangent s p := slope_center _ _ _
  have hz : (L ∘ D) (c p p) = 0 := by rw [Function.comp_apply, eqn]; exact h
  have he := differential_eval (L.hasFDerivAt.comp (c p p) hd) hz hu
  have h' : (L.comp (second B s p)).flip (u (c p p)) =
      ℓ.comp (second B s p (direction b (B.projectedTangent s p))) := by
    refine ContinuousLinearMap.ext fun w => ?_
    change ℓ (second B s p w (direction b (D (c p p)))) = _
    rw [eqn, symm_second]
    rfl
  rw [h'] at he
  exact he

theorem spatial_rank {B : FlagFamily M} {p : M} {s : ℝ} {b : Bool} {a : ℝ}
    (hp : (pivot b).comp (B.projectedTangent s p) ≠ 0)
    (hz : equations b a (B.projectedTangent s p) = 0)
    (hg : GoodHessian b a (B.projectedTangent s p) (second B s p)) :
    Surjective (fderiv ℝ (fun w => (B.morseBranchMinors p b s w).1) (c p p)) := by
  have h₁ : (transverse b a).comp (B.projectedTangent s p) = 0 := congrArg Prod.fst hz
  have h₂ : ht.comp (B.projectedTangent s p) = 0 := congrArg Prod.snd hz
  have hd := ((parity b).hasFDerivAt.comp (c p p) (spatial_derivative (b := b) _ h₁)).prodMk
    (spatial_derivative (b := b) _ h₂)
  let v := direction b (B.projectedTangent s p)
  let L := ht.comp (second B s p v)
  let R := (transverse b a).comp (second B s p v)
  have eqn : fderiv ℝ (fun w => (B.morseBranchMinors p b s w).1) (c p p) =
      ((parity b).comp R).prod L := by
    have e := funext fun w => congrArg Prod.fst (minors B p b s a w)
    rw [e]
    exact hd.fderiv
  rw [eqn]
  rintro ⟨x, y⟩
  obtain ⟨w, hw⟩ := hg.independent hp (y, parity b x)
  have hx : R w = parity b x := congrArg Prod.snd hw
  have hy : L w = y := congrArg Prod.fst hw
  exact ⟨w, Prod.ext ((congrArg (parity b) hx).trans (parity_involutive _ _)) hy⟩

end

/-! ## Ordinary critical projection branches in the active region -/

section

/-- At a projection branch which is also height-critical, the height
is Morse, its Hessian is non-null on the depth direction and the raw
spatial and moving minors have full rank (F l.599–601, MM11–13). -/
theorem ae_regular (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : 2 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, Active F e b a fun B s p =>
      B.IsHeightCritical s p → B.IsBranch s p →
        B.MorseBranchRegular s p ∧ ¬ B.IsHeightBirthDeath s p ∧
          ∀ v ≠ 0, ht.comp (second B s p v) ≠ 0 := by
  filter_upwards [ae_kernel F e hb hd, ae_all_iff.mpr (ae_goodHessian F e hb hd),
    ae_all_iff.mpr (ae_system F e hb hd)] with a hk hg hr
  intro hu B s p hp act hc hbr
  obtain ⟨sw, t, hn, hz⟩ := choose_pivot hc hbr
  have hG := hg sw hu s p hp act t hz
  have hR := hr sw hu s p hp act t hz
  exact ⟨⟨hk hu s p hp act hc, sw, spatial_rank hn hz hG, moving_rank hn hz hR⟩,
    hG.no_birth, hG.1⟩

end

end ExoticS4.Movie.CriticalProjection

/-! ## Excluding mixed critical points in the protected part of the movie -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open TauCeti

variable {A B : FlagFamily M} {s t : ℝ} {k : ℕ}

open SpatialJets

theorem tangent_transfer {x y : M}
    (h : ∀ v, ∃ u, A.tangentMap s x u = B.tangentMap t y v) :
    (A.IsHeightCritical s x → B.IsHeightCritical t y) ∧ (A.IsBranch s x → B.IsBranch t y) := by
  let D := A.projectedTangent s x
  let T := B.projectedTangent t y
  have ht (v) : ∃ u, D u = T v := by
    obtain ⟨u, hu⟩ := h v
    exact ⟨u, (A.projectedTangent_apply s x u).trans
      ((congrArg Prod.fst hu).trans (B.projectedTangent_apply t y v).symm)⟩
  constructor
  · rw [critical_iff, critical_iff]
    intro hz
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u, hu⟩ := ht v
    exact (congrArg SpatialJets.ht hu.symm).trans (DFunLike.congr_fun hz u)
  · intro ha hb
    have hi : Injective T := injective_mvfderiv_iff.mpr hb
    have sub : T.toLinearMap.range ≤ D.toLinearMap.range := by
      rintro _ ⟨v, rfl⟩
      exact ht v
    have hr := Submodule.finrank_mono sub
    rw [LinearMap.finrank_range_of_inj hi] at hr
    have hk : 1 ≤ Module.finrank ℝ D.toLinearMap.ker :=
      Submodule.one_le_finrank_iff.mpr fun he =>
        ha (injective_mvfderiv_iff.mp (LinearMap.ker_eq_bot.mp he))
    have hd := D.toLinearMap.finrank_range_add_finrank_ker
    omega

theorem OrdinaryTangents.no_critical_branch {x : Fin (k + 1) → M}
    (h : A.OrdinaryTangents s x) (i : Fin (k + 1)) (hc : A.IsHeightCritical s (x i)) :
    ¬A.IsBranch s (x i) := by
  obtain ⟨m, y, hy, _, _, ht⟩ := h
  have hh := tangent_transfer (A := A) (B := m.surface.stationary) (s := s) (t := 0) (ht i)
  intro hb
  rcases m.generic.single _ (hy i) (.inl (hh.2 hb)) with h | h
  · exact h.2.1 (hh.2 hb)
  · exact h.2.1 (hh.1 hc)

theorem OrdinaryTangents.regular_pair {x : Fin 2 → M} (h : A.OrdinaryTangents s x) (i : Fin 2) :
    ¬A.IsBranch s (x i) ∧ ¬A.IsHeightCritical s (x i) := by
  obtain ⟨m, y, hy, hinj, eq, ht⟩ := h
  have h₀ := (m.generic.double ⟨(0, y), hinj, eq⟩ rfl hy).1 i
  have h₁ := tangent_transfer (A := A) (B := m.surface.stationary) (s := s) (t := 0) (ht i)
  exact ⟨mt h₁.2 h₀.1, mt h₁.1 h₀.2⟩

end ExoticS4.Movie.FlagFamily

/-! ## Relative regularity of all Morse–sheet passages -/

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

/-- The MM14/15 condition holds at every critical double incidence for
almost every relative perturbation, on the same coefficient space used
for projection transversality (F l.599–601). -/
theorem Window.ae_morseSheetRegular {ι : Type*} [Fintype ι] {d : ℕ} (hd : 5 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        let B := ((ofIsotopy Φ h).perturb hu).family
        ∀ q : B.multiple 2, q.val.1 ∈ Icc (0 : ℝ) 1 →
          (∀ i, q.val.2 i ∈ B.core) → B.IsHeightCritical q.val.1 (q.val.2 0) →
          B.MorseSheetRegular q.val.1 q.val.2 ∧
          (∀ i, ¬ B.IsBranch q.val.1 (q.val.2 i)) ∧
          ¬ B.IsHeightCritical q.val.1 (q.val.2 1) := by
  filter_upwards [ae_morse_sheet (ofIsotopy Φ h).family e hb hd] with a ha
  intro hu hf B q ht hc hcrit
  rcases w.active_or_ordinaryTangents hu hf (k := 1) q ht hc with act | frozen
  · exact ha hu q hc (fun i => show _ ∈ support (b ∘ e) from hs.symm ▸ act i) hcrit
  · exact ((frozen.regular_pair 0).2 hcrit).elim

end ExoticS4.Movie.SmoothDiagramMovie.Motion

/-! ## All critical projection branches of the relative movie -/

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

/-- The critical branch tests also hold on the protected set. There
an ordinary slice excludes a simultaneous branch and critical point
even when its raw Whitney derivative is singular (F l.599–601). -/
theorem Window.ae_morseBranchRegular {ι : Type*} [Fintype ι] {d : ℕ} (hd : 2 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        let B := ((ofIsotopy Φ h).perturb hu).family
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ B.core,
          B.IsHeightCritical s p → B.IsBranch s p →
          B.MorseBranchRegular s p ∧ ¬ B.IsHeightBirthDeath s p ∧
            ∀ v ≠ 0, ht.comp (CriticalProjection.second B s p v) ≠ 0 := by
  filter_upwards [CriticalProjection.ae_regular (ofIsotopy Φ h).family e hb hd] with a ha
  intro hu hf B s hs' p hp hc hbr
  let q : B.multiple 1 := ⟨(s, fun _ => p), fun _ _ _ => Subsingleton.elim _ _, fun _ _ => rfl⟩
  rcases w.active_or_ordinaryTangents hu hf (k := 0) q hs' (fun _ => hp) with act | frozen
  · exact ha hu s p hp (show _ ∈ support (b ∘ e) from hs.symm ▸ act 0) hc hbr
  · exact (frozen.no_critical_branch 0 hc hbr).elim

end ExoticS4.Movie.SmoothDiagramMovie.Motion

/-! ## A single family satisfying the projection and mixed Morse conditions -/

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

/-- The three mixed Morse conditions of `FlagGeneric` concerning birth–death
immersion, critical branches and critical crossings (F l.599–601). -/
def _root_.ExoticS4.Movie.FlagFamily.RegularCriticalPassages (B : FlagFamily M) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ B.core,
    B.IsHeightBirthDeath s p → ¬B.IsBranch s p) ∧
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ B.core,
    B.IsHeightCritical s p → B.IsBranch s p → B.MorseBranchRegular s p) ∧
  (∀ q : B.multiple 2, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ B.core) →
    B.IsHeightCritical q.val.1 (q.val.2 0) → B.MorseSheetRegular q.val.1 q.val.2)

/-- Combine all of the tests on the identical polynomial displacement.
In particular the saddle and extremum cases use the same coefficient
(F l.599–601). -/
theorem Window.ae_criticalPassages {ι : Type*} [Fintype ι] {d : ℕ} (hd : 5 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        ((ofIsotopy Φ h).perturb hu).family.RegularCriticalPassages := by
  filter_upwards [w.ae_morseSheetRegular hd e hb hs,
    w.ae_morseBranchRegular (d := d) (by omega) e hb hs] with a h₁ h₂
  intro hu hf
  exact ⟨fun s hs p hp bd br => (h₂ hu hf s hs p hp bd.1 br).2.1 bd,
    fun s hs p hp hc br => (h₂ hu hf s hs p hp hc br).1,
    fun q ht hq hc => (h₁ hu hf q ht hq hc).1⟩

end ExoticS4.Movie.SmoothDiagramMovie.Motion
