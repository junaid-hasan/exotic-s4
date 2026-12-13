module

public import ExoticS4.Lib.Movie.SmoothDiagramMovies
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! # Positive affine changes of isotopy time (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Affine changes of isotopy time for a projection–height flag -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- A positive affine change of isotopy time between two presentations of the same
family on the full continuation (Carter–Rieger–Saito, Theorem 3.3.3, F l.587–601).
The physical height, depth and counted core are unchanged. -/
structure AffineTime (A B : FlagFamily M) where
  /-- The new parameter corresponding to each old parameter (F l.599–601). -/
  time : ℝ ≃ ℝ
  /-- The constant positive derivative of the parameter change (F l.599–601). -/
  slope : ℝ
  pos : 0 < slope
  add : ∀ s t, time (s + t) = time s + slope * t
  embed : ∀ s, B.embed (time s) = A.embed s
  core : B.core = A.core

namespace AffineTime

variable {A B : FlagFamily M} (c : AffineTime A B)

/-- The inverse parameter change (F l.599–601). -/
def symm : AffineTime B A where
  time := c.time.symm
  slope := c.slope⁻¹
  pos := inv_pos.mpr c.pos
  add s t := by
    apply c.time.injective
    rw [Equiv.apply_symm_apply, c.add, Equiv.apply_symm_apply, mul_inv_cancel_left₀ c.pos.ne']
  embed s := by rw [← c.embed, Equiv.apply_symm_apply]
  core := c.core.symm

theorem formula (t : ℝ) : c.time t = c.time 0 + c.slope * t := by
  simpa using c.add 0 t

theorem smooth : ContDiff ℝ ∞ c.time := by
  rw [show ⇑c.time = (fun s => c.time 0 + c.slope * s) from funext c.formula]
  fun_prop

theorem hasDerivAt (t : ℝ) : HasDerivAt c.time c.slope t := by
  rw [show ⇑c.time = (fun s => c.time 0 + c.slope * s) from funext c.formula]
  simpa using ((hasDerivAt_id' t).const_mul c.slope).const_add (c.time 0)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem deriv_comp (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun t => c.time (f t)) x = c.slope * deriv f x := by
  rw [show (fun t => c.time (f t)) = fun t => c.time 0 + c.slope * f t from
    funext fun _ => c.formula _, deriv_const_add, deriv_const_mul_field]

theorem fderiv_comp (f : E → ℝ) (x : E) :
    fderiv ℝ (fun t => c.time (f t)) x = c.slope • fderiv ℝ f x := by
  rw [show (fun t => c.time (f t)) = fun t => c.time 0 + c.slope * f t from
    funext fun _ => c.formula _, fderiv_const_add]
  exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c.slope) x

theorem hessian (f : E → ℝ) (x v : E) :
    flagHessian (fun t => c.time (f t)) x v = c.slope * flagHessian f x v := by
  simp only [flagHessian, iteratedFDeriv_two_apply]
  rw [show fderiv ℝ (fun t => c.time (f t)) = c.slope • fderiv ℝ f from
    funext (c.fderiv_comp f)]
  exact congrArg (fun F : E → E →L[ℝ] E →L[ℝ] ℝ => F x v v)
    (fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ f) c.slope)

/-- Multiplication by the time scale on a real coordinate (F l.599–601). -/
def linear : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 c.slope c.pos.ne')

/-- The derivative of the change of time in configuration space (F l.599–601). -/
def tangent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℝ × E) ≃L[ℝ] (ℝ × E) :=
  c.linear.prodCongr (.refl ℝ E)

theorem tangent_apply (x : ℝ × E) : c.tangent E x = (c.slope * x.1, x.2) := rfl

theorem hasFDerivAt (z : ℝ × E) :
    HasFDerivAt (fun w : ℝ × E => (c.time w.1, w.2)) (c.tangent E : _ →L[ℝ] _) z := by
  have h := (((c.hasDerivAt z.1).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ))).prodMk
    hasFDerivAt_snd)
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext
    · exact mul_comm _ _
    · rfl

theorem rank {f g : ℝ × E → F} (eqn : ∀ t x, g (c.time t, x) = f (t, x))
    {t : ℝ} {x : E} (h : Surjective (fderiv ℝ f (t, x))) :
    Surjective (fderiv ℝ g (c.time t, x)) := by
  by_cases hf : DifferentiableAt ℝ f (t, x)
  · have e : g = f ∘ (fun z : ℝ × E => (c.symm.time z.1, z.2)) := by
      ext z
      simpa [symm] using eqn (c.time.symm z.1) z.2
    rw [e, _root_.fderiv_comp _ (by simpa [symm] using hf)
      (c.symm.hasFDerivAt (c.time t, x)).differentiableAt,
      (c.symm.hasFDerivAt _).fderiv]
    have hh := h.comp (c.symm.tangent E).surjective
    simpa [symm, Surjective] using hh
  · rw [fderiv_zero_of_not_differentiableAt hf] at h
    intro y
    obtain ⟨u, rfl⟩ := h y
    exact ⟨0, map_zero _⟩

theorem projection (t : ℝ) : B.projection (c.time t) = A.projection t := by
  funext q
  simp only [FlagFamily.projection, c.embed]

theorem height (t : ℝ) : B.height (c.time t) = A.height t := by
  funext q
  simp only [FlagFamily.height, c.projection]

theorem branch (t : ℝ) (p : M) : B.IsBranch (c.time t) p ↔ A.IsBranch t p := by
  rw [IsBranch, IsBranch, c.projection]

theorem critical (t : ℝ) (p : M) :
    B.IsHeightCritical (c.time t) p ↔ A.IsHeightCritical t p := by
  rw [IsHeightCritical, IsHeightCritical, c.height]

theorem heightInChart (p : M) (t : ℝ) :
    B.heightInChart p (c.time t) = A.heightInChart p t := by
  funext q
  simp only [FlagFamily.heightInChart, c.height]

end AffineTime

end ExoticS4.Movie.FlagFamily

/-! ## Transport of incidence charts under changes of isotopy time -/

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A B : FlagFamily M} (c : AffineTime A B)

variable {k : ℕ}

/-- Affine change of time on configurations of `k` ordered sources (F l.587–601). -/
def ambient (k : ℕ) : (ℝ × (Fin k → M)) ≃ₜ (ℝ × (Fin k → M)) :=
  Homeomorph.prodCongr
    { c.time with
      continuous_toFun := c.smooth.continuous
      continuous_invFun := c.symm.smooth.continuous }
    (Homeomorph.refl _)

theorem multiple_iff (q : ℝ × (Fin k → M)) :
    q ∈ A.multiple k ↔ c.ambient k q ∈ B.multiple k := by
  change _ ↔ (c.time q.1, q.2) ∈ B.multiple k
  simp only [multiple, mem_ofPred, c.projection]

theorem closure_iff (q : ℝ × (Fin k → M)) :
    q ∈ closure (A.multiple k) ↔ c.ambient k q ∈ closure (B.multiple k) := by
  rw [← mem_preimage, Homeomorph.preimage_closure,
    show (c.ambient k) ⁻¹' B.multiple k = A.multiple k from
      Set.ext fun _ => (c.multiple_iff _).symm]

/-- Transfer ordered incidence to the same sources at the new parameter (F l.587–601). -/
def multipleMap (k : ℕ) : (A.multiple k) ≃ₜ (B.multiple k) :=
  (c.ambient k).subtype c.multiple_iff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem immersed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ × F} (hf : ContDiffAt ℝ ∞ f 0) (hi : Injective (fderiv ℝ f 0))
    (L : E ≃L[ℝ] E) :
    ContDiffAt ℝ ∞ (fun v => (c.time (f (L v)).1, (f (L v)).2)) 0 ∧
    Injective (fderiv ℝ (fun v => (c.time (f (L v)).1, (f (L v)).2)) 0) := by
  have hd : HasFDerivAt (f ∘ L) ((fderiv ℝ f 0).comp (L : _ →L[ℝ] _)) 0 := by
    apply HasFDerivAt.comp _ _ L.hasFDerivAt
    rw [map_zero]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hfl : ContDiffAt ℝ ∞ (f ∘ L) 0 := by
    exact ContDiffAt.comp _ (by rwa [map_zero]) L.contDiff.contDiffAt
  refine ⟨(c.smooth.contDiffAt.comp _ hfl.fst).prodMk hfl.snd, ?_⟩
  change Injective (fderiv ℝ ((fun w : ℝ × F => (c.time w.1, w.2)) ∘ f ∘ L) 0)
  rw [((c.hasFDerivAt _).comp _ hd).fderiv]
  exact (c.tangent F).injective.comp (hi.comp L.injective)

variable {X Y : Set (ℝ × (Fin k → M))}

/-- Transport an immersed stratum chart, allowing linear changes of its coordinates.
This applies also on the diagonal of the closed double locus (F l.587–601). -/
def chart (h : ∀ q, q ∈ X ↔ c.ambient k q ∈ Y) {q : X}
    (d : FlagStratumChart X q E) (L : E ≃L[ℝ] E) :
    FlagStratumChart Y ((c.ambient k).subtype h q) E where
  chart := (L.toHomeomorph.transOpenPartialHomeomorph d.chart).transHomeomorph
    ((c.ambient k).subtype h)
  zero_mem := by
    change L 0 ∈ d.chart.source
    rw [map_zero]
    exact d.zero_mem
  centered := by
    change (c.ambient k).subtype h (d.chart (L 0)) = _
    rw [map_zero, d.centered]
  smooth := (c.immersed d.smooth d.immersion L).1
  immersion := (c.immersed d.smooth d.immersion L).2

/-- Keep the original chart variables for tests intrinsic to the stratum (F l.599–601). -/
def stratum {q : A.multiple k} (d : FlagStratumChart (A.multiple k) q E) :
    FlagStratumChart (B.multiple k) (c.multipleMap k q) E :=
  c.chart c.multiple_iff d (.refl ℝ E)

theorem chart_height (h : ∀ q, q ∈ X ↔ c.ambient k q ∈ Y) {q : X}
    (d : FlagStratumChart X q E) (L : E ≃L[ℝ] E) (i : Fin k) :
    (c.chart h d L).height B i = fun u => d.height A i (L u) := by
  funext u
  exact congrFun (c.height (d.time (L u))) ((d.chart (L u)).val.2 i)

theorem stratum_time {q : A.multiple k} (d : FlagStratumChart (A.multiple k) q E) :
    (c.stratum d).time = fun u => c.time (d.time u) := rfl

theorem stratum_height {q : A.multiple k} (d : FlagStratumChart (A.multiple k) q E)
    (i : Fin k) : (c.stratum d).height B i = d.height A i :=
  c.chart_height c.multiple_iff d (.refl ℝ E) i

theorem differences (x : Fin (k + 1) → M) (s : ℝ) (z : Fin (k + 1) → FlagSourcePlane) :
    B.multipleDifference x (c.time s, z) = A.multipleDifference x (s, z) := by
  funext i
  simp only [multipleDifference, c.projection]

theorem regularMultiple {q : A.multiple (k + 1)} (h : A.IsRegularMultiple q) :
    B.IsRegularMultiple (c.multipleMap _ q) :=
  c.rank (c.differences q.val.2) h

theorem fixedMultiple {s : ℝ} {x : Fin (k + 1) → M} (h : A.IsRegularMultipleAtTime s x) :
    B.IsRegularMultipleAtTime (c.time s) x := by
  simpa only [IsRegularMultipleAtTime, c.differences] using h

theorem transversePair {s : ℝ} {x : Fin 2 → M} (h : A.IsTransverseStillPair s x) :
    B.IsTransverseStillPair (c.time s) x := by
  simpa only [IsTransverseStillPair, c.differences, c.height] using h

end ExoticS4.Movie.FlagFamily.AffineTime

/-! ## Morse and birth–death tests under affine changes of time -/

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A B : FlagFamily M} (c : AffineTime A B)

variable {s : ℝ} {p : M}

theorem velocity {f g : ℝ → ℝ} (h : ∀ t, g (c.time t) = f t) (t : ℝ) :
    deriv f t = c.slope * deriv g (c.time t) := by
  have e : f = fun u => g (c.time 0 + c.slope * u) := by
    funext u
    rw [← c.formula, h]
  rw [e, deriv_comp_mul_left c.slope (fun x => g (c.time 0 + x)), deriv_comp_const_add,
    ← c.formula, smul_eq_mul]

theorem birthDeath (h : A.IsHeightBirthDeath s p) :
    B.IsHeightBirthDeath (c.time s) p := by
  obtain ⟨hc, v, w, h1, h2, h3, h4⟩ := h
  simp only [IsHeightBirthDeath, c.heightInChart, c.critical]
  refine ⟨hc, v, w, h1, h2, h3, ?_⟩
  have e := c.velocity (f := fun t => fderiv ℝ (A.heightInChart p t)
    (chartAt FlagSourcePlane p p) v) (g := fun t => fderiv ℝ (B.heightInChart p t)
    (chartAt FlagSourcePlane p p) v) (by simp only [c.heightInChart, implies_true]) s
  exact right_ne_zero_of_mul (e ▸ h4)

theorem spatial {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ × E → F}
    (h : ∀ t x, g (c.time t, x) = f (t, x)) (s : ℝ) (x v : E) (n : ℕ) :
    iteratedFDeriv ℝ n f (s, x) (fun _ => (0, v)) =
    iteratedFDeriv ℝ n g (c.time s, x) (fun _ => (0, v)) := by
  let a : ℝ × E := (c.time 0, 0)
  have eqn : ∀ y : ℝ × E, a + c.tangent E y = (c.time y.1, y.2) := by
    intro y
    exact Prod.ext (c.formula y.1).symm (zero_add _)
  have e : f = (fun z => g (a + z)) ∘ c.tangent E := by
    funext y
    rw [comp_apply, eqn, h]
  have d := (c.tangent E).iteratedFDerivWithin_comp_right (fun z => g (a + z))
    uniqueDiffOn_univ (mem_univ (c.tangent E (s, x))) n
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    iteratedFDeriv_comp_add_left, eqn] at d
  rw [e, d, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [ContinuousLinearEquiv.coe_coe, tangent_apply, mul_zero]

theorem kernel (h : A.MorseBranchKernelRegular s p) :
    B.MorseBranchKernelRegular (c.time s) p := by
  intro v hv hP
  let z := chartAt FlagSourcePlane p p
  have d := c.spatial
    (f := fun y => A.projection y.1 ((chartAt FlagSourcePlane p).symm y.2))
    (g := fun y => B.projection y.1 ((chartAt FlagSourcePlane p).symm y.2))
    (by simp only [c.projection, implies_true]) s z v 1
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at d
  have e := c.spatial (f := fun y => A.heightInChart p y.1 y.2)
    (g := fun y => B.heightInChart p y.1 y.2) (by simp only [c.heightInChart, implies_true])
    s z v 2
  exact e.symm ▸ h v hv (d.trans hP)

theorem morseBranch (h : A.MorseBranchRegular s p) : B.MorseBranchRegular (c.time s) p := by
  obtain ⟨hk, b, hs, ht⟩ := h
  have eqn (t : ℝ) : B.morseBranchMinors p b (c.time t) = A.morseBranchMinors p b t := by
    funext x
    simp only [morseBranchMinors, c.projection]
  refine ⟨c.kernel hk, b, ?_, ?_⟩
  · simp only [eqn]
    exact hs
  · apply c.rank _ ht
    intro t x
    rw [eqn]

theorem morseSheet {x : Fin 2 → M} (h : A.MorseSheetRegular s x) :
    B.MorseSheetRegular (c.time s) x where
  passage := c.rank (fun t z => by
    simp only [morseSheetEquation, c.differences, c.heightInChart]) h.passage
  fixed_time := c.fixedMultiple h.fixed_time
  tangent_hessian := by
    simp only [c.differences, c.heightInChart]
    exact h.tangent_hessian

end ExoticS4.Movie.FlagFamily.AffineTime

/-! ## Reduced branch germs after an affine change of time -/

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A B : FlagFamily M} (c : AffineTime A B)

/-- Apply the change of isotopy time to a resolved branch flag (F l.587–601). -/
def reduced (b : ReducedBranchFlag) : ReducedBranchFlag where
  time z := c.time (b.time z)
  height := b.height
  smooth_time := c.smooth.contDiffAt.comp _ b.smooth_time
  smooth_height := b.smooth_height

theorem reduced_time (b : ReducedBranchFlag) (z v : FlagSourcePlane) :
    fderiv ℝ (c.reduced b).time z v = c.slope * fderiv ℝ b.time z v :=
  DFunLike.congr_fun (c.fderiv_comp b.time z) v

theorem jacobian (b : ReducedBranchFlag) (z : FlagSourcePlane) :
    (c.reduced b).jacobian z = c.slope * b.jacobian z := by
  simp only [ReducedBranchFlag.jacobian, c.reduced_time]
  change _ * fderiv ℝ b.height z _ - _ * fderiv ℝ b.height z _ = _
  ring

theorem ordinary (b : ReducedBranchFlag) :
    (fderiv ℝ (c.reduced b).time 0 (1, 0) ≠ 0 ∧ (c.reduced b).jacobian 0 ≠ 0) ↔
      fderiv ℝ b.time 0 (1, 0) ≠ 0 ∧ b.jacobian 0 ≠ 0 := by
  simp [c.reduced_time, c.jacobian, c.pos.ne']

theorem fold (b : ReducedBranchFlag) :
    (c.reduced b).IsBranchFold ↔ b.IsBranchFold := by
  simp [ReducedBranchFlag.IsBranchFold, c.reduced_time, c.jacobian, deriv_const_mul_field,
    c.pos.ne']

theorem horizontal (b : ReducedBranchFlag) :
    (c.reduced b).IsHorizontal ↔ b.IsHorizontal := by
  have eqn : (c.reduced b).jacobian = c.slope • b.jacobian := funext (c.jacobian b)
  have scale : (-(c.slope * fderiv ℝ b.time 0 (0, 1)), c.slope * fderiv ℝ b.time 0 (1, 0)) =
      c.slope • (-(fderiv ℝ b.time 0 (0, 1)), fderiv ℝ b.time 0 (1, 0)) := by
    simp [Prod.smul_mk]
  unfold ReducedBranchFlag.IsHorizontal
  simp only [c.reduced_time, eqn, scale, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, map_smul]
  simp [c.pos.ne']

variable {s : ℝ} {p q : M}

theorem transverse (p : M) (s : ℝ) :
    B.IsTransverseHeightBranch (c.time s) p ↔ A.IsTransverseHeightBranch s p := by
  have e : B.heightProjectionMinors (c.time s) p = A.heightProjectionMinors s p := by
    funext x
    simp only [heightProjectionMinors, c.projection]
  rw [IsTransverseHeightBranch, IsTransverseHeightBranch, e]

theorem familyBranch (h : A.IsRegularFamilyBranch s p) :
    B.IsRegularFamilyBranch (c.time s) p := by
  apply c.rank _ h
  intro t x
  simp only [heightProjectionMinors, c.projection]

/-- The signed double cover and its descent in the new time coordinate
(F l.587–601, S8 §3). -/
def branchChart (b : FlagBranchChart A s p) : FlagBranchChart B (c.time s) p where
  on_diagonal := (c.closure_iff _).mp b.on_diagonal
  signed := c.chart c.closure_iff b.signed (.refl ℝ _)
  reduced := c.reduced b.reduced
  realizes := by
    filter_upwards [b.realizes] with z hz
    refine ⟨congrArg c.time hz.1, ?_⟩
    exact (congrFun (c.height (b.signed.time z)) ((b.signed.chart z).val.2 0)).trans hz.2
  boundary := b.boundary
  interchange := b.interchange

theorem transverseSheet (b : FlagBranchChart A s p) (h : b.IsTransverseSheet q) :
    (c.branchChart b).IsTransverseSheet q := by
  obtain ⟨γ, hγ, hg, hL⟩ := h
  refine ⟨γ, hγ, ?_, ?_⟩
  · filter_upwards [hg] with z hz
    exact hz.trans (congrFun (c.projection (b.signed.time z))
      ((b.signed.chart z).val.2 0)).symm
  · have eqn : (c.branchChart b).sheetIncidence q γ = b.sheetIncidence q γ := by
      funext x
      simp only [FlagBranchChart.sheetIncidence, branchChart, reduced, c.projection]
    rw [eqn]
    obtain ⟨L, he, hv⟩ := hL
    refine ⟨L, he, ?_⟩
    exact (c.reduced_time b.reduced 0 _).trans_ne (mul_ne_zero c.pos.ne' hv)

theorem single (h : FlagConfiguration.regularSingle (A := A) s p) :
    FlagConfiguration.regularSingle (A := B) (c.time s) p := by
  simp only [FlagConfiguration.regularSingle, c.critical, c.branch, c.heightInChart]
  rcases h with h | ⟨hb, hh, b, h⟩
  · exact .inl h
  · exact .inr ⟨hb, hh, c.branchChart b, (c.ordinary _).mpr h⟩

end ExoticS4.Movie.FlagFamily.AffineTime
