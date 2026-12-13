module

public import ExoticS4.Lib.Movie.SmoothDiagramMovies

/-! # Affine changes of isotopy time for a projection–height flag (F l.587–601). -/

@[expose] public noncomputable section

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
