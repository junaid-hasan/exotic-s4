module

public import ExoticS4.Lib.Movie.FlagAffineIncidence
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! # Morse and birth–death tests under affine changes of time (F l.587–601). -/

@[expose] public noncomputable section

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
