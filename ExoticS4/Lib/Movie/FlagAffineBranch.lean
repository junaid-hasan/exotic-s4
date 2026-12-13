module

public import ExoticS4.Lib.Movie.FlagAffineIncidence

/-! # Reduced branch germs after an affine change of time (F l.587–601). -/

@[expose] public noncomputable section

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
