module

public import ExoticS4.Lib.Movie.SmoothMovieContinuation
public import ExoticS4.Lib.Movie.RelativeFlagFamily
public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-! # An ambient perturbation preserving the two parameter ends (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter
open scoped Manifold ContDiff Topology



open TauCeti
open scoped NNReal unitInterval

local notation "V" => FlagAmbientSpace

/-- A smooth space-time displacement fixing the parameter ends and both
physical collars. The joint derivative bound ensures that it acts by a
diffeomorphism on the cylinder (F l.587–601). -/
structure RelativeDisplacement (u : ℝ × V → V) : Prop where
  smooth : ContDiff ℝ ∞ u
  small : ∀ q, ‖fderiv ℝ u q‖ ≤ 1 / 2
  compact : HasCompactSupport u
  left : ∀ x, u (0, x) = 0
  right : ∀ x, u (1, x) = 0
  collars : ∃ ε : ℝ, 0 < ε ∧ ∀ t x, x.1.2.2 ≤ ε ∨ 1 - ε ≤ x.1.2.2 → u (t, x) = 0

namespace RelativeDisplacement

variable {u : ℝ × V → V} (h : RelativeDisplacement u)

include h in
theorem lip : LipschitzWith (1 / 2 : ℝ≥0) u :=
  lipschitzWith_of_nnNorm_fderiv_le (h.smooth.differentiable (by simp))
    fun q => by exact_mod_cast h.small q

include h in
theorem spatial (s : ℝ) : ∃ φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ⇑φ = fun y => y + u (s, y) := by
  have hl : LipschitzWith (1 / 2 : ℝ≥0) (fun y => u (s, y)) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y => by
      simpa [Prod.dist_eq] using h.lip.dist_le_mul (s, x) (s, y)
  exact ⟨hl.idAddDiffeomorph (by norm_num)
    (h.smooth.comp (contDiff_const.prodMk contDiff_id)) (by simp),
      LipschitzWith.coe_idAddDiffeomorph _ _ _ _⟩

include h in
theorem joint : LipschitzWith (1 / 2 : ℝ≥0) (fun z => ((0, u z) : ℝ × V)) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y => by
    simpa [Prod.dist_eq] using h.lip.dist_le_mul x y

/-- The ambient diffeomorphism retaining outer time (F l.587–601). -/
def total : (ℝ × V) ≃ₘ^∞⟮𝓘(ℝ, ℝ × V), 𝓘(ℝ, ℝ × V)⟯ (ℝ × V) :=
  h.joint.idAddDiffeomorph (by norm_num) (contDiff_const.prodMk h.smooth) (by simp)

theorem total_apply (z : ℝ × V) : h.total z = (z.1, z.2 + u z) := by
  rw [total, LipschitzWith.coe_idAddDiffeomorph]
  change z + (0, u z) = _
  exact Prod.ext (add_zero _) rfl

theorem inverse_fst (z : ℝ × V) : (h.total.symm z).1 = z.1 :=
  (congrArg Prod.fst (h.total_apply (h.total.symm z))).symm.trans
    (congrArg Prod.fst (h.total.apply_symm_apply z))

/-- The actual smooth diffeotopy of the ambient space, including the
jointly smooth inverse on the cylinder (F l.587–601). -/
def motion : Diffeotopy 𝓘(ℝ, V) ∞ V :=
  have hinc : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ × V) ∞
      (fun p : I × V => ((p.1 : ℝ), p.2)) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd
  { toDiffeomorph :=
      { toFun := fun p => (p.1, p.2 + u (p.1, p.2))
        invFun := fun p => (p.1, (h.total.symm (p.1, p.2)).2)
        left_inv := fun p => by
          refine Prod.ext rfl ?_
          have e := congrArg Prod.snd ((congrArg h.total.symm (h.total_apply (p.1, p.2))).symm.trans
            (h.total.symm_apply_apply _))
          exact e
        right_inv := fun p => by
          have he := h.total_apply (h.total.symm (p.1, p.2))
          rw [h.total.apply_symm_apply] at he
          have hf : ((p.1 : ℝ), (h.total.symm (p.1, p.2)).2) = h.total.symm (p.1, p.2) :=
            Prod.ext (h.inverse_fst (p.1, p.2)).symm rfl
          refine Prod.ext rfl ?_
          change (h.total.symm (p.1, p.2)).2 + u (p.1, (h.total.symm (p.1, p.2)).2) = p.2
          rw [hf]
          exact congrArg Prod.snd he.symm
        contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.add
          (h.smooth.contMDiff.comp hinc))
        contMDiff_invFun := contMDiff_fst.prodMk
          ((contDiff_snd.contMDiff.comp h.total.symm.contMDiff).comp hinc) }
    fst_apply _ := rfl
    snd_apply_zero' x := by change x + u (0, x) = x; rw [h.left, add_zero] }

theorem motion_apply (s : I) (x : V) :
    h.motion (s, x) = x + u (s, x) := rfl

theorem final_apply (x : V) : h.motion.final x = x := by
  rw [Diffeotopy.final_def, Diffeotopy.timeSlice_apply, h.motion_apply,
    show ((1 : I) : ℝ) = 1 from rfl,
    h.right, add_zero]

end RelativeDisplacement

end ExoticS4.Movie
