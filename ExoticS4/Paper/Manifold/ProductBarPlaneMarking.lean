module

public import ExoticS4.Paper.Manifold.ProductBarPlanePants
import all ExoticS4.Paper.Manifold.ProductBarThetaCorners

/-! # The six marked legs on the product bar

Both sides of each self collar have the same physical half-width. The
outer leg is parametrized in the reverse direction in the planar pants.
These formulas identify all six boundary loops pointwise
(X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.ProductBar.Plane

open ThetaBand StandardMarking

private theorem angle_comp (a b : Bool) (u : Circle) :
    angle a (angle b u) = angle (a == b) u := by cases a <;> cases b <;> simp

private theorem angle_expLoop (a : Bool) (t : I) :
    angle a (Circle.expLoop t) = if !a then Circle.expLoop.symm t else Circle.expLoop t := by
  cases a
  · exact (expLoop_reverse t).symm
  · rfl

private theorem finiteLeg_loop (b : Bool) (t : I) :
    finiteLeg b (Circle.expLoop t) = PantsShear.legLoop (edge b) t := by
  cases b
  · change 1 + (1 / 4 : ℂ) * (Circle.expLoop t : ℂ) =
      1 + (↑(1 / 4 : ℝ) : ℂ) * (Circle.expLoop t : ℂ)
    push_cast
    rfl
  · change 0 + (1 / 4 : ℂ) * (Circle.expLoop t : ℂ) =
      0 + (↑(1 / 4 : ℝ) : ℂ) * (Circle.expLoop t : ℂ)
    push_cast
    rfl

private theorem outerLeg_loop (t : I) :
    2 * (angle false (Circle.expLoop t) : ℂ) = PantsShear.legLoop 2 t := by
  change _ = 0 + (↑(2 : ℝ) : ℂ) * (Circle.expLoop.symm t : ℂ)
  rw [expLoop_reverse, angle_neg, zero_add, Complex.ofReal_ofNat]

/-- The side belonging to a pair of pants for each of its three legs
(X l.1619–1624). -/
def legSide (i : Bool) : Fin 3 → Bool := ![sign i true, sign i false, !i]

/-- Index the inner and outer pants by 0 and 1 (X l.1619–1624). -/
@[expose] def inner (i : Fin 2) := decide (i = 0)

theorem both_sides (e : Fin 3) (s : Bool) :
    ∃! p : Fin 2 × Fin 3, Theta.pants p.1 p.2 = e ∧ legSide (inner p.1) p.2 = s := by
  have hi : Function.Bijective inner := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [inner]
    · intro b
      cases b
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  have hs : Function.Bijective (fun i => legSide i e) := by
    fin_cases e
    · exact sign_bijective true
    · exact sign_bijective false
    · exact ⟨fun _ _ h => Bool.not_injective h, fun b => ⟨!b, Bool.not_not b⟩⟩
  obtain ⟨b, hb⟩ := hs.surjective s
  obtain ⟨i, rfl⟩ := hi.surjective b
  refine ⟨(i, e), ⟨rfl, hb⟩, ?_⟩
  rintro ⟨j, r⟩ ⟨he, hj⟩
  change r = e at he
  subst r
  exact Prod.ext (hi.injective (hs.injective (hj.trans hb.symm))) rfl

namespace MarkedPlane.Width

variable {m : MarkedPlane} (w : Width m)

/-- Given a common positive collar width and the normalized disk
parametrizations, construct the two self annuli and the oriented round annulus
(X l.1619–1624). -/
def collar (o : Bool) : Fin 3 → Collar :=
  ![thinSelfCollar true w.δ w.pos, thinSelfCollar false w.δ w.pos, m.annulus o]

theorem collar_source (o e) : (w.collar o e).source = univ := by
  fin_cases e <;> simp [collar, annulus_source]

theorem collar_zero (o e) (u : Circle) :
    w.collar o e (u, 0) = cuffsWithOuter (m.unitCuff.comp (angle o)) e u := by
  fin_cases e <;> simp [collar, cuffsWithOuter, annulus_zero]

theorem collar_disjoint (o) :
    Pairwise fun e f => Disjoint (w.collar o e).target (w.collar o f).target :=
  threeCollars_disjoint (δ := fun _ => w.δ) (fun _ => w.pos)
    (m.annulus o) (m.annulus_disjoint w o)

private theorem self_leg (i b : Bool) (t : I) :
    (w.disks i).pants.symm (PantsShear.legLoop (edge b) t) =
      level b (sign i b) (angle ((w.disks i).j b) (Circle.expLoop t)) (w.δ / 2) := by
  let u := angle ((w.disks i).j b) (Circle.expLoop t)
  let x := level b (sign i b) u (w.δ / 2)
  have hx : x ∈ (w.disks i).pants.source := by
    rw [LegDisk.pants_source, mem_piece]
    exact ⟨level_cut _ _ _ (half_pos w.pos),
      (w.small i b u _ ⟨half_pos w.pos, (half_lt_self w.pos).le⟩).trans
        (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  have he : (w.disks i).pants x = PantsShear.legLoop (edge b) t := by
    rw [LegDisk.pants_apply]
    exact ((w.disks i).legs b u).trans
      ((congrArg (finiteLeg b) (angle_angle _ _)).trans (finiteLeg_loop b t))
  rw [← he]
  exact (w.disks i).pants.left_inv hx

private theorem outer_leg (o i : Bool) (t : I) :
    (w.disks i).pants.symm (PantsShear.legLoop 2 t) =
      m.annulus o (angle o (angle i (angle false (Circle.expLoop t))), if i then -1 else 1) := by
  let v := angle false (Circle.expLoop t)
  let u := angle o (angle i v)
  let x := m.annulus o (u, if i then -1 else 1)
  have he : side i (m.p x) = Real.exp (-1) • (v : ℂ) := by
    unfold x u
    rw [annulus_level, angle_angle, angle_angle]
  have hx : x ∈ (w.disks i).pants.source := by
    rw [LegDisk.pants_source, mem_piece, he]
    refine ⟨m.annulus_cut o ((m.annulus o).map_source (by simp [annulus_source])), ?_⟩
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hf : (w.disks i).pants x = PantsShear.legLoop 2 t := by
    rw [LegDisk.pants_apply, he, LegDisk.outer]
    exact outerLeg_loop t
  rw [← hf]
  exact (w.disks i).pants.left_inv hx

private theorem self_level (o b s) (u : Circle) :
    level b s u (w.δ / 2) =
      w.collar o (edge b) (angle (!s) u, if s then 1 else -1) := by
  have h : w.collar o (edge b) = thinSelfCollar b w.δ w.pos := by cases b <;> rfl
  rw [h]
  cases s
  · exact (thinSelfCollar_levels b w.pos u).2.symm
  · exact (thinSelfCollar_levels b w.pos u⁻¹).1.symm

/-- Given a common positive collar width and the normalized disk
parametrizations, identify each prescribed planar leg with its signed
unit level in the indicated annulus, up to angular reversal
(X l.649–656, 1619–1624). -/
theorem leg_collar (o i : Bool) (r : Fin 3) :
    ∃ rev : Bool, ∀ t : I, (w.disks i).pants.symm (PantsShear.legLoop r t) =
      w.collar o r ((if rev then Circle.expLoop.symm t else Circle.expLoop t),
        if legSide i r then 1 else -1) := by
  have h (b) : ∃ rev : Bool, ∀ t : I,
      (w.disks i).pants.symm (PantsShear.legLoop (edge b) t) =
        w.collar o (edge b) ((if rev then Circle.expLoop.symm t else Circle.expLoop t),
          if legSide i (edge b) then 1 else -1) := by
    refine ⟨!((!sign i b) == (w.disks i).j b), fun t => ?_⟩
    have he : legSide i (edge b) = sign i b := by cases b <;> rfl
    rw [w.self_leg, w.self_level, he, angle_comp, angle_expLoop]
  fin_cases r
  · exact h true
  · exact h false
  · refine ⟨!(o == (i == false)), fun t => ?_⟩
    erw [w.outer_leg o i t, angle_comp i, angle_comp o, angle_expLoop]
    cases i <;> rfl

end MarkedPlane.Width
end ExoticS4.KnotBar.ProductBar.Plane
