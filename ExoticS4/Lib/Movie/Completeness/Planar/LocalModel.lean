module

public import ExoticS4.Lib.Movie.FlagAdaptedSource
public import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
public import TauCeti.Analysis.Calculus.Hadamard.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-! # The local planar problem at a branch (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "north" => ((0, 1) : V)

/-! ## Smooth coordinate changes at a point -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E} {f : E → E}

/-- A smooth inverse of a coordinate germ with specified centers (F l.587–601). -/
structure Inverse (f : E → E) (x y : E) where
  /-- The inverse in the indicated neighborhoods. -/
  back : E → E
  center : f x = y
  smooth : ContDiffAt ℝ ∞ f x
  regular : ContDiffAt ℝ ∞ back y
  left : ∀ᶠ z in 𝓝 x, back (f z) = z
  right : ∀ᶠ z in 𝓝 y, f (back z) = z

namespace Inverse

theorem exists_of_injective [FiniteDimensional ℝ E] (he : f x = y)
    (hf : ContDiffAt ℝ ∞ f x) (hi : Injective (fderiv ℝ f x)) :
    Nonempty (Inverse f x y) := by
  subst y
  obtain ⟨L, hL⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).mpr hi
  have hd : HasFDerivAt f (L : E →L[ℝ] E) x :=
    hL.symm ▸ (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph _ hd (by simp)
  have hx : x ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  exact ⟨⟨e.symm, rfl, hf, hf.to_localInverse hd (by simp),
    e.eventually_left_inverse hx, e.eventually_right_inverse' hx⟩⟩

variable (a : Inverse f x y)

theorem at_center : a.back y = x :=
  (congrArg a.back a.center.symm).trans a.left.self_of_nhds

include a in
theorem tends : Tendsto f (𝓝 x) (𝓝 y) := a.center ▸ a.smooth.continuousAt.tendsto

theorem tends_back : Tendsto a.back (𝓝 y) (𝓝 x) :=
  by simpa only [a.at_center] using a.regular.continuousAt.tendsto

include a in
theorem bijective_near [FiniteDimensional ℝ E] :
    ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 f z ∧ Bijective (fderiv ℝ f z) := by
  have h := (show a.back ∘ f =ᶠ[𝓝 x] id from a.left).eventuallyEq_nhds
  filter_upwards [(a.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
    a.tends.eventually ((a.regular.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually
      (by simp)), h] with z hz hw he
  have d := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id, fderiv_comp _ (hw.differentiableAt (by simp))
    (hz.differentiableAt (by simp))] at d
  have hi := (show LeftInverse (fderiv ℝ a.back (f z)) (fderiv ℝ f z) from
    fun x => DFunLike.congr_fun d x).injective
  exact ⟨hz, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ f z).toLinearMap) rfl).mp hi⟩

end Inverse
end

namespace Inverse

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y z : E} {f g : E → E}
  (a : Inverse f x y)

/-- Swapping the two coordinate systems (F l.587–601). -/
def symm : Inverse a.back y x :=
  ⟨f, a.at_center, a.regular, a.smooth, a.right, a.left⟩

/-- Composition of coordinate changes (F l.587–601). -/
def thenMap (b : Inverse g y z) : Inverse (g ∘ f) x z :=
  ⟨a.back ∘ b.back, (congrArg g a.center).trans b.center,
    (ContDiffAt.comp x (by rw [a.center]; exact b.smooth) a.smooth),
    (ContDiffAt.comp z (by simp only [b.at_center]; exact a.regular) b.regular),
    by
      filter_upwards [a.left, a.tends.eventually b.left] with u hu hv
      simp only [Function.comp_apply, hv, hu]
    , by
      filter_upwards [b.right, b.tends_back.eventually a.right] with u hu hv
      simp only [Function.comp_apply, hv, hu]⟩

theorem smooth_back [FiniteDimensional ℝ E]
    (h : ∀ᶠ v in 𝓝 x, ContDiffAt ℝ ∞ f v) :
    ∀ᶠ v in 𝓝 y, ContDiffAt ℝ ∞ a.back v := by
  have he := (show a.back ∘ f =ᶠ[𝓝 x] id from a.left).eventuallyEq_nhds
  filter_upwards [a.right, a.tends_back.eventually h, a.tends_back.eventually a.bijective_near,
    a.tends_back.eventually he] with v hv hh hi he
  obtain ⟨b⟩ := exists_of_injective hv hh hi.2.1
  apply b.regular.congr_of_eventuallyEq
  filter_upwards [b.tends_back.eventually he, b.right] with w hw hr
  exact (congrArg a.back hr.symm).trans hw

end

/-- Independent changes of the two real coordinates (F l.587–601). -/
def paired {x y u v : ℝ} {f g : ℝ → ℝ} (a : Inverse f x u) (b : Inverse g y v) :
    Inverse (Prod.map f g) (x, y) (u, v) :=
  ⟨Prod.map a.back b.back, Prod.ext a.center b.center,
    (a.smooth.comp _ contDiffAt_fst).prodMk (b.smooth.comp _ contDiffAt_snd),
    (a.regular.comp _ contDiffAt_fst).prodMk (b.regular.comp _ contDiffAt_snd),
    by
      filter_upwards [continuousAt_fst.eventually a.left,
        continuousAt_snd.eventually b.left] with p hp hq
      exact Prod.ext hp hq
    , by
      filter_upwards [continuousAt_fst.eventually a.right,
        continuousAt_snd.eventually b.right] with p hp hq
      exact Prod.ext hp hq⟩

end Inverse

/-! ## The crossing relation and the Whitney condition -/

/-- The signed double curve in the new coordinates (F l.587–601). -/
def parabola (v : ℝ) : V := (v ^ 2, v)

theorem parabola_zero : parabola 0 = 0 := Prod.ext (by simp [parabola]) rfl

theorem tends_parabola : Tendsto parabola (𝓝 0) (𝓝 0) :=
  (show Continuous parabola from by unfold parabola; fun_prop).tendsto' _ _ parabola_zero

/-- The two sources are equal, or are opposite lifts of a point on
the parabola (F l.587–601). -/
def Related (z w : V) : Prop :=
  z = w ∨ ∃ v, z = parabola v ∧ w = parabola (-v)

/-- The tangent vectors at the two depths span the plane (F l.587–601). -/
def Crossing (f : V → V) (z w : V) : Prop :=
  ∀ y : V, ∃ a b : ℝ, b • fderiv ℝ f w north - a • fderiv ℝ f z north = y

/-- Planar curves labelled by normalized movie height. Their only
singular point is at the origin. The double curve and its two tangent
directions are specified on the punctured parabola (F l.587–601). -/
structure Kink (f : V → V) (U : Set V) : Prop where
  smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ f z
  branch : ∀ z ∈ U, fderiv ℝ f z north = 0 ↔ z = 0
  same : ∀ z ∈ U, ∀ w ∈ U, f z = f w ∧ z.1 = w.1 ↔ Related z w
  cross : ∀ z ∈ U, ∀ w ∈ U, z ≠ w → Related z w → Crossing f z w

/-- Full spatial rank of the vanishing derivative in the depth
direction (F l.587–601). -/
def Strong (f : V → V) : Prop :=
  ∀ w : V, fderiv ℝ (fderiv ℝ f) 0 w north = 0 → w = 0

theorem vertical_of_fst_eq_zero {v : V} (h : v.1 = 0) : v = v.2 • north :=
  Prod.ext (h.trans (mul_zero _).symm) (mul_one _).symm

/-! ## Planar resolutions supported near a branch -/

/-- A smooth displacement of a family of plane curves, from the identity
to a transverse branch. It leaves both the exact crossing relation and
the set of singular points fixed (F l.587–601). -/
structure Resolution (f : V → V) (A : Set V) (ε : ℝ) where
  /-- Planar displacement at each time and normalized source point. -/
  add : ℝ → V → V
  smooth : ContDiff ℝ ∞ (uncurry add)
  zero : ∀ x, add 0 x = 0
  small : ∀ s x, ‖add s x‖ < ε
  support : ∀ s x, ε ≤ ‖x‖ → add s x = 0
  ordinary : ∀ s, Kink (f + add s) A
  final : Strong (f + add 1)

/-- Arbitrarily small, locally supported resolutions in a fixed
neighborhood of the origin (F l.587–601). -/
def PlanarResolution : Prop :=
  ∀ (f : V → V), (∃ O ∈ 𝓝 0, Kink f O) →
    ∃ A ∈ 𝓝 0, ∀ ε > 0, Nonempty (Resolution f A ε)

theorem Kink.congr {A D : Set V} {f g : V → V} (h : Kink f A)
    (hd : D ⊆ A) (he : ∀ z ∈ D, g =ᶠ[𝓝 z] f) : Kink g D := by
  refine ⟨fun z hz => (h.smooth z (hd hz)).congr_of_eventuallyEq (he z hz), ?_, ?_, ?_⟩
  · intro z hz
    rw [(he z hz).fderiv_eq]
    exact h.branch z (hd hz)
  · intro z hz w hw
    rw [(he z hz).eq_of_nhds, (he w hw).eq_of_nhds]
    exact h.same z (hd hz) w (hd hw)
  · intro z hz w hw hn hr
    unfold Crossing
    rw [(he z hz).fderiv_eq, (he w hw).fderiv_eq]
    exact h.cross z (hd hz) w (hd hw) hn hr

theorem Strong.congr {f g : V → V} (h : Strong f) (he : g =ᶠ[𝓝 0] f) : Strong g := by
  intro w hw
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq] at hw
  exact h w hw

end ExoticS4.Movie.BranchEnd
