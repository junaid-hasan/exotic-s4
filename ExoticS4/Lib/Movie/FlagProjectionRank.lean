module

public import ExoticS4.Lib.Movie.FlagAtlasTransversality

/-! # Rank in standard coordinates on a tuple of moving sheets (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ProjectionRank

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
  {J R : Type*} [Fintype J] [NormedAddCommGroup R] [NormedSpace ℝ R]

local notation "B" => ℝ × (J → FlagSourcePlane)
local notation "c" => chartAt FlagSourcePlane (M := M)

/-- Take source coordinates at each point of an ordered tuple. -/
def coords (j : J → M) (p : ℝ × (J → M)) : B :=
  (p.1, fun i => c (j i) (p.2 i))

/-- Recover all sources, leaving the common isotopy time unchanged. -/
def back (j : J → M) (z : B) : ℝ × (J → M) :=
  (z.1, fun i => (c (j i)).symm (z.2 i))

variable {s : ℝ} {x j : J → M}

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] [Fintype J] in
theorem back_coords (hj : ∀ i, x i ∈ (c (j i)).source) :
    back j (coords j (s, x)) = (s, x) :=
  Prod.ext rfl (funext fun i => (c (j i)).left_inv (hj i))

theorem change_smooth {k : J → M} (hj : ∀ i, x i ∈ (c (j i)).source)
    (hk : ∀ i, x i ∈ (c (k i)).source) :
    ContDiffAt ℝ ∞ (coords k ∘ back j) (coords j (s, x)) := by
  let z := coords j (s, x)
  refine contDiffAt_fst.prodMk (contDiffAt_pi.mpr fun i => ?_)
  have h : ContMDiffAt 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagSourcePlane) ∞
      (c (k i)) ((c (j i)).symm (z.2 i)) := by
    rw [show (c (j i)).symm (z.2 i) = x i from (c (j i)).left_inv (hj i)]
    exact contMDiffOn_chart.contMDiffAt ((c (k i)).open_source.mem_nhds (hk i))
  have g : ContMDiffAt 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagSourcePlane) ∞
      (c (j i)).symm (z.2 i) :=
    contMDiffOn_chart_symm.contMDiffAt
      ((c (j i)).open_target.mem_nhds ((c (j i)).map_source (hj i)))
  have hg : ContDiffAt ℝ ∞ ((c (k i)) ∘ (c (j i)).symm) (z.2 i) :=
    (h.comp (z.2 i) g).contDiffAt
  exact hg.comp z (f := fun w : B => w.2 i) ((contDiffAt_apply ℝ _ i z.2).comp z contDiffAt_snd)

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] [Fintype J] in
theorem change_back [Finite J] {k : J → M} (hj : ∀ i, x i ∈ (c (j i)).source)
    (hk : ∀ i, x i ∈ (c (k i)).source) :
    (back k ∘ coords k) ∘ back j =ᶠ[𝓝 (coords j (s, x))] back j := by
  let z := coords j (s, x)
  have h (i : J) : ∀ᶠ w in 𝓝 z, (back j w).2 i ∈ (c (k i)).source := by
    have t : ContinuousAt (fun w : B => (back j w).2 i) z :=
      ((c (j i)).symm.continuousAt (show z.2 i ∈ (c (j i)).target from
        (c (j i)).map_source (hj i))).comp (f := fun w : B => w.2 i)
        ((continuous_apply i).continuousAt.comp continuousAt_snd)
    apply t
    dsimp only
    rw [show (back j z).2 i = x i from (c (j i)).left_inv (hj i)]
    exact (c (k i)).open_source.mem_nhds (hk i)
  filter_upwards [eventually_all.mpr h] with w hw using back_coords hw

/-- A regular equation in any tuple of source charts has full derivative
rank in the charts centered at the actual tuple (F l.599–601). -/
theorem of_chart (hj : ∀ i, x i ∈ (c (j i)).source) {f : ℝ × (J → M) → R}
    (hs : ContDiffAt ℝ ∞ (f ∘ back j) (coords j (s, x)))
    (hr : Surjective (fderiv ℝ (f ∘ back j) (coords j (s, x)))) :
    Surjective (fderiv ℝ (f ∘ back x) (coords x (s, x))) := by
  have hx : ∀ i, x i ∈ (c (x i)).source := fun i => mem_chart_source _ _
  have hw : ContDiffAt ℝ ∞ (f ∘ back x) (coords x (s, x)) := by
    have hh : ContDiffAt ℝ ∞ (f ∘ back j) ((coords j ∘ back x) (coords x (s, x))) := by
      rw [comp_apply, back_coords hx]
      exact hs
    exact (hh.comp _ (change_smooth hx hj)).congr_of_eventuallyEq
      ((change_back (s := s) hx hj).fun_comp f).symm
  have hh : ContDiffAt ℝ ∞ (f ∘ back x) ((coords x ∘ back j) (coords j (s, x))) := by
    rw [comp_apply, back_coords hj]
    exact hw
  have he := ((change_back (s := s) hj hx).fun_comp f).fderiv_eq (𝕜 := ℝ)
  have hc := ((hh.differentiableAt (by simp)).hasFDerivAt.comp _
    ((change_smooth hj hx).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [comp_apply, back_coords hj] at hc
  rw [he.symm.trans hc] at hr
  exact Function.Surjective.of_comp (f := ⇑(fderiv ℝ (f ∘ back x) (coords x (s, x))))
    (g := ⇑(fderiv ℝ (coords x ∘ back j) (coords j (s, x)))) hr

end ExoticS4.Movie.ProjectionRank
