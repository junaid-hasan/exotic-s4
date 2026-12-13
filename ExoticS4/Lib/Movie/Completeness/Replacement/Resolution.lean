module

public import ExoticS4.Lib.Movie.Completeness.Replacement.Deformations
public import ExoticS4.Lib.Movie.Completeness.Planar.Control

/-! # Resolution of an interior branch in the plane (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Matching the old and new families at the boundary -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ} {U : Set ℂ} {r : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {x y : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ} {z : V}

namespace Region.Pieces

variable {D : Region G R r U} {A' : D.Pieces}

/-- Restore the original movie outside the modified rectangle
using the same interpolation at the two ends (F l.587–601). -/
def restore (A' : D.Pieces) (F : ℝ → ℝ → ℂ) (t x : ℝ) :=
  if |t| ≤ 2 * A'.depth ^ 2 ∧ |x| ≤ r / 3 then F t x else A'.exterior t x

theorem outer_germ (A' : D.Pieces) (F : ℝ → ℝ → ℂ)
    (h : ¬ (|t| ≤ 2 * A'.depth ^ 2 ∧ |x| ≤ r / 3)) :
    uncurry (A'.restore F) =ᶠ[𝓝 (t, x)] uncurry A'.exterior := by
  have hs : IsClosed {z : V | |z.1| ≤ 2 * A'.depth ^ 2 ∧ |z.2| ≤ r / 3} :=
    (isClosed_le (show Continuous (fun z : V => |z.1|) by fun_prop)
      (continuous_const (y := 2 * A'.depth ^ 2))).inter
      (isClosed_le (show Continuous (fun z : V => |z.2|) by fun_prop)
        (continuous_const (y := r / 3)))
  filter_upwards [hs.isOpen_compl.mem_nhds (x := (t, x)) h] with z hz
  exact ite_eq_right hz

namespace Replacement

variable (q : A'.Replacement F)

include q

theorem agrees (ht : |t| < 3 * A'.depth ^ 2) (hx : |x| < r / 2)
    (h : 3 * A'.depth ^ 2 / 2 < |t| ∨ r / 8 < |x|) : F t x = A'.exterior t x := by
  have he : A'.exterior t x = A'.frozen t x :=
    (A'.freeze.overlap _ _ (ht.trans A'.short) hx).eq_of_nhds
  rw [he]
  rcases h with h | h
  · exact congrFun (q.unchanged t h) x
  rw [(q.stage _ ht.le).confined.outer _ (D.remote h.le),
    (A'.freeze.fixed t x (D.width_lt.trans h)).eq_of_nhds]

theorem inner_germ (ht : |t| ≤ 2 * A'.depth ^ 2) (hx : |x| ≤ r / 3) :
    uncurry (A'.restore F) =ᶠ[𝓝 (t, x)] uncurry F := by
  have hp := sq_pos_of_pos A'.positive
  have hr := D.size.1
  have cu : ContinuousAt (fun z : V => |z.1|) (t, x) := by fun_prop
  have cv : ContinuousAt (fun z : V => |z.2|) (t, x) := by fun_prop
  have h₁ : ∀ᶠ z : V in 𝓝 (t, x), |z.1| < 3 * A'.depth ^ 2 :=
    cu.eventually (gt_mem_nhds (by change |t| < _; linarith))
  have h₂ : ∀ᶠ z : V in 𝓝 (t, x), |z.2| < r / 2 :=
    cv.eventually (gt_mem_nhds (by change |x| < _; linarith))
  filter_upwards [h₁, h₂] with z hu hv
  simp only [uncurry, restore]
  split
  · rfl
  next h =>
    apply (q.agrees hu hv _).symm
    by_contra! hn
    exact h ⟨by linarith [hn.1], by linarith [hn.2]⟩

end Replacement

end Region.Pieces

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Levels obtained by joining along a depth interval -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a : ℝ} {h : ℝ → ℂ} {f : ℝ → ℂ} {k : ℝ → ℝ} {R : ℝ} {F : ℝ → ℝ → ℂ} {e x y : ℝ}
variable {P : ℝ → ℝ} {G : ℝ → ℝ → ℂ} {H : ℝ → ℝ → ℂ}

theorem paired_abs (h : paired t x y) : |x| = |y| := by
  rcases h with rfl | ⟨_, rfl⟩
  · rfl
  rw [abs_neg]

theorem Band.glue (hf : Band F t R) (hg : Band G t R)
    (hi : ∀ x, |x| ≤ a → uncurry H =ᶠ[𝓝 (t, x)] uncurry F)
    (ho : ∀ x, a < |x| → uncurry H =ᶠ[𝓝 (t, x)] uncurry G)
    (hn : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |x| ≤ a → a < |y| → F t x ≠ G t y) :
    Band H t R := by
  have h₁ (x) (h : |x| ≤ a) : H t =ᶠ[𝓝 x] F t :=
    restrict_depth (P := fun t x => H t x = F t x) (hi x h)
  have h₂ (x) (h : a < |x|) : H t =ᶠ[𝓝 x] G t :=
    restrict_depth (P := fun t x => H t x = G t x) (ho x h)
  have hs (x) (hx : x ∈ Icc (-R) R) : ContDiffAt ℝ ∞ (uncurry H) (t, x) := by
    rcases le_or_gt |x| a with h | h
    · exact (hf.smooth _ hx).congr_of_eventuallyEq (hi x h)
    exact (hg.smooth _ hx).congr_of_eventuallyEq (ho x h)
  have he (x) (hx : x ∈ Icc (-R) R) (y) (hy : y ∈ Icc (-R) R) :
      H t x = H t y ↔ paired t x y := by
    rcases le_or_gt |x| a with h | h <;> rcases le_or_gt |y| a with k | k
    · rw [(h₁ _ h).eq_of_nhds, (h₁ _ k).eq_of_nhds, hf.level.same _ hx _ hy]
    · rw [(h₁ _ h).eq_of_nhds, (h₂ _ k).eq_of_nhds]
      exact iff_of_false (hn _ hx _ hy h k) (fun e => (h.trans_lt k).ne (paired_abs e))
    · rw [(h₂ _ h).eq_of_nhds, (h₁ _ k).eq_of_nhds]
      exact iff_of_false (hn _ hy _ hx k h).symm (fun e => (k.trans_lt h).ne (paired_abs e).symm)
    rw [(h₂ _ h).eq_of_nhds, (h₂ _ k).eq_of_nhds, hg.level.same _ hx _ hy]
  refine ⟨hs, ?_, ?_, he, ?_⟩
  · exact fun x hx => (hs _ hx).comp (f := fun y => (t, y)) x (by fun_prop)
  · intro x hx
    rcases le_or_gt |x| a with h | h
    · rw [(h₁ x h).deriv_eq, hf.level.branch _ hx]
    rw [(h₂ x h).deriv_eq, hg.level.branch _ hx]
  intro x hx y hy h e
  have hp := (he _ hx _ hy).mp e
  have ha := paired_abs hp
  rcases le_or_gt |x| a with k | k
  · exact (hf.level.cross _ hx _ hy h ((hf.level.same _ hx _ hy).mpr hp)).congr
      (h₁ _ k) (h₁ _ (ha ▸ k))
  exact (hg.level.cross _ hx _ hy h ((hg.level.same _ hx _ hy).mpr hp)).congr
    (h₂ _ k) (h₂ _ (ha ▸ k))

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Separation from the original movie on remote strands -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {U : Set ℂ} {r : ℝ} {R : ℝ} {F : ℝ → ℝ → ℂ} {e x y : ℝ}
variable {G : ℝ → ℝ → ℂ}

namespace Region.Pieces

variable {D : Region G R r U} {A' : D.Pieces}

namespace Replacement

variable (q : A'.Replacement F)

include q

theorem mixed (ht : |t| ≤ 2 * A'.depth ^ 2) (hx : x ∈ Icc (-R) R)
    (hy : y ∈ Icc (-R) R) (hu : |x| ≤ r / 3) (hv : r / 3 < |y|) :
    F t x ≠ A'.exterior t y := by
  have ht' : |t| < 3 * A'.depth ^ 2 := by linarith [sq_pos_of_pos A'.positive]
  have hb := ht'.trans A'.short
  have hs : |t| ≤ A'.bound := by linarith [A'.freeze.small.1]
  have hf := (q.stage t ht'.le).confined
  by_cases h : x ∈ Ioo D.left D.right
  · intro e
    apply D.outer_far A'.freeze hs hy (by linarith [D.size.1])
    exact e ▸ hf.inside h
  have he : A'.exterior t x = A'.frozen t x :=
    (A'.freeze.overlap t x hb (by linarith [D.size.1])).eq_of_nhds
  have ha := (A'.freeze.fixed t x (lt_of_not_ge fun e => h (D.core e))).eq_of_nhds
  have hm : t ∈ Icc (-R) R := abs_le.mp (hs.trans (A'.freeze.small.2.trans D.ambient).le)
  rw [hf.outer _ h, ← ha, ← he, ne_eq, (A'.freeze.outer _ hm).level.same _ hx _ hy]
  exact fun h => (hu.trans_lt hv).ne (paired_abs h)

theorem band (ht : t ∈ Icc (-R) R) : Band (A'.restore F) t R := by
  have hg := A'.freeze.outer _ ht
  rcases le_or_gt |t| (2 * A'.depth ^ 2) with h | h
  · have hh := q.stage t (by linarith [sq_nonneg A'.depth])
    have hw : Band F t R := ⟨hh.smooth, hh.level⟩
    exact hw.glue hg (fun _ hx => q.inner_germ h hx)
      (fun _ hx => A'.outer_germ _ (fun e => hx.not_ge e.2))
      (fun _ hx _ hy => q.mixed h hx hy)
  exact hg.congr fun _ _ => A'.outer_germ _ (fun e => h.not_ge e.1)

theorem standard_restore : Standard (A'.restore F) :=
  q.standard.congr (q.inner_germ (t := 0) (x := 0) (by rw [abs_zero]; positivity)
    (by rw [abs_zero]; linarith [D.size.1]))

end Replacement

end Region.Pieces

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Support and size of the new planar family -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {U : Set ℂ} {r : ℝ} {R : ℝ} {F : ℝ → ℝ → ℂ} {e x : ℝ} {G : ℝ → ℝ → ℂ}

namespace Region.Pieces

variable {D : Region G R r U} {A' : D.Pieces}

theorem shell (A' : D.Pieces) (F : ℝ → ℝ → ℂ) (h : r ≤ |t| ∨ r ≤ |x|) :
    A'.restore F t x = G t x := by
  have he : ¬ (|t| ≤ 2 * A'.depth ^ 2 ∧ |x| ≤ r / 3) := by
    intro e
    rcases h with h | h
    · linarith [e.1, A'.short, A'.freeze.small.1, A'.freeze.small.2, D.width_small]
    linarith [e.2, D.size.1]
  exact (ite_eq_right he).trans (A'.freeze.shell t x h)

theorem Replacement.close (q : A'.Replacement F) (ht : |t| ≤ r) (hx : |x| ≤ r) :
    A'.restore F t x ∈ U := by
  have he := D.outer_close A'.freeze ht hx
  unfold restore
  split
  next e =>
    have ht' : |t| < 3 * A'.depth ^ 2 := by linarith [e.1, sq_pos_of_pos A'.positive]
    have hf := (q.stage _ ht'.le).confined
    by_cases h : x ∈ Ioo D.left D.right
    · exact D.sub (hf.inside h)
    rw [hf.outer _ h]
    exact D.close _ _ (by rw [abs_zero]; exact D.size.1.le) hx
  exact he

end Region.Pieces

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Resolving the planar branch -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ} {r : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {A : Set ℂ} {x δ : ℝ}
local notation "V" => FlagSourcePlane
variable {P : ℝ → ℝ} {G : ℝ → ℝ → ℂ} {z : V} {L : ℝ}

/-- A strong replacement supported in an arbitrarily small square
with image there arbitrarily close to the old branch value (F l.587–601). -/
theorem Original.patchable (q : Original G R) : Patchable (realMap G) R := by
  intro δ hδ
  let L := Complex.equivRealProdCLM
  have hU : L ⁻¹' ball (realMap G 0) δ ∈ 𝓝 (G 0 0) :=
    L.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ)
  obtain ⟨r, hr, ⟨D⟩⟩ := q.region hU hδ
  obtain ⟨A'⟩ := D.pieces
  obtain ⟨F, hF⟩ := A'.replacement
  have he : ∀ z ∈ square R, r ≤ ‖z‖ → realMap (A'.restore F) z = realMap G z := by
    rintro ⟨t, x⟩ _ h
    simp only [Prod.norm_def, Real.norm_eq_abs, le_max_iff] at h
    exact congrArg L (A'.shell F h)
  let P : Patch (realMap G) R r :=
    ⟨realMap (A'.restore F), D.size.1, D.size.2, kink_of_bands (fun _ ht => hF.band ht),
      hF.standard_restore.strong, he⟩
  refine ⟨r, hr, P, ?_⟩
  intro z hz
  obtain ⟨hu, hv⟩ := square_iff.mp hz
  exact hF.close (t := z.1) (x := z.2) (abs_le.mpr hu) (abs_le.mpr hv)

end PlaneCurves

/-- Replace a weak branch by a Whitney branch through movies with
the same crossing relation and with support in any prescribed
neighborhood (F l.587–601). -/
theorem planarResolution : PlanarResolution := by
  apply Replaceable.planar
  apply replaceable_of_patchable
  intro f R hR h
  have h' : Kink (PlaneCurves.realMap (PlaneCurves.curves f)) (square R) := by
    rwa [PlaneCurves.realMap_curves]
  have q : PlaneCurves.Original (PlaneCurves.curves f) R :=
    ⟨hR, fun _ ht => PlaneCurves.bands_of_kink h' ht⟩
  simpa only [PlaneCurves.realMap_curves] using q.patchable

end ExoticS4.Movie.BranchEnd.Smoothing
