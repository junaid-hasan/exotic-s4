module

public import ExoticS4.Lib.Movie.Completeness.Replacement.Stability

/-! # A common neighborhood for the two deformations (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Bounds near the singular point and away from its depth -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t b : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z p : ℂ} {U : Set ℂ} {r : ℝ} {R : ℝ} {e x y δ : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ} {z : V}
local notation "Q" => (V × ℝ)
variable {K : Set ℂ}

theorem small_square {Q' : V → Prop} (h : ∀ᶠ z in 𝓝 0, Q' z) (hr : 0 < r) :
    ∃ b ∈ Ioo 0 r, ∀ t x : ℝ, |t| ≤ b → |x| ≤ b → Q' (t, x) := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp h
  have h₀ := lt_min hδ hr
  refine ⟨_, ⟨half_pos h₀, (half_lt_self h₀).trans_le (min_le_right _ _)⟩, ?_⟩
  intro t x ht hx
  apply h
  rw [mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (max_le ht hx).trans_lt ((half_lt_self h₀).trans_le (min_le_left _ _))

theorem Original.close (q : Original G R) (hu : U ∈ 𝓝 (G 0 0)) (hr : 0 < r) :
    ∃ b ∈ Ioo 0 r, ∀ t x : ℝ, |t| ≤ b → |x| ≤ b → G t x ∈ U := by
  have h := (q.zero.smooth 0 (mem_of_mem_nhds q.window)).continuousAt
  exact small_square (Q' := fun z => G z.1 z.2 ∈ U) (h.eventually hu) hr

theorem Original.clearance (q : Original G R) (hu : U ∈ 𝓝 (G 0 0)) (hr : 0 < r) :
    ∃ ε > 0, ball (G 0 0) ε ⊆ U ∧
      ∀ᶠ t in 𝓝 0, ∀ x ∈ Icc (-R) R, r ≤ |x| → G t x ∉ ball (G 0 0) ε := by
  let K := Icc (-R) R \ Ioo (-r) r
  have hK : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have h : ∀ᶠ p : V in 𝓝 0, ∀ x ∈ K, p.2 < dist (G p.1 x) (G 0 0) := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hn : x ≠ 0 := fun e => hx.2 (e.symm ▸
      (show 0 ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr, hr⟩))
    have hp := dist_pos.mpr (q.zero.level.zero_inj.ne hx.1
      (mem_of_mem_nhds q.window) hn)
    have hv : ContinuousAt (fun z : Q => G z.1.1 z.2) (0, x) :=
      (q.slice (v := fun z : Q => z.1.1) (u := Prod.snd) (y := (0, x))
        (by fun_prop) contDiffAt_snd (mem_of_mem_nhds q.window) hx.1).continuousAt
    have hc : ContinuousAt (fun z : Q => dist (G z.1.1 z.2) (G 0 0) - z.1.2) (0, x) :=
      (hv.dist continuousAt_const).sub continuousAt_fst.snd
    exact (hc.eventually (lt_mem_nhds (show 0 < dist (G 0 x) (G 0 0) - 0 by
      simpa using hp))).mono fun _ hy => sub_pos.mp hy
  obtain ⟨b, hb, hsub⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨ε, hε, hh⟩ := small_square h hb
  refine ⟨ε, hε.1, (ball_subset_ball hε.2.le).trans hsub, ?_⟩
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hε.1) hε.1] with t ht x hx he
  exact fun h => (hh _ ε (abs_le.mpr ht) (abs_of_pos hε.1).le x
    ⟨hx, fun e => he.not_gt (abs_lt.mpr e)⟩).not_ge (mem_ball.mp h).le

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A disk, closing arc and disjoint inner neighborhood -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {g : ℝ → ℂ} {U : Set ℂ} {s r : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {d : ℝ}
variable {x δ : ℝ} {G : ℝ → ℝ → ℂ} {η : ℝ}

/-- Regions for the two deformations. The closing arc for the
negative levels lies in a disk avoiding all remote strands. The
crossing and its local model fit away from this arc (F l.587–601). -/
structure Region (G : ℝ → ℝ → ℂ) (R r : ℝ) (U : Set ℂ) where
  /-- Left depth at the closing arc. -/
  left : ℝ
  /-- Right depth at the closing arc. -/
  right : ℝ
  /-- Radius of the comparison disk. -/
  radius : ℝ
  /-- Width of the region disjoint from the closing arc. -/
  width : ℝ
  /-- Closing arc shared by the negative levels. -/
  cap : ℝ → ℂ
  original : Original G R
  size : r ∈ Ioo 0 R
  close : ∀ t x, |t| ≤ r → |x| ≤ r → G t x ∈ U
  positive : 0 < radius
  sub : ball (G 0 0) radius ⊆ U
  narrow : 0 < width
  lo : left ∈ Ioo (-(r / 8)) (-width)
  hi : right ∈ Ioo width (r / 8)
  closingArc : ClosingArc (G 0) cap left right R
  covered : MapsTo cap (Icc (-1) 1) (ball (G 0 0) radius)
  arc : MapsTo (G 0) (Icc left right) (ball (G 0 0) radius)
  clear : ∀ t x, |t| ≤ width → |x| ≤ width →
    G t x ∈ ball (G 0 0) radius \ cap '' Icc (-1) 1
  outside : ∀ t x, |t| ≤ width → x ∈ Icc (-R) R → r / 4 ≤ |x| → G t x ∉ ball (G 0 0) radius

theorem Original.region (q : Original G R) (hu : U ∈ 𝓝 (G 0 0)) (hδ : 0 < δ) :
    ∃ r < δ, Nonempty (Region G R r U) := by
  obtain ⟨r, hr, hc⟩ := q.close hu (lt_min hδ q.pos)
  have hr₀ := hr.1
  obtain ⟨ε, hε, hs, ho⟩ := q.clearance hu (show 0 < r / 4 by positivity)
  have hb : ball (G 0 0) ε ∈ 𝓝 (G 0 0) := ball_mem_nhds _ hε
  obtain ⟨d, hd, he⟩ := q.close hb (show 0 < r / 8 by positivity)
  obtain ⟨a, ha, b, hb', g, hg, hg'⟩ := q.zero.level.closingArc q.pos hd.1 hb
  have h₀ : 0 ∈ Ioo a b := ⟨ha.2, hb'.1⟩
  have h₁ : 0 < -a := neg_pos.mpr ha.2
  obtain ⟨s, hs', hs''⟩ := small_interval ho (lt_min h₁ hb'.1)
  obtain ⟨η, hη, hv⟩ := q.close (inter_mem hb (hg.avoiding h₀)) hs'.1
  obtain ⟨h₂, h₃⟩ := lt_min_iff.mp (hη.2.trans hs'.2)
  refine ⟨r, (lt_min_iff.mp hr.2).1, ⟨⟨a, b, ε, η, g, q, ⟨hr.1, (lt_min_iff.mp hr.2).2⟩, hc,
    hε, hs, hη.1, ⟨by linarith [hd.2, ha.1], by linarith⟩,
    ⟨h₃, by linarith [hd.2, hb'.2]⟩, hg, hg', ?_, hv, ?_⟩⟩⟩
  · intro x hx
    exact he 0 x (by simpa using hd.1.le)
      (abs_le.mpr ⟨ha.1.le.trans hx.1, hx.2.trans hb'.2.le⟩)
  exact fun _ _ ht hx hy => hs'' _ (abs_le.mp (ht.trans hη.2.le)) _ hx hy

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Bounds for the active interval and the fixed strands -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {U : Set ℂ} {f : ℝ → ℂ} {s r : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ}
variable {A : Set ℂ} {e x : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ} {w : V}

namespace Region

variable (D : Region G R r U)

/-- The open part of the disk available to the central model (F l.587–601). -/
def room := ball (G 0 0) D.radius \ D.cap '' Icc (-1) 1

theorem open_room : IsOpen D.room := isOpen_ball.sdiff D.closingArc.back.compact.isClosed

theorem width_lt : D.width < r / 8 := D.hi.1.trans D.hi.2

theorem width_small : D.width < r := by linarith [D.width_lt, D.size.1]

theorem ambient : D.width < R := D.width_small.trans D.size.2

theorem core (hx : |x| ≤ D.width) : x ∈ Ioo D.left D.right :=
  ⟨D.lo.2.trans_le (abs_le.mp hx).1, (abs_le.mp hx).2.trans_lt D.hi.1⟩

theorem remote (hx : r / 8 ≤ |x|) : x ∉ Ioo D.left D.right :=
  fun h => hx.not_gt (abs_lt.mpr ⟨D.lo.1.trans h.1, h.2.trans D.hi.2⟩)

theorem left_out : -R ∉ Ioo D.left D.right :=
  D.remote (by rw [abs_neg, abs_of_pos D.original.pos]; linarith [D.size.1, D.size.2])

theorem right_out : R ∉ Ioo D.left D.right :=
  D.remote (by rw [abs_of_pos D.original.pos]; linarith [D.size.1, D.size.2])

/-- A curve changes only within the active interval, and remains
inside the comparison disk there (F l.587–601). -/
structure Confined (f : ℝ → ℂ) : Prop where
  inside : MapsTo f (Ioo D.left D.right) (ball (G 0 0) D.radius)
  outer : ∀ x ∉ Ioo D.left D.right, f x = G 0 x

/-- Germ agreement and avoidance of the closing arc before sliding (F l.587–601). -/
structure Clear (f : ℝ → ℂ) : Prop where
  inside : MapsTo f (Ioo D.left D.right) D.room
  outer : ∀ x ∉ Ioo D.left D.right, f =ᶠ[𝓝 x] G 0

variable {D}

theorem Clear.confined (h : D.Clear f) : D.Confined f :=
  ⟨fun _ hx => (h.inside hx).1, fun _ hx => (h.outer _ hx).eq_of_nhds⟩

theorem Clear.closingArc (h : D.Clear f) : ClosingArc f D.cap D.left D.right R := by
  refine D.closingArc.transfer (h.outer _ (by simp)).symm (h.outer _ (by simp)).symm ?_
  intro x _
  rcases em (x ∈ Ioo D.left D.right) with hx | hx
  · exact Or.inr ⟨(h.inside hx).2, hx⟩
  exact Or.inl (h.outer _ hx).eq_of_nhds

theorem Confined.left (h : D.Confined f) : f (-R) ∉ ball (G 0 0) D.radius := by
  rw [h.outer _ D.left_out]
  apply D.outside _ _ (by simpa using D.narrow.le)
    (left_mem_Icc.mpr (neg_le_self D.original.pos.le))
  rw [abs_neg, abs_of_pos D.original.pos]
  linarith [D.size.1, D.size.2]

theorem Confined.right (h : D.Confined f) : f R ∉ ball (G 0 0) D.radius := by
  rw [h.outer _ D.right_out]
  apply D.outside _ _ (by simpa using D.narrow.le)
    (right_mem_Icc.mpr (neg_le_self D.original.pos.le))
  rw [abs_of_pos D.original.pos]
  linarith [D.size.1, D.size.2]

theorem Confined.strand (h : D.Confined f) (q : Level f t R) (ht : t < 0) :
    Strand f D.left D.right R (G 0 0) D.radius := by
  have h₀ := D.core (x := 0) (by simpa using D.narrow.le)
  refine ⟨h₀.1.trans h₀.2, q.smooth, (q.immersed ht.ne).regular,
    fun x hx _ hy => q.simple ht (Ioo_subset_Icc_self (D.closingArc.subset hx)) hy, ?_,
      h.left, h.right⟩
  intro x hx
  by_cases he : x ∈ Ioo D.left D.right
  · exact h.inside he
  rw [h.outer _ he]
  exact D.arc hx

theorem Confined.shift (h : D.Confined f)
    (w : Shift f g a b R (G 0 0) D.radius F)
    (ha : Ioo a b ⊆ Ioo D.left D.right) (s : ℝ) : D.Confined (F s) := by
  constructor
  · intro x hx
    by_cases he : x ∈ Ioo a b
    · exact w.inside s he
    rw [(w.outer _ he).self_of_nhds s]
    exact h.inside hx
  intro x hx
  rw [(w.outer _ (fun e => hx (ha e))).self_of_nhds s, h.outer _ hx]

end Region

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Keeping the common closing arc clear during insertion -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t b : ℝ} {h : ℝ → ℂ} {U : Set ℂ} {f : ℝ → ℂ} {s r : ℝ} {R : ℝ} {F : ℝ → ℝ → ℂ}
variable {e x y : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ} {H J : ℝ → ℝ → ℂ} {w : V}

namespace Region

variable (D : Region G R r U)

theorem frozen_clear (w : Freezing G H J R r D.width b) (ht : |t| ≤ b) : D.Clear (H t) := by
  have hh (x : ℝ) (hx : D.width < |x|) := w.fixed t x hx
  refine ⟨?_, fun x hx => hh x (lt_of_not_ge fun e => hx (D.core e))⟩
  intro x hx
  rcases le_or_gt |x| D.width with h | h
  · obtain ⟨s, hs, he⟩ := w.inner_time t x
    rw [he]
    exact D.clear _ _ ((hs.trans ht).trans w.small.2.le) h
  rw [(hh _ h).eq_of_nhds]
  exact ⟨D.arc (Ioo_subset_Icc_self hx), D.closingArc.excludes hx⟩

theorem outer_far (w : Freezing G H J R r D.width b)
    (ht : |t| ≤ b) (hx : x ∈ Icc (-R) R) (hy : r / 4 ≤ |x|) :
    J t x ∉ ball (G 0 0) D.radius := by
  obtain ⟨s, hs, he⟩ := w.outer_time t x
  rw [he]
  exact D.outside _ _ ((hs.trans ht).trans w.small.2.le) hx hy

theorem outer_close (w : Freezing G H J R r D.width b)
    (ht : |t| ≤ r) (hx : |x| ≤ r) : J t x ∈ U := by
  obtain ⟨s, hs, he⟩ := w.outer_time t x
  rw [he]
  exact D.close _ _ (hs.trans ht) hx

variable {D}

theorem Clear.fit (q : D.Clear f) (hc : Crossed f e R) (he : e ≤ 1) (hw : e ≤ D.width) :
    Nonempty (Fit f e R D.room) :=
  hc.fit he (D.open_room.mem_nhds (q.inside (D.core (by rwa [abs_of_pos hc.pos]))))

theorem Clear.install (q : D.Clear f) (L : Fit f e R D.room) (hw : 2 * e ≤ D.width)
    (ht : t ∈ Icc (-(e ^ 2)) (e ^ 2)) : D.Clear (L.full t) := by
  have hs : Ioo (-L.cut) L.cut ⊆ Ioo D.left D.right :=
    fun x hx => D.core ((abs_lt.mpr hx).le.trans (L.narrower.le.trans hw))
  refine ⟨?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ Ioo (-L.cut) L.cut
    · exact L.full_inside ht h
    rw [(L.full_outer h).self_of_nhds t]
    exact q.inside hx
  intro x hx
  filter_upwards [q.outer _ hx, L.full_outer (fun e => hx (hs e))] with y hy hy'
  exact (hy' t).trans hy

theorem Clear.negative (q : D.Clear f) (q' : D.Clear h)
    (hf : Level f t R) (hh : Level h t R) (ht : t < 0) :
    ∃ F, Shift f h D.left D.right R (G 0 0) D.radius F := by
  apply q.closingArc.shift (q.confined.strand hf ht) (q'.confined.strand hh ht) D.positive D.covered
  · exact fun _ _ hx => (q.outer _ hx).trans (q'.outer _ hx).symm
  exact fun _ hx => (q'.inside hx).2

theorem Clear.positive (q : D.Clear f) (L : Fit f e R D.room) (hw : e ≤ D.width) :
    ∃ F, Shift (L.full (e ^ 2)) f (-e) e R (G 0 0) D.radius F :=
  L.shift sdiff_subset
    (fun _ hx => (q.inside (D.core ((abs_le.mpr hx).trans hw))).1)
    q.confined.left q.confined.right

end Region

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Compatible choices of a model and the two regular deformations -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {a b : ℝ} {U : Set ℂ} {s r : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {e x : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ} {H J : ℝ → ℝ → ℂ} {M : V → ℝ → ℂ} {w : V}

namespace Region

variable (D : Region G R r U)

/-- The central family, together with regular deformations from the
old negative end and back to the old positive end (F l.587–601). -/
structure Pieces where
  /-- Time range over which the tails can be held fixed. -/
  bound : ℝ
  /-- Positive marked depth. -/
  depth : ℝ
  /-- Family with frozen outer strands. -/
  frozen : ℝ → ℝ → ℂ
  /-- Family with the time restored on the outside. -/
  exterior : ℝ → ℝ → ℂ
  /-- Deformation from the old family to the simple end of the model. -/
  before : ℝ → ℝ → ℂ
  /-- Deformation from the loop of the model to the old family. -/
  after : ℝ → ℝ → ℂ
  freeze : Freezing G frozen exterior R r D.width bound
  narrow : 4 * depth < D.width
  short : 3 * depth ^ 2 < bound / 2
  /-- Data giving the strong model on this time interval. -/
  model : Fit (frozen (depth ^ 2)) depth R D.room
  first : Shift (frozen (-(depth ^ 2))) (model.full (-(depth ^ 2)))
    D.left D.right R (G 0 0) D.radius before
  last : Shift (model.full (depth ^ 2)) (frozen (depth ^ 2))
    (-depth) depth R (G 0 0) D.radius after

theorem pieces : Nonempty D.Pieces := by
  obtain ⟨b, H, J, w⟩ := D.original.freezing D.narrow D.width_small
  have h₁ := (show Continuous (fun x : ℝ => 4 * x) by fun_prop).tendsto' 0 0 (by simp)
  have h₂ := (show Continuous (fun x : ℝ => 3 * x ^ 2) by fun_prop).tendsto' 0 0 (by simp)
  have h₃ := (h₁.eventually (gt_mem_nhds D.narrow)).and
    ((h₂.eventually (gt_mem_nhds (half_pos w.small.1))).and (gt_mem_nhds one_pos))
  obtain ⟨e, he, h₄, h₅, h₆⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    (h₃.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < e at he
  change 4 * e < D.width at h₄
  change 3 * e ^ 2 < b / 2 at h₅
  have he' : e ≤ D.width := by linarith
  have h₇ : e ^ 2 ≤ b := by linarith [w.small.1]
  have h₈ : |e ^ 2| ≤ b := by rwa [abs_of_nonneg (sq_nonneg _)]
  have h₉ : |-(e ^ 2)| ≤ b := by rwa [abs_neg]
  have hp := D.frozen_clear w h₈
  have hn := D.frozen_clear w h₉
  have hc := (w.core _ (abs_le.mp h₈)).level.crossed ⟨he, he'.trans_lt D.ambient⟩
  obtain ⟨L⟩ := hp.fit hc (le_of_lt h₆) he'
  have h₀ := left_mem_Icc.mpr (neg_le_self (sq_nonneg e))
  obtain ⟨M, hM⟩ := hn.negative (hp.install L (by linarith) h₀) (w.core _ (abs_le.mp h₉)).level
    (L.full_level h₀) (neg_lt_zero.mpr (sq_pos_of_pos he))
  obtain ⟨N, hN⟩ := hp.positive L he'
  exact ⟨⟨b, e, H, J, M, N, w, h₄, h₅, L, hM, hN⟩⟩

end Region

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Smooth level data for a comparison with stopped time -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a : ℝ} {z : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {j : ℝ → ℝ} {s r : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ}
variable {A : Set ℂ} {e y : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ} {H J : ℝ → ℝ → ℂ} {z : V}

namespace Region

variable (D : Region G R r U)

/-- A stage where the time argument may have stopped at a fixed
movie level. Joint smoothness refers to the actual argument `s`,
the crossing equations to the level `t` (F l.587–601). -/
structure Stage (H : ℝ → ℝ → ℂ) (s t : ℝ) : Prop where
  smooth : ∀ y ∈ Icc (-R) R, ContDiffAt ℝ ∞ (uncurry H) (s, y)
  level : Level (H s) t R
  confined : D.Confined (H s)

variable {D}

theorem Stage.congr (q : D.Stage H s t) (e : J s = H s)
    (he : ∀ y ∈ Icc (-R) R, uncurry J =ᶠ[𝓝 (s, y)] uncurry H) : D.Stage J s t :=
  ⟨fun _ hy => (q.smooth _ hy).congr_of_eventuallyEq (he _ hy), e.symm ▸ q.level,
    e.symm ▸ q.confined⟩

theorem Stage.time (q : D.Stage H (j s) t) (hs : ContDiffAt ℝ ∞ j s) :
    D.Stage (fun t => H (j t)) s t := by
  refine ⟨fun y hy => ?_, q.level, q.confined⟩
  exact (q.smooth _ hy).comp (f := fun z : V => (j z.1, z.2)) (s, y)
    ((hs.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

namespace Pieces

variable (A' : D.Pieces)

theorem positive : 0 < A'.depth := A'.model.chart.pos

theorem small : A'.depth < D.width := by linarith [A'.narrow, A'.positive]

theorem time_lt : A'.depth ^ 2 < A'.bound := by linarith [A'.short, A'.freeze.small.1]

theorem frozen_stage (ht : |t| ≤ A'.bound) : D.Stage A'.frozen t t :=
  ⟨(A'.freeze.core _ (abs_le.mp ht)).smooth, (A'.freeze.core _ (abs_le.mp ht)).level,
    (D.frozen_clear A'.freeze ht).confined⟩

theorem inner_stage (ht : t ∈ Icc (-(A'.depth ^ 2)) (A'.depth ^ 2)) :
    D.Stage A'.model.full t t := by
  have hh := D.frozen_clear A'.freeze (t := A'.depth ^ 2)
    (by rw [abs_of_nonneg (sq_nonneg _)]; exact A'.time_lt.le)
  exact ⟨fun _ hx => A'.model.full_smooth ht hx, A'.model.full_level ht,
    (hh.install A'.model (by linarith [A'.narrow, A'.positive]) ht).confined⟩

theorem first_stage (s : ℝ) : D.Stage A'.before s (-(A'.depth ^ 2)) := by
  have hh := A'.frozen_stage (t := -(A'.depth ^ 2))
    (by rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; exact A'.time_lt.le)
  exact ⟨A'.first.smooth s,
    A'.first.negative hh.level (neg_lt_zero.mpr (sq_pos_of_pos A'.positive)) s,
    hh.confined.shift A'.first Subset.rfl s⟩

theorem last_stage (s : ℝ) : D.Stage A'.after s (A'.depth ^ 2) := by
  have hh := A'.inner_stage (right_mem_Icc.mpr (neg_le_self (sq_nonneg A'.depth)))
  exact ⟨A'.last.smooth s, A'.last.positive (hh.level.crossed
    ⟨A'.positive, A'.model.chart.lt⟩) s, hh.confined.shift A'.last
      (fun _ hx => D.core ((abs_lt.mpr hx).trans A'.small).le) s⟩

end Pieces

end Region

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
