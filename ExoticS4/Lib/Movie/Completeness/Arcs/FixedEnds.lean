module

public import ExoticS4.Lib.Movie.Completeness.Arcs.ClosingCurve

/-! # Isotopy with the external strands fixed (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Keeping the two exterior strands clear of both fillings -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {g h : ℝ → ℂ} {p : ℂ} {C : Set ℂ} {f : ℝ → ℂ} {r : ℝ}
variable {l R : ℝ} {F : ℝ → ℝ → ℂ}

theorem hull_ball (he : 0 < ε) (hc : C ⊆ ball p ε) : filledHull C ⊆ ball p ε := by
  have h : filledHull (ball p ε) = ball p ε := by
    apply filledHull_eq_self_of_isPreconnected_frontier isOpen_ball
    · rw [frontier_ball _ he.ne']
      exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) p ε
    intro h
    exact NormedSpace.unbounded_univ ℝ ℂ (by
      rw [← union_compl_self (ball p ε)]
      exact isBounded_ball.union h)
  exact (filledHull_mono hc).trans h.subset

theorem avoid_hull (he : 0 < ε) (hc : C ⊆ ball p ε) {A : Set ℝ}
    (ha : IsPreconnected A) (hf : ContinuousOn f A) (ht : t ∈ A)
    (ho : f t ∉ ball p ε) (hd : ∀ y ∈ A, f y ∉ C) :
    ∀ y ∈ A, f y ∉ filledHull C := by
  have h : Disjoint (f '' A) C := by
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩
    exact hd y hy
  intro y hy e
  exact ho (hull_ball he hc ((ha.image f hf).subset_filledHull h
    ⟨_, mem_image_of_mem f hy, e⟩ (mem_image_of_mem f ht)))

/-- A closing arc following the two outgoing strands up to specified cuts
and otherwise missing the whole curve (F l.587–601). -/
structure ClosingArc (f g : ℝ → ℂ) (a b R : ℝ) : Prop where
  back : Segment g (-1) 1
  start : ∀ᶠ t in 𝓝 (-1 : ℝ), g t = f (b + (t + 1))
  finish : ∀ᶠ t in 𝓝 (1 : ℝ), g t = f (a + (t - 1))
  cuts : ∃ l ∈ Ioc (-R) a, ∃ r ∈ Ico b R, ∀ y ∈ Icc (-R) R,
    f y ∈ g '' Icc (-1) 1 ↔ y ∈ Icc l a ∨ y ∈ Icc b r

/-- Smooth immersion of a strand, embedded and free of double points
throughout the subinterval being changed (F l.587–601). -/
structure Strand (f : ℝ → ℂ) (a b R : ℝ) (p : ℂ) (ε : ℝ) : Prop where
  lt : a < b
  smooth : ∀ y ∈ Icc (-R) R, ContDiffAt ℝ ∞ f y
  regular : ∀ y ∈ Icc (-R) R, deriv f y ≠ 0
  free : ∀ y ∈ Icc a b, ∀ t ∈ Icc (-R) R, f y = f t → y = t
  inside : MapsTo f (Icc a b) (ball p ε)
  left : f (-R) ∉ ball p ε
  right : f R ∉ ball p ε

theorem ClosingArc.bounds (d : ClosingArc f g a b R) : -R < a ∧ b < R := by
  obtain ⟨_, hl, _, hr, _⟩ := d.cuts
  exact ⟨hl.1.trans_le hl.2, hr.1.trans_lt hr.2⟩

theorem ClosingArc.subset (d : ClosingArc f g a b R) : Icc a b ⊆ Ioo (-R) R :=
  fun _ h => ⟨d.bounds.1.trans_le h.1, h.2.trans_lt d.bounds.2⟩

theorem Strand.segment (d : Strand f a b R p ε) (h : Icc a b ⊆ Ioo (-R) R) :
    Segment f a b := by
  have hs := h.trans Ioo_subset_Icc_self
  refine ⟨d.lt, fun y hy => ?_, fun _ hy => d.regular _ (hs hy),
    fun y hy _ ht e => d.free y hy _ (hs ht) e⟩
  filter_upwards [Icc_mem_nhds (h hy).1 (h hy).2] with t ht
  exact d.smooth _ ht

theorem ClosingArc.closes (d : ClosingArc f g a b R) (q : Strand f a b R p ε) : Closes f g a b := by
  refine ⟨q.segment d.subset, d.back, d.start, d.finish, ?_⟩
  obtain ⟨_, _, _, _, e⟩ := d.cuts
  intro y hy he
  rcases (e _ (Ioo_subset_Icc_self (d.subset (Ioo_subset_Icc_self hy)))).mp he with h | h
  · exact hy.1.not_ge h.2
  exact hy.2.not_ge h.1

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The far ends of the strands lie outside both hulls -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {g h : ℝ → ℂ} {z p : ℂ} {C U : Set ℂ} {f : ℝ → ℂ} {s r : ℝ}
variable {l R : ℝ} {F : ℝ → ℝ → ℂ}

/-- The free part of the prescribed ball after reserving both fixed
strands (F l.587–601). -/
def available (f : ℝ → ℂ) (a b R : ℝ) (p : ℂ) (ε : ℝ) :=
  ball p ε \ f '' (Icc (-R) R \ Ioo a b)

theorem Strand.clear (q : Strand f a b R p ε) (he : 0 < ε)
    (hc : MapsTo g (Icc (-1) 1) (ball p ε)) {A : Set ℝ} (ha : IsPreconnected A)
    (ha' : A ⊆ Icc (-R) R) (ht : t ∈ A) (ho : f t ∉ ball p ε)
    (hd : ∀ y ∈ A, y ∉ Icc a b ∧ f y ∉ g '' Icc (-1) 1) :
    ∀ y ∈ A, f y ∉ filledHull (boundary f g a b) := by
  have hs : boundary f g a b ⊆ ball p ε := union_subset q.inside.image_subset hc.image_subset
  have hf : ContinuousOn f A :=
    fun y hy => (q.smooth y (ha' hy)).continuousAt.continuousWithinAt
  apply avoid_hull he hs ha hf ht ho
  rintro y hy (⟨z, hz, ez⟩ | h)
  · exact (hd y hy).1 ((q.free _ hz y (ha' hy) ez) ▸ hz)
  exact (hd y hy).2 h

theorem Strand.outside (q : Strand f a b R p ε) (he : 0 < ε)
    (hc : MapsTo g (Icc (-1) 1) (ball p ε))
    (hl : l ∈ Ioc (-R) a) (hr : r ∈ Ico b R)
    (hd : ∀ y ∈ Icc (-R) R, y ∉ Icc l r → f y ∉ g '' Icc (-1) 1) :
    ∀ y ∈ Icc (-R) R, y ∉ Icc l r → f y ∉ filledHull (boundary f g a b) := by
  have hab := q.lt
  have h (y : ℝ) (hy : y ∈ Icc (-R) R) (h : y ∉ Icc l r) :
      y ∉ Icc a b ∧ f y ∉ g '' Icc (-1) 1 :=
    ⟨fun ha => h ⟨hl.2.trans ha.1, ha.2.trans hr.1⟩, hd _ hy h⟩
  intro y hy hy'
  rcases lt_or_ge y l with e | e
  · have hs : Ico (-R) l ⊆ Icc (-R) R := fun z hz =>
      ⟨hz.1, by linarith [hz.2, hl.2, hr.1, hr.2]⟩
    exact q.clear he hc isPreconnected_Ico hs (left_mem_Ico.mpr hl.1) q.left
      (fun _ hz => h _ (hs hz) (fun he => hz.2.not_ge he.1)) y ⟨hy.1, e⟩
  have hs : Ioc r R ⊆ Icc (-R) R := fun z hz =>
    ⟨by linarith [hz.1, hl.1, hl.2, hr.1], hz.2⟩
  exact q.clear he hc isPreconnected_Ioc hs (right_mem_Ioc.mpr hr.2) q.right
    (fun _ hz => h _ (hs hz) (fun he => hz.1.not_ge he.2)) y
      ⟨lt_of_not_ge fun h => hy' ⟨e, h⟩, hy.2⟩

theorem Slide.mono (d : Slide f h a b U F) (hs : U ⊆ C) : Slide f h a b C F :=
  { d with inside := fun s _ hy => hs (d.inside s hy) }

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Accessible common boundary and the relative slide -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {g h : ℝ → ℂ} {z p : ℂ} {f : ℝ → ℂ} {s r : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ}

theorem ClosingArc.slide (d : ClosingArc f g a b R) (q : Strand f a b R p ε)
    (q' : Strand h a b R p ε)
    (he : 0 < ε) (hc : MapsTo g (Icc (-1) 1) (ball p ε))
    (hh : ∀ t ∈ Icc (-R) R, t ∉ Ioo a b → f =ᶠ[𝓝 t] h)
    (ho : ∀ y ∈ Ioo a b, h y ∉ g '' Icc (-1) 1) :
    ∃ F, Slide f h a b (available f a b R p ε) F := by
  obtain ⟨l, hl, r, hr, hd⟩ := d.cuts
  have hab := q.lt
  have hs : Icc a b ⊆ Icc l r := Icc_subset_Icc hl.2 hr.1
  have hd' (y : ℝ) (hy : y ∈ Icc (-R) R) (hn : y ∉ Icc l r) :
      f y ∉ g '' Icc (-1) 1 := by
    intro h
    rcases (hd y hy).mp h with e | e
    · exact hn ⟨e.1, e.2.trans (hab.le.trans hr.1)⟩
    exact hn ⟨hl.2.trans (hab.le.trans e.1), e.2⟩
  have hx (y : ℝ) (hy : y ∈ Icc (-R) R) (hn : y ∉ Icc l r) :
      f y ∉ filledHull (boundary f g a b) ∧ f y ∉ filledHull (boundary h g a b) := by
    have heq (t : ℝ) (ht : t ∈ Icc (-R) R) (h : t ∉ Icc l r) : f t = _ :=
      (hh t ht (fun e => h (hs (Ioo_subset_Icc_self e)))).eq_of_nhds
    refine ⟨q.outside he hc hl hr hd' y hy hn, ?_⟩
    rw [heq y hy hn]
    exact q'.outside he hc hl hr (fun t ht h => by rw [← heq t ht h]; exact hd' t ht h)
      y hy hn
  have hl' : l ∈ Icc (-R) R := ⟨hl.1.le, by linarith [hl.2, hr.1, hr.2]⟩
  obtain ⟨t, ht, et⟩ := (hd l hl').mpr (Or.inl ⟨le_rfl, hl.2⟩)
  have hfreq : ∃ᶠ w in 𝓝 (g t),
      w ∉ filledHull (boundary f g a b) ∧ w ∉ filledHull (boundary h g a b) := by
    rw [et]
    apply Tendsto.frequently ((q.smooth _ hl').continuousAt.continuousWithinAt (s := Iio l))
    apply Eventually.frequently
    filter_upwards [Ico_mem_nhdsLT hl.1] with y hy
    exact hx _ ⟨hy.1, hy.2.le.trans hl'.2⟩ (fun e => hy.2.not_ge e.1)
  have ha := d.subset.trans Ioo_subset_Icc_self
  obtain ⟨F, hw⟩ := (d.closes q).slide (q'.segment d.subset)
    (hh _ (ha (left_mem_Icc.mpr hab.le)) (by simp))
    (hh _ (ha (right_mem_Icc.mpr hab.le)) (by simp)) ho ht hfreq
  refine ⟨F, hw.mono ?_⟩
  rintro z ⟨hz, hz'⟩
  constructor
  · rcases hz with h | h
    · exact hull_ball he (union_subset q.inside.image_subset hc.image_subset) h
    exact hull_ball he (union_subset q'.inside.image_subset hc.image_subset) h
  rintro ⟨y, ⟨hy, hn⟩, rfl⟩
  by_cases hy' : y ∈ Icc l r
  · apply hz' ((hd y hy).mpr _)
    rcases le_or_gt y a with e | e
    · exact Or.inl ⟨hy'.1, e⟩
    exact Or.inr ⟨le_of_not_gt fun h => hn ⟨e, h⟩, hy'.2⟩
  exact hz.elim (hx y hy hy').1 (hx y hy hy').2

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Extending a slide by the fixed pair of tails -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z p : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {s : ℝ}
variable {l R : ℝ} {F : ℝ → ℝ → ℂ}

/-- A change through immersed curves preserving every pair of coincident
points and confined to a ball and a parameter interval (F l.587–601). -/
structure Shift (f h : ℝ → ℂ) (a b R : ℝ) (p : ℂ) (ε : ℝ) (F : ℝ → ℝ → ℂ) : Prop where
  smooth : ∀ s, ∀ t ∈ Icc (-R) R, ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2) (s, t)
  regular : ∀ s, ∀ t ∈ Icc (-R) R, deriv (F s) t ≠ 0
  same : ∀ s, ∀ y ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R, F s y = F s t ↔ f y = f t
  inside : ∀ s, MapsTo (F s) (Ioo a b) (ball p ε)
  outer : ∀ t ∉ Ioo a b, ∀ᶠ y in 𝓝 t, ∀ s, F s y = f y
  start : ∀ t ∈ Icc (-R) R, ∀ᶠ y in 𝓝 t, ∀ s ≤ 0, F s y = f y
  finish : ∀ t ∈ Icc (-R) R, ∀ᶠ y in 𝓝 t, ∀ s ≥ 1, F s y = h y

/-- Use the slide only on the open interval between its fixed ends (F l.587–601). -/
def insertSlide (f : ℝ → ℂ) (a b : ℝ) (F : ℝ → ℝ → ℂ) (s y : ℝ) :=
  if y ∈ Ioo a b then F s y else f y

theorem Slide.outer_near (w : Slide f h a b U F) (ht : t ∉ Ioo a b) :
    ∀ᶠ y in 𝓝 t, ∀ s, insertSlide f a b F s y = f y := by
  by_cases h : t ∈ Icc a b
  · have he : t ∈ ({a, b} : Set ℝ) := by
      rcases h.1.eq_or_lt with rfl | hl
      · exact Or.inl rfl
      exact Or.inr (show t = b from h.2.eq_or_lt.resolve_right fun x => ht ⟨hl, x⟩)
    filter_upwards [w.outer t he] with y hy s
    simp [insertSlide, hy]
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with y hy s
  exact ite_eq_right (fun e => hy (Ioo_subset_Icc_self e))

theorem Slide.full_same (w : Slide f h a b (available f a b R p ε) F)
    (q : Strand f a b R p ε) (s : ℝ) {y : ℝ} (hy : y ∈ Icc (-R) R)
    (ht : t ∈ Icc (-R) R) :
    insertSlide f a b F s y = insertSlide f a b F s t ↔ f y = f t := by
  have h {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Icc (-R) R) (hn : v ∉ Ioo a b) :
      F s u ≠ f v ∧ f u ≠ f v := by
    exact ⟨fun e => (w.inside s hu).2 ⟨v, ⟨hv, hn⟩, e.symm⟩,
      fun e => hn (q.free u (Ioo_subset_Icc_self hu) v hv e ▸ hu)⟩
  unfold insertSlide
  by_cases ey : y ∈ Ioo a b <;> by_cases et : t ∈ Ioo a b
  · rw [ite_eq_left ey, ite_eq_left et]
    exact ⟨fun e => congrArg f (w.simple s (Ioo_subset_Icc_self ey)
      (Ioo_subset_Icc_self et) e), fun e => congrArg (F s)
        (q.free _ (Ioo_subset_Icc_self ey) t ht e)⟩
  · simp [ey, et, (h ey ht et).1, (h ey ht et).2]
  · simp [ey, et, (h et hy ey).1.symm, (h et hy ey).2.symm]
  simp [ey, et]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Changing the moving interval without changing any double point -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {g h : ℝ → ℂ} {z p : ℂ} {f : ℝ → ℂ} {s : ℝ} {R : ℝ} {F : ℝ → ℝ → ℂ}

theorem Slide.shift (w : Slide f h a b (available f a b R p ε) F)
    (q : Strand f a b R p ε)
    (hh : ∀ t ∈ Icc (-R) R, t ∉ Ioo a b → f =ᶠ[𝓝 t] h) :
    Shift f h a b R p ε (insertSlide f a b F) := by
  let G := insertSlide f a b F
  have hi (t : ℝ) (ht : t ∈ Ioo a b) : ∀ᶠ y in 𝓝 t, ∀ s, G s y = F s y := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy s
    exact ite_eq_left hy
  refine ⟨?_, ?_, fun s _ hy _ ht => w.full_same q s hy ht, ?_, fun _ => w.outer_near, ?_, ?_⟩
  · intro s t ht
    by_cases h : t ∈ Ioo a b
    · apply (w.smooth s t (Ioo_subset_Icc_self h)).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually (hi _ h)] with z hz
      exact hz z.1
    apply ((q.smooth _ ht).comp (f := Prod.snd) (s, t) contDiffAt_snd).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (w.outer_near h)] with z hz
    exact hz z.1
  · intro s t ht
    by_cases h : t ∈ Ioo a b
    · have he : G s =ᶠ[𝓝 t] F s := (hi _ h).mono fun _ e => e s
      exact he.deriv_eq.trans_ne (w.regular s t (Ioo_subset_Icc_self h))
    have he : G s =ᶠ[𝓝 t] f := (w.outer_near h).mono fun _ e => e s
    exact he.deriv_eq.trans_ne (q.regular t ht)
  · intro s t ht
    change G s t ∈ ball p ε
    exact ((hi t ht).self_of_nhds s).symm ▸ (w.inside s ht).1
  · intro t ht
    by_cases h : t ∈ Ioo a b
    · filter_upwards [hi _ h, w.start _ (Ioo_subset_Icc_self h)] with y he hy s hs
      exact (he s).trans (hy s hs)
    exact (w.outer_near h).mono fun _ e s _ => e s
  intro t ht
  by_cases h : t ∈ Ioo a b
  · filter_upwards [hi _ h, w.finish _ (Ioo_subset_Icc_self h)] with y he hy s hs
    exact (he s).trans (hy s hs)
  filter_upwards [w.outer_near h, hh t ht h] with y he hy s _
  exact (he s).trans hy

theorem ClosingArc.shift (d : ClosingArc f g a b R) (q : Strand f a b R p ε)
    (q' : Strand h a b R p ε)
    (he : 0 < ε) (hc : MapsTo g (Icc (-1) 1) (ball p ε))
    (hh : ∀ t ∈ Icc (-R) R, t ∉ Ioo a b → f =ᶠ[𝓝 t] h)
    (ho : ∀ y ∈ Ioo a b, h y ∉ g '' Icc (-1) 1) :
    ∃ F, Shift f h a b R p ε F := by
  obtain ⟨_, hw⟩ := d.slide q q' he hc hh ho
  exact ⟨_, hw.shift q hh⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
