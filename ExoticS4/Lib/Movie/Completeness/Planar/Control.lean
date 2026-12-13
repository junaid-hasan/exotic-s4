module

public import ExoticS4.Lib.Movie.Completeness.Planar.Decrease
public import Mathlib.Topology.TietzeExtension

/-! # A common decreasing function on the plane (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Gluing the boundary values of the two sides -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {g : ℝ → ℂ} {R t a b : ℝ} {x : ℂ} {C U : Set ℂ} {h : ℂ → ℂ} {F : ℂ → ℝ} {W : Set ℂ}

theorem Line.lift (l : Line g R) {P : ℂ → Prop} (hP : ∀ᶠ t in 𝓝 0, P (g t)) :
    ∀ᶠ x in 𝓝 (g 0), x ∈ g '' Icc (-R) R → P x := by
  obtain ⟨W, hw, ho, h₀⟩ := _root_.mem_nhds_iff.mp hP
  have hk := ((isCompact_Icc (a := -R) (b := R)).diff ho).image_of_continuousOn
    (l.continuous.mono sdiff_subset)
  have hn : g 0 ∉ g '' (Icc (-R) R \ W) := by
    rintro ⟨x, hx, h⟩
    exact hx.2 (l.inj (Ioo_subset_Icc_self l.zero_mem) hx.1 h.symm ▸ h₀)
  filter_upwards [hk.isClosed.isOpen_compl.eventually_mem hn] with x hx hm
  obtain ⟨t, ht, rfl⟩ := hm
  exact hw (by_contra fun h => hx ⟨t, ⟨ht, h⟩, rfl⟩)

theorem glued (S : Sides C (g 0)) (l : Line g R)
    (hm : ∀ᶠ x in 𝓝 (g 0), x ∈ C ↔ x ∈ g '' Icc (-R) R)
    (A : Portion g S.first) (B : Portion g S.second) :
    ∃ F : ℂ → ℝ, F =ᶠ[𝓝[S.first] (g 0)] A.value ∧ F =ᶠ[𝓝[S.second] (g 0)] B.value := by
  classical
  let F := fun x => if x ∈ S.first then A.value x else B.value x
  have h : ∀ᶠ x in 𝓝 (g 0), x ∈ g '' Icc (-R) R → A.value x = B.value x :=
    l.lift ((A.along.and B.along).mono fun _ ht => ht.1.2.trans ht.2.2.symm)
  refine ⟨F, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ite_eq_left hx
  filter_upwards [self_mem_nhdsWithin, hm.filter_mono nhdsWithin_le_nhds,
    h.filter_mono nhdsWithin_le_nhds] with x hx hx' hh
  unfold F
  split
  · exact hh (hx'.mp ((S.meet _).mp ⟨by assumption, hx⟩))
  · rfl

theorem Portion.smooth_near (A : Portion g U) (he : F =ᶠ[𝓝[U] (g 0)] A.value) :
    ∀ᶠ x in 𝓝 (g 0), x ∈ U → x ≠ g 0 → 0 < F x ∧ ∃ h : ℂ → ℝ,
      ContDiffAt ℝ ∞ h x ∧ F =ᶠ[𝓝[U] x] h ∧ ∃ v, fderiv ℝ h x v < 0 := by
  filter_upwards [A.regular, eventually_eventually_nhds.mpr
    (eventually_nhdsWithin_iff.mp he)] with x hx hh hm hn
  have e : F =ᶠ[𝓝[U] x] A.value := eventually_nhdsWithin_iff.mpr hh
  obtain ⟨hp, H, hH, he', hv⟩ := hx hm hn
  exact ⟨(e.eq_of_nhdsWithin hm).symm ▸ hp, H, hH, e.trans he', hv⟩

theorem Portion.near (A : Portion g U) (he : F =ᶠ[𝓝[U] (g 0)] A.value) :
    ∀ᶠ x in 𝓝 (g 0), x ∈ U → ContinuousWithinAt F U x := by
  filter_upwards [A.smooth_near he] with x hx h
  by_cases hn : x = g 0
  · subst x; exact A.continuous.congr_of_eventuallyEq he (he.eq_of_nhdsWithin h)
  obtain ⟨_, H, hH, he', _⟩ := hx h hn
  exact hH.continuousAt.continuousWithinAt.congr_of_eventuallyEq he' (he'.eq_of_nhdsWithin h)

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Common tangential decrease at the seam -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {g : ℝ → ℂ} {R t : ℝ} {x : ℂ} {C U : Set ℂ} {h : ℂ → ℂ} {F H : ℂ → ℝ}

/-- Both local representatives decrease in the specified direction
(F l.587–601). -/
def Shrinks (F : ℂ → ℝ) (x v : ℂ) : Prop :=
  ∃ H J : ℂ → ℝ, ContDiffAt ℝ ∞ H x ∧ ContDiffAt ℝ ∞ J x ∧
    fderiv ℝ H x v < 0 ∧ fderiv ℝ J x v < 0 ∧
    ∀ᶠ y in 𝓝 x, F y = H y ∨ F y = J y

theorem Portion.tangent (A : Portion g U) (l : Line g R)
    (he : F =ᶠ[𝓝[U] (g 0)] A.value) :
    ∀ᶠ t in 𝓝 0, t ≠ 0 → ∃ h : ℂ → ℝ, ContDiffAt ℝ ∞ h (g t) ∧
      F =ᶠ[𝓝[U] (g t)] h ∧ fderiv ℝ h (g t) (-t • deriv g t) < 0 := by
  have hg := l.continuous.continuousAt (Icc_mem_nhds l.zero_mem.1 l.zero_mem.2)
  have h : ∀ᶠ t in 𝓝 0, g t ∈ U ∧ F (g t) = t ^ 2 := by
    filter_upwards [A.along, hg.eventually (eventually_nhdsWithin_iff.mp he)] with s hs h
    exact ⟨hs.1, (h hs.1).trans hs.2⟩
  filter_upwards [hg.eventually (A.smooth_near he), eventually_eventually_nhds.mpr h,
    isOpen_Ioo.eventually_mem l.zero_mem] with t ht hh hm hn
  obtain ⟨_, H, hH, eq, _⟩ := ht hh.self_of_nhds.1
    (l.inj.ne (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self l.zero_mem) hn)
  have ha := (l.analytic t hm hn).differentiableAt
  have he' : H ∘ g =ᶠ[𝓝 t] fun s => s ^ 2 := by
    filter_upwards [hh, ha.continuousAt.eventually
      (eventually_nhdsWithin_iff.mp eq)] with s hs he
    exact (he hs.1).symm.trans hs.2
  have hd := (hH.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t ha.hasDerivAt
  have hd' : HasDerivAt (fun s => s ^ 2) (2 * t) t :=
    by simpa using! (hasDerivAt_id' t).pow 2
  refine ⟨H, hH, eq, ?_⟩
  rw [map_smul, hd.unique (hd'.congr_of_eventuallyEq he'), smul_eq_mul]
  nlinarith [sq_pos_of_ne_zero hn]

theorem Sides.tangent (S : Sides C (g 0)) (l : Line g R)
    (A : Portion g S.first) (B : Portion g S.second)
    (he : F =ᶠ[𝓝[S.first] (g 0)] A.value) (he' : F =ᶠ[𝓝[S.second] (g 0)] B.value) :
    ∀ᶠ t in 𝓝 0, t ≠ 0 → Shrinks F (g t) (-t • deriv g t) := by
  filter_upwards [A.tangent l he, B.tangent l he'] with t ht ht' hn
  obtain ⟨H, hH, hh, hd⟩ := ht hn
  obtain ⟨J, hJ, hj, hd'⟩ := ht' hn
  refine ⟨H, J, hH, hJ, hd, hd', ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hh, eventually_nhdsWithin_iff.mp hj] with y hy hy'
  exact (S.cover y).imp hy hy'

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A continuous two-sided measure near the center -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {g : ℝ → ℂ} {R t : ℝ} {x : ℂ} {C U : Set ℂ} {h : ℂ → ℂ} {F : ℂ → ℝ}

/-- Local distance function whose directions of decrease include the
motion along the given arc (F l.587–601). -/
structure Control (g : ℝ → ℂ) (F : ℂ → ℝ) : Prop where
  zero : F (g 0) = 0
  continuous : ∀ᶠ x in 𝓝 (g 0), ContinuousAt F x
  near : ∀ᶠ x in 𝓝 (g 0), x ≠ g 0 → 0 < F x ∧ ∃ v, Shrinks F x v
  tangent : ∀ᶠ t in 𝓝 0, t ≠ 0 → Shrinks F (g t) (-t • deriv g t)

theorem Portion.off (A : Portion g U) (he : F =ᶠ[𝓝[U] (g 0)] A.value) :
    ∀ᶠ x in 𝓝 (g 0), U ∈ 𝓝 x → x ≠ g 0 → ∃ v, Shrinks F x v := by
  filter_upwards [A.smooth_near he] with x hx hu hn
  obtain ⟨_, H, hH, hh, v, hv⟩ := hx (mem_of_mem_nhds hu) hn
  rw [nhdsWithin_eq_nhds.mpr hu] at hh
  exact ⟨v, H, H, hH, hH, hv, hv, hh.mono fun _ h => Or.inl h⟩

theorem Portion.cont (A : Portion g U) (hc : IsClosed U)
    (he : F =ᶠ[𝓝[U] (g 0)] A.value) :
    ∀ᶠ x in 𝓝 (g 0), ContinuousWithinAt F U x := by
  filter_upwards [A.near he] with x hx
  by_cases h : x ∈ U
  · exact hx h
  exact continuousWithinAt_of_notMem_closure (by rwa [hc.closure_eq])

theorem Line.control (l : Line g R) : ∃ F, Control g F := by
  obtain ⟨C, _, hm, ⟨S⟩⟩ := l.sides
  have hg := l.continuous.continuousAt (Icc_mem_nhds l.zero_mem.1 l.zero_mem.2)
  have hc : ∀ᶠ t in 𝓝 0, g t ∈ C := by
    filter_upwards [hg.eventually hm, isOpen_Ioo.eventually_mem l.zero_mem] with t ht h
    exact ht.mpr (mem_image_of_mem _ (Ioo_subset_Icc_self h))
  obtain ⟨A⟩ := S.left.portion l hc (fun _ h => ((S.meet _).mpr h).1)
  obtain ⟨B⟩ := S.right.portion l hc (fun _ h => ((S.meet _).mpr h).2)
  obtain ⟨F, he, he'⟩ := glued S l hm A B
  have ht := S.tangent l A B he he'
  refine ⟨F, ?_, ?_, ?_, ht⟩
  · rw [he.eq_of_nhdsWithin A.along.self_of_nhds.1, A.along.self_of_nhds.2]
    norm_num
  · filter_upwards [A.cont S.closed_first he, B.cont S.closed_second he'] with x hx hy
    exact (hx.union hy).continuousAt (mem_of_superset univ_mem (fun y _ => S.cover y))
  have hl : ∀ᶠ x in 𝓝 (g 0), x ∈ g '' Icc (-R) R → x ≠ g 0 → ∃ v, Shrinks F x v :=
    l.lift (ht.mono fun t h hn => ⟨_, h (fun e => hn (congrArg g e))⟩)
  filter_upwards [hl, hm, A.smooth_near he, B.smooth_near he',
    A.off he, B.off he'] with x hl hm ha hb hx hy hn
  refine ⟨(S.cover x).elim (fun h => (ha h hn).1) (fun h => (hb h hn).1), ?_⟩
  by_cases h : x ∈ S.first
  · by_cases h' : x ∈ S.second
    · exact hl (hm.mp ((S.meet x).mp ⟨h, h'⟩)) hn
    exact hx (mem_of_superset (S.closed_second.isOpen_compl.mem_nhds h')
      (fun y h => (S.cover y).resolve_right h)) hn
  exact hy (mem_of_superset (S.closed_first.isOpen_compl.mem_nhds h)
    (fun y h => (S.cover y).resolve_left h)) hn

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
variable {u t r : ℝ} {x y p w : V}

/-! ## Transferring the directions of decrease to the original plane -/

section

namespace Arc

variable {g h : ℝ → V} {H : V → V} {a : ℝ} {P : V → ℂ} {F : ℂ → ℝ} {v : V} {R : ℝ} {L : V → ℝ}

theorem Shrinks.pull (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (F ∘ P) y)
    (hP : ContDiffAt ℝ ∞ P x) (hd : Shrinks F (P x) (fderiv ℝ P x v)) :
    v ∈ descent (F ∘ P) x := by
  obtain ⟨H, J, hH, hJ, h₁, h₂, he⟩ := hd
  apply descent_of_pieces hc (G := H ∘ P) (J := J ∘ P)
    (hP.continuousAt.eventually he) (hH.comp x hP) (hJ.comp x hP)
  · rwa [fderiv_comp _ (hH.differentiableAt (by simp))
      (hP.differentiableAt (by simp)), ContinuousLinearMap.comp_apply]
  rwa [fderiv_comp _ (hJ.differentiableAt (by simp))
    (hP.differentiableAt (by simp)), ContinuousLinearMap.comp_apply]

/-- A germ of a gauge compatible with the arc (F l.587–601). -/
structure LocalGauge (g : ℝ → V) (L : V → ℝ) : Prop where
  zero : L (g 0) = 0
  continuous : ∀ᶠ x in 𝓝 (g 0), ContinuousAt L x
  near : ∀ᶠ x in 𝓝 (g 0), x ≠ g 0 → 0 < L x ∧ (descent L x).Nonempty
  tangent : ∀ᶠ t in 𝓝 0, t ≠ 0 → -t • deriv g t ∈ descent L (g t)

theorem Simple.localGauge (d : Simple g R) : ∃ L, LocalGauge g L := by
  obtain ⟨P, r, hP, l⟩ := d.plane
  obtain ⟨F, hF⟩ := l.control
  have hc : ∀ᶠ x in 𝓝 (g 0), ContinuousAt (F ∘ P) x := by
    filter_upwards [hP.continuous.continuousAt.eventually (show ∀ᶠ x in 𝓝 (P (g 0)),
      ContinuousAt F x from hF.continuous)] with y hy
    exact hy.comp hP.continuous.continuousAt
  refine ⟨F ∘ P, hF.zero, hc, ?_, ?_⟩
  · filter_upwards [hP.continuous.continuousAt.eventually
      (show ∀ᶠ x in 𝓝 (P (g 0)), _ from hF.near), hP.distinct, hP.regular,
      eventually_eventually_nhds.mpr hc] with x hx h h' he hn
    obtain ⟨hp, v, hv⟩ := hx (fun e => hn (h e))
    obtain ⟨w, hw⟩ := (h' hn).2.2 v
    exact ⟨hp, w, Shrinks.pull he (h' hn).1 (hw.symm ▸ hv)⟩
  have h₀ : 0 ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr d.pos, d.pos⟩
  have hg := (d.smooth 0 (Ioo_subset_Icc_self h₀)).continuousAt
  filter_upwards [hF.tangent, isOpen_Ioo.eventually_mem h₀, hg.eventually hP.regular,
    hg.eventually (eventually_eventually_nhds.mpr hc)] with t ht h h' he hn
  have hm := Ioo_subset_Icc_self h
  have hs := (h' (d.inj.ne hm (Ioo_subset_Icc_self h₀) hn)).1
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((d.smooth _ hm).differentiableAt (by simp)).hasDerivAt
  apply Shrinks.pull he hs
  rw [map_smul, ← hd.deriv]
  exact ht hn

end Arc

end

/-! ## Extending the gauge while keeping small sublevels local -/

section

namespace Arc

variable {g h : ℝ → V} {K : Set V} {F : ℂ → ℝ} {v : V} {L : V → ℝ}

theorem descent_congr {M : V → ℝ} (he : L =ᶠ[𝓝 x] M) :
    descent L x = descent M x := by
  have h (v : V) (q : ℝ) : Rate L x v q ↔ Rate M x v q := by
    let G := fun p : (V × V) × ℝ => p.1.1 + p.2 • p.1.2
    have hg : Tendsto G (𝓝 ((x, v), 0)) (𝓝 x) :=
      (show Continuous G by unfold G; fun_prop).tendsto' _ _ (by simp [G])
    apply eventually_congr
    filter_upwards [hg.eventually he,
      ((continuousAt_fst (p := ((x, v), (0 : ℝ)))).fst.eventually he)] with p hp hy
    change L (p.1.1 + p.2 • p.1.2) = M _ at hp
    rw [hp, hy]
  ext v
  simp only [descent, mem_ofPred_eq, h]

theorem LocalGauge.extend (h : LocalGauge g L) :
    ∃ D : Gauge (g 0), L =ᶠ[𝓝 (g 0)] D.value := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (h.continuous.and h.near)
  let K := closedBall (g 0) (r / 2)
  have hk : IsCompact K := isCompact_closedBall _ _
  have h₁ : K ⊆ ball (g 0) r := closedBall_subset_ball (half_lt_self hr)
  have hc : ContinuousOn L K :=
    fun _ hx => (hs (h₁ hx)).1.continuousWithinAt
  obtain ⟨u, hu⟩ := ContinuousMap.exists_restrict_eq hk.isClosed
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩
  have he (x : V) (hx : x ∈ K) : u x = L x :=
    DFunLike.congr_fun hu ⟨x, hx⟩
  let F := fun x => max (u x) (dist x (g 0) - r / 4)
  have hF : Continuous F := by unfold F; fun_prop
  have h₀ : F (g 0) = 0 := by
    unfold F
    rw [he _ (mem_closedBall_self (by linarith)), h.zero, dist_self]
    exact max_eq_left (by linarith)
  have hp (x : V) (hn : x ≠ g 0) : 0 < F x := by
    by_cases hx : x ∈ K
    · exact lt_max_of_lt_left ((hs (h₁ hx)).2 hn |>.1 |>.trans_eq (he _ hx).symm)
    have h' := lt_of_not_ge (show ¬dist x (g 0) ≤ r / 2 from hx)
    exact lt_max_of_lt_right (by linarith)
  have hb : IsCompact {x | F x ≤ r / 4} := by
    apply hk.of_isClosed_subset (isClosed_le hF continuous_const)
    intro x hx
    have h₂ := (max_le_iff.mp (show F x ≤ r / 4 from hx)).2
    exact mem_closedBall.mpr (by linarith)
  refine ⟨⟨F, hF, h₀, hp, r / 4, by linarith, hb⟩, ?_⟩
  filter_upwards [ball_mem_nhds (g 0) (show 0 < r / 4 by linarith)] with x hx
  have h₂ : x ∈ K := mem_closedBall.mpr (by linarith [mem_ball.mp hx])
  have h₃ : 0 ≤ L x := by
    by_cases hn : x = g 0
    · rw [hn, h.zero]
    exact ((hs (h₁ h₂)).2 hn).1.le
  exact (he _ h₂).symm.trans (max_eq_left (by rw [he _ h₂]; linarith [mem_ball.mp hx])).symm

end Arc

end

end ExoticS4.Movie.BranchEnd.Smoothing

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "north" => ((0, 1) : V)
variable {u t : ℝ} {x y z w : V} {f : V → V}

/-! ## A compact sublevel with the prescribed directions -/

section

namespace Arc

variable {g h : ℝ → V} {b : ℝ} {v : V} {R : ℝ} {L : V → ℝ}

theorem LocalGauge.sublevel (h : LocalGauge g L) (hg : ContinuousAt g 0) :
    ∃ D : Gauge (g 0), (∀ x, x ≠ g 0 → D.value x ≤ D.top →
      (descent D.value x).Nonempty) ∧
      ∀ᶠ t in 𝓝 0, t ≠ 0 → -t • deriv g t ∈ descent D.value (g t) := by
  obtain ⟨D, he⟩ := h.extend
  obtain ⟨ε, hε, hk⟩ := Metric.mem_nhds_iff.mp (h.near.and he.eventuallyEq_nhds)
  obtain ⟨b, hb, hs⟩ := D.small hε
  have h' : IsCompact {x | D.value x ≤ min b D.top} := D.compact.of_isClosed_subset
    (isClosed_le D.continuous continuous_const) fun _ hx =>
      (le_min_iff.mp (show _ ≤ min b D.top from hx)).2
  refine ⟨{ D with top := min b D.top, pos := lt_min hb D.pos, compact := h' }, ?_, ?_⟩
  · intro x hn hx
    obtain ⟨hx', he'⟩ := hk (mem_ball.mpr (hs x (le_min_iff.mp hx).1))
    change (descent D.value x).Nonempty
    rw [← descent_congr he']
    exact (hx' hn).2
  filter_upwards [h.tangent, hg.eventually he.eventuallyEq_nhds] with t ht he' hn
  rw [← descent_congr he']
  exact ht hn

variable {O : Set V}

theorem slice_deriv (h : Kink f O) (hz : ((0, t) : V) ∈ O) :
    deriv (fun y => f (0, y)) t = fderiv ℝ f (0, t) north := by
  have hd := ((h.smooth _ hz).differentiableAt (by simp)).hasFDerivAt
  exact (hd.comp_hasDerivAt t ((hasDerivAt_const (x := t) (0 : ℝ)).prodMk
    (hasDerivAt_id' t))).deriv

theorem slice_simple (h : Kink f O) (hR : 0 < R) (hs : square R ⊆ O) :
    Simple (fun y => f (0, y)) R := by
  have hm (t : ℝ) (ht : t ∈ Icc (-R) R) : ((0, t) : V) ∈ O := by
    apply hs
    simpa only [square, mem_ofPred_eq, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_le_iff]
      using And.intro hR.le (abs_le.mpr ht)
  refine ⟨hR, fun t ht => (h.smooth _ (hm t ht)).comp t
    (contDiffAt_const.prodMk contDiffAt_id), ?_, ?_⟩
  · intro t ht u hu he
    rcases (h.same _ (hm _ ht) _ (hm _ hu)).mp ⟨he, rfl⟩ with e | ⟨v, e, e'⟩
    · exact congrArg Prod.snd e
    have hv : (0 : ℝ) = v ^ 2 := congrArg Prod.fst e
    have hv' : v = 0 := by nlinarith
    rw [hv', neg_zero] at e'
    rw [hv'] at e
    exact congrArg Prod.snd (e.trans e'.symm)
  intro t ht hn
  rw [slice_deriv h (hm _ ht), Ne, h.branch _ (hm _ ht)]
  exact fun he => hn (congrArg Prod.snd he)

end Arc

end

/-! ## Reducing the smooth family to one local replacement -/

section

variable {O B : Set V} {R : ℝ}

theorem restrict_kink (h : Kink f O) (hs : B ⊆ O) : Kink f B :=
  ⟨fun z hz => h.smooth z (hs hz), fun z hz => h.branch z (hs hz),
    fun z hz w hw => h.same z (hs hz) w (hs hw),
    fun z hz w hw => h.cross z (hs hz) w (hs hw)⟩

theorem driver_of_kink (h : Kink f O) (ho : IsOpen O) (h₀ : (0 : V) ∈ O) :
    ∃ R > 0, Kink f (square R) ∧ Nonempty (Driver f R) := by
  obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h₀)
  have hs : square (a / 2) ⊆ O := fun z hz =>
    hsub (mem_ball.mpr (by rw [dist_zero_right]; exact lt_of_le_of_lt hz (half_lt_self ha)))
  obtain ⟨L, hL⟩ := (Arc.slice_simple h (half_pos ha) hs).localGauge
  obtain ⟨G, hG, he⟩ := hL.sublevel (by
    exact ContinuousAt.comp (f := fun t : ℝ => ((0, t) : V))
      (h.smooth _ h₀).continuousAt (by fun_prop))
  obtain ⟨b, hb, hn⟩ := Metric.mem_nhds_iff.mp he
  let R := min a b / 2
  have hr : 0 < R := half_pos (lt_min ha hb)
  have hd : square R ⊆ O := fun z hz => hs (show ‖z‖ ≤ a / 2 from
    le_trans hz (div_le_div_of_nonneg_right (min_le_left a b) (by norm_num)))
  refine ⟨R, hr, restrict_kink h hd, Driver.Fits.driver ⟨hG, ?_⟩ h ho hd⟩
  rintro ⟨t, y⟩ hz hn' ht _
  change t = 0 at ht
  subst t
  have hy : y ∈ ball (0 : ℝ) b := by
    rw [mem_ball, dist_zero_right]
    exact (norm_snd_le ((0, y) : V)).trans_lt
      (lt_of_le_of_lt hz ((half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _)))
  have he' := hn hy (fun e => hn' (Prod.ext rfl e))
  rw [Arc.slice_deriv h (hd hz), ← map_smul] at he'
  have hv : -y • north = velocity (0, y) := by ext <;> simp [velocity]
  rw [hv] at he'
  exact he'

theorem replaceable_of_patchable
    (H : ∀ (f : V → V) (R : ℝ), 0 < R → Kink f (square R) → Patchable f R) :
    Replaceable := by
  apply replaceable_of_driver
  rintro f ⟨O, ho, h⟩
  obtain ⟨R, hr, hk, hd⟩ := driver_of_kink (restrict_kink h interior_subset)
    isOpen_interior (mem_interior_iff_mem_nhds.mpr ho)
  exact ⟨R, hr, hk, hd, H _ _ hr hk⟩

end

end ExoticS4.Movie.BranchEnd.Smoothing
