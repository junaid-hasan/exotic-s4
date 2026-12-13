module

public import ExoticS4.Lib.Movie.Completeness.Planar.Flow

/-! # Contraction preserving the crossing relation (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {u r : ℝ} {x y z w : V} {f : V → V}
local notation "E" => (V × V)
variable {a b : ℝ}

/-! ## A local repair and its moving boundary -/

section

/-- Compact square in height and depth (F l.587–601). -/
def square (r : ℝ) : Set V := {z | ‖z‖ ≤ r}

theorem square_compact (r : ℝ) : IsCompact (square r) := by
  simpa only [closedBall, dist_zero_right] using! isCompact_closedBall (0 : V) r

theorem square_mem (h : 0 < r) : square r ∈ 𝓝 0 := by
  simpa only [closedBall, dist_zero_right] using! closedBall_mem_nhds (0 : V) h

theorem square_fst (h : z ∈ square r) : |z.1| ≤ r :=
  ((Real.norm_eq_abs _).symm.le.trans (norm_fst_le z)).trans h

/-- One replacement of the planar curves, relative to a shell.
The interior of this square will be moved to smaller scales (F l.587–601). -/
structure Patch (f : V → V) (R r : ℝ) where
  /-- Curves with a strong branch. -/
  g : V → V
  positive : 0 < r
  lt : r < R
  ordinary : Kink g (square R)
  strong : Strong g
  shell : ∀ z ∈ square R, r ≤ ‖z‖ → g z = f z

/-- Smooth transport on each plane that follows the original sheets
outside the shrinking inner square (F l.587–601). -/
structure Transport (f : V → V) (R r : ℝ) where
  /-- Velocity with parameters time and initial height. -/
  field : E → V
  smooth : ContDiff ℝ ∞ field
  /-- Global evolution from the initial plane. -/
  flow : Evolution field univ
  follows : ∀ u ≥ 0, ∀ z : V, |z.1| ≤ R → contract u z ∈ square R → r ≤ ‖z‖ →
    field ((u, z.1), f (contract u z)) =
      fderiv ℝ f (contract u z) (velocity (contract u z))

variable {R : ℝ}

/-- Transported points remain separated from the outer boundary
and converge uniformly to the original branch point (F l.587–601). -/
structure Contracts (P : Patch f R r) (T : Transport f R r) : Prop where
  avoids : ∀ u ≥ 0, ∀ z ∈ square r, ∀ w : V, w.1 = (contract u z).1 → ‖w‖ = R →
    T.flow.move u z.1 (P.g z) ≠ f w
  tends : ∀ ε > 0, ∀ᶠ u in atTop, ∀ z ∈ square r,
    dist (T.flow.move u z.1 (P.g z)) (f 0) < ε

namespace Transport

variable (T : Transport f R r)

theorem along (h : Kink f (square R)) (hu : 0 ≤ a)
    (hb : a ≤ b) (ht : |z.1| ≤ R) (hz : contract a z ∈ square R) (hr : r ≤ ‖z‖)
    (he : T.flow.move b z.1 x = f (contract b z) ∨
      T.flow.move a z.1 x = f (contract a z)) :
    ∀ s ∈ Icc a b, T.flow.move s z.1 x = f (contract s z) := by
  have hd (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt (fun v => f (contract v z))
      (T.field ((s, z.1), f (contract s z))) s := by
    have hm : contract s z ∈ square R := (contract_mono hs.1 _).trans hz
    rw [T.follows _ (hu.trans hs.1) _ ht hm hr]
    exact ((h.smooth _ hm).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (contract_deriv _ _)
  have h₁ {v : ℝ} := Evolution.compare (u := v) T.smooth (I := Icc a b) isPreconnected_Icc
    (F := fun s => T.flow.move s z.1 x) (G := fun v => f (contract v z))
    (fun s _ => T.flow.solves s trivial _ _) hd
  exact fun _ hs => (he.elim (h₁ (right_mem_Icc.mpr hb)) (h₁ (left_mem_Icc.mpr hb))) hs

end Transport

end

/-! ## Boundary control under planar transport -/

section

variable {R : ℝ} {P : Patch f R r} {T : Transport f R r}

namespace Contracts

theorem separate (D : Contracts P T) (h : Kink f (square R))
    (hu : 0 ≤ u) (hz : z ∈ square r) (hw : w ∈ square R)
    (ht : w.1 = (contract u z).1) (he : T.flow.move u z.1 (P.g z) = f w) :
    ‖contract (-u) w‖ < R := by
  let y := contract (-u) w
  have hy : y.1 = z.1 := by
    change (contract (-u) w).1 = _
    exact (show (contract (-u) w).1 = (contract (-u) (contract u z)).1 by
      simp only [contract] at ht ⊢; rw [ht]).trans (congrArg Prod.fst (contract_inv u z))
  have he' : contract u y = w := inv_contract _ _
  by_contra! hn
  have hc : Continuous (fun s => ‖contract s y‖) :=
    (smooth_contract.continuous.comp (f := fun s => (s, y)) (by fun_prop)).norm
  obtain ⟨a, ha, h₁⟩ := intermediate_value_Icc' hu hc.continuousOn
    (show R ∈ Icc ‖contract u y‖ ‖contract 0 y‖ by
      rw [contract_zero, he']; exact ⟨hw, hn⟩)
  change ‖contract a y‖ = R at h₁
  have h₂ : T.flow.move u y.1 (P.g z) = f (contract u y) := by rwa [hy, he']
  have h₃ := T.along h ha.1 ha.2 (z := y)
    (by rw [hy]; exact (square_fst hz).trans P.lt.le) h₁.le (P.lt.le.trans hn)
    (Or.inl h₂) a (left_mem_Icc.mpr ha.2)
  rw [hy] at h₃
  exact D.avoids a ha.1 z hz _ (by simp only [contract, hy]) h₁ h₃

/-- The new curves in contracting coordinates. Outside the moving square
they are exactly the original curves (F l.587–601). -/
def insert (P : Patch f R r) (T : Transport f R r) (u : ℝ) (z : V) : V :=
  if ‖contract (-u) z‖ ≤ R then
    T.flow.move u (contract (-u) z).1 (P.g (contract (-u) z))
  else f z

theorem inside (hz : ‖contract (-u) z‖ ≤ R) :
    insert P T u z = T.flow.move u (contract (-u) z).1 (P.g (contract (-u) z)) :=
  ite_eq_left hz

theorem outside (h : Kink f (square R)) (hu : 0 ≤ u) (hz : r ≤ ‖contract (-u) z‖) :
    insert P T u z = f z := by
  by_cases hm : ‖contract (-u) z‖ ≤ R
  · rw [inside hm, P.shell _ hm hz]
    have h₁ : contract 0 (contract (-u) z) ∈ square R := by rw [contract_zero]; exact hm
    have h₂ := T.along h le_rfl hu (square_fst (z := contract (-u) z) hm) h₁ hz
      (x := f (contract (-u) z))
      (Or.inr (by rw [T.flow.initial, contract_zero])) u (right_mem_Icc.mpr hu)
    rwa [inv_contract] at h₂
  exact ite_eq_right hm

theorem no_escape (D : Contracts P T) (h : Kink f (square R)) (hu : 0 ≤ u)
    (hz : ‖contract (-u) z‖ < r) (hw : w ∈ square R)
    (he : insert P T u z = insert P T u w) (ht : z.1 = w.1) :
    ‖contract (-u) w‖ < R := by
  by_contra! hn
  rw [inside (hz.trans P.lt).le, outside h hu (P.lt.le.trans hn)] at he
  exact (D.separate h hu hz.le hw (by rw [inv_contract, ht]) he).not_ge hn

end Contracts

end

/-! ## Properties of the moving inner square -/

section

variable {R : ℝ} {P : Patch f R r} {T : Transport f R r}

namespace Contracts

/-- On this square, the change is a smooth planar coordinate change
and a weighted dilation (F l.587–601). -/
def model (P : Patch f R r) (T : Transport f R r) (u : ℝ) : V → V :=
  (uncurry (T.flow.move u) ∘ trace P.g) ∘ contract (-u)

theorem smooth_flow (T : Transport f R r) (u : ℝ) :
    ContDiff ℝ ∞ (uncurry (T.flow.move u)) :=
  T.flow.at_height.comp (f := fun z : S => ((u, z.1), z.2)) (by fun_prop)

theorem model_kink (P : Patch f R r) (T : Transport f R r) (u : ℝ) :
    Kink (model P T u) (contract (-u) ⁻¹' square R) :=
  contract_kink (map_kink (smooth_flow T u) (T.flow.injective u)
    (fun {_} _ _ => T.flow.regular _ _ _) P.ordinary) _

theorem model_strong (P : Patch f R r) (T : Transport f R r) (u : ℝ) :
    Strong (model P T u) := by
  have h₀ : (0 : V) ∈ square R := by
    exact mem_of_mem_nhds (square_mem (P.positive.trans P.lt))
  exact contract_strong ((smooth_flow T u).contDiffAt.comp 0
    (contDiffAt_fst.prodMk (P.ordinary.smooth _ h₀)))
    (map_strong (smooth_flow T u) (T.flow.regular _ _ _) P.ordinary h₀ P.strong) _

theorem inner (hz : ‖contract (-u) z‖ < R) :
    insert P T u =ᶠ[𝓝 z] model P T u := by
  have hc : Continuous (fun z => ‖contract (-u) z‖) :=
    (smooth_contract.continuous.comp (f := fun z => (-u, z)) (by fun_prop)).norm
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with w hw
  exact inside (le_of_lt hw)

theorem outer (h : Kink f (square R)) (hu : 0 ≤ u) (hz : r < ‖contract (-u) z‖) :
    insert P T u =ᶠ[𝓝 z] f := by
  have hc : Continuous (fun z => ‖contract (-u) z‖) :=
    (smooth_contract.continuous.comp (f := fun z => (-u, z)) (by fun_prop)).norm
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hz)] with w hw
  exact outside h hu (le_of_lt hw)

theorem strong (P : Patch f R r) (T : Transport f R r) (u : ℝ) :
    Strong (insert P T u) := by
  have hi : insert P T u =ᶠ[𝓝 0] model P T u :=
    inner (by rw [contract_origin, norm_zero]; exact P.positive.trans P.lt)
  intro w hw
  rw [hi.fderiv.fderiv_eq] at hw
  exact model_strong _ _ _ w hw

end Contracts

end

/-! ## Preserving all projected incidences at every finite scale -/

section

variable {R : ℝ} {P : Patch f R r} {T : Transport f R r}

namespace Contracts

theorem nearby (D : Contracts P T) (h : Kink f (square R)) (hu : 0 ≤ u)
    (hz : z ∈ square R) (hw : w ∈ square R)
    (he : insert P T u z = insert P T u w ∧ z.1 = w.1 ∨ Related z w) :
    ∃ (g : V → V) (A : Set V), Kink g A ∧ z ∈ A ∧ w ∈ A ∧
      insert P T u =ᶠ[𝓝 z] g ∧ insert P T u =ᶠ[𝓝 w] g := by
  by_cases hm : r < ‖contract (-u) z‖ ∧ r < ‖contract (-u) w‖
  · exact ⟨f, square R, h, hz, hw, outer h hu hm.1, outer h hu hm.2⟩
  have hi : ‖contract (-u) z‖ < R ∧ ‖contract (-u) w‖ < R := by
    rcases he with ⟨he, ht⟩ | hr
    · by_cases hz' : ‖contract (-u) z‖ < r
      · exact ⟨hz'.trans P.lt, D.no_escape h hu hz' hw he ht⟩
      by_cases hw' : ‖contract (-u) w‖ < r
      · exact ⟨D.no_escape h hu hw' hz he.symm ht.symm, hw'.trans P.lt⟩
      rw [outside h hu (le_of_not_gt hz'), outside h hu (le_of_not_gt hw')] at he
      have e := related_norm (contract_related (-u) ((h.same _ hz _ hw).mp ⟨he, ht⟩))
      rw [e] at hm ⊢
      exact and_self_iff.mpr ((le_of_not_gt (fun h => hm ⟨h, h⟩)).trans_lt P.lt)
    rw [related_norm (contract_related (-u) hr)] at hm ⊢
    exact and_self_iff.mpr ((le_of_not_gt (fun h => hm ⟨h, h⟩)).trans_lt P.lt)
  exact ⟨_, _, model_kink P T u, hi.1.le, hi.2.le, inner hi.1, inner hi.2⟩

theorem ordinary (D : Contracts P T) (h : Kink f (square R)) (hu : 0 ≤ u) :
    Kink (insert P T u) (square R) where
  smooth z hz := by
    obtain ⟨g, A, hg, hm, _, he, _⟩ := D.nearby h hu hz hz (Or.inr (Or.inl rfl))
    exact (hg.smooth _ hm).congr_of_eventuallyEq he
  branch z hz := by
    obtain ⟨g, A, hg, hm, _, he, _⟩ := D.nearby h hu hz hz (Or.inr (Or.inl rfl))
    rw [he.fderiv_eq]
    exact hg.branch _ hm
  same z hz w hw := by
    by_cases he : insert P T u z = insert P T u w ∧ z.1 = w.1 ∨ Related z w
    · obtain ⟨g, A, hg, hm, hn, h₁, h₂⟩ := D.nearby h hu hz hw he
      rw [h₁.eq_of_nhds, h₂.eq_of_nhds]
      exact hg.same _ hm _ hn
    exact iff_of_false (fun h => he (.inl h)) (fun h => he (.inr h))
  cross z hz w hw hn hr := by
    obtain ⟨g, A, hg, hm, hk, h₁, h₂⟩ := D.nearby h hu hz hw (Or.inr hr)
    unfold Crossing
    rw [h₁.fderiv_eq, h₂.fderiv_eq]
    exact hg.cross _ hm _ hk hn hr

end Contracts

end

end ExoticS4.Movie.BranchEnd.Smoothing

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {δ : ℝ} {u r : ℝ} {x y p z w : V} {f : V → V} {b L : ℝ}
variable {R : ℝ} {P : Patch f R r} {T : Transport f R r}

/-! ## Scale and displacement bounds for the contracting patch -/

section

namespace Contracts

theorem small_source (r : ℝ) (h : 0 < δ) :
    ∀ᶠ u in atTop, ∀ z : V, ‖contract (-u) z‖ ≤ r → ‖z‖ < δ := by
  have hl := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const r)
  rw [zero_mul] at hl
  filter_upwards [eventually_ge_atTop 0, hl.eventually (gt_mem_nhds h)] with u hu h₁ z hz
  calc
    ‖z‖ = ‖contract u (contract (-u) z)‖ := by rw [inv_contract]
    _ ≤ _ := contract_shrinks hu _
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
    _ < δ := h₁

theorem small (D : Contracts P T) (h : Kink f (square R)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ z : V, dist (insert P T u z) (f z) < ε ∧
      (ε ≤ ‖z‖ → insert P T u z = f z) := by
  have hp := P.positive.trans P.lt
  have h₀ := (h.smooth 0 (mem_of_mem_nhds (square_mem hp))).continuousAt
  obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.mp h₀ _ (half_pos hε)
  filter_upwards [eventually_ge_atTop 0, D.tends _ (half_pos hε), small_source r hd,
    small_source r hε] with u hu ht hc hb z
  rcases le_or_gt r ‖contract (-u) z‖ with hz | hz
  · rw [outside h hu hz, dist_self]
    exact ⟨hε, fun _ => rfl⟩
  rw [inside (hz.trans P.lt).le]
  have he : dist (f 0) (f z) < ε / 2 := by
    rw [dist_comm]; exact hd' (by rw [dist_zero_right]; exact hc z hz.le)
  exact ⟨(dist_triangle _ _ _).trans_lt ((add_lt_add (ht _ hz.le) he).trans_eq (add_halves _)),
    fun he => False.elim ((hb z hz.le).not_ge he)⟩

theorem smooth_insert (P : Patch f R r) (T : Transport f R r) (h : Kink f (square R))
    {q : S} (hu : 0 < q.1) (hz : q.2 ∈ square R) :
    ContDiffAt ℝ ∞ (uncurry (insert P T)) q := by
  let W := fun w : S => contract (-w.1) w.2
  have hW : ContDiff ℝ ∞ W := smooth_contract.comp (contDiff_fst.neg.prodMk contDiff_snd)
  rcases lt_or_ge ‖W q‖ R with hm | hm
  · have h₁ : ContDiffAt ℝ ∞ (P.g ∘ W) q :=
      (P.ordinary.smooth _ (show W q ∈ square R from hm.le)).comp q hW.contDiffAt
    refine (T.flow.at_height.contDiffAt.comp q
      ((contDiffAt_fst.prodMk hW.contDiffAt.fst).prodMk h₁)).congr_of_eventuallyEq ?_
    filter_upwards [hW.continuous.continuousAt.norm.eventually (gt_mem_nhds hm)] with y hy
    exact inside (le_of_lt hy)
  refine ((h.smooth _ hz).comp q contDiffAt_snd).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hu),
    hW.continuous.continuousAt.norm.eventually (lt_mem_nhds (P.lt.trans_le hm))] with y hy hm
  exact outside h (le_of_lt hy) (le_of_lt hm)

end Contracts

end

/-! ## Extension to the limiting parameter -/

section

namespace Contracts

variable {s : ℝ}

/-- Time tends to infinity on either approach to the original branch (F l.587–601). -/
def time (L s : ℝ) := L + (s ^ 2)⁻¹

theorem time_ge (L s : ℝ) : L ≤ time L s := le_add_of_nonneg_right (by positivity)

theorem tends_time (L : ℝ) : Tendsto (time L) (𝓝[≠] 0) atTop := by
  have h : Tendsto (fun s : ℝ => s ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using! ((continuous_id.pow 2).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sq_pos_of_ne_zero hs
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_inv_nhdsGT_zero.comp h).eventually (eventually_ge_atTop (b - L))]
    with s hs
  exact sub_le_iff_le_add'.mp hs

/-- The original curves at zero and the transported patch elsewhere (F l.587–601). -/
def path (P : Patch f R r) (T : Transport f R r) (L s : ℝ) : V → V :=
  if s = 0 then f else insert P T (time L s)

theorem start (P : Patch f R r) (T : Transport f R r) (L : ℝ) :
    path P T L 0 = f := ite_eq_left rfl

theorem path_small (D : Contracts P T) (h : Kink f (square R)) (L : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 0, ∀ z : V, dist (path P T L s z) (f z) < ε ∧
      (ε ≤ ‖z‖ → path P T L s z = f z) := by
  filter_upwards [eventually_nhdsWithin_iff.mp ((tends_time L).eventually (D.small h hε))]
    with s hs z
  by_cases h₀ : s = 0
  · rw [h₀, start, dist_self]; exact ⟨hε, fun _ => rfl⟩
  rw [path, ite_eq_right h₀]
  exact hs h₀ z

theorem continuous (D : Contracts P T) (h : Kink f (square R)) (L : ℝ) :
    ContinuousAt (uncurry (path P T L)) 0 := by
  have h₀ := (h.smooth 0
    (mem_of_mem_nhds (square_mem (P.positive.trans P.lt)))).continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(continuousAt_fst (p := (0 : S))).eventually (D.path_small h L (half_pos hε)),
    (h₀.comp (x := (0 : S)) continuousAt_snd).eventually (ball_mem_nhds _ (half_pos hε))]
    with q h₁ h₂
  change dist (path P T L q.1 q.2) (path P T L 0 0) < ε
  rw [start]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (h₁ q.2).1 (mem_ball.mp h₂)).trans_eq
    (add_halves _))

end Contracts

end

/-! ## Construction of the limiting replacement -/

section

namespace Contracts

theorem smooth (D : Contracts P T) (h : Kink f (square R)) (hL : 0 < L)
    (q : S) (hz : q.2 ∈ square R) (hne : q ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry (path P T L)) q := by
  have h₁ : ContinuousAt Prod.fst q := continuousAt_fst
  by_cases he : q.1 = 0
  · have hp : 0 < ‖q.2‖ := norm_pos_iff.mpr fun h => hne (Prod.ext he h)
    have h₂ : ∀ᶠ s in 𝓝 q.1, ∀ z, dist (path P T L s z) (f z) < ‖q.2‖ / 2 ∧
        (‖q.2‖ / 2 ≤ ‖z‖ → path P T L s z = f z) := by
      rw [he]; exact D.path_small h L (half_pos hp)
    refine ((h.smooth _ hz).comp q contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [h₁.eventually h₂,
      (show ContinuousAt Prod.snd q from continuousAt_snd).norm.eventually
        (lt_mem_nhds (half_lt_self hp))] with y hy h
    exact (hy y.2).2 (le_of_lt h)
  have ht : ContDiffAt ℝ ∞ (fun s : ℝ => time L s) q.1 :=
    contDiffAt_const.add ((contDiffAt_id.pow 2).inv (pow_ne_zero _ he))
  refine ((smooth_insert P T h (q := (time L q.1, q.2)) (hL.trans_le (time_ge _ _)) hz).comp q
    ((ht.comp q contDiffAt_fst).prodMk contDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [h₁.eventually (eventually_ne_nhds he)] with y hy
  simp only [uncurry, path, ite_eq_right hy, comp_apply]

theorem replacement (D : Contracts P T) (h : Kink f (square R)) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (Replacement f (square R) ε) := by
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (D.small h hε))
  have hp := (hL L le_rfl).1
  have h₁ (s : ℝ) (z : V) : dist (path P T L s z) (f z) < ε ∧
      (ε ≤ ‖z‖ → path P T L s z = f z) := by
    by_cases hs : s = 0
    · rw [hs, start, dist_self]; exact ⟨hε, fun _ => rfl⟩
    rw [path, ite_eq_right hs]
    exact (hL _ (time_ge L s)).2 z
  refine ⟨⟨path P T L, fun z _ => by rw [start], D.continuous h L, D.smooth h hp, ?_,
    fun s z _ => by rw [← dist_eq_norm]; exact (h₁ s z).1,
    fun s z _ => (h₁ s z).2, ?_⟩⟩
  · intro s
    by_cases hs : s = 0
    · rwa [hs, start]
    rw [path, ite_eq_right hs]
    exact D.ordinary h (hp.le.trans (time_ge _ _))
  rw [path, ite_eq_right one_ne_zero]
  exact strong _ _ _

end Contracts

end

end ExoticS4.Movie.BranchEnd.Smoothing
