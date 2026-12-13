module

public import ExoticS4.Lib.Movie.Completeness.Arcs.Coordinates

/-! # Matching two fillings on a common collar (F l.587–601). -/

@[expose] public noncomputable section

/-! ## The common arc on a filled disk -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {a : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z p : ℂ} {C : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
local notation "Edge" => (sphere (0 : ℂ) 1)

open Complex
open scoped ComplexConjugate

variable {x y : ℂ} {e : ℂ ≃ₜ ℂ} {d : Bool} {L : ℂ → ℂ}

/-- An immersed strip parametrizing part of a closed boundary
(F l.587–601). -/
structure Along (L : ℂ → ℂ) (C : Set ℂ) : Prop where
  regular : ∀ z ∈ seam, Change L z
  edge : ∀ z ∈ seam, ∀ᶠ y in 𝓝 z, y.im = 0 → L y ∈ C
  misses : ∃ x ∈ C, x ∉ L '' seam

theorem Along.mem (h : Along L C) (hz : z ∈ seam) : L z ∈ C :=
  (h.edge _ hz).self_of_nhds (mem_seam.mp hz).1

theorem Filling.back (D : Filling C) : ∃ v, ContDiff ℝ ∞ v ∧
    (∀ z ∈ Disk, v (D.map z) = z) ∧
    ∀ x ∈ C, Change v x ∧ v x ∈ Edge ∧ ∀ᶠ y in 𝓝 x, D.map (v y) = y := by
  obtain ⟨v, hv, he⟩ := inverse_near (isCompact_closedBall (0 : ℂ) 1)
    (fun _ _ => Eventually.of_forall fun _ => D.smooth.contDiffAt) D.onto.injOn D.rank
  refine ⟨v, hv, fun z hz => (he _ hz).1.self_of_nhds, fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := D.edge.surjOn hx
  obtain ⟨hl, hr⟩ := he z (sphere_subset_closedBall hz)
  let d : Inverse D.map z (D.map z) :=
    ⟨v, rfl, D.smooth.contDiffAt, hv.contDiffAt, hl, hr⟩
  exact ⟨⟨Eventually.of_forall fun _ => hv.contDiffAt,
    d.symm.bijective_near.self_of_nhds.2.1⟩, by rwa [hl.self_of_nhds], hr⟩

theorem Filling.lift (D : Filling C) (h : Along L C) :
    ∃ p ∈ Edge, ∃ u, AxisMap u ∧
      ∀ z ∈ seam, D.map ∘ toDisk p ∘ u =ᶠ[𝓝 z] L := by
  obtain ⟨v, _, _, he⟩ := D.back
  obtain ⟨x, hx, hn⟩ := h.misses
  let p := v x
  have hp : p ∈ Edge := (he _ hx).2.1
  have h₁ (z : ℂ) (hz : z ∈ seam) :
      Change (v ∘ L) z ∧ v (L z) ∈ Disk \ {p} := by
    obtain ⟨hs, hr, hr'⟩ := he _ (h.mem hz)
    refine ⟨(h.regular _ hz).follow hs, sphere_subset_closedBall hr, fun e => hn ⟨z, hz, ?_⟩⟩
    exact hr'.self_of_nhds.symm.trans ((congrArg D.map (show v (L z) = v x from e)).trans
      (he _ hx).2.2.self_of_nhds)
  let u := toHalfPlane p ∘ (v ∘ L)
  have h₂ (z : ℂ) (hz : z ∈ seam) : Change u z :=
    (h₁ z hz).1.follow (Change.of_regular (toHalfPlane_regular hp (h₁ z hz).2))
  have h₃ (z : ℂ) (hz : z ∈ seam) : ∀ᶠ y in 𝓝 z, v (L y) ≠ p :=
    (h₁ z hz).1.smooth.continuousAt.eventually_ne (h₁ z hz).2.2
  refine ⟨p, hp, u, ⟨fun z hz => ⟨(mem_seam.mp hz).1, (h₂ z hz).near, ?_⟩,
    fun z hz => (h₂ z hz).rank⟩, fun z hz => ?_⟩
  · filter_upwards [h.edge z hz, h₃ _ hz] with y hy hne hy'
    have hj := (he _ (hy hy')).2.1
    exact (toHalfPlane_edge hp ⟨sphere_subset_closedBall hj, hne⟩).mp hj
  filter_upwards [(h.regular _ hz).smooth.continuousAt.eventually
    (he _ (h.mem hz)).2.2, h₃ z hz] with y hy hn'
  exact (congrArg D.map (toDisk_toHalfPlane_of_ne hp hn').2).trans hy

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Choosing the inward normal on the shared arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)
variable {s : ℝ}

open Complex
open scoped ComplexConjugate

variable {x y : ℂ} {d : Bool}

theorem turn_real (d : Bool) (hz : z.im = 0) : turn d z = z := by
  cases d
  · rfl
  rw [turn_true]
  exact Complex.ext rfl (by simp [hz])

theorem AxisMap.reverse (h : AxisMap u) (d : Bool) : AxisMap (u ∘ turn d) := by
  have hc (x : ℂ) (hx : x ∈ seam) : Change (u ∘ turn d) x := by
    have h' : Change (turn d) x :=
      ⟨Eventually.of_forall fun _ => (turn d).contDiff.contDiffAt, by
        rw [ContinuousLinearMap.fderiv]
        exact (show LeftInverse (turn d) (turn d) from turn_twice d).injective⟩
    apply h'.follow
    rw [turn_real d (mem_seam.mp hx).1]
    exact ⟨(h.axis _ hx).smooth, h.rank _ hx⟩
  refine ⟨fun x hx => ⟨(mem_seam.mp hx).1, (hc x hx).near, ?_⟩, fun x hx => (hc x hx).rank⟩
  filter_upwards [(h.axis _ hx).real] with y hy hz
  rw [comp_apply, turn_real d hz]
  exact hy hz

theorem AxisMap.sign (h : AxisMap u) (hz : z ∈ seam) :
    ∃ d : Bool, 0 < (fderiv ℝ (u ∘ turn d) z I).im := by
  have hn := ((h.axis z hz).diagonal (h.rank z hz)).2
  have he (d : Bool) : fderiv ℝ (u ∘ turn d) z I = fderiv ℝ u z (turn d I) := by
    have hd : DifferentiableAt ℝ u (turn d z) := by
      rw [turn_real d (mem_seam.mp hz).1]
      exact (h.axis _ hz).smooth.self_of_nhds.differentiableAt (by simp)
    rw [fderiv_comp _ hd (turn d).differentiableAt, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, turn_real d (mem_seam.mp hz).1]
  rcases hn.lt_or_gt with hl | hl
  · exact ⟨true, by rw [he, turn_true, conj_I, map_neg, neg_im]; exact neg_pos.mpr hl⟩
  exact ⟨false, by rwa [he, turn_false]⟩

theorem AxisMap.same_side (hu : AxisMap u) (hv : AxisMap v) (hz : z ∈ seam)
    (hp : 0 < (fderiv ℝ u z I).im) (he : ∃ᶠ y in 𝓝 z, u y ∉ Half ∧ v y ∉ Half) :
    0 < (fderiv ℝ v z I).im := by
  rcases ((hv.axis _ hz).diagonal (hv.rank _ hz)).2.lt_or_gt with hn | hn
  · obtain ⟨y, ⟨hy, hy'⟩, ⟨s, hs, hs'⟩, t, ht, ht'⟩ := (he.and_eventually
      (((hu.axis _ hz).slope (lt_mem_nhds hp)).and
        ((hv.axis _ hz).slope (gt_mem_nhds hn)))).exists
    have hy₀ : y.im < 0 := by
      by_contra! hl
      exact hy (show 0 ≤ (u y).im by rw [hs']; exact mul_nonneg hl (show 0 < s from hs).le)
    exact False.elim (hy' (show 0 ≤ (v y).im by rw [ht']; exact (mul_pos_of_neg_of_neg hy₀ ht).le))
  exact hn

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Making two disk parametrizations coincide in a collar -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {b : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z p : ℂ} {C : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Edge" => (sphere (0 : ℂ) 1)
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)
variable {w : ℂ → ℂ} {r : ℝ}

open Complex
open scoped ComplexConjugate

variable {q x y : ℂ} {e : ℂ ≃ₜ ℂ} {d : Bool} {L : ℂ → ℂ}

theorem lift_adjust (D : Filling C) (hp : p ∈ Edge) (hq : q ∈ Edge) (h : AxisMap u)
    (he : ∀ x ∈ seam, D.map ∘ toDisk p ∘ u =ᶠ[𝓝 x] L)
    (hz : z ∈ seam) (hn : 0 < (fderiv ℝ (u ∘ turn d) z I).im) :
    ∃ F : Filling C, ∀ x ∈ seam, F.map ∘ toDisk q =ᶠ[𝓝 x] L ∘ turn d := by
  obtain ⟨b, e, he', h₁⟩ := (h.reverse d).extension hz hn
  obtain ⟨F, hF⟩ := D.adapt hp hq he' b
  refine ⟨F, fun x hx => (hF x (mem_seam.mp hx).1.ge).trans ?_⟩
  have ht := (turn d).continuous.tendsto' _ _ (turn_real d (mem_seam.mp hx).1)
  filter_upwards [h₁ x hx, ht.eventually (he x hx)] with y hy hh
  exact (congrArg (D.map ∘ toDisk p) hy).trans hh

theorem lift_out (D : Filling C) (hp : p ∈ Edge)
    (he : D.map ∘ toDisk p ∘ u =ᶠ[𝓝 z] L) :
    ∀ᶠ y in 𝓝 z, L y ∉ filledHull C → u y ∉ Half := by
  filter_upwards [he] with y hy h hm
  exact h (hy ▸ D.onto.mapsTo ((toDisk_disk hp).mapsTo hm).1)

theorem align {A : Set ℂ} (D : Filling C) (E : Filling A)
    (h : Along L C) (h' : Along L A) (hq : q ∈ Edge) (hz : z ∈ seam)
    (ho : ∃ᶠ w in 𝓝 (L z), w ∉ filledHull C ∧ w ∉ filledHull A) :
    ∃ (F : Filling C) (G : Filling A) (d : Bool),
      ∀ x ∈ seam, F.map ∘ toDisk q =ᶠ[𝓝 x] L ∘ turn d ∧
        G.map ∘ toDisk q =ᶠ[𝓝 x] L ∘ turn d := by
  obtain ⟨p, hp, u, hu, he⟩ := D.lift h
  obtain ⟨r, hr, v, hv, hf⟩ := E.lift h'
  obtain ⟨d, hd⟩ := hu.sign hz
  have ht := (turn d).continuous.tendsto' _ _ (turn_real d (mem_seam.mp hz).1)
  have h₀ := h.regular z hz
  obtain ⟨i⟩ := Inverse.exists_of_injective rfl h₀.smooth h₀.rank
  have hm : ∃ᶠ y in 𝓝 z, (u ∘ turn d) y ∉ Half ∧ (v ∘ turn d) y ∉ Half := by
    intro hnot
    have h₁ := lift_out D hp (he _ hz)
    have h₂ := lift_out E hr (hf _ hz)
    obtain ⟨w, ⟨hw, hw'⟩, hw₀, ha, hb, hc⟩ := (ho.and_eventually
      (i.right.and (i.tends_back.eventually (h₁.and (h₂.and (ht.eventually hnot)))))).exists
    simp only [comp_apply, turn_twice] at hc
    exact hc ⟨ha (hw₀.symm ▸ hw), hb (hw₀.symm ▸ hw')⟩
  have h₁ := (hu.reverse d).same_side (hv.reverse d) hz hd hm
  obtain ⟨F, hF⟩ := lift_adjust D hp hq hu he hz hd
  obtain ⟨G, hG⟩ := lift_adjust E hr hq hv hf hz h₁
  exact ⟨F, G, d, fun x hx => ⟨hF _ hx, hG _ hx⟩⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Thickening a parametrized regular arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {g h : ℝ → ℂ} {v : ℂ → ℂ} {z : ℂ} {C : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {s : ℝ}

open Complex
open scoped ComplexConjugate

variable {x y : ℂ} {d : Bool}

/-- A common arc, with the two endpoints included in the smooth part
of the boundary (F l.587–601). -/
structure Cap (g : ℝ → ℂ) (C : Set ℂ) : Prop where
  near : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ g s ∧ g s ∈ C
  regular : ∀ t ∈ Icc (-1 : ℝ) 1, deriv g t ≠ 0
  misses : ∃ z ∈ C, z ∉ g '' Icc (-1) 1

/-- The normal strip along the arc (F l.587–601). -/
def strip (g : ℝ → ℂ) (z : ℂ) := g z.re + z.im • (I * deriv g z.re)

theorem strip_real (g : ℝ → ℂ) (t : ℝ) : strip g t = g t := by simp [strip]

theorem strip_smooth (h : ContDiffAt ℝ ∞ g z.re) : ContDiffAt ℝ ∞ (strip g) z :=
  (h.comp z reCLM.contDiff.contDiffAt).add (imCLM.contDiff.contDiffAt.smul
    (contDiffAt_const.mul ((h.derivWithin (m := ∞) (by simp)).comp z reCLM.contDiff.contDiffAt)))

theorem strip_deriv (h : ContDiffAt ℝ ∞ g t) (v : ℂ) :
    fderiv ℝ (strip g) t v = v * deriv g t := by
  have hg : HasFDerivAt (fun z : ℂ => g z.re)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g t)).comp reCLM) (t : ℂ) :=
    (h.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp _ reCLM.hasFDerivAt
  have hs (z : ℂ) (h : ContDiffAt ℝ ∞ g z.re) :
      ContDiffAt ℝ ∞ (fun z : ℂ => I * deriv g z.re) z :=
    contDiffAt_const.mul ((h.derivWithin (m := ∞) (by simp)).comp z reCLM.contDiff.contDiffAt)
  have hd := (hs (t : ℂ) h).differentiableAt (by simp)
  have he := (hg.add (imCLM.hasFDerivAt.smul hd.hasFDerivAt)).fderiv
  change fderiv ℝ (strip g) t = _ at he
  rw [he]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, reCLM_apply, imCLM_apply, ofReal_re, ofReal_im,
    zero_smul, zero_add, Complex.real_smul]
  rw [← mul_assoc, ← add_mul, re_add_im]

theorem Cap.along (d : Cap g C) : Along (strip g) C := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨(continuous_re.continuousAt.eventually (d.near t ht)).mono
      (fun _ h => strip_smooth h.1), fun x y h => ?_⟩
    rwa [strip_deriv (d.near _ ht).self_of_nhds.1, strip_deriv (d.near _ ht).self_of_nhds.1,
      mul_left_inj' (d.regular _ ht)] at h
  · rintro _ ⟨t, ht, rfl⟩
    filter_upwards [(continuous_re.continuousAt (x := (t : ℂ))).eventually (d.near _ ht)]
      with y hy he
    rw [strip, he, zero_smul, add_zero]
    exact hy.2
  simpa only [seam, image_image, strip_real] using d.misses

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The marked upper and lower semicircles -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
local notation "Edge" => (sphere (0 : ℂ) 1)

open Complex
open scoped ComplexConjugate

/-- Closed fixed semicircle (F l.587–601). -/
def top : Set ℂ := {z ∈ Edge | 0 ≤ z.im}

/-- Closed moving semicircle (F l.587–601). -/
def bottom : Set ℂ := {z ∈ Edge | z.im ≤ 0}

theorem pole_top : I ∈ Edge := mem_sphere_zero_iff_norm.mpr norm_I

theorem pole_bottom : -I ∈ Edge :=
  mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans norm_I)

theorem toDisk_height (t : ℝ) : (toDisk I t).im = (t ^ 2 - 1) / (t ^ 2 + 1) := by
  simp only [toDisk, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re, normSq_apply,
    add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im]
  ring

theorem toDisk_lower (t : ℝ) : toDisk I t ∈ bottom ↔ t ∈ Icc (-1) 1 := by
  have h : toDisk I t ∈ Edge :=
      (toDisk_edge pole_top (z := t) (show (0 : ℝ) ≤ 0 from le_rfl)).mpr rfl
  have ht : 0 < t ^ 2 + 1 := by positivity
  rw [bottom, mem_ofPred_eq, toDisk_height, div_le_iff₀ ht, zero_mul, and_iff_right h]
  change _ ↔ -1 ≤ t ∧ t ≤ 1
  constructor
  · intro h; constructor <;> nlinarith
  rintro ⟨h₁, h₂⟩
  nlinarith

theorem toDisk_upper (t : ℝ) : toDisk (-I) t ∈ top ↔ t ∈ Icc (-1) 1 := by
  have h : toDisk (-I) t ∈ Edge :=
    (toDisk_edge pole_bottom (z := t) (show (0 : ℝ) ≤ 0 from le_rfl)).mpr rfl
  have he : toDisk (-I) t = -toDisk I t := neg_mul _ _
  rw [top, mem_ofPred_eq, and_iff_right h, he, neg_im, neg_nonneg, ← toDisk_lower, bottom,
    mem_ofPred_eq,
    and_iff_right ((toDisk_edge pole_top (z := t) (show (0 : ℝ) ≤ 0 from le_rfl)).mpr rfl)]

theorem top_eq : toDisk (-I) '' seam = top := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact (toDisk_upper t).mpr ht
  intro z h
  have hn : z ≠ -I := fun he => (show (-I).im < 0 by simp).not_ge (he ▸ h.2)
  have hz : z ∈ Disk \ {-I} := ⟨sphere_subset_closedBall h.1, hn⟩
  have he := (toDisk_toHalfPlane pole_bottom hz).2
  have hr := (toHalfPlane_edge pole_bottom hz).mp h.1
  refine ⟨_, mem_seam.mpr ⟨hr, ?_⟩, he⟩
  rw [← toDisk_upper,
      show ((toHalfPlane (-I) z).re : ℂ) = toHalfPlane (-I) z from Complex.ext rfl hr.symm, he]
  exact h

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A common collar of two smooth Jordan disks -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {g h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ} {C : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)
variable {w : ℂ → ℂ}

open Complex
open scoped ComplexConjugate

variable {x y : ℂ} {e : ℂ ≃ₜ ℂ} {d : Bool} {A : Set ℂ} {D : Filling C} {E : Filling A}

/-- Coordinated parametrizations agreeing past the fixed semicircle
(F l.587–601). -/
structure Together (D : Filling C) (E : Filling A) (g : ℝ → ℂ) : Prop where
  common : ∀ z ∈ top, D.map =ᶠ[𝓝 z] E.map
  cap : ∀ t ∈ Icc (-1 : ℝ) 1, D.map (toDisk (-I) t) = g t

theorem together (D : Filling C) (E : Filling A) (h : Cap g C) (h' : Cap g A)
    (ht : t ∈ Icc (-1 : ℝ) 1)
    (ho : ∃ᶠ w in 𝓝 (g t), w ∉ filledHull C ∧ w ∉ filledHull A) :
    ∃ (F : Filling C) (G : Filling A), Together F G g := by
  rw [← strip_real g t] at ho
  obtain ⟨F, G, d, he⟩ := align D E h.along h'.along pole_bottom (mem_image_of_mem _ ht) ho
  refine ⟨F, G, ?_, ?_⟩
  · intro z hz
    rw [← top_eq] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have h₁ : x ∈ Half := (mem_seam.mp hx).1.ge
    have e := (he x hx).1.trans (he x hx).2.symm
    obtain ⟨v, hv, hl, hr⟩ := (toDisk_regular pole_bottom h₁).inverse
    have ht : Tendsto v (𝓝 (toDisk (-I) x)) (𝓝 x) := by
      simpa only [hl.self_of_nhds] using! hv.continuous.tendsto
    filter_upwards [hr, ht.eventually e] with y hy hm
    exact (congrArg F.map hy.symm).trans (hm.trans (congrArg G.map hy))
  intro u hu
  have e := (he (u : ℂ) (mem_image_of_mem _ hu)).1.eq_of_nhds
  rwa [comp_apply, comp_apply, turn_real d rfl, strip_real] at e

theorem Together.left (h : Together D E g) :
    D.map '' top = g '' Icc (-1) 1 := by
  rw [← top_eq, seam, image_image, image_image]
  exact image_congr fun _ ht => h.cap _ ht

theorem Together.swap (h : Together D E g) : Together E D g := by
  refine ⟨fun _ hz => (h.common _ hz).symm, fun t ht => ?_⟩
  rw [← (h.common _ ((toDisk_upper _).mpr ht)).eq_of_nhds, h.cap t ht]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
