module

public import ExoticS4.Lib.Movie.Completeness.Arcs.HalfPlane

/-! # Adapting the parametrization of a disk (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Rotation and reflection between two disk charts -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {h : ℝ → ℂ} {z p : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Edge" => (sphere (0 : ℂ) 1)
variable {K : Set ℂ} {w : ℂ → ℂ}

open Complex
open scoped ComplexConjugate

variable {q x : ℂ} {d : Bool}

theorem toDisk_toHalfPlane_of_ne (hp : p ∈ Edge) (hz : z ≠ p) :
    toHalfPlane p z + I ≠ 0 ∧ toDisk p (toHalfPlane p z) = z := by
  have h₀ : z / p ≠ 1 := by rwa [Ne, div_eq_one_iff_eq (pole_ne hp)]
  refine ⟨I_mul_one_add_div_one_sub_add_I_ne_zero h₀, ?_⟩
  rw [toDisk, toHalfPlane, sub_I_div_add_I_I_mul_one_add_div_one_sub h₀,
      mul_div_cancel₀ _ (pole_ne hp)]

theorem toHalfPlane_large (hp : p ∈ Edge) (hk : IsCompact K) :
    ∀ᶠ z in 𝓝 p, z ≠ p → toHalfPlane p z ∉ K := by
  have h : ∀ᶠ z in 𝓝 p, ∀ w ∈ K, I * (1 + z / p) ≠ w * (1 - z / p) := by
    apply hk.eventually_forall_of_forall_eventually
    intro w _
    have hc : Continuous (fun x : ℂ × ℂ =>
        I * (1 + x.1 / p) - x.2 * (1 - x.1 / p)) := by fun_prop
    have hn : I * (1 + p / p) - w * (1 - p / p) ≠ 0 := by
      rw [div_self (pole_ne hp), sub_self, mul_zero, sub_zero]
      exact mul_ne_zero I_ne_zero (by norm_num)
    exact ((hc.continuousAt (x := (p, w))).eventually_ne hn).mono fun _ hy => sub_ne_zero.mp hy
  filter_upwards [h] with z hz hn hm
  have h₀ : z / p ≠ 1 := by rwa [Ne, div_eq_one_iff_eq (pole_ne hp)]
  exact hz _ hm (div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h₀))).symm

/-- Optional complex conjugation (F l.587–601). -/
def turn (d : Bool) : ℂ →L[ℝ] ℂ :=
  if d then conjCLE.toContinuousLinearMap else ContinuousLinearMap.id ℝ ℂ

theorem turn_true (z : ℂ) : turn true z = conj z := rfl
theorem turn_false (z : ℂ) : turn false z = z := rfl

theorem turn_twice (d : Bool) (z : ℂ) : turn d (turn d z) = z := by
  cases d <;> simp [turn_true, turn_false]

theorem turn_toDisk (hq : q ∈ Edge) (p z : ℂ) (d : Bool) :
    p * turn d (toDisk q z / q) = toDisk p (reflect d z) := by
  rw [toDisk, mul_div_cancel_left₀ _ (pole_ne hq), toDisk]
  cases d
  · rfl
  rw [turn_true, reflect_true, map_div₀, map_sub, map_add, conj_I]
  congr 1
  rw [show -conj z - I = -(conj z - -I) by ring,
    show -conj z + I = -(conj z + -I) by ring, neg_div_neg_eq]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Extending a change of half-plane coordinates over the pole -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {a : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z p : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Edge" => (sphere (0 : ℂ) 1)
variable {K : Set ℂ}

open Complex
open scoped ComplexConjugate

variable {q y : ℂ} {e : ℂ ≃ₜ ℂ} {d : Bool}

/-- Moving the marked interval into a prescribed disk chart (F l.587–601). -/
def adjust (p q : ℂ) (d : Bool) (e : ℂ ≃ₜ ℂ) (z : ℂ) :=
  if z = q then p else toDisk p (reflect d (e (toHalfPlane q z)))

theorem adjust_pole (p : ℂ) (hq : q ∈ Edge) (he : Preserves e) :
    adjust p q d e =ᶠ[𝓝 q] fun z => p * turn d (z / q) := by
  obtain ⟨K, hk, hm⟩ := he.compact
  filter_upwards [toHalfPlane_large hq hk] with z hz
  by_cases hn : z = q
  · rw [adjust, ite_eq_left hn, hn, div_self (pole_ne hq)]
    cases d <;> simp [turn_true, turn_false]
  rw [adjust, ite_eq_right hn, hm _ (hz hn), ← turn_toDisk hq, (toDisk_toHalfPlane_of_ne hq hn).2]

theorem rank_cancel (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (he : LeftInverse v u) (z : ℂ) : Injective (fderiv ℝ u z) := by
  have h := congrArg (fun f => fderiv ℝ f z) he.id
  change fderiv ℝ (v ∘ u) z = fderiv ℝ id z at h
  rw [fderiv_comp z (hv.differentiable (by simp) _) (hu.differentiable (by simp) _),
    fderiv_id] at h
  exact (show LeftInverse (fderiv ℝ v (u z)) (fderiv ℝ u z) from
    fun y => DFunLike.congr_fun h y).injective

theorem adjust_at_pole (hp : p ∈ Edge) (hq : q ∈ Edge) (he : Preserves e) :
    (∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ (adjust p q d e) y) ∧
      Injective (fderiv ℝ (adjust p q d e) q) := by
  have h := adjust_pole (d := d) p hq he
  have h₁ : ContDiff ℝ ∞ (fun z => p * turn d (z / q)) :=
    contDiff_const.mul ((turn d).contDiff.comp (contDiff_id.div_const _))
  have h₂ : ContDiff ℝ ∞ (fun z => q * turn d (z / p)) :=
    contDiff_const.mul ((turn d).contDiff.comp (contDiff_id.div_const _))
  refine ⟨h.eventuallyEq_nhds.mono fun _ hh => h₁.contDiffAt.congr_of_eventuallyEq hh, ?_⟩
  rw [h.fderiv_eq]
  apply rank_cancel h₁ h₂
  intro z
  simp only [mul_div_cancel_left₀ _ (pole_ne hp), turn_twice, mul_div_cancel₀ _ (pole_ne hq)]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Transport of the whole disk and its boundary -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {a : ℝ} {h : ℝ → ℂ} {z p : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
local notation "Edge" => (sphere (0 : ℂ) 1)
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)

open Complex
open scoped ComplexConjugate

variable {q x y : ℂ} {e : ℂ ≃ₜ ℂ} {d : Bool}

theorem Preserves.bij (he : Preserves e) (d : Bool) :
    BijOn (reflect d ∘ e) Half Half := by
  have hm (z : ℂ) : (reflect d ∘ e) z ∈ Half ↔ z ∈ Half := by
    change 0 ≤ (reflect d (e z)).im ↔ z ∈ Half
    rw [reflect_im]
    exact he.half _
  refine ⟨fun _ h => (hm _).mpr h, ((reflect_injective _).comp e.injective).injOn, ?_⟩
  intro z hz
  have h : (reflect d ∘ e) (e.symm (reflect d z)) = z := by
    rw [comp_apply, Homeomorph.apply_symm_apply, reflect_twice]
  exact ⟨_, (hm _).mp (h.symm ▸ hz), h⟩

theorem toHalfPlane_bij (hp : p ∈ Edge) : BijOn (toHalfPlane p) (Disk \ {p}) Half := by
  refine ⟨fun z hz => (toDisk_toHalfPlane hp hz).1, ?_, fun z hz =>
    ⟨_, (toDisk_disk hp).mapsTo hz, toHalfPlane_toDisk hp (add_I_ne_zero_of_im_nonneg hz)⟩⟩
  intro z hz y hy e
  exact (toDisk_toHalfPlane hp hz).2.symm.trans ((congrArg _ e).trans (toDisk_toHalfPlane hp hy).2)

theorem adjust_disk (hp : p ∈ Edge) (hq : q ∈ Edge) (he : Preserves e) (d : Bool) :
    BijOn (adjust p q d e) Disk Disk := by
  have h : BijOn (adjust p q d e) (Disk \ {q}) (Disk \ {p}) := by
    apply ((toDisk_disk hp).comp ((he.bij d).comp (toHalfPlane_bij hq))).congr
    intro z hz
    exact (ite_eq_right (show z ≠ q from hz.2)).symm
  have ha : adjust p q d e q = p := ite_eq_left rfl
  have hs := h.insert (a := q) (by rw [ha]; exact fun h => h.2 rfl)
  have hi (x : ℂ) (hx : x ∈ Edge) : insert x (Disk \ {x}) = Disk := by
    ext y
    by_cases hy : y = x
    · simp only [hy, mem_insert_iff, true_or, true_iff]; exact sphere_subset_closedBall hx
    simp [hy]
  rwa [ha, hi _ hp, hi _ hq] at hs

theorem adjust_edge (hp : p ∈ Edge) (hq : q ∈ Edge) (he : Preserves e) (d : Bool) :
    BijOn (adjust p q d e) Edge Edge := by
  have hm (z : ℂ) (hz : z ∈ Disk) : adjust p q d e z ∈ Edge ↔ z ∈ Edge := by
    rcases eq_or_ne z q with rfl | hn
    · simp only [adjust, ite_true, hq, hp]
    have h₀ : z ∈ Disk \ {q} := ⟨hz, hn⟩
    have h : reflect d (e (toHalfPlane q z)) ∈ Half :=
      (he.bij d).mapsTo ((toHalfPlane_bij hq).mapsTo h₀)
    rw [adjust, ite_eq_right hn, toDisk_edge hp h,
      reflect_im, he.axis, toHalfPlane_edge hq h₀]
  have h := (adjust_disk hp hq he d).inter_mapsTo (s₂ := Edge) (t₂ := Edge)
    (fun _ h => (hm _ (sphere_subset_closedBall h)).mpr h) (fun _ h => (hm _ h.1).mp h.2)
  rwa [inter_eq_right.mpr sphere_subset_closedBall] at h

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Local changes of real coordinates up to the circle -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {a : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z p : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
local notation "Edge" => (sphere (0 : ℂ) 1)
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)

open Complex
open scoped ComplexConjugate

variable {q x y : ℂ} {e : ℂ ≃ₜ ℂ} {d : Bool}

/-- A smooth local change of real coordinates (F l.587–601). -/
structure Change (u : ℂ → ℂ) (z : ℂ) : Prop where
  near : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y
  rank : Injective (fderiv ℝ u z)

theorem Change.of_regular (h : Regular u z) : Change u z :=
  ⟨h.nearby.mono fun _ h => h.smooth, h.rank.1⟩

theorem Change.smooth (h : Change u z) : ContDiffAt ℝ ∞ u z := h.near.self_of_nhds

theorem Change.follow (hu : Change u z) (hv : Change v (u z)) : Change (v ∘ u) z := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hu.near, hu.smooth.continuousAt.eventually hv.near] with y hy hv
    exact hv.comp y hy
  rw [fderiv_comp _ (hv.smooth.differentiableAt (by simp))
    (hu.smooth.differentiableAt (by simp))]
  exact hv.rank.comp hu.rank

theorem Change.congr (h : Change u z) (he : v =ᶠ[𝓝 z] u) : Change v z := by
  refine ⟨?_, ?_⟩
  · filter_upwards [he.eventuallyEq_nhds, h.near] with y he hy
    exact hy.congr_of_eventuallyEq he
  rw [he.fderiv_eq]
  exact h.rank

theorem Change.nhds (h : Change u z) : ∀ᶠ y in 𝓝 z, Change u y := by
  obtain ⟨a⟩ := Inverse.exists_of_injective rfl h.smooth h.rank
  filter_upwards [eventually_eventually_nhds.mpr h.near, a.bijective_near] with y hy hj
  exact ⟨hy, hj.2.1⟩

theorem adjust_change (hp : p ∈ Edge) (hq : q ∈ Edge) (he : Preserves e)
    (d : Bool) (hz : z ∈ Disk) : Change (adjust p q d e) z := by
  rcases eq_or_ne z q with rfl | hn
  · exact ⟨(adjust_at_pole hp hq he).1, (adjust_at_pole hp hq he).2⟩
  have h₀ : z ∈ Disk \ {q} := ⟨hz, hn⟩
  have h₁ := Change.of_regular (toHalfPlane_regular hq h₀)
  have h₂ (x : ℂ) : Change e x :=
    ⟨Eventually.of_forall fun _ => he.smooth.contDiffAt,
      rank_cancel he.smooth he.inverse e.left_inv x⟩
  have h₃ (x : ℂ) : Change (reflect d) x :=
    ⟨Eventually.of_forall fun _ => (reflect d).contDiff.contDiffAt, by
      rw [ContinuousLinearMap.fderiv]; exact reflect_injective d⟩
  have h₄ : reflect d (e (toHalfPlane q z)) ∈ Half := by
    change 0 ≤ (reflect d _).im
    rw [reflect_im]
    exact (he.half _).mpr (toDisk_toHalfPlane hq h₀).1
  apply (((h₁.follow (h₂ _)).follow (h₃ _)).follow (Change.of_regular (toDisk_regular hp h₄))).congr
  filter_upwards [eventually_ne_nhds hn] with y hy
  exact ite_eq_right hy

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Adjusting the coordinates on a filling -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {h : ℝ → ℂ} {v : ℂ → ℂ} {z p : ℂ} {C : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
local notation "Edge" => (sphere (0 : ℂ) 1)
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)

open Complex
open scoped ComplexConjugate

variable {q x y : ℂ} {e : ℂ ≃ₜ ℂ} {d : Bool}

theorem Filling.change (D : Filling C) (hz : z ∈ Disk) : Change D.map z :=
  ⟨Eventually.of_forall fun _ => D.smooth.contDiffAt, D.rank _ hz⟩

theorem Filling.adapt (D : Filling C) (hp : p ∈ Edge) (hq : q ∈ Edge) (he : Preserves e)
    (d : Bool) : ∃ E : Filling C, ∀ x ∈ Half,
      E.map ∘ toDisk q =ᶠ[𝓝 x] D.map ∘ toDisk p ∘ reflect d ∘ e := by
  obtain ⟨v, hv, hh⟩ := smooth_around (isCompact_closedBall (0 : ℂ) 1)
    (f := adjust p q d e) (fun _ hz => (adjust_change hp hq he d hz).near)
  have h₀ : EqOn (adjust p q d e) v Disk := fun _ hz => (hh _ hz).eq_of_nhds.symm
  have h₁ := (adjust_disk hp hq he d).congr h₀
  have h₂ := (adjust_edge hp hq he d).congr (h₀.mono sphere_subset_closedBall)
  refine ⟨⟨D.map ∘ v, D.smooth.comp hv, ?_, D.onto.comp h₁, D.edge.comp h₂⟩, ?_⟩
  · intro z hz
    exact (((adjust_change hp hq he d hz).congr (hh _ hz)).follow
      (D.change (h₁.mapsTo hz))).rank
  intro x hx
  have h₃ := (toDisk_disk hq).mapsTo hx
  have hx' := (toDisk_regular hq hx).continuous
  filter_upwards [hx'.eventually (hh _ h₃.1), hx'.eventually_ne
    (show toDisk q x ≠ q from h₃.2), (continuousAt_id.add continuousAt_const).eventually_ne
      (add_I_ne_zero_of_im_nonneg hx)] with y hy hn h
  change D.map (v (toDisk q y)) = _
  rw [hy, adjust, ite_eq_right hn, toHalfPlane_toDisk hq (z := y) h]
  rfl

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
