module

public import ExoticS4.Lib.Movie.Completeness.Transversality.DoubleCurve

/-! # Critical points of time on a regular level (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.CerfTest

open Set Function Filter
open scoped Manifold ContDiff Topology
open ContinuousLinearMap TauCeti

variable {E U V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

open Module
open scoped Pointwise

/-! ## A second-order rank test for folds of outer time -/

section

/-- Acceleration of `f` on a curve with prescribed velocity and acceleration. -/
def acc (f : E → Y) (x v w : E) : Y :=
  fderiv ℝ (fderiv ℝ f) x v v + fderiv ℝ f x w

/-- No nonstationary two-jet in a time fibre solves the level equations
through second order. For an immersed curve this rules out degenerate
critical points of its time coordinate. -/
def Fold (f : E → Y) (τ : E →L[ℝ] ℝ) (x : E) : Prop :=
  ∀ v, v ≠ 0 → τ v = 0 → fderiv ℝ f x v = 0 → ∀ w, τ w = 0 → acc f x v w ≠ 0

/-- Append the derivative of each equation in a free spatial direction. -/
def prolong (f : E → Y) (L : U →L[ℝ] E) (z : E × U) : Y × Y :=
  (f z.1, fderiv ℝ f z.1 (L z.2))

theorem prolong_derivative {f : E → Y} (L : U →L[ℝ] E) {x : E}
    (hs : ContDiffAt ℝ ∞ f x) (u : U) (v : E) (a : U) :
    fderiv ℝ (prolong f L) (x, u) (v, a) =
      (fderiv ℝ f x v, fderiv ℝ (fderiv ℝ f) x v (L u) + fderiv ℝ f x (L a)) := by
  have h₁ := (hs.differentiableAt (by simp)).hasFDerivAt.comp
    (f := Prod.fst) (x, u) hasFDerivAt_fst
  have h₂ := (hs.hasFDerivAt_fderiv (by simp)).comp (f := Prod.fst) (x, u) hasFDerivAt_fst
  have h₃ := L.hasFDerivAt.comp (f := Prod.snd) (x, u) hasFDerivAt_snd
  have h := DFunLike.congr_fun (h₁.prodMk (h₂.clm_apply h₃)).fderiv (v, a)
  exact h.trans (Prod.ext rfl (add_comm _ _))

theorem kernel_line [FiniteDimensional ℝ E]
    {T : E →L[ℝ] Y} (hr : Surjective T) (hd : finrank ℝ Y + 1 = finrank ℝ E)
    {v : E} (hne : v ≠ 0) (hv : T v = 0) : T.ker = ℝ ∙ v := by
  have h := T.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hr, finrank_top] at h
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
  rw [finrank_span_singleton hne]
  exact le_of_eq (Nat.add_left_cancel (h.trans hd.symm))

/-- The radial variation of the extra direction already accounts for
the entire kernel of a regular prolonged equation. -/
theorem fold_of_prolong [FiniteDimensional ℝ E] [FiniteDimensional ℝ U]
    {f : E → Y} {τ : E →L[ℝ] ℝ} {x : E} (hs : ContDiffAt ℝ ∞ f x)
    {L : U →L[ℝ] E} (hl : ∀ w, τ w = 0 → ∃ u, L u = w)
    (hd : finrank ℝ (Y × Y) + 1 = finrank ℝ (E × U))
    (hr : ∀ u, L u ≠ 0 → fderiv ℝ f x (L u) = 0 →
      Surjective (fderiv ℝ (prolong f L) (x, u))) : Fold f τ x := by
  intro v hv htv hz w htw hw
  obtain ⟨u, rfl⟩ := hl v htv
  obtain ⟨a, rfl⟩ := hl w htw
  let T := fderiv ℝ (prolong f L) (x, u)
  have h₀ : T (0, u) = 0 := by
    simp [T, prolong_derivative L hs, hz]
  have hn : ((0 : E), u) ≠ 0 := fun h => hv ((congrArg L (congrArg Prod.snd h)).trans (map_zero _))
  have hm : (L u, a) ∈ T.ker := by
    change T (L u, a) = 0
    unfold T
    rw [prolong_derivative L hs]
    exact Prod.ext hz hw
  rw [kernel_line (hr u hv hz) hd hn h₀] at hm
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
  exact hv ((congrArg Prod.fst ht.symm).trans (smul_zero t))

end

/-! ## First-order rank from the augmented fold equations -/

section

theorem smooth_prolong {f : E → Y} {x : E} (hs : ContDiffAt ℝ ∞ f x)
    (L : U →L[ℝ] E) (u : U) : ContDiffAt ℝ ∞ (prolong f L) (x, u) :=
  (hs.comp (f := Prod.fst) (x, u) contDiffAt_fst).prodMk
    (((hs.fderiv_right (m := ∞) (by simp)).comp (f := Prod.fst) (x, u) contDiffAt_fst).clm_apply
      (L.contDiff.comp contDiff_snd).contDiffAt)

/-- Where the spatial block is singular, its nonzero kernel vector
gives a test point at which the augmented equations have full rank. -/
theorem rank_of_prolong [FiniteDimensional ℝ Y]
    {f : E → Y} {x : E} (hs : ContDiffAt ℝ ∞ f x)
    {L : U →L[ℝ] E} (hi : Injective L)
    (hd : finrank ℝ U = finrank ℝ Y)
    (hr : ∀ u, L u ≠ 0 → fderiv ℝ f x (L u) = 0 →
      Surjective (fderiv ℝ (prolong f L) (x, u))) : Surjective (fderiv ℝ f x) := by
  let T := (fderiv ℝ f x).comp L
  by_cases h : Injective T
  · have sur := ((isInvertible_iff_injective_of_finrank_eq hd).mpr h).surjective
    intro y
    obtain ⟨u, hu⟩ := sur y
    exact ⟨L u, hu⟩
  · rw [injective_iff_map_eq_zero] at h
    push Not at h
    obtain ⟨u, hz, hu⟩ := h
    intro y
    obtain ⟨⟨v, a⟩, hv⟩ := hr u ((map_ne_zero_iff _ hi).mpr hu) hz (y, 0)
    rw [prolong_derivative L hs] at hv
    exact ⟨v, congrArg Prod.fst hv⟩

/-- A rank test can be descended along any smooth map into its domain. -/
theorem descend {g : U → E} {f : E → Y} {x : U} (hg : DifferentiableAt ℝ g x)
    (hf : DifferentiableAt ℝ f (g x)) (hr : Surjective (fderiv ℝ (f ∘ g) x)) :
    Surjective (fderiv ℝ f (g x)) := by
  rw [fderiv_comp _ hf hg] at hr
  intro y
  obtain ⟨v, hv⟩ := hr y
  exact ⟨_, hv⟩

end

/-! ## Second-order chain rules for the fold test -/

section

variable {f : E → Y} {g : Y → V} {x : E}

theorem acc_add (f : E → Y) (x v w u : E) :
    acc f x v (w + u) = acc f x v w + fderiv ℝ f x u := by
  rw [acc, acc, map_add, add_assoc]

theorem acc_comp (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x)) (v w : E) :
    acc (g ∘ f) x v w = acc g (f x) (fderiv ℝ f x v) (acc f x v w) := by
  unfold acc
  rw [TauCeti.fderiv_fderiv_comp_apply (hg.of_le (by simp)) (hf.of_le (by simp)),
    fderiv_comp _ (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, map_add, add_assoc]

theorem acc_congr {h : E → Y} (he : f =ᶠ[𝓝 x] h) (v w : E) :
    acc f x v w = acc h x v w := by
  rw [acc, acc, (he.fderiv (𝕜 := ℝ)).fderiv_eq, he.fderiv_eq]

theorem acc_const (y : Y) (x v w : E) : acc (fun _ => y) x v w = 0 := by
  simp [acc, fderiv_fun_const]

theorem acc_linear (L : E →L[ℝ] Y) (x v w : E) : acc L x v w = L w := by
  simp [acc]

theorem acc_proj (L : Y →L[ℝ] V) (hf : ContDiffAt ℝ ∞ f x) (v w : E) :
    acc (L ∘ f) x v w = L (acc f x v w) := by
  rw [acc_comp hf L.contDiff.contDiffAt, acc_linear]

theorem acc_prod {h : E → V} (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x)
    (v w : E) : acc (fun z => (f z, h z)) x v w = (acc f x v w, acc h x v w) :=
  Prod.ext (acc_proj (fst ℝ Y V) (hf.prodMk hh) v w).symm
    (acc_proj (snd ℝ Y V) (hf.prodMk hh) v w).symm

theorem acc_id (x v w : E) : acc id x v w = w :=
  acc_linear (ContinuousLinearMap.id ℝ E) _ _ _

/-- Pulling back a fold to an immersed parametrization that preserves
elapsed time cannot create a degenerate critical curve. -/
theorem Fold.pull {τ : E →L[ℝ] ℝ} {σ : Y →L[ℝ] ℝ} {s : ℝ}
    (h : Fold g σ (f x)) (hf : ContDiffAt ℝ ∞ f x) (hi : Injective (fderiv ℝ f x))
    (hg : ContDiffAt ℝ ∞ g (f x)) (ht : σ ∘ f =ᶠ[𝓝 x] fun z => τ z + s) :
    Fold (g ∘ f) τ x := by
  have d : σ.comp (fderiv ℝ f x) = τ :=
    (σ.fderiv_comp_left (hf.differentiableAt (by simp))).symm.trans
      (ht.fderiv_eq.trans (τ.hasFDerivAt.add_const s).fderiv)
  intro v hv htv hz w htw hw
  have ha : σ (acc f x v w) = τ w := by
    rw [← acc_proj σ hf, acc_congr ht]
    have he : fderiv ℝ (fun z => τ z + s) = fun _ => τ :=
      funext fun z => (τ.hasFDerivAt.add_const s (x := z)).fderiv
    simp [acc, he, fderiv_fun_const]
  rw [fderiv_comp _ (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp))] at hz
  rw [acc_comp hf hg] at hw
  exact h _ ((map_ne_zero_iff _ hi).mpr hv) ((DFunLike.congr_fun d v).trans htv) hz _
    (ha.trans htw) hw

end

/-! ## Base-dependent changes of equation rows -/

section

variable {f : E → Y} {g : E → V} {R : E → Y → V} {x : E}

/-- The effect on the rows alone, at fixed base point. -/
def action (R : E → Y → V) (x : E) : Y →L[ℝ] V :=
  (fderiv ℝ (uncurry R) (x, 0)).comp (inr ℝ E Y)

theorem action_velocity (hf : ContDiffAt ℝ ∞ f x) (hz : f x = 0)
    (hr : ContDiffAt ℝ ∞ (uncurry R) (x, 0)) (h₀ : ∀ z, R z 0 = 0)
    (he : g =ᶠ[𝓝 x] fun z => R z (f z)) (v : E) :
    fderiv ℝ g x v = action R x (fderiv ℝ f x v) := by
  have vanish : fderiv ℝ (uncurry R) (x, 0) (v, 0) = 0 := by
    have h := fderiv_slice_left (hr.differentiableAt (by simp))
    change fderiv ℝ (fun z => R z 0) x = _ at h
    rw [show (fun z => R z 0) = fun _ => 0 from funext h₀, fderiv_fun_const] at h
    exact DFunLike.congr_fun h.symm v
  have h : ContDiffAt ℝ ∞ (uncurry R) (x, f x) := by rwa [hz]
  have hd := (h.differentiableAt (by simp)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hf.differentiableAt (by simp)).hasFDerivAt)
  rw [he.fderiv_eq]
  refine (DFunLike.congr_fun hd.fderiv _).trans ?_
  change fderiv ℝ (uncurry R) (x, f x) (v, fderiv ℝ f x v) = _
  rw [hz, show (v, fderiv ℝ f x v) = (v, 0) + (0, fderiv ℝ f x v) by simp,
    map_add, vanish, zero_add]
  rfl

theorem action_acc (hf : ContDiffAt ℝ ∞ f x) (hz : f x = 0)
    (hr : ContDiffAt ℝ ∞ (uncurry R) (x, 0)) (h₀ : ∀ z, R z 0 = 0)
    (he : g =ᶠ[𝓝 x] fun z => R z (f z)) {v : E} (hv : fderiv ℝ f x v = 0) (w : E) :
    acc g x v w = action R x (acc f x v w) := by
  have step (a : E → Y) (ha : ContDiffAt ℝ ∞ a x) (h : a x = 0)
      (hd : fderiv ℝ a x v = 0) :
      acc (fun z => R z (a z)) x v w = acc (uncurry R) (x, 0) (v, 0) (w, acc a x v w) := by
    have sm : ContDiffAt ℝ ∞ (uncurry R) ((fun z => (id z, a z)) x) := by
      simpa only [id_eq, h] using hr
    rw [show (fun z => R z (a z)) = uncurry R ∘ (fun z => (id z, a z)) from rfl,
      acc_comp (contDiffAt_id.prodMk ha) sm, acc_prod contDiffAt_id ha, acc_id,
      ((hasFDerivAt_id x).prodMk (ha.differentiableAt (by simp)).hasFDerivAt).fderiv]
    simp [hd, h]
  have vanish := step (fun _ => 0) contDiffAt_const rfl (by simp)
  rw [show (fun z => R z 0) = fun _ => 0 from funext h₀, acc_const, acc_const] at vanish
  rw [acc_congr he, step f hf hz hv, show (w, acc f x v w) = (w, 0) + (0, acc f x v w) by simp,
    acc_add, ← vanish, zero_add]
  rfl

theorem Fold.of_action {τ : E →L[ℝ] ℝ} (hg : Fold g τ x) (hf : ContDiffAt ℝ ∞ f x)
    (hz : f x = 0) (hr : ContDiffAt ℝ ∞ (uncurry R) (x, 0)) (h₀ : ∀ z, R z 0 = 0)
    (he : g =ᶠ[𝓝 x] fun z => R z (f z)) : Fold f τ x := by
  intro v hv ht hd w hw ha
  have h := action_velocity hf hz hr h₀ he v
  rw [hd, map_zero] at h
  apply hg v hv ht h w hw
  rw [action_acc hf hz hr h₀ he hd, ha, map_zero]

end

/-! ## Transport of the fold test between local atlases -/

section

/-- Row changes over a local change of source coordinates preserve the
two-jet obstruction. It suffices to know a smooth right inverse to the
coordinate change. -/
theorem Fold.change {g : E → U} {r : U → E} {f : U → Y} {h : E → V}
    {R : E → Y → V} {τ : E →L[ℝ] ℝ} {σ : U →L[ℝ] ℝ} {x : E} {y : U}
    (ht : Fold h τ x) (hg : ContDiffAt ℝ ∞ g x)
    (hr : ContDiffAt ℝ ∞ r y) (hy : r y = x) (he : g ∘ r =ᶠ[𝓝 y] id)
    (htime : ∀ z, τ (r z) = σ z) (hf : ContDiffAt ℝ ∞ f y) (hz : f y = 0)
    (hR : ContDiffAt ℝ ∞ (uncurry R) (x, 0)) (h₀ : ∀ z, R z 0 = 0)
    (eq : h =ᶠ[𝓝 x] fun z => R z (f (g z))) : Fold f σ y := by
  subst x
  have inj : Injective (fderiv ℝ r y) := by
    have h := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hg.differentiableAt (by simp)) (hr.differentiableAt (by simp)),
      fderiv_id] at h
    intro v w e
    exact (show Injective ((fderiv ℝ g (r y)).comp (fderiv ℝ r y)) from
      h.symm ▸ injective_id) (congrArg (fderiv ℝ g (r y)) e)
  have hh : ContDiffAt ℝ ∞ h (r y) := by
    have h₁ : g (r y) = y := he.eq_of_nhds
    have h₂ : ContDiffAt ℝ ∞ f (g (r y)) := h₁.symm ▸ hf
    have h₃ : ContDiffAt ℝ ∞ (uncurry R) (r y, (f ∘ g) (r y)) := by
      simpa only [Function.comp_apply, h₁, hz] using hR
    exact (h₃.comp (f := fun z => (z, (f ∘ g) z)) (r y)
      (contDiffAt_id.prodMk (h₂.comp _ hg))).congr_of_eventuallyEq eq
  have pull := ht.pull (σ := τ) (τ := σ) (s := 0) hr inj hh
    (Eventually.of_forall fun z => (htime z).trans (add_zero _).symm)
  let R' (z : U) := R (r z)
  have hR' : ContDiffAt ℝ ∞ (uncurry R') (y, 0) :=
    hR.comp (f := fun z : U × Y => (r z.1, z.2)) (y, 0)
      ((hr.comp (y, (0 : Y)) (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd)
  apply pull.of_action hf hz hR' (fun z => h₀ (r z))
  filter_upwards [eq.comp_tendsto hr.continuousAt.tendsto, he] with z hm hz
  exact hm.trans (congrArg (fun w => R (r z) (f w)) hz)

end

/-! ## Eliminating the multipliers in a scalar fold equation -/

section

theorem solve_extra [FiniteDimensional ℝ Y]
    {D : (E × U) →L[ℝ] Y} {L : Y →L[ℝ] ℝ} {G : E →L[ℝ] ℝ}
    (he : ∀ z, G z.1 = L (D z)) (hn : G ≠ 0) (hi : ∀ u, D (0, u) = 0 → u = 0)
    (dim : finrank ℝ U + 1 = finrank ℝ Y) {y : Y} (hy : L y = 0) :
    ∃ u, y + D (0, u) = 0 := by
  let A := D.comp (inr ℝ E U)
  have inj : Injective A := (injective_iff_map_eq_zero _).mpr hi
  have nz : L ≠ 0 := by
    intro h
    apply hn
    apply ContinuousLinearMap.ext
    intro v
    exact (he (v, 0)).trans (DFunLike.congr_fun h _)
  have sub : A.range ≤ L.ker := by
    rintro _ ⟨u, rfl⟩
    exact (he (0, u)).symm.trans (map_zero _)
  have h := L.toLinearMap.finrank_range_add_finrank_ker
  have hl : 1 ≤ finrank ℝ L.toLinearMap.range := Submodule.one_le_finrank_iff.mpr
    (fun hr => nz (ContinuousLinearMap.coe_injective (LinearMap.range_eq_bot.mp hr)))
  have hk : A.range = L.ker := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [LinearMap.finrank_range_of_inj inj]
    omega
  have hm : -y ∈ A.range := hk.symm ▸ L.ker.neg_mem hy
  obtain ⟨u, hu⟩ := hm
  exact ⟨u, (congrArg (y + ·) hu).trans (add_neg_cancel _)⟩

/-- After forgetting auxiliary multipliers, a two-jet solving the
scalar equation lifts uniquely in each order. The differential in
the multiplier variables fills the discarded directions. -/
theorem Fold.eliminate [FiniteDimensional ℝ Y]
    {f : E × U → Y} {g : E → ℝ} {τ : E →L[ℝ] ℝ} {x : E} {a : U}
    {R : (E × U) → Y → ℝ}
    (h : Fold f (τ.comp (fst ℝ E U)) (x, a))
    (hf : ContDiffAt ℝ ∞ f (x, a)) (hz : f (x, a) = 0)
    (hr : ContDiffAt ℝ ∞ (uncurry R) ((x, a), 0)) (h₀ : ∀ z, R z 0 = 0)
    (he : g ∘ Prod.fst =ᶠ[𝓝 (x, a)] fun z => R z (f z))
    (hg : ContDiffAt ℝ ∞ g x) (hn : fderiv ℝ g x ≠ 0)
    (hi : ∀ u, fderiv ℝ f (x, a) (0, u) = 0 → u = 0)
    (dim : finrank ℝ U + 1 = finrank ℝ Y) : Fold g τ x := by
  have hvel (z : E × U) : fderiv ℝ g x z.1 = action R (x, a) (fderiv ℝ f (x, a) z) := by
    rw [← action_velocity hf hz hr h₀ he, fderiv_comp _
      (hg.differentiableAt (by simp)) differentiableAt_fst, fderiv_fst]
    rfl
  intro v hv ht hd w hw ha
  obtain ⟨u, hu⟩ := solve_extra hvel hn hi dim ((hvel (v, 0)).symm.trans hd)
  have h₁ : fderiv ℝ f (x, a) (v, u) = 0 := by
    rw [show (v, u) = (v, 0) + (0, u) by simp, map_add]
    exact hu
  have h₂ := action_acc hf hz hr h₀ he h₁ (w, 0)
  change acc (g ∘ ⇑(fst ℝ E U)) (x, a) (v, u) (w, 0) = _ at h₂
  rw [acc_comp (x := (x, a)) (g := g) (fst ℝ E U).contDiff.contDiffAt hg, acc_linear,
    (fst ℝ E U).fderiv] at h₂
  obtain ⟨b, hb⟩ := solve_extra hvel hn hi dim (h₂.symm.trans ha)
  apply h (v, u) (fun hz => hv (congrArg Prod.fst hz)) ht h₁ (w, b) hw
  rw [show (w, b) = (w, 0) + (0, b) by simp, acc_add]
  exact hb

end

/-! ## Acceleration with the time variable held fixed -/

section

variable {f : ℝ × E → Y} {t : ℝ} {x : E}

theorem acc_slice (hf : ContDiffAt ℝ ∞ f (t, x)) (v w : E) :
    acc f (t, x) (0, v) (0, w) = acc (fun u => f (t, u)) x v w := by
  let β (u : E) := (t, u)
  have hb : ContDiffAt ℝ ∞ β x := contDiffAt_const.prodMk contDiffAt_id
  have ha : acc β x v w = (0, w) := by
    change acc (fun z => (t, id z)) x v w = _
    rw [acc_prod contDiffAt_const contDiffAt_id, acc_const, acc_id]
  have hd : fderiv ℝ β x = inr ℝ ℝ E :=
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)).fderiv
  have h := acc_comp (g := f) hb hf v w
  rw [ha, hd] at h
  exact h.symm

theorem Fold.slice {v : E} (h : Fold f (fst ℝ ℝ E) (t, x))
    (hf : ContDiffAt ℝ ∞ f (t, x)) (hv : v ≠ 0)
    (hd : fderiv ℝ (fun z => f (t, z)) x v = 0) (w : E) :
    acc (fun u => f (t, u)) x v w ≠ 0 := by
  have he := DFunLike.congr_fun (fderiv_slice_right (hf.differentiableAt (by simp))) v
  rw [← acc_slice hf]
  exact h (0, v) (fun hz => hv (congrArg Prod.snd hz)) rfl (he.symm.trans hd) (0, w) rfl

end

end ExoticS4.Movie.CerfTest
