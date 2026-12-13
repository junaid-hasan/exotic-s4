module

public import ExoticS4.Lib.Movie.Completeness.Planar.Smoothing
public import TauCeti.Analysis.ODE.InitialCondition
public import TauCeti.Analysis.ODE.ExistUnique

/-! # Contracting flows of plane curves (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {u t : ℝ} {x y z w : V} {f : V → V}
local notation "E" => (V × V)
variable {a b L : ℝ} {X : E → V}

/-! ## Planar transport with moving height parameter -/

section

/-- A smooth motion in the projection plane, depending on the initial
height. Time runs in both directions (F l.587–601). -/
structure Evolution (X : E → V) (I : Set ℝ) where
  /-- Planar motion from time zero. -/
  move : ℝ → ℝ → V → V
  initial : ∀ t x, move 0 t x = x
  solves : ∀ u ∈ I, ∀ t x, HasDerivAt (fun s => move s t x) (X ((u, t), move u t x)) u
  smooth : ∀ w : E, w.1.1 ∈ I → ContDiffAt ℝ ∞ (fun q : E => move q.1.1 q.1.2 q.2) w
  inverse : ∀ u ∈ I, ∀ t, ∃ g : V → V, ContDiff ℝ ∞ g ∧ LeftInverse g (move u t)

namespace Evolution

theorem exists_of_compact (h : ContDiff ℝ ∞ X) (hc : HasCompactSupport X) :
    Nonempty (Evolution X univ) := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc h (by simp)
  let U : E → E := fun w => ((1, 0), X w)
  have hU : LipschitzWith (max 0 K) U := (LipschitzWith.const ((1, 0) : V)).prodMk hK
  have hs : ContDiff ℝ ∞ U := contDiff_const.prodMk h
  let P := ODE.globalSolution U hU
  have hP : ContDiff ℝ ∞ (fun q : E × ℝ => P q.1 q.2) := by
    have H := ODE.contDiff_globalSolution (n := ⊤) U hU (by simpa using! hs)
    rw [show ((↑(⊤ : ℕ∞) : ℕ∞ω) + 1) = ∞ by simp] at H
    exact H
  have h₀ (t : ℝ) (x : V) (u : ℝ) : (P ((0, t), x) u).1 = (u, t) := by
    let Y := fun s => (P ((0, t), x) s).1 - ((s, t) : V)
    have hY (s : ℝ) : HasDerivAt Y 0 s := by
      have h' : HasDerivAt (fun q => (P ((0, t), x) q).1) ((1, 0) : V) s :=
        (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt s
          (ODE.hasDerivAt_globalSolution U hU _ s)
      simpa using! h'.sub ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
    have he := is_const_of_deriv_eq_zero (fun s => (hY s).differentiableAt)
      (fun s => (hY s).deriv) u 0
    exact sub_eq_zero.mp (by simpa [Y, P] using he)
  refine ⟨⟨fun u t x => (P ((0, t), x) u).2, fun t x => by simp [P], ?_, ?_, ?_⟩⟩
  · intro u _ t x
    have hd : HasDerivAt (fun q => (P ((0, t), x) q).2) (X (P ((0, t), x) u)) u :=
      (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt u
        (ODE.hasDerivAt_globalSolution U hU _ u)
    rwa [← h₀ t x u, Prod.mk.eta]
  · intro w _
    exact (hP.comp (f := fun q : E => (((0, q.1.2), q.2), q.1.1)) (by fun_prop)).snd.contDiffAt
  · intro u _ t
    refine ⟨fun y => (P ((u, t), y) (-u)).2,
      (hP.comp (f := fun y : V => (((u, t), y), -u)) (by fun_prop)).snd, fun x => ?_⟩
    change (P ((u, t), (P ((0, t), x) u).2) (-u)).2 = x
    rw [← h₀ t x u, Prod.mk.eta]
    simp [P, ← ODE.globalSolution_add]

end Evolution

end

/-! ## Planar motion on arbitrary time intervals -/

section

namespace Evolution

theorem exists_bounded (h : ContDiff ℝ ∞ X) (hc : ∃ K, IsCompact K ∧
    ∀ u t x, (t, x) ∉ K → X ((u, t), x) = 0) (L : ℝ) :
    Nonempty (Evolution X (Icc (-L) L)) := by
  obtain ⟨K, hK, hc⟩ := hc
  obtain ⟨β, hβ, _, he, hs, _⟩ :=
    (isCompact_Icc (a := -L) (b := L)).exists_contDiff_cutoff_eventuallyEq_one
      isOpen_univ (subset_univ _)
  let F : E → V := fun w => β w.1.1 • X w
  have hF : ContDiff ℝ ∞ F := (hβ.comp contDiff_fst.fst).smul h
  have hK' : HasCompactSupport F := by
    apply HasCompactSupport.intro ((hs.isCompact.prod hK).image
      (show Continuous (fun q : ℝ × S => ((q.1, q.2.1), q.2.2)) by fun_prop))
    rintro ⟨⟨u, t⟩, x⟩ hm
    change β u • X ((u, t), x) = 0
    by_cases h₁ : u ∈ tsupport β
    · rw [hc u t x (fun h₂ => hm ⟨(u, t, x), ⟨h₁, h₂⟩, rfl⟩), smul_zero]
    rw [image_eq_zero_of_notMem_tsupport h₁, zero_smul]
  obtain ⟨P⟩ := exists_of_compact hF hK'
  refine ⟨⟨P.move, P.initial, fun u hu t x => ?_, fun w _ => P.smooth w trivial,
    fun u _ => P.inverse u trivial⟩⟩
  simpa only [F, (he u hu).self_of_nhds, one_smul] using P.solves u trivial t x

variable {I : Set ℝ}

/-- Forward and backward uniqueness on subintervals, also from either endpoint. -/
theorem compare (h : ContDiff ℝ ∞ X) (hI : IsPreconnected I)
    {F G : ℝ → V} (dF : ∀ s ∈ I, HasDerivAt F (X ((s, t), F s)) s)
    (dG : ∀ s ∈ I, HasDerivAt G (X ((s, t), G s)) s)
    (hu : u ∈ I) (he : F u = G u) : EqOn F G I :=
  hI.ode_eqOn_of_contDiffAt («V» := fun z : S => X ((z.1, t), z.2))
    (fun _ _ => ((h.comp (f := fun z : S => ((z.1, t), z.2)) (by fun_prop)).of_le
      (by simp)).contDiffAt) hu he
    (fun s hs => (dF s hs).hasDerivWithinAt) (fun s hs => (dG s hs).hasDerivWithinAt)

end Evolution

end

/-! ## Smooth dependence of the complete planar motion -/

section

namespace Evolution

theorem exists_all (h : ContDiff ℝ ∞ X) (hc : ∃ K, IsCompact K ∧
    ∀ u t x, (t, x) ∉ K → X ((u, t), x) = 0) :
    Nonempty (Evolution X univ) := by
  let P := fun L => (exists_bounded h hc L).some
  let g (s t : ℝ) (x : V) := (P (|s| + 1)).move s t x
  have eq {L : ℝ} (u : ℝ) (hu : |u| < L) (t : ℝ) (x : V) :
      g u t x = (P L).move u t x := by
    have h₁ := abs_le.mp (le_refl |u|)
    have h₂ := abs_nonneg u
    exact compare (t := t) (u := 0) (F := fun s => (P (|u| + 1)).move s t x)
      (G := fun s => (P L).move s t x) (I := Icc (-|u|) |u|) h isPreconnected_Icc
      (fun s hs => (P (|u| + 1)).solves s (Icc_subset_Icc (by linarith) (by linarith) hs) t x)
      (fun s hs => (P L).solves s (Icc_subset_Icc (by linarith) hu.le hs) t x)
      ⟨neg_nonpos.mpr h₂, h₂⟩ (((P _).initial _ _).trans ((P _).initial _ _).symm) h₁
  refine ⟨⟨g, fun t x => (P _).initial _ _, ?_, ?_, ?_⟩⟩
  · intro u _ t x
    have hu := lt_add_one |u|
    apply ((P (|u| + 1)).solves u (abs_le.mp hu.le) t x).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hu)] with s hs
    exact eq s hs t x
  · intro w _
    have hu := lt_add_one |w.1.1|
    apply ((P (|w.1.1| + 1)).smooth w (abs_le.mp hu.le)).congr_of_eventuallyEq
    filter_upwards [(show Continuous (fun z : E => |z.1.1|) by
      fun_prop).continuousAt.eventually (gt_mem_nhds hu)] with z hz
    exact eq z.1.1 hz _ _
  · intro u _ t
    exact (P (|u| + 1)).inverse u (abs_le.mp (lt_add_one |u|).le) t

variable (P : Evolution X univ)

theorem at_height : ContDiff ℝ ∞ (fun z : E => P.move z.1.1 z.1.2 z.2) :=
  contDiff_iff_contDiffAt.mpr fun w => P.smooth w trivial

theorem injective (u t : ℝ) : Injective (P.move u t) := by
  obtain ⟨_, _, hg⟩ := P.inverse u trivial t
  exact hg.injective

theorem regular (u t : ℝ) (x : V) : Injective (fderiv ℝ (P.move u t) x) := by
  obtain ⟨g, hg, he⟩ := P.inverse u trivial t
  have h₁ : ContDiff ℝ ∞ (P.move u t) :=
    P.at_height.comp (f := fun y : V => ((u, t), y)) (by fun_prop)
  have h₂ := fderiv_comp x (hg.differentiable (by simp) (P.move u t x))
    (h₁.differentiable (by simp) x)
  rw [he.id, fderiv_id] at h₂
  exact LeftInverse.injective (g := fderiv ℝ g (P.move u t x))
    fun y => (DFunLike.congr_fun h₂ y).symm

end Evolution

end

end ExoticS4.Movie.BranchEnd.Smoothing

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "north" => ((0, 1) : V)
variable {u : ℝ} {y z w : V} {f : V → V} {a b L : ℝ}

/-! ## Weighted dilation of the signed crossing -/

section

/-- Contraction with twice the weight in height as in depth (F l.587–601). -/
def contract (u : ℝ) (z : V) : V := (Real.exp (-u) ^ 2 * z.1, Real.exp (-u) * z.2)

/-- Velocity of the signed contraction (F l.587–601). -/
def velocity (z : V) : V := (-2 * z.1, -z.2)

@[simp] theorem contract_zero (z : V) : contract 0 z = z := by simp [contract]

@[simp] theorem contract_origin (u : ℝ) : contract u 0 = 0 := by
  ext <;> simp [contract]

theorem contract_add (a b : ℝ) (z : V) :
    contract a (contract b z) = contract (a + b) z := by
  simp only [contract, neg_add, Real.exp_add, mul_pow, mul_assoc]

@[simp] theorem contract_inv (u : ℝ) (z : V) : contract (-u) (contract u z) = z := by
  rw [contract_add, neg_add_cancel, contract_zero]

@[simp] theorem inv_contract (u : ℝ) (z : V) : contract u (contract (-u) z) = z := by
  rw [contract_add, add_neg_cancel, contract_zero]

theorem contract_injective (u : ℝ) : Injective (contract u) :=
  LeftInverse.injective (g := contract (-u)) (contract_inv u)

theorem smooth_contract : ContDiff ℝ ∞ (uncurry contract) := by
  unfold uncurry contract
  fun_prop

theorem contract_deriv (u : ℝ) (z : V) :
    HasDerivAt (fun s => contract s z) (velocity (contract u z)) u := by
  have h := (hasDerivAt_id' u).neg.exp
  convert ((h.pow 2).mul_const z.1).prodMk (h.mul_const z.2) using 1 <;> try rfl
  ext <;> simp [contract, velocity]
  ring

theorem contract_shrinks (hu : 0 ≤ u) (z : V) : ‖contract u z‖ ≤ Real.exp (-u) * ‖z‖ := by
  have h : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp := Real.exp_pos (-u)
  rw [contract, Prod.norm_def, norm_mul, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs (Real.exp (-u)),
    abs_of_nonneg (sq_nonneg _), abs_of_pos hp]
  exact max_le (mul_le_mul (show Real.exp (-u) ^ 2 ≤ Real.exp (-u) by nlinarith)
    (norm_fst_le z) (norm_nonneg _)
    hp.le) (mul_le_mul_of_nonneg_left (norm_snd_le z) hp.le)

theorem contract_bound (hu : 0 ≤ u) (z : V) : ‖contract u z‖ ≤ ‖z‖ :=
  (contract_shrinks hu z).trans (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)))

theorem contract_mono (h : a ≤ b) (z : V) : ‖contract b z‖ ≤ ‖contract a z‖ := by
  simpa only [contract_add, sub_add_cancel] using contract_bound (sub_nonneg.mpr h) (contract a z)

theorem contract_related (u : ℝ) (h : Related z w) :
    Related (contract u z) (contract u w) := by
  rcases h with rfl | ⟨v, rfl, rfl⟩
  · exact Or.inl rfl
  exact Or.inr ⟨Real.exp (-u) * v, by simp [contract, parabola, mul_pow],
    by simp [contract, parabola, mul_pow]⟩

theorem related_norm (h : Related z w) : ‖z‖ = ‖w‖ := by
  rcases h with rfl | ⟨v, rfl, rfl⟩
  · rfl
  simp [parabola, Prod.norm_def]

end

/-! ## Dilation of a resolved planar branch -/

section

variable {A : Set V}

private def linear (u : ℝ) : V →L[ℝ] V :=
  ((Real.exp (-u) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (Real.exp (-u) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem contract_depth (u : ℝ) (hf : ContDiffAt ℝ ∞ f (contract u z)) :
    fderiv ℝ (f ∘ contract u) z north =
      Real.exp (-u) • fderiv ℝ f (contract u z) north := by
  have h := ((hf.differentiableAt (by simp)).hasFDerivAt.comp z
    (linear u).hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ contract u) z = _ at h
  have he : linear u north = Real.exp (-u) • north := by
    ext <;> simp [linear]
  rw [h, ContinuousLinearMap.comp_apply, he, map_smul]

theorem contract_kink (h : Kink f A) (u : ℝ) :
    Kink (f ∘ contract u) (contract u ⁻¹' A) := by
  refine ⟨fun z hz => (h.smooth _ hz).comp z (linear u).contDiff.contDiffAt, ?_, ?_, ?_⟩
  · intro z hz
    rw [contract_depth _ (h.smooth _ hz), smul_eq_zero, h.branch _ hz,
      ← (contract_injective u).eq_iff (a := z) (b := 0)]
    simp [Real.exp_ne_zero]
  · intro z hz w hw
    have e : z.1 = w.1 ↔ (contract u z).1 = (contract u w).1 :=
      (mul_right_inj' (pow_ne_zero 2 (Real.exp_ne_zero (-u)))).symm
    rw [e, comp_apply, comp_apply, h.same _ hz _ hw]
    exact ⟨fun h => by simpa using contract_related (-u) h, contract_related _⟩
  · intro z hz w hw hn hr y
    obtain ⟨a, b, he⟩ := h.cross _ hz _ hw ((contract_injective u).ne hn)
      (contract_related _ hr) y
    refine ⟨a / Real.exp (-u), b / Real.exp (-u), ?_⟩
    rwa [contract_depth _ (h.smooth _ hz), contract_depth _ (h.smooth _ hw),
      smul_smul, smul_smul, div_mul_cancel₀ _ (Real.exp_ne_zero _),
      div_mul_cancel₀ _ (Real.exp_ne_zero _)]

theorem contract_strong (h : ContDiffAt ℝ ∞ f 0) (hf : Strong f) (u : ℝ) :
    Strong (f ∘ contract u) := by
  intro w hw
  have hz : linear u 0 = 0 := map_zero _
  have hs : ContDiffAt ℝ 2 f (linear u 0) := by rw [hz]; exact h.of_le (by simp)
  have h₂ : fderiv ℝ (linear u) = fun _ => linear u :=
    funext fun _ => (linear u).hasFDerivAt.fderiv
  have h₃ := TauCeti.fderiv_fderiv_comp_apply hs
    (show ContDiffAt ℝ 2 (linear u) 0 from (linear u).contDiff.contDiffAt) w north
  have he : linear u north = Real.exp (-u) • north := by ext <;> simp [linear]
  rw [h₂, (hasFDerivAt_const _ _).fderiv, hz, he, map_smul] at h₃
  change fderiv ℝ (fderiv ℝ (f ∘ contract u)) 0 w north =
    Real.exp (-u) • fderiv ℝ (fderiv ℝ f) 0 (contract u w) north + fderiv ℝ f 0 0 at h₃
  rw [h₃, map_zero, add_zero] at hw
  exact (contract_injective u) ((hf _ ((smul_eq_zero.mp hw).resolve_left
    (Real.exp_ne_zero _))).trans (contract_origin _).symm)

end

end ExoticS4.Movie.BranchEnd.Smoothing
