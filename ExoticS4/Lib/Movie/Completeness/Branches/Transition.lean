module

public import ExoticS4.Lib.Movie.Completeness.Branches.Charts
public import ExoticS4.Lib.Movie.FlagDiagonalFiniteness

/-! # Independence of the branch tests from signed coordinates (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchJet

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace

/-! ## Transition functions between two actual branch charts -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets FlagFamily

local notation "tuple" => (fun a : M => tupleCharts (fun _ : Fin 2 => a))
variable {B : FlagFamily M} {s : ℝ} {p : M}

/-- A transition from a given chart to coordinates chosen for computation. -/
structure Change (β α : FlagBranchChart B s p) where
  /-- Transition between two signed incidence charts (F l.587–601). -/
  map : V → V
  center : map 0 = 0
  smooth : ContDiffAt ℝ ∞ map 0
  immersion : Injective (fderiv ℝ map 0)
  agrees : ∀ᶠ z in 𝓝 0, α.signed.chart (map z) = β.signed.chart z

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem change (β α : FlagBranchChart B s p) : Nonempty (Change β α) := by
  let h := α.signed.chart.symm ∘ β.signed.chart
  have e : β.signed.chart 0 = α.signed.chart 0 :=
    β.signed.centered.trans α.signed.centered.symm
  have h₀ : h 0 = 0 :=
    (congrArg α.signed.chart.symm e).trans (α.signed.chart.left_inv α.signed.zero_mem)
  have hc := β.signed.chart.continuousAt β.signed.zero_mem
  have hy : β.signed.chart 0 ∈ α.signed.chart.target :=
    e.symm ▸ α.signed.chart.map_source α.signed.zero_mem
  have ha : ∀ᶠ z in 𝓝 0, α.signed.chart (h z) = β.signed.chart z :=
    hc.tendsto.eventually (α.signed.chart.eventually_right_inverse hy)
  have ht : Tendsto h (𝓝 0) (𝓝 0) := by
    have hh : ContinuousAt h 0 := (α.signed.chart.symm.continuousAt hy).comp hc
    simpa only [h₀] using hh.tendsto
  let F (γ : FlagBranchChart B s p) (z : V) := tuple p (γ.signed.chart z).val
  have hs (γ) : ContDiffAt ℝ ∞ (F γ) 0 := γ.signed.smooth
  have hi (γ) : Injective (fderiv ℝ (F γ) 0) := γ.signed.immersion
  have he : F α ∘ h =ᶠ[𝓝 0] F β :=
    ha.mono fun _ h => congrArg (fun q : closure (B.multiple 2) => tuple p q.val) h
  obtain ⟨ρ, hρ, ret⟩ := exists_smooth_local_leftInverse (hs α) (hi α)
  have hg : ContDiffAt ℝ ∞ h 0 := by
    have eq : h =ᶠ[𝓝 0] ρ ∘ F β := by
      filter_upwards [ht.eventually ret, he] with z hz he
      exact hz.symm.trans (congrArg ρ he)
    have h₁ : F β 0 = F α 0 :=
      (congrArg (fun q : closure (B.multiple 2) => tuple p q.val) e)
    have h₂ : ContDiffAt ℝ ∞ ρ (F β 0) := h₁.symm ▸ hρ
    exact (h₂.comp _ (hs β)).congr_of_eventuallyEq eq
  refine ⟨⟨h, h₀, hg, ?_, ha⟩⟩
  have hd : ContDiffAt ℝ ∞ (F α) (h 0) := h₀.symm ▸ hs α
  intro v w hv
  apply hi β
  rw [← he.fderiv_eq, fderiv_comp _ (hd.differentiableAt (by simp))
    (hg.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hv]

end

/-! ## The two tangent axes preserved by a branch chart transition -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]

open SpatialJets FlagFamily

variable {b : Bool} {B : FlagFamily M} {s : ℝ} {p : M}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)
variable {β α : FlagBranchChart B s p}

namespace Change

variable (h : Change β α)

theorem tendsto : Tendsto h.map (𝓝 0) (𝓝 0) := by
  simpa only [h.center] using h.smooth.continuousAt.tendsto

theorem swap_time (β : FlagBranchChart B s p) :
    ∀ᶠ z in 𝓝 0, β.signed.time (flip z) = β.signed.time z := by
  filter_upwards [tendsto_flip.eventually β.realizes, β.realizes] with z hf hz
  rw [hf.1, hz.1]
  simp [flip]

theorem commutes : h.map ∘ flip =ᶠ[𝓝 0] flip ∘ h.map := by
  let e := α.signed.chart
  have mem : ∀ᶠ z in 𝓝 0, h.map z ∈ e.source :=
    h.tendsto.eventually (e.open_source.eventually_mem α.signed.zero_mem)
  filter_upwards [h.agrees, tendsto_flip.eventually h.agrees,
    tendsto_flip.eventually mem, h.tendsto.eventually (tendsto_flip.eventually
      (e.open_source.eventually_mem α.signed.zero_mem)), h.tendsto.eventually α.interchange,
    β.interchange, h.tendsto.eventually (swap_time α), swap_time β] with z he he' m m' ha hb ht ht'
  apply e.injOn m m'
  rw [show e (h.map (flip z)) = _ from he']
  refine Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
  · exact ht'.trans ((congrArg (fun q : closure (B.multiple 2) => q.val.1) he.symm).trans ht.symm)
  · obtain ⟨l, hl⟩ := exists_ne i
    exact (hb i l hl.symm).trans ((congrArg
      (fun q : closure (B.multiple 2) => q.val.2 l) he.symm).trans (ha i l hl.symm).symm)

/-- The involution reversing the order of a pair (F l.587–601). -/
def turn : V →L[ℝ] V := (fst ℝ ℝ ℝ).prod (-(snd ℝ ℝ ℝ))

theorem commutes_derivative (v : V) :
    fderiv ℝ h.map 0 (turn v) = turn (fderiv ℝ h.map 0 v) := by
  have e : h.map ∘ turn =ᶠ[𝓝 0] turn ∘ h.map := h.commutes
  have hd := h.smooth.differentiableAt (by simp)
  have hs : DifferentiableAt ℝ h.map (turn 0) := (map_zero turn).symm ▸ hd
  have hh := e.fderiv_eq (𝕜 := ℝ)
  rw [turn.fderiv_comp_left hd, fderiv_comp _ hs turn.differentiableAt, map_zero, turn.fderiv] at hh
  exact DFunLike.congr_fun hh v

theorem diagonal :
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ fderiv ℝ h.map 0 east = a • east ∧
      fderiv ℝ h.map 0 north = b • north := by
  let D := fderiv ℝ h.map 0
  have h₁ := h.commutes_derivative east
  have h₂ := h.commutes_derivative north
  rw [show turn east = east by ext <;> simp [turn]] at h₁
  rw [show turn north = -north by ext <;> simp [turn], map_neg] at h₂
  have he : D east = (D east).1 • east := by
    have v : (D east).2 = -(D east).2 := congrArg Prod.snd h₁
    exact Prod.ext (mul_one _).symm ((by linarith : (D east).2 = 0).trans (mul_zero _).symm)
  have hn : D north = (D north).2 • north := by
    have v : -(D north).1 = (D north).1 := congrArg Prod.fst h₂
    exact Prod.ext ((by linarith : (D north).1 = 0).trans (mul_zero _).symm) (mul_one _).symm
  refine ⟨_, _, ?_, ?_, he, hn⟩
  · intro e
    have hv := (map_ne_zero_iff D h.immersion).mpr (by simp : east ≠ 0)
    exact hv (he.trans (by rw [e, zero_smul]))
  · intro e
    have hv := (map_ne_zero_iff D h.immersion).mpr (by simp : north ≠ 0)
    exact hv (hn.trans (by rw [e, zero_smul]))

end Change

end

/-! ## First and second derivatives of squared separation -/

section

open SpatialJets CerfTest FlagFamily

local notation "east" => ((1, 0) : V)

/-- Passage from signed separation to its square (F l.587–601). -/
def squareSep (z : V) : V := (z.1, z.2 ^ 2)

@[simp] theorem squareSep_zero : squareSep 0 = 0 :=
  Prod.ext rfl (zero_pow (by decide : 2 ≠ 0))

theorem smooth_squareSep : ContDiff ℝ ∞ squareSep := contDiff_fst.prodMk (contDiff_snd.pow 2)

theorem derivative_square (z v : V) :
    fderiv ℝ squareSep z v = (v.1, 2 * z.2 * v.2) := by
  have hd : HasFDerivAt Prod.snd (snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have h := DFunLike.congr_fun (hasFDerivAt_fst.prodMk (hd.pow 2)).fderiv v
  unfold squareSep
  simpa [two_mul] using h

theorem acceleration_square (v w : V) :
    acc squareSep 0 v w = (w.1, 2 * v.2 ^ 2) := by
  have hs := smooth_squareSep.contDiffAt (x := (0 : V))
  have hh := DFunLike.congr_fun (((hs.hasFDerivAt_fderiv (by simp)).clm_apply
    (hasFDerivAt_const v 0)).fderiv) v
  have h : fderiv ℝ (fderiv ℝ squareSep) 0 v v = (0, 2 * v.2 ^ 2) := by
    have eq : (fun z => fderiv ℝ squareSep z v) = fun z => (v.1, 2 * z.2 * v.2) :=
      funext fun z => derivative_square z v
    rw [eq, ((hasFDerivAt_const v.1 0).prodMk
      ((hasFDerivAt_snd.const_mul 2).mul_const v.2)).fderiv] at hh
    simpa [pow_two, mul_assoc, mul_left_comm] using hh.symm
  rw [acc, h, derivative_square]
  ext <;> simp

theorem east_acc {F : V → ℝ} (hs : ContDiffAt ℝ ∞ F 0) :
    deriv (fun σ => fderiv ℝ F (σ, 0) east) 0 = acc F 0 east 0 := by
  have hh : HasDerivAt (fun σ : ℝ => (σ, 0)) east 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) 0)
  have h := ((hs.hasFDerivAt_fderiv (by simp)).clm_apply (hasFDerivAt_const east 0)).comp_hasDerivAt
    (f := fun σ : ℝ => (σ, 0)) 0 hh
  simpa [acc, Function.comp_def] using h.deriv

end

/-! ## Reduced derivatives under a signed reparametrization -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]

open SpatialJets CerfTest FlagFamily

variable {f : S → Q} {B : FlagFamily M} {s : ℝ} {p : M}
local notation "east" => ((1, 0) : V)
variable {β α : FlagBranchChart B s p}

namespace Change

variable (h : Change β α)

/-- Agreement of reduced functions after pullback to the signed charts (F l.587–601). -/
def Relates (F G : V → ℝ) : Prop :=
  F ∘ squareSep =ᶠ[𝓝 0] (G ∘ squareSep) ∘ h.map

theorem time_relates : h.Relates β.reduced.time α.reduced.time := by
  filter_upwards [h.agrees, h.tendsto.eventually α.realizes, β.realizes] with z he ha hb
  exact hb.1.symm.trans ((congrArg (fun q : closure (B.multiple 2) => q.val.1)
    he.symm).trans ha.1)

theorem height_relates : h.Relates β.reduced.height α.reduced.height := by
  filter_upwards [h.agrees, h.tendsto.eventually α.realizes, β.realizes] with z he ha hb
  exact hb.2.symm.trans ((congrArg (fun q : closure (B.multiple 2) =>
    B.height q.val.1 (q.val.2 0)) he.symm).trans ha.2)

variable {F G : V → ℝ} {a : ℝ}

theorem composition (hg : ContDiffAt ℝ ∞ G 0) :
    ContDiffAt ℝ ∞ (G ∘ squareSep) (h.map 0) := by
  rw [h.center]
  exact (show ContDiffAt ℝ ∞ G (squareSep 0) by rwa [squareSep_zero]).comp
    0 smooth_squareSep.contDiffAt

theorem east_derivative (hf : ContDiffAt ℝ ∞ F 0) (hg : ContDiffAt ℝ ∞ G 0)
    (he : h.Relates F G) (ha : fderiv ℝ h.map 0 east = a • east) :
    fderiv ℝ F 0 east = a * fderiv ℝ G 0 east := by
  have hh := EventuallyEq.fderiv_eq (𝕜 := ℝ) he
  have hd {f : V → ℝ} (hs : ContDiffAt ℝ ∞ f 0) : fderiv ℝ (f ∘ squareSep) 0 east =
      fderiv ℝ f 0 east := by
    rw [fderiv_comp _ (show DifferentiableAt ℝ f (squareSep 0) by
      rw [squareSep_zero]; exact hs.differentiableAt (by simp))
      (smooth_squareSep.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
      squareSep_zero, derivative_square]
    simp
  rw [← hd hf, hh, fderiv_comp _ ((h.composition hg).differentiableAt (by simp))
    (h.smooth.differentiableAt (by simp)), h.center, ContinuousLinearMap.comp_apply,
    ha, map_smul, hd hg, smul_eq_mul]

theorem square_acc (hf : ContDiffAt ℝ ∞ F 0) (v w : V) :
    acc (F ∘ squareSep) 0 v w = acc F 0 (v.1, 0) (w.1, 2 * v.2 ^ 2) := by
  have hs : ContDiffAt ℝ ∞ F (squareSep 0) := by rwa [squareSep_zero]
  rw [acc_comp smooth_squareSep.contDiffAt hs, squareSep_zero,
    derivative_square, acceleration_square]
  simp

theorem composed_acc (hf : ContDiffAt ℝ ∞ F 0) (hg : ContDiffAt ℝ ∞ G 0)
    (he : h.Relates F G) (v : V) :
    acc F 0 (v.1, 0) (0, 2 * v.2 ^ 2) =
    acc G 0 ((fderiv ℝ h.map 0 v).1, 0) ((acc h.map 0 v 0).1, 2 * (fderiv ℝ h.map 0 v).2 ^ 2) := by
  have e := acc_congr he v 0
  rw [acc_comp h.smooth (h.composition hg), h.center, square_acc hf, square_acc hg] at e
  exact e

end Change

end

/-! ## The reduced Jacobian is multiplied by a nonzero factor -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]

open CriticalProjection CerfTest FlagFamily

variable {B : FlagFamily M} {s : ℝ} {p : M}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)
variable {β α : FlagBranchChart B s p}

namespace Change

variable (h : Change β α) {F G : V → ℝ} {a u : ℝ}

/-- The quadratic term of the first coordinate in the separation direction (F l.587–601). -/
def shear := (acc h.map 0 north 0).1 / 2

theorem north_derivative (hf : ContDiffAt ℝ ∞ F 0) (hg : ContDiffAt ℝ ∞ G 0)
    (he : h.Relates F G) (hu : fderiv ℝ h.map 0 north = u • north) :
    fderiv ℝ F 0 north = h.shear * fderiv ℝ G 0 east + u ^ 2 * fderiv ℝ G 0 north := by
  have hh := h.composed_acc hf hg he north
  rw [hu] at hh
  have h₁ : ((0, 2 * north.2 ^ 2) : V) = (2 : ℝ) • north := by ext <;> simp
  have h₂ : (((acc h.map 0 north 0).1, 2 * (u • north).2 ^ 2) : V) =
      (acc h.map 0 north 0).1 • east + (2 * u ^ 2) • north := by ext <;> simp
  rw [h₁, h₂] at hh
  have h₃ : (((u • north).1, 0) : V) = 0 := by ext <;> simp
  rw [h₃] at hh
  simp only [Prod.mk_zero_zero, acc, map_zero, zero_add, add_zero, map_add, map_smul,
    smul_eq_mul] at hh
  simp only [shear, acc, map_zero, add_zero]
  linarith

theorem jacobian (ha : fderiv ℝ h.map 0 east = a • east)
    (hu : fderiv ℝ h.map 0 north = u • north) :
    β.reduced.jacobian 0 = a * u ^ 2 * α.reduced.jacobian 0 := by
  have t₁ := h.east_derivative β.reduced.smooth_time α.reduced.smooth_time h.time_relates ha
  have t₂ := h.north_derivative β.reduced.smooth_time α.reduced.smooth_time h.time_relates hu
  have h₁ := h.east_derivative β.reduced.smooth_height α.reduced.smooth_height h.height_relates ha
  have h₂ := h.north_derivative β.reduced.smooth_height α.reduced.smooth_height h.height_relates hu
  unfold ReducedBranchFlag.jacobian
  rw [t₁, t₂, h₁, h₂]
  ring

theorem east_second (hf : ContDiffAt ℝ ∞ F 0) (hg : ContDiffAt ℝ ∞ G 0)
    (he : h.Relates F G) (ha : fderiv ℝ h.map 0 east = a • east)
    (hz : fderiv ℝ G 0 east = 0) : acc F 0 east 0 = a ^ 2 * acc G 0 east 0 := by
  have hh := h.composed_acc hf hg he east
  rw [ha] at hh
  have e₁ : (((a • east).1, 0) : V) = a • east := by ext <;> simp
  have e₂ : (((acc h.map 0 east 0).1, 2 * (a • east).2 ^ 2) : V) =
      (acc h.map 0 east 0).1 • east := by ext <;> simp
  rw [e₁, e₂] at hh
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Prod.mk_zero_zero] at hh
  rw [hh]
  simp only [acc, map_zero, add_zero, map_smul, smul_apply, hz, smul_eq_mul]
  ring

end Change

end

end ExoticS4.Movie.BranchJet

namespace ExoticS4.Movie.BranchJet

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace

/-! ## Transformation of the signed Jacobian at the boundary -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] {d : ℕ}

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)

open FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "T" => (S × ℝ)
variable {f : S → Q} {x : T} {n : Cov} {B : FlagFamily M} {s : ℝ} {p : M}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)
variable {β α : FlagBranchChart B s p}

namespace Change

variable (h : Change β α)

/-- The determinant in the ordered coordinate basis of the plane (F l.587–601). -/
def det (A : V →L[ℝ] V) :=
  (A east).1 * (A north).2 - (A north).1 * (A east).2

theorem compose_row (L : Dual) (v : V) : L v = v.1 * L east + v.2 * L north := by
  have e : v = v.1 • east + v.2 • north := by ext <;> simp
  exact (congrArg L e).trans (by rw [map_add, map_smul, map_smul]; rfl)

theorem det_comp (A D : V →L[ℝ] V) : det (A.comp D) = det A * det D := by
  let L := (fst ℝ ℝ ℝ).comp A
  let R := (snd ℝ ℝ ℝ).comp A
  change L (D east) * R (D north) - L (D north) * R (D east) =
    (L east * R north - L north * R east) * det D
  rw [compose_row L (D east), compose_row L (D north), compose_row R (D east),
    compose_row R (D north)]
  unfold det
  ring

theorem det_square (z : V) : det (fderiv ℝ squareSep z) = 2 * z.2 := by
  simp [det, derivative_square]

/-- The time and height of the reduced flag as a single map (F l.587–601). -/
def pair (F : ReducedBranchFlag) (z : V) := (F.time z, F.height z)

theorem jac_det (F : ReducedBranchFlag) :
    ∀ᶠ z in 𝓝 0, DifferentiableAt ℝ (pair F) z ∧
      det (fderiv ℝ (pair F) z) = F.jacobian z := by
  filter_upwards [(F.smooth_time.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
    (F.smooth_height.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z ht hh
  have h := (ht.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hh.differentiableAt (by simp)).hasFDerivAt
  exact ⟨h.differentiableAt, by unfold pair; rw [h.fderiv]; rfl⟩

/-- The factor in the transformation law of the signed Jacobian (F l.587–601). -/
def factor (z : V) := (h.map z).2 * det (fderiv ℝ h.map z)

theorem factor_smooth : ContDiffAt ℝ ∞ h.factor 0 := by
  have d := h.smooth.fderiv_right (m := ∞) (by simp)
  have e := d.clm_apply (contDiffAt_const (c := east))
  have n := d.clm_apply (contDiffAt_const (c := north))
  exact h.smooth.snd.mul ((e.fst.mul n.snd).sub (n.fst.mul e.snd))

theorem signed_jacobian :
    ∀ᶠ z in 𝓝 0, z.2 * β.reduced.jacobian (squareSep z) =
      h.factor z * α.reduced.jacobian (squareSep (h.map z)) := by
  have eq : pair β.reduced ∘ squareSep =ᶠ[𝓝 0] (pair α.reduced ∘ squareSep) ∘ h.map :=
    (h.time_relates.and h.height_relates).mono fun _ e => Prod.ext e.1 e.2
  have hs : Tendsto squareSep (𝓝 0) (𝓝 0) := by
    simpa only [squareSep_zero] using (smooth_squareSep.continuous.continuousAt (x := 0)).tendsto
  have hd := smooth_squareSep.differentiable (by simp)
  filter_upwards [hs.eventually (jac_det β.reduced),
    (hs.comp h.tendsto).eventually (jac_det α.reduced), eq.fderiv (𝕜 := ℝ),
    (h.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hβ hα he hφ
  simp only [Function.comp_apply] at hα
  have hx := congrArg det he
  rw [fderiv_comp _ hβ.1 (hd _), fderiv_comp _ (hα.1.comp (f := squareSep) (h.map z) (hd (h.map z)))
    (hφ.differentiableAt (by simp)),
    fderiv_comp (f := squareSep) _ hα.1 (hd (h.map z)), det_comp, det_comp,
    det_comp, det_square, det_square, hβ.2, hα.2] at hx
  unfold factor
  linarith

end Change

end

/-! ## Differentiating identities with a vanishing divisor -/

section

open CerfTest FlagFamily

theorem second_product {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) :
    iteratedDeriv 2 (f * g) 0 = 2 * deriv f 0 * deriv g 0 := by
  rw [iteratedDeriv_mul (n := 2) (hf.of_le (by simp)) (hg.of_le (by simp))]
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, hf₀, hg₀, Nat.choose]

theorem third_product {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hd : deriv g 0 = 0) :
    iteratedDeriv 3 (f * g) 0 = 3 * deriv f 0 * iteratedDeriv 2 g 0 := by
  rw [iteratedDeriv_mul (n := 3) (hf.of_le (by simp)) (hg.of_le (by simp))]
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, hf₀, hg₀, hd, Nat.choose]

/-- The line with prescribed velocity through the origin (F l.587–601). -/
def line (v : V) (s : ℝ) := s • v

@[simp] theorem line_zero (v : V) : line v 0 = 0 := zero_smul _ _

theorem line_smooth (v : V) : ContDiff ℝ ∞ (line v) := contDiff_id.smul contDiff_const

variable {f : V → ℝ}

theorem smooth_along (hf : ContDiffAt ℝ ∞ f 0) (v : V) :
    ContDiffAt ℝ ∞ (f ∘ line v) 0 :=
  (show ContDiffAt ℝ ∞ f (line v 0) by rwa [line_zero]).comp 0 (line_smooth v).contDiffAt

theorem along (hf : ContDiffAt ℝ ∞ f 0) (v : V) :
    deriv (f ∘ line v) 0 = fderiv ℝ f 0 v := by
  have h : HasDerivAt (line v) v 0 := by
    unfold line
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hs : DifferentiableAt ℝ f (line v 0) := by
    rw [line_zero]
    exact hf.differentiableAt (by simp)
  exact (hs.hasFDerivAt.comp_hasDerivAt 0 h).deriv.trans (by rw [line_zero])

theorem second_along (hf : ContDiffAt ℝ ∞ f 0) (v : V) :
    iteratedDeriv 2 (f ∘ line v) 0 = acc f 0 v 0 := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have eq : line v = L := rfl
  rw [eq, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply]
  have hs : ContDiffAt ℝ ∞ f (L 0) := by rw [map_zero]; exact hf
  have h := acc_comp L.contDiff.contDiffAt hs 1 0
  rw [L.fderiv, map_zero, acc_linear, map_zero, show L 1 = v from one_smul ℝ v] at h
  simpa only [acc, map_zero, add_zero] using h

end

/-! ## First and second derivatives after cancellation of signed separation -/

section

open SpatialJets CerfTest FlagFamily

variable {f g m : V → ℝ}

theorem line_eq (he : ∀ᶠ z in 𝓝 0, z.2 * f z = m z * g z) {v : V} (hv : v.2 = 1) :
    (id * (f ∘ line v)) =ᶠ[𝓝 (0 : ℝ)] ((m ∘ line v) * (g ∘ line v)) := by
  have ht : Tendsto (line v) (𝓝 0) (𝓝 0) := by
    simpa only [line_zero] using ((line_smooth v).continuous.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually he] with t h
  have e : (line v t).2 = t := by change t * v.2 = t; rw [hv, mul_one]
  rw [e] at h
  exact h

theorem first_factor (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hm : ContDiffAt ℝ ∞ m 0) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hm₀ : m 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, z.2 * f z = m z * g z) {v : V} (hv : v.2 = 1) :
    fderiv ℝ f 0 v = fderiv ℝ m 0 v * fderiv ℝ g 0 v := by
  have e := (line_eq he hv).iteratedDeriv_eq 2
  rw [second_product contDiffAt_id (smooth_along hf v) rfl (by simp [hf₀]),
    second_product (smooth_along hm v) (smooth_along hg v) (by simp [hm₀]) (by simp [hg₀]),
    deriv_id, along hf, along hm, along hg] at e
  linarith

theorem second_factor (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hm : ContDiffAt ℝ ∞ m 0) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hm₀ : m 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, z.2 * f z = m z * g z) {v : V} (hv : v.2 = 1)
    (hd : fderiv ℝ g 0 v = 0) :
    acc f 0 v 0 = fderiv ℝ m 0 v * acc g 0 v 0 := by
  have e := (line_eq he hv).iteratedDeriv_eq 3
  have hf' : deriv (f ∘ line v) 0 = 0 := by
    rw [along hf, first_factor hf hg hm hf₀ hg₀ hm₀ he hv, hd, mul_zero]
  rw [third_product contDiffAt_id (smooth_along hf v) rfl (by simp [hf₀]) hf',
    third_product (smooth_along hm v) (smooth_along hg v) (by simp [hm₀]) (by simp [hg₀])
      ((along hg v).trans hd), deriv_id, along hm, second_along hf, second_along hg] at e
  linarith

end

/-! ## Transformation of the two derivatives at a horizontal branch -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open CerfTest FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
variable {n : Cov} {B : FlagFamily M} {s : ℝ} {p : M}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)
variable {β α : FlagBranchChart B s p}

namespace Change

variable (h : Change β α) {a u : ℝ}

theorem factor_derivative (ha : fderiv ℝ h.map 0 east = a • east)
    (hu : fderiv ℝ h.map 0 north = u • north) {v : V} (hv : v.2 = 1) :
    fderiv ℝ h.factor 0 v = a * u ^ 2 := by
  have d := h.smooth.fderiv_right (m := ∞) (by simp)
  have e := d.clm_apply (contDiffAt_const («c» := east))
  have n := d.clm_apply (contDiffAt_const («c» := north))
  have sm : ContDiffAt ℝ ∞ (fun z => det (fderiv ℝ h.map z)) 0 :=
    (e.fst.mul n.snd).sub (n.fst.mul e.snd)
  have eq := DFunLike.congr_fun (((h.smooth.snd.differentiableAt (by simp)).hasFDerivAt).mul
    (sm.differentiableAt (by simp)).hasFDerivAt).fderiv v
  have hs := (h.smooth.differentiableAt (by simp)).hasFDerivAt.snd.fderiv
  have he : v = v.1 • east + north := by ext <;> simp [hv]
  have hh : (fderiv ℝ h.map 0 v).2 = u := by
    nth_rw 1 [he]
    rw [map_add, map_smul, ha, hu]
    simp
  refine eq.trans ?_
  rw [hs]
  simp [h.center, det, ha, hu, hh]
  ring

theorem signed_derivative {G : V → ℝ} (hg : ContDiffAt ℝ ∞ G 0) (v : V) :
    fderiv ℝ (G ∘ squareSep) 0 v = fderiv ℝ G 0 (v.1, 0) := by
  rw [fderiv_comp _ (show DifferentiableAt ℝ G (squareSep 0) by
      rw [squareSep_zero]; exact hg.differentiableAt (by simp))
      (smooth_squareSep.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
      squareSep_zero, derivative_square]
  simp

theorem jacobian_derivatives (ha : fderiv ℝ h.map 0 east = a • east)
    (hu : fderiv ℝ h.map 0 north = u • north) (hz : α.reduced.jacobian 0 = 0) :
    fderiv ℝ β.reduced.jacobian 0 east = a * u ^ 2 * (a * fderiv ℝ α.reduced.jacobian 0 east) ∧
    fderiv ℝ β.reduced.jacobian 0 north = a * u ^ 2 *
      (h.shear * fderiv ℝ α.reduced.jacobian 0 east +
        u ^ 2 * fderiv ℝ α.reduced.jacobian 0 north) := by
  let F := β.reduced.jacobian ∘ squareSep
  let G := α.reduced.jacobian ∘ squareSep ∘ h.map
  have hα := α.reduced.smooth_jacobian
  have hβ := β.reduced.smooth_jacobian
  have hf : ContDiffAt ℝ ∞ F 0 := by
    exact (show ContDiffAt ℝ ∞ β.reduced.jacobian (squareSep 0) by
      rwa [squareSep_zero]).comp 0 smooth_squareSep.contDiffAt
  have hg : ContDiffAt ℝ ∞ G 0 := (h.composition hα).comp _ h.smooth
  have h₀ : F 0 = 0 := by simp [F, h.jacobian ha hu, hz]
  have h₁ : G 0 = 0 := by simp [G, h.center, hz]
  have h₂ : h.factor 0 = 0 := by simp [factor, h.center]
  have hd (v : V) : fderiv ℝ G 0 v = fderiv ℝ α.reduced.jacobian 0
      ((fderiv ℝ h.map 0 v).1, 0) := by
    change fderiv ℝ ((α.reduced.jacobian ∘ squareSep) ∘ h.map) 0 v = _
    rw [fderiv_comp _ ((h.composition hα).differentiableAt (by simp))
      (h.smooth.differentiableAt (by simp)), h.center, ContinuousLinearMap.comp_apply,
      signed_derivative hα]
  constructor
  · let v := east + north
    have hv : v.2 = 1 := by simp [v]
    have e := first_factor hf hg h.factor_smooth h₀ h₁ h₂ h.signed_jacobian hv
    unfold F at e
    rw [signed_derivative hβ, h.factor_derivative ha hu hv, hd,
      show ((fderiv ℝ h.map 0 v).1, 0) = a • east by
        unfold v; rw [map_add, ha, hu]; ext <;> simp, map_smul, smul_eq_mul] at e
    simpa [v] using e
  · have hv : north.2 = 1 := rfl
    have hd₀ : fderiv ℝ G 0 north = 0 := by rw [hd, hu]; simp [Prod.mk_zero_zero]
    have e := second_factor hf hg h.factor_smooth h₀ h₁ h₂ h.signed_jacobian hv hd₀
    change acc (β.reduced.jacobian ∘ squareSep) 0 north 0 =
      _ * acc ((α.reduced.jacobian ∘ squareSep) ∘ h.map) 0 north 0 at e
    rw [h.factor_derivative ha hu hv, square_acc hβ, acc_comp h.smooth (h.composition hα),
      h.center, square_acc hα, hu] at e
    have e₁ : ((0, 2 * north.2 ^ 2) : V) = (2 : ℝ) • north := by ext <;> simp
    have e₂ : (((acc h.map 0 north 0).1, 2 * (u • north).2 ^ 2) : V) =
        (acc h.map 0 north 0).1 • east + (2 * u ^ 2) • north := by ext <;> simp
    have e₃ : (((u • north).1, 0) : V) = 0 := by ext <;> simp
    change acc _ 0 (0 : V) (0, 2 * north.2 ^ 2) = _ at e
    rw [e₁, e₂, e₃] at e
    simp only [acc, map_zero, zero_add, add_zero, map_add, map_smul, smul_eq_mul] at e
    simp only [shear, acc, map_zero, add_zero]
    linarith

end Change

end

/-! ## Invariance of each reduced branch test under chart changes -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]

open FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
variable {n : Cov} {B : FlagFamily M} {s : ℝ} {p : M} {r : ℝ}
local notation "east" => ((1, 0) : V)
variable {β α : FlagBranchChart B s p}

namespace Change

variable (h : Change β α)

/-- Time is regular along the boundary and the reduced flag has full rank (F l.587–601). -/
def Ordinary (L : ReducedBranchFlag) : Prop :=
  fderiv ℝ L.time 0 east ≠ 0 ∧ L.jacobian 0 ≠ 0

/-- An ordinary branch, boundary fold or horizontal branch (F l.587–601). -/
def Typical (L : ReducedBranchFlag) : Prop :=
  Ordinary L ∨ L.IsBranchFold ∨ L.IsHorizontal

include h

theorem ordinary (ho : Ordinary α.reduced) : Ordinary β.reduced := by
  obtain ⟨a, u, ha, hu, e, n⟩ := h.diagonal
  unfold Ordinary
  rw [h.east_derivative β.reduced.smooth_time α.reduced.smooth_time h.time_relates e,
    h.jacobian e n]
  exact ⟨mul_ne_zero ha ho.1, mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hu)) ho.2⟩

theorem fold (ho : α.reduced.IsBranchFold) : β.reduced.IsBranchFold := by
  obtain ⟨a, u, ha, hu, e, n⟩ := h.diagonal
  have t := h.east_derivative β.reduced.smooth_time α.reduced.smooth_time h.time_relates e
  refine ⟨t.trans (by rw [ho.1, mul_zero]), ?_, ?_⟩
  · rw [east_acc β.reduced.smooth_time,
      h.east_second β.reduced.smooth_time α.reduced.smooth_time h.time_relates e ho.1,
      ← east_acc α.reduced.smooth_time]
    exact mul_ne_zero (pow_ne_zero 2 ha) ho.2.1
  · rw [h.jacobian e n]
    exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hu)) ho.2.2

theorem horizontal (ho : α.reduced.IsHorizontal) : β.reduced.IsHorizontal := by
  obtain ⟨a, u, ha, hu, e, n⟩ := h.diagonal
  have t := h.east_derivative β.reduced.smooth_time α.reduced.smooth_time h.time_relates e
  have r := h.north_derivative β.reduced.smooth_time α.reduced.smooth_time h.time_relates n
  obtain ⟨hd, hv⟩ := h.jacobian_derivatives e n ho.2.1
  have hn := mul_ne_zero ha (pow_ne_zero 2 hu)
  refine ⟨t.symm ▸ mul_ne_zero ha ho.1, (h.jacobian e n).trans (by rw [ho.2.1, mul_zero]),
    hd.symm ▸ mul_ne_zero hn (mul_ne_zero ha ho.2.2.1), ?_⟩
  have hy := ho.2.2.2
  rw [compose_row] at hy ⊢
  rw [t, r, hd, hv]
  intro hz
  apply mul_ne_zero (mul_ne_zero hn hn) hy
  simp only at hz ⊢
  linarith

theorem typical (ho : Typical α.reduced) : Typical β.reduced :=
  ho.imp h.ordinary (Or.imp h.fold h.horizontal)

end Change

end

end ExoticS4.Movie.BranchJet
