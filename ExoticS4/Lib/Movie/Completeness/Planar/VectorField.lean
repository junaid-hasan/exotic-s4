module

public import ExoticS4.Lib.Movie.Completeness.Planar.Estimates

/-! # A smooth vector field tangent to the double curve (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Extending a velocity off a smooth immersed sheet -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] {a : A} {e : A → B} {g : A → C}

theorem extend_sheet [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (he : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ e x) (hi : Injective (fderiv ℝ e a))
    (hg : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ g x) :
    ∃ H : B → C, (∀ᶠ y in 𝓝 (e a), ContDiffAt ℝ ∞ H y) ∧
      ∀ᶠ x in 𝓝 a, H (e x) = g x := by
  let hD := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let L := hD.leftInverse
  have hs : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ (L ∘ e) x :=
    he.mono fun x hx => L.contDiff.contDiffAt.comp x hx
  have hd : Injective (fderiv ℝ (L ∘ e) a) := by
    rw [fderiv_comp _ L.differentiableAt
      (he.self_of_nhds.differentiableAt (by simp)), ContinuousLinearMap.fderiv]
    exact (show LeftInverse id (L.comp (fderiv ℝ e a))
      from hD.leftInverse_leftInverse).injective
  obtain ⟨b⟩ := Inverse.exists_of_injective rfl hs.self_of_nhds hd
  refine ⟨g ∘ b.back ∘ L, ?_, ?_⟩
  · have ht : Tendsto L (𝓝 (e a)) (𝓝 ((L ∘ e) a)) := L.continuous.continuousAt
    filter_upwards [ht.eventually (b.smooth_back hs),
      (b.tends_back.comp ht).eventually hg] with y hy hh
    exact hh.comp y (hy.comp y L.contDiff.contDiffAt)
  filter_upwards [b.left] with x hx
  exact congrArg g hx

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Velocity along the signed double curve -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {x y z w : V} {f : V → V} {F : V → ℝ} {v : V}

namespace Driver

variable {R : ℝ} (D : Driver f R) {O : Set V} {d : ℝ → ℝ}

/-- Velocity prescribed by the source dilation (F l.587–601). -/
def speed (f : V → V) (z : V) := fderiv ℝ f z (velocity z)

theorem smooth_speed (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (speed f) z :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply (by unfold velocity; fun_prop)

theorem extend_single (h : Kink f O) (ho : O ∈ 𝓝 z) (hz : z ≠ 0) :
    ∃ H : S → V, (∀ᶠ y in 𝓝 (trace f z), ContDiffAt ℝ ∞ H y) ∧
      ∀ᶠ w in 𝓝 z, H (trace f w) = speed f w := by
  apply extend_sheet
  · filter_upwards [ho] with x hx
    exact contDiffAt_fst.prodMk (h.smooth _ hx)
  · have h₀ := mem_of_mem_nhds ho
    have hd := (hasFDerivAt_fst.prodMk
      ((h.smooth _ h₀).differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (trace f) z = _ at hd
    rw [hd]
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h₁ : v.1 = 0 := congrArg Prod.fst hv
    have h₂ : fderiv ℝ f z v = 0 := congrArg Prod.snd hv
    have hn := (h.branch _ h₀).not.mpr hz
    rw [vertical_of_fst_eq_zero h₁, map_smul] at h₂
    exact Prod.ext h₁ ((smul_eq_zero.mp h₂).resolve_right hn)
  filter_upwards [ho] with x hx
  exact smooth_speed (h.smooth _ hx)

theorem common_speed (h : Kink f O) (hz : O ∈ 𝓝 z) (hw : O ∈ 𝓝 w)
    (hr : Related z w) : speed f z = speed f w := by
  have d (z : V) (hz : O ∈ 𝓝 z) :
      HasDerivAt (fun s => f (contract s z)) (speed f z) 0 := by
    have hm : contract 0 z ∈ O := by rw [contract_zero]; exact mem_of_mem_nhds hz
    have hd := ((h.smooth _ hm).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      0 (contract_deriv 0 z)
    rw [contract_zero] at hd
    exact hd
  have ht (v : V) : Tendsto (fun s => contract s v) (𝓝 0) (𝓝 v) :=
    (smooth_contract.continuous.comp (f := fun s => (s, v)) (by fun_prop)).tendsto'
      _ _ (contract_zero v)
  apply (d z hz).unique ((d w hw).congr_of_eventuallyEq ?_)
  filter_upwards [(ht z).eventually hz, (ht w).eventually hw] with s hs ht
  exact ((h.same _ hs _ ht).mpr (contract_related _ hr)).1

end Driver

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Product coordinates on the two transverse sheets -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "north" => ((0, 1) : V)
variable {t : ℝ} {x y : V} {f : V → V} {a b L : ℝ} {F G : V → ℝ}

namespace Driver

variable {R : ℝ} (D : Driver f R) {d : ℝ → ℝ}

/-- Add values on the two sheets and subtract the value on their
common curve once (F l.587–601). -/
def join (f : V → V) (d : ℝ → ℝ) (s : S) : V :=
  f (s.1, s.2.1) + f (s.1, s.2.2) - f (s.1, d s.1)

/-- Height and the planar product coordinates (F l.587–601). -/
def combined (f : V → V) (d : ℝ → ℝ) (s : S) : S := (s.1, join f d s)

theorem join_smooth {s : S} (hd : ContDiffAt ℝ ∞ d s.1)
    (h₁ : ContDiffAt ℝ ∞ f (s.1, s.2.1)) (h₂ : ContDiffAt ℝ ∞ f (s.1, s.2.2))
    (h₃ : ContDiffAt ℝ ∞ f (s.1, d s.1)) : ContDiffAt ℝ ∞ (join f d) s :=
  ((h₁.comp (f := fun x : S => (x.1, x.2.1)) s (by fun_prop)).add
    (h₂.comp (f := fun x : S => (x.1, x.2.2)) s (by fun_prop))).sub
    (h₃.comp (f := fun x : S => (x.1, d x.1)) s
      (contDiffAt_fst.prodMk (hd.comp _ contDiffAt_fst)))

theorem join_injective {s : S} (hd : ContDiffAt ℝ ∞ d s.1)
    (h₁ : ContDiffAt ℝ ∞ f (s.1, s.2.1)) (h₂ : ContDiffAt ℝ ∞ f (s.1, s.2.2))
    (h₃ : ContDiffAt ℝ ∞ f (s.1, d s.1))
    (hr : Crossing f (s.1, s.2.1) (s.1, s.2.2)) :
    Injective (fderiv ℝ (combined f d) s) := by
  let F : S → V := fun x => (x.1, x.2.1)
  let G : S → V := fun x => (x.1, x.2.2)
  let J : S → V := fun x => (x.1, d x.1)
  have hF : HasFDerivAt F _ s := (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.prodMk
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp s (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt)
  have hG : HasFDerivAt G _ s := (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.prodMk
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp s (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt)
  have hJ : HasFDerivAt J _ s := hasFDerivAt_fst.prodMk
    ((hd.differentiableAt (by simp)).hasFDerivAt.comp s hasFDerivAt_fst)
  have h := (hasFDerivAt_fst.prodMk
    ((((h₁.differentiableAt (by simp)).hasFDerivAt.comp s hF).add
      ((h₂.differentiableAt (by simp)).hasFDerivAt.comp s hG)).sub
      ((h₃.differentiableAt (by simp)).hasFDerivAt.comp s hJ))).fderiv
  let L := fderiv ℝ (combined f d) s
  change L = _ at h
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mpr
  rintro ⟨t, y⟩
  obtain ⟨a, b, he⟩ := hr (y - (L (t, 0)).2)
  refine ⟨(t, (0 : V)) + (0, -a, b), ?_⟩
  have hv : L (0, -a, b) = (0, y - (L (t, 0)).2) := by
    rw [← he, h]
    refine Prod.ext rfl ?_
    change fderiv ℝ f (s.1, s.2.1) (0, -a) + fderiv ℝ f (s.1, s.2.2) (0, b) -
      fderiv ℝ f (s.1, d s.1) (0, fderiv ℝ d s.1 0) = _
    rw [show ((0, -a) : V) = -(a • north) by ext <;> simp,
      show ((0, b) : V) = b • north by ext <;> simp,
      map_neg, map_smul, map_smul, map_zero, show ((0, 0) : V) = 0 from rfl,
      map_zero, sub_zero, add_comm, sub_eq_add_neg]
  change L _ = _
  rw [map_add, hv]
  exact Prod.ext (by rw [h]; exact add_zero _) (add_sub_cancel _ _)

end Driver

end ExoticS4.Movie.BranchEnd.Smoothing

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {t : ℝ} {x y p z w : V} {f : V → V} {a b : ℝ} {F : V → ℝ} {v : V} {q : ℝ}

/-! ## Local signed parameter on a double curve -/

section

namespace Driver

variable {R : ℝ} (D : Driver f R) {O : Set V} {d : ℝ → ℝ}

theorem root (h : Kink f O) (ho : IsOpen O)
    (ha : a ≠ 0) (hz : parabola a ∈ O) (hw : parabola (-a) ∈ O) :
    ∃ d : ℝ → ℝ, d (a ^ 2) = a ∧ ∀ᶠ t in 𝓝 (a ^ 2), ContDiffAt ℝ ∞ d t ∧
      (t, d t) ∈ O ∧ f (t, d t) = f (t, -d t) ∧ speed f (t, d t) = speed f (t, -d t) := by
  let g : ℝ → ℝ := fun x => x ^ 2
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hi : Injective (fderiv ℝ g a) := by
    have hd : HasDerivAt g (2 * a) a := by
      simpa using! (hasDerivAt_id' a).pow 2
    rw [hd.hasFDerivAt.fderiv]
    intro x y he
    simpa [mul_comm, ha] using he
  obtain ⟨d⟩ := Inverse.exists_of_injective rfl hg.contDiffAt hi
  have h₁ : ContinuousAt (fun t => (t, d.back t)) (g a) :=
    continuousAt_id.prodMk d.regular.continuousAt
  have h₂ : ContinuousAt (fun t => (t, -d.back t)) (g a) :=
    continuousAt_id.prodMk d.regular.continuousAt.neg
  refine ⟨d.back, d.at_center, ?_⟩
  filter_upwards [d.smooth_back (Eventually.of_forall fun _ => hg.contDiffAt), d.right,
    h₁.eventually (ho.eventually_mem (by dsimp only; rw [d.at_center]; exact hz)),
    h₂.eventually (ho.eventually_mem (by dsimp only; rw [d.at_center]; simpa [g, parabola]
      using hw))] with t ht he h₁ h₂
  have hr : Related (t, d.back t) (t, -d.back t) :=
    Or.inr ⟨d.back t, Prod.ext he.symm rfl, Prod.ext (by
      simp only [parabola, neg_sq]; exact he.symm) rfl⟩
  exact ⟨ht, h₁, ((h.same _ h₁ _ h₂).mpr hr).1,
    common_speed h (ho.mem_nhds h₁) (ho.mem_nhds h₂) hr⟩

end Driver

end

/-! ## A simultaneous extension on the crossing -/

section

namespace Driver

variable {R : ℝ} (D : Driver f R) {O : Set V} {d : ℝ → ℝ}

theorem extend_double (h : Kink f O) (ho : IsOpen O)
    (ha : a ≠ 0) (hz : parabola a ∈ O) (hw : parabola (-a) ∈ O) :
    ∃ H : S → V, (∀ᶠ y in 𝓝 (trace f (parabola a)), ContDiffAt ℝ ∞ H y) ∧
      (∀ᶠ z in 𝓝 (parabola a), H (trace f z) = speed f z) ∧
      ∀ᶠ z in 𝓝 (parabola (-a)), H (trace f z) = speed f z := by
  obtain ⟨d, hd, hr⟩ := root h ho ha hz hw
  let p : S := (a ^ 2, a, -a)
  have hw' : (a ^ 2, -a) ∈ O := by simpa [parabola] using hw
  have h₁ : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (combined f d) y ∧
      ContDiffAt ℝ ∞ (join (speed f) d) y := by
    filter_upwards [(continuousAt_fst (p := p)).eventually hr,
      (continuousAt_fst.prodMk continuousAt_snd.fst :
        ContinuousAt (fun y : S => (y.1, y.2.1)) p).eventually (ho.eventually_mem hz),
      (continuousAt_fst.prodMk continuousAt_snd.snd :
        ContinuousAt (fun y : S => (y.1, y.2.2)) p).eventually (ho.eventually_mem hw')]
      with y hy hv hu
    have s₁ := h.smooth _ hv
    have s₂ := h.smooth _ hu
    have s₃ := h.smooth _ hy.2.1
    exact ⟨contDiffAt_fst.prodMk (join_smooth hy.1 s₁ s₂ s₃),
      join_smooth hy.1 (smooth_speed s₁) (smooth_speed s₂) (smooth_speed s₃)⟩
  have hc : Crossing f (a ^ 2, a) (a ^ 2, -a) := by
    apply h.cross _ hz _ hw'
    · intro he
      have e : a = -a := congrArg Prod.snd he
      exact ha (by linarith)
    exact Or.inr ⟨a, rfl, by simp [parabola]⟩
  have hi : Injective (fderiv ℝ (combined f d) p) :=
    join_injective hr.self_of_nhds.1 (h.smooth _ hz) (h.smooth _ hw')
      (h.smooth _ hr.self_of_nhds.2.1) hc
  obtain ⟨H, hH, he⟩ := extend_sheet (h₁.mono fun _ h => h.1) hi
    (h₁.mono fun _ h => h.2)
  have h₂ : ∀ᶠ y in 𝓝 (parabola a), H (trace f y) = speed f y ∧
      combined f d (y.1, y.2, -d y.1) = trace f y := by
    have ht : Tendsto (fun z : V => (z.1, z.2, -d z.1)) (𝓝 (parabola a)) (𝓝 p) := by
      have hh : ContinuousAt (d ∘ Prod.fst) (parabola a) :=
        hr.self_of_nhds.1.continuousAt.comp (f := Prod.fst) continuousAt_fst
      simpa only [comp_apply, p, parabola, hd, Pi.neg_apply] using!
        (continuousAt_fst.prodMk (continuousAt_snd.prodMk hh.neg)).tendsto
    filter_upwards [ht.eventually he, (continuousAt_fst (p := parabola a)).eventually hr]
      with y he' hy
    have hm : combined f d (y.1, y.2, -d y.1) = trace f y := by
      simp only [combined, join, ← hy.2.2.1, add_sub_cancel_right, trace]
    refine ⟨?_, hm⟩
    rw [← hm, he']
    simp only [join, ← hy.2.2.2, add_sub_cancel_right]
  have he' := h₂.self_of_nhds.2
  simp only [parabola, hd] at he'
  rw [show p = (a ^ 2, a, -a) from rfl, he'] at hH
  refine ⟨H, hH, h₂.mono fun _ h => h.1, ?_⟩
  have ht : Tendsto (fun z : V => (z.1, d z.1, z.2)) (𝓝 (parabola (-a))) (𝓝 p) := by
    have hh : ContinuousAt (d ∘ Prod.fst) (parabola (-a)) :=
      (show ContinuousAt d (parabola (-a)).1 by
        simp only [parabola, neg_sq]; exact hr.self_of_nhds.1.continuousAt).comp continuousAt_fst
    simpa only [comp_apply, p, parabola, neg_sq, hd] using!
      (continuousAt_fst.prodMk (hh.prodMk continuousAt_snd)).tendsto
  filter_upwards [ht.eventually he] with y hy
  simpa only [combined, join, add_sub_cancel_left, trace] using! hy

end Driver

end

/-! ## Prescribing the sheet velocity on an entire compact square -/

section

namespace Driver

variable {R : ℝ} (D : Driver f R) {O : Set V}

/-- Simultaneous agreement with every sheet through the point (F l.587–601). -/
def agrees (f : V → V) (R : ℝ) (p : S) (v : V) : Prop :=
  ∀ z ∈ square R, trace f z = p → v = speed f z

theorem local_agreement (h : Kink f O) (hR : square R ⊆ O) {p : S} {H : S → V}
    (he : ∀ z ∈ square R, trace f z = p → ∀ᶠ w in 𝓝 z, H (trace f w) = speed f w) :
    ∀ᶠ y in 𝓝 p, agrees f R y (H y) := by
  apply (square_compact R).eventually_forall_of_forall_eventually
  intro z hz
  by_cases ht : trace f z = p
  · filter_upwards [(continuousAt_snd (p := (p, z))).eventually (he z hz ht)] with q hq
    exact fun h' => (congrArg H h'.symm).trans hq
  have hc : ContinuousAt (trace f) z :=
    continuousAt_fst.prodMk (h.smooth _ (hR hz)).continuousAt
  filter_upwards [((hc.comp (g := trace f) (continuousAt_snd (p := (p, z)))).sub
    continuousAt_fst).eventually_ne (sub_ne_zero.mpr ht)] with q hq
  exact fun h' => False.elim (hq (sub_eq_zero.mpr h'))

theorem local_sheet (h : Kink f O) (ho : IsOpen O) (hR : square R ⊆ O)
    (hz : z ∈ square R) (hn : z ≠ 0) :
    ∃ H : S → V, (∀ᶠ y in 𝓝 (trace f z), ContDiffAt ℝ ∞ H y) ∧
      ∀ᶠ y in 𝓝 (trace f z), agrees f R y (H y) := by
  have pair {w y : V} (hw : w ∈ square R) (hy : y ∈ square R)
      (he : trace f w = trace f y) : Related w y :=
    (h.same _ (hR hw) _ (hR hy)).mp ⟨congrArg Prod.snd he, congrArg (Prod.fst : S → ℝ) he⟩
  by_cases he : ∀ w ∈ square R, trace f w = trace f z → w = z
  · obtain ⟨H, h₁, h₂⟩ := extend_single h (ho.mem_nhds (hR hz)) hn
    exact ⟨H, h₁, local_agreement h hR (fun w hw e => (he w hw e).symm ▸ h₂)⟩
  push Not at he
  obtain ⟨w, hw, h₁, h₂⟩ := he
  obtain ⟨a, rfl, rfl⟩ := (pair hz hw h₁.symm).resolve_left (Ne.symm h₂)
  have ha : a ≠ 0 := fun e => hn (by rw [e, parabola_zero])
  obtain ⟨H, hH, h₃, h₄⟩ := extend_double h ho ha (hR hz) (hR hw)
  refine ⟨H, hH, local_agreement h hR ?_⟩
  intro y hy e
  rcases pair hz hy e.symm with rfl | ⟨b, he, he'⟩
  · exact h₃
  have e' : a = b := congrArg Prod.snd he
  rwa [he', ← e']

end Driver

end

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Smooth selection on a punctured coordinate neighborhood -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology Manifold

theorem select_open {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A]
    {O : Set A} (ho : IsOpen O) (P : A → Set B) (hc : ∀ x ∈ O, Convex ℝ (P x))
    (hl : ∀ x ∈ O, ∃ g : A → B, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ g y ∈ P y) :
    ∃ g : A → B, ∀ x ∈ O, ContDiffAt ℝ ∞ g x ∧ g x ∈ P x := by
  let U : TopologicalSpace.Opens A := ⟨O, ho⟩
  have : LocallyCompactSpace U := ho.locallyCompactSpace
  have h₁ : ∀ x : U, ∃ W ∈ 𝓝 x, ∃ g : U → B, ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ g W ∧
      ∀ y ∈ W, g y ∈ P y := by
    intro x
    obtain ⟨g, hg⟩ := hl x x.property
    exact ⟨_, (continuous_subtypeVal.continuousAt (x := x)).eventually hg,
      fun y => g y, fun y hy =>
        (contMDiffAt_subtype_iff.mpr hy.1.contMDiffAt).contMDiffWithinAt, fun _ hy => hy.2⟩
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, A)
    (t := fun x : U => P x) (fun x => hc x x.property) h₁
  refine ⟨Function.extend Subtype.val G 0, fun x hx => ⟨?_, ?_⟩⟩
  · exact ((ContMDiffMap.contMDiffOn_extend U G 0).contMDiffAt (ho.mem_nhds hx)).contDiffAt
  have h₂ : Function.extend Subtype.val G (0 : A → B) x = G ⟨x, hx⟩ :=
    congrFun (extend_comp Subtype.val_injective G 0) ⟨x, hx⟩
  rw [h₂]
  exact hG ⟨x, hx⟩

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Assembling the velocity along a singular arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {x y z w : V} {f : V → V} {a b : ℝ} {F G : V → ℝ} {v : V} {q : ℝ}

namespace Driver

variable {R : ℝ} (D : Driver f R) {O : Set V}

/-- A gauge on both sides of the singular arc. Only the value of the
velocity along the arc is prescribed (F l.587–601). -/
structure Fits (f : V → V) (R : ℝ) (G : Gauge (f 0)) : Prop where
  off : ∀ x, x ≠ f 0 → G.value x ≤ G.top → (descent G.value x).Nonempty
  along : ∀ z ∈ square R, z ≠ 0 → z.1 = 0 → G.value (f z) ≤ G.top →
    speed f z ∈ descent G.value (f z)

variable {G : Gauge (f 0)} {s : S}

/-- Allowable velocities at a point of a moving plane (F l.587–601). -/
def allowed (f : V → V) (R : ℝ) (G : Gauge (f 0)) (s : S) : Set V :=
  {v | agrees f R s v ∧ (s.1 = 0 → G.value s.2 ≤ G.top → v ∈ descent G.value s.2)}

theorem allowed_convex (f : V → V) (R : ℝ) (G : Gauge (f 0)) (s : S) :
    Convex ℝ (allowed f R G s) := by
  rintro v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ a b ha hb he
  refine ⟨fun z hz hs => ?_, fun h₁ h₂ =>
    descent_convex _ _ (hv' h₁ h₂) (hw' h₁ h₂) ha hb he⟩
  rw [hv z hz hs, hw z hz hs, ← add_smul, he, one_smul]

theorem local_allowed (h : Kink f O) (ho : IsOpen O) (hR : square R ⊆ O)
    (hg : Fits f R G) (hs : s ≠ (0, f 0)) :
    ∃ H : S → V, ∀ᶠ y in 𝓝 s, ContDiffAt ℝ ∞ H y ∧ H y ∈ allowed f R G y := by
  have H : ∃ H : S → V, (∀ᶠ y in 𝓝 s, ContDiffAt ℝ ∞ H y) ∧
      (∀ᶠ y in 𝓝 s, agrees f R y (H y)) ∧
      (s.1 = 0 → G.value s.2 ≤ G.top → H s ∈ descent G.value s.2) := by
    by_cases he : ∃ z ∈ square R, trace f z = s
    · obtain ⟨z, hz, rfl⟩ := he
      have hn : z ≠ 0 := fun e => hs (by rw [e]; rfl)
      obtain ⟨H, hH, hm⟩ := local_sheet h ho hR hz hn
      exact ⟨H, hH, hm, fun ht hu => by
        rw [hm.self_of_nhds z hz rfl]
        exact hg.along _ hz hn ht hu⟩
    have hex : ∃ v, s.1 = 0 → G.value s.2 ≤ G.top → v ∈ descent G.value s.2 := by
      by_cases hm : s.1 = 0 ∧ G.value s.2 ≤ G.top
      · obtain ⟨v, hv⟩ := hg.off _ (fun hu => hs (Prod.ext hm.1 hu)) hm.2
        exact ⟨v, fun _ _ => hv⟩
      exact ⟨0, fun ht hu => False.elim (hm ⟨ht, hu⟩)⟩
    obtain ⟨v, hv⟩ := hex
    exact ⟨fun _ => v, Eventually.of_forall fun _ => contDiffAt_const,
      local_agreement h hR (fun z hz e => False.elim (he ⟨z, hz, e⟩)), hv⟩
  obtain ⟨H, hH, hm, hv⟩ := H
  refine ⟨H, hH.and (hm.and ?_)⟩
  by_cases h₁ : s.1 = 0
  · by_cases h₂ : G.value s.2 ≤ G.top
    · obtain ⟨q, hq, hr⟩ := hv h₁ h₂
      filter_upwards [(continuousAt_snd.prodMk hH.self_of_nhds.continuousAt).eventually
        hr.nearby] with y hy
      exact fun _ _ => ⟨q, hq, hy⟩
    filter_upwards [(G.continuous.comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds (lt_of_not_ge h₂))] with y hy
    exact fun _ h => False.elim ((not_le_of_gt hy) h)
  filter_upwards [continuousAt_fst.eventually_ne h₁] with y hy
  exact fun ht => False.elim (hy ht)

theorem Fits.driver (hg : Fits f R G) (h : Kink f O) (ho : IsOpen O) (hR : square R ⊆ O) :
    Nonempty (Driver f R) := by
  obtain ⟨H, hH⟩ := select_open (isClosed_singleton (x := ((0, f 0) : S))).isOpen_compl
    (allowed f R G) (fun s _ => allowed_convex _ _ _ s)
    (fun _ hs => local_allowed h ho hR hg hs)
  refine ⟨⟨G, H, fun y hy => (hH y hy).1, ?_, ?_⟩⟩
  · intro z hz hn
    have h₀ : (0 : V) ∈ square R := norm_zero.le.trans ((norm_nonneg z).trans hz)
    have he : trace f z ≠ (0, f 0) := by
      intro he
      have hr := (h.same _ (hR hz) _ (hR h₀)).mp
        ⟨congrArg Prod.snd he, congrArg (Prod.fst : S → ℝ) he⟩
      exact hn (norm_eq_zero.mp ((related_norm hr).trans norm_zero))
    exact (hH _ he).2.1 z hz rfl
  intro x hx hl
  exact (hH (0, x) (fun h => hx (congrArg Prod.snd h))).2.2 rfl hl

end Driver

end ExoticS4.Movie.BranchEnd.Smoothing
