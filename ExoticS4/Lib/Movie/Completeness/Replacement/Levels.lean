module

public import ExoticS4.Lib.Movie.Completeness.Replacement.Insertion

/-! # Transferring planar branch conditions between levels (F l.587–601). -/

@[expose] public noncomputable section

/-! ## The level and joint smoothness conditions -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {h : ℝ → ℂ} {v : ℂ → ℂ} {z : ℂ} {s : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {x y : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ}
local notation "north" => ((0, 1) : V)
variable {X : V → V} {z : V}

/-- Smoothness in both variables and the complete conditions at one
movie height (F l.587–601). -/
structure Band (G : ℝ → ℝ → ℂ) (t R : ℝ) : Prop where
  smooth : ∀ x ∈ Icc (-R) R, ContDiffAt ℝ ∞ (uncurry G) (t, x)
  level : Level (G t) t R

/-- Real coordinates of a family of complex curves (F l.587–601). -/
def realMap (G : ℝ → ℝ → ℂ) : V → V := Complex.equivRealProdCLM ∘ uncurry G

/-- Complex coordinates of an original planar family (F l.587–601). -/
def curves (X : V → V) (t x : ℝ) := Complex.equivRealProdCLM.symm (X (t, x))

theorem realMap_curves (X : V → V) : realMap (curves X) = X :=
  funext fun z => Complex.equivRealProdCLM.apply_symm_apply (X z)

theorem square_iff : z ∈ square R ↔ z.1 ∈ Icc (-R) R ∧ z.2 ∈ Icc (-R) R := by
  simp only [square, mem_ofPred_eq, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le, mem_Icc]

theorem related_iff : Related (t, x) (s, y) ↔ t = s ∧ paired t x y := by
  constructor
  · rintro (he | ⟨v, h, h'⟩)
    · exact ⟨congrArg Prod.fst he, Or.inl (congrArg Prod.snd he)⟩
    have h₁ : t = v ^ 2 := congrArg Prod.fst h
    have h₂ : x = v := congrArg Prod.snd h
    have h₃ : s = (-v) ^ 2 := congrArg Prod.fst h'
    have h₄ : y = -v := congrArg Prod.snd h'
    exact ⟨by rw [h₁, h₃, neg_sq], Or.inr ⟨by rw [h₁, h₂], by rw [h₂, h₄]⟩⟩
  rintro ⟨rfl, rfl | ⟨h, rfl⟩⟩
  · exact Or.inl rfl
  exact Or.inr ⟨x, Prod.ext h.symm rfl, Prod.ext (h.symm.trans (neg_sq x).symm) rfl⟩

theorem realMap_smooth :
    ContDiffAt ℝ ∞ (realMap G) z ↔ ContDiffAt ℝ ∞ (uncurry G) z := by
  let L := Complex.equivRealProdCLM
  refine ⟨fun h => ?_, fun h => L.contDiff.contDiffAt.comp _ h⟩
  have he : L.symm ∘ realMap G = uncurry G :=
    funext fun _ => L.symm_apply_apply _
  rw [← he]
  exact L.symm.contDiff.contDiffAt.comp _ h

theorem realMap_deriv (h : ContDiffAt ℝ ∞ (uncurry G) (t, x)) :
    fderiv ℝ (realMap G) (t, x) north = Complex.equivRealProdCLM (deriv (G t) x) := by
  rw [realMap, fderiv_comp _ Complex.equivRealProdCLM.differentiableAt
    (h.differentiableAt (by simp)), ContinuousLinearEquiv.fderiv,
    ContinuousLinearMap.comp_apply]
  exact congrArg Complex.equivRealProdCLM (deriv_slice h).symm

theorem realMap_cross (hx : ContDiffAt ℝ ∞ (uncurry G) (t, x))
    (hy : ContDiffAt ℝ ∞ (uncurry G) (t, y)) :
    Crossing (realMap G) (t, x) (t, y) ↔ Spans (G t) x y := by
  let L := Complex.equivRealProdCLM
  unfold Crossing
  rw [realMap_deriv hx, realMap_deriv hy]
  constructor
  · intro h z
    obtain ⟨a, b, he⟩ := h (L z)
    refine ⟨-a, b, L.injective ?_⟩
    rw [map_add, map_smul, map_smul, neg_smul, add_comm, ← sub_eq_add_neg]
    exact he
  intro h z
  obtain ⟨a, b, he⟩ := h (L.symm z)
  refine ⟨-a, b, ?_⟩
  rw [neg_smul, sub_neg_eq_add, add_comm, ← map_smul, ← map_smul, ← map_add, he]
  exact L.apply_symm_apply _

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Combining the local branch conditions -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {f : ℝ → ℂ} {s : ℝ} {R : ℝ} {e x y : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ}
local notation "north" => ((0, 1) : V)

theorem realMap_branch (h : ContDiffAt ℝ ∞ (uncurry G) (t, x)) :
    fderiv ℝ (realMap G) (t, x) north = 0 ↔ deriv (G t) x = 0 := by
  rw [realMap_deriv h]
  exact map_eq_zero_iff _ Complex.equivRealProdCLM.injective

theorem realMap_same :
    realMap G (t, x) = realMap G (s, y) ↔ G t x = G s y :=
  Complex.equivRealProdCLM.injective.eq_iff

theorem bands_of_kink (h : Kink (realMap G) (square R)) (ht : t ∈ Icc (-R) R) :
    Band G t R := by
  have hm {x : ℝ} (hx : x ∈ Icc (-R) R) : (t, x) ∈ square R := square_iff.mpr ⟨ht, hx⟩
  have hs (x : ℝ) (hx : x ∈ Icc (-R) R) := realMap_smooth.mp (h.smooth _ (hm hx))
  have he (x : ℝ) (hx : x ∈ Icc (-R) R) (y : ℝ) (hy : y ∈ Icc (-R) R) :
      G t x = G t y ↔ paired t x y := by
    simpa only [realMap_same, related_iff, Prod.fst, eq_self, true_and, and_true] using
      h.same _ (hm hx) _ (hm hy)
  refine ⟨hs, ⟨fun x hx => (hs _ hx).comp (f := fun y => (t, y)) x (by fun_prop),
    ?_, he, ?_⟩⟩
  · intro y hy
    rw [← realMap_branch (hs _ hy), h.branch _ (hm hy)]
    exact ⟨fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, fun e => Prod.ext e.1 e.2⟩
  intro x hx y hy hn e
  exact (realMap_cross (hs _ hx) (hs _ hy)).mp
    (h.cross _ (hm hx) _ (hm hy) (fun h => hn (congrArg Prod.snd h))
      (related_iff.mpr ⟨rfl, (he _ hx _ hy).mp e⟩))

theorem kink_of_bands (h : ∀ t ∈ Icc (-R) R, Band G t R) : Kink (realMap G) (square R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨t, x⟩ hz
    obtain ⟨ht, hx⟩ := square_iff.mp hz
    exact realMap_smooth.mpr ((h _ ht).smooth _ hx)
  · rintro ⟨t, x⟩ hz
    obtain ⟨ht, hx⟩ := square_iff.mp hz
    rw [realMap_branch ((h _ ht).smooth _ hx), (h _ ht).level.branch _ hx]
    exact ⟨fun e => Prod.ext e.1 e.2, fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
  · rintro ⟨t, x⟩ hz ⟨s, y⟩ hw
    obtain ⟨ht, hx⟩ := square_iff.mp hz
    obtain ⟨_, hy⟩ := square_iff.mp hw
    rw [realMap_same, related_iff]
    change G t x = G s y ∧ t = s ↔ _
    by_cases e : t = s
    · subst s
      simp only [(h t ht).level.same _ hx _ hy, eq_self, and_true, true_and]
    simp [e]
  rintro ⟨t, x⟩ hz ⟨s, y⟩ hw hn hr
  obtain ⟨rfl, hp⟩ := related_iff.mp hr
  obtain ⟨ht, hx⟩ := square_iff.mp hz
  obtain ⟨_, hy⟩ := square_iff.mp hw
  exact (realMap_cross ((h _ ht).smooth _ hx) ((h _ ht).smooth _ hy)).mpr
    ((h _ ht).level.cross _ hx _ hy (fun e => hn (Prod.ext rfl e))
      (((h _ ht).level.same _ hx _ hy).mpr hp))

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Transferring level data across equal germs -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {g h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {k : ℝ → ℝ}
variable {R : ℝ} {d : ℝ} {e x y : ℝ}
local notation "V" => FlagSourcePlane
variable {P : ℝ → ℝ} {G : ℝ → ℝ → ℂ} {H : ℝ → ℝ → ℂ} {z : V}

theorem restrict_depth {P : ℝ → ℝ → Prop}
    (h : ∀ᶠ z : V in 𝓝 (t, x), P z.1 z.2) : ∀ᶠ y in 𝓝 x, P t y :=
  ((show Continuous (fun y => (t, y)) by fun_prop).tendsto x).eventually h

theorem Level.congr (q : Level f t R) (he : ∀ x ∈ Icc (-R) R, h =ᶠ[𝓝 x] f) :
    Level h t R := by
  refine ⟨fun _ hx => (q.smooth _ hx).congr_of_eventuallyEq (he _ hx), ?_, ?_, ?_⟩
  · intro x hx
    rw [(he _ hx).deriv_eq, q.branch _ hx]
  · intro x hx y hy
    rw [(he _ hx).eq_of_nhds, (he _ hy).eq_of_nhds, q.same _ hx _ hy]
  intro x hx y hy hn e
  rw [(he _ hx).eq_of_nhds, (he _ hy).eq_of_nhds] at e
  exact (q.cross _ hx _ hy hn e).congr (he _ hx) (he _ hy)

theorem Band.congr (q : Band G t R)
    (he : ∀ x ∈ Icc (-R) R, uncurry H =ᶠ[𝓝 (t, x)] uncurry G) : Band H t R :=
  ⟨fun _ hx => (q.smooth _ hx).congr_of_eventuallyEq (he _ hx), q.level.congr
    (fun _ hx => restrict_depth (P := fun t y => H t y = G t y) (he _ hx))⟩

theorem Level.continuous (q : Level f t R) : ContinuousOn f (Icc (-R) R) :=
  fun _ ht => (q.smooth _ ht).continuousAt.continuousWithinAt

theorem Level.zero_inj (q : Level f 0 R) : InjOn f (Icc (-R) R) := by
  intro x hx y hy e
  rcases (q.same _ hx _ hy).mp e with h | ⟨h, rfl⟩
  · exact h
  rw [eq_zero_of_pow_eq_zero h, neg_zero]

theorem ImmersedArc.negative (w : ImmersedArc f R) (hi : InjOn f (Icc (-R) R)) (ht : t < 0) :
    Level f t R := by
  refine ⟨w.smooth, fun _ hx => iff_of_false (w.regular _ hx) (fun h => ht.ne h.1),
    ?_, fun _ hx _ hy hn he => (hn (hi hx hy he)).elim⟩
  exact fun _ hx _ hy => (hi.eq_iff hx hy).trans (paired_neg ht).symm

theorem Level.zero_arc (q : Level f 0 R) (hr : 0 < R) :
    Arc.Simple (Complex.equivRealProdCLM ∘ f) R := by
  let L := Complex.equivRealProdCLM
  refine ⟨hr, fun _ hx => L.contDiff.contDiffAt.comp _ (q.smooth _ hx),
    fun _ hx _ hy e => q.zero_inj hx hy (L.injective e), ?_⟩
  intro t ht hn
  have hd := L.hasFDerivAt.comp_hasDerivAt t
    ((q.smooth _ ht).differentiableAt (by simp)).hasDerivAt
  rw [hd.deriv]
  exact fun e => hn (((q.branch t ht).mp (L.injective (e.trans (map_zero L).symm))).2)

theorem Level.closingArc (q : Level f 0 R) (hr : 0 < R) (hε : 0 < ε)
    (hU : U ∈ 𝓝 (f 0)) :
    ∃ a ∈ Ioo (-ε) 0, ∃ b ∈ Ioo 0 ε, ∃ g, ClosingArc f g a b R ∧ MapsTo g (Icc (-1) 1) U := by
  obtain ⟨u, k, d, hk, he⟩ := sector_of_simple (q.zero_arc hr)
  have he' : ∀ᶠ t : ℝ in 𝓝 0, u t = f (k t) := by
    filter_upwards [he] with t ht
    exact ht.trans (Complex.equivRealProdCLM.symm_apply_apply _)
  exact hk.closingArc d he' q.continuous q.zero_inj hr hε hU

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Level conditions along the two regular deformations -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {g h : ℝ → ℂ} {p : ℂ} {f : ℝ → ℂ} {s r : ℝ} {l R : ℝ} {e x y : ℝ}
variable {G : ℝ → ℝ → ℂ}

theorem Shift.immersed (w : Shift f h a b R p ε G) (s : ℝ) : ImmersedArc (G s) R :=
  ⟨fun x hx => (w.smooth s _ hx).comp (f := fun y => (s, y)) x (by fun_prop), w.regular s⟩

theorem Shift.negative (w : Shift f h a b R p ε G) (q : Level f t R) (ht : t < 0)
    (s : ℝ) : Level (G s) t R :=
  (w.immersed s).negative (fun _ hx _ hy e => q.simple ht hx hy ((w.same s _ hx _ hy).mp e)) ht

theorem Shift.positive (w : Shift f h (-e) e R p ε G) (q : Crossed f e R)
    (s : ℝ) : Level (G s) (e ^ 2) R := by
  have h₁ : G s =ᶠ[𝓝 (-e)] f := (w.outer _ (by simp)).mono fun _ h => h s
  have h₂ : G s =ᶠ[𝓝 e] f := (w.outer _ (by simp)).mono fun _ h => h s
  have hh : Crossed (G s) e R := ⟨w.immersed s, q.pos, q.lt,
    h₁.eq_of_nhds.trans (q.meet.trans h₂.eq_of_nhds.symm),
    fun _ hx _ hy e => q.only _ hx _ hy ((w.same s _ hx _ hy).mp e), q.span.congr h₁ h₂⟩
  exact hh.level

theorem ClosingArc.excludes (q : ClosingArc f g a b R) (hy : y ∈ Ioo a b) :
    f y ∉ g '' Icc (-1) 1 := by
  obtain ⟨_, _, _, _, h⟩ := q.cuts
  intro e
  rcases (h _ (Ioo_subset_Icc_self (q.subset (Ioo_subset_Icc_self hy)))).mp e with e | e
  · exact hy.1.not_ge e.2
  exact hy.2.not_ge e.1

theorem ClosingArc.transfer (q : ClosingArc f g a b R) (ha : f =ᶠ[𝓝 a] h) (hb : f =ᶠ[𝓝 b] h)
    (he : ∀ y ∈ Icc (-R) R, h y = f y ∨ h y ∉ g '' Icc (-1) 1 ∧ y ∈ Ioo a b) :
    ClosingArc h g a b R := by
  have h₁ := (show Continuous (fun t : ℝ => b + (t + 1)) by fun_prop).tendsto' (-1) b
    (by ring)
  have h₂ := (show Continuous (fun t : ℝ => a + (t - 1)) by fun_prop).tendsto' 1 a
    (by ring)
  obtain ⟨l, hl, r, hr, hd⟩ := q.cuts
  refine ⟨q.back, (q.start.and (h₁.eventually hb)).mono fun _ h => h.1.trans h.2,
    (q.finish.and (h₂.eventually ha)).mono fun _ h => h.1.trans h.2,
    l, hl, r, hr, fun y hy => ?_⟩
  rcases he y hy with e | e
  · rw [e, hd _ hy]
  exact iff_of_false e.1 (fun h => q.excludes e.2 ((hd _ hy).mpr h))

theorem ClosingArc.avoiding (q : ClosingArc f g a b R)
    (hy : y ∈ Ioo a b) : (g '' Icc (-1) 1)ᶜ ∈ 𝓝 (f y) :=
  q.back.compact.isClosed.isOpen_compl.mem_nhds (q.excludes hy)

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
