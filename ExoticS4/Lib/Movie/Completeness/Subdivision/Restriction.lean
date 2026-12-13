module

public import ExoticS4.Lib.Movie.Completeness.Subdivision.AffineTime
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Infinite

/-! # Restriction of generic families and finite subdivision (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Time coordinates on double curves and triple tracks -/

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A B : FlagFamily M}
  (c : AffineTime A B)

theorem time_offset (s t : ℝ) : c.time (s + c.symm.slope * t) = c.time s + t := by
  rw [c.add, show c.symm.slope = c.slope⁻¹ from rfl, mul_inv_cancel_left₀ c.pos.ne']

variable {q : A.multiple 2}

/-- Change both the parameter and the elapsed time coordinate along the double locus
(F l.587–601). -/
def double (d : FlagDoubleTimeChart A q) : FlagDoubleTimeChart B (c.multipleMap 2 q) where
  chart := c.chart c.multiple_iff d.chart (c.symm.tangent ℝ)
  time_eq := by
    have ht : Tendsto (c.symm.tangent ℝ) (𝓝 0) (𝓝 0) :=
      (c.symm.tangent ℝ).continuous.tendsto' _ _ (map_zero _)
    filter_upwards [ht.eventually d.time_eq] with z hz
    exact (congrArg c.time hz).trans (c.time_offset _ _)

theorem double_height (d : FlagDoubleTimeChart A q) :
    (c.double d).chart.height B 0 =
    fun z => d.chart.height A 0 (c.symm.slope * z.1, z.2) :=
  c.chart_height c.multiple_iff d.chart (c.symm.tangent ℝ) 0

theorem fibre_height (d : FlagDoubleTimeChart A q) :
    (fun r => (c.double d).chart.height B 0 (0, r)) = fun r => d.chart.height A 0 (0, r) := by
  simp only [c.double_height, mul_zero]

theorem double_morse (d : FlagDoubleTimeChart A q)
    (h : FlagConfiguration.IsMorseDoubleHeight (d.chart.height A 0)) :
    FlagConfiguration.IsMorseDoubleHeight ((c.double d).chart.height B 0) := by
  rwa [FlagConfiguration.IsMorseDoubleHeight, c.fibre_height]

theorem regularDouble (h : FlagConfiguration.regularDouble q) :
    FlagConfiguration.regularDouble (c.multipleMap 2 q) := by
  obtain ⟨hne, d, hd⟩ := h
  refine ⟨fun i => ⟨?_, ?_⟩, c.double d, c.double_morse d hd⟩
  · exact mt (c.branch _ _).mp (hne i).1
  · exact mt (c.critical _ _).mp (hne i).2

theorem cusp (d : FlagDoubleTimeChart A q) (h : IsDoubleHeightCusp (d.chart.height A 0)) :
    IsDoubleHeightCusp ((c.double d).chart.height B 0) := by
  unfold IsDoubleHeightCusp
  rw [c.fibre_height]
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [c.double_height]
  have eqn := deriv_comp_mul_left c.symm.slope
    (fun t => deriv (fun r => d.chart.height A 0 (t, r)) 0) 0
  simpa only [mul_zero, smul_eq_mul] using eqn.trans_ne
    (mul_ne_zero c.symm.pos.ne' (by simpa only [mul_zero] using h.2.2.2))

theorem mixedPassage {s : ℝ} {p p' : M}
    (h : FlagConfiguration.ordinaryMixedPassage (A := A) s p p') :
    FlagConfiguration.ordinaryMixedPassage (A := B) (c.time s) p p' := by
  obtain ⟨hh, hb, ⟨b, hm, ht⟩, d, hd, hs, D, he⟩ := h
  refine ⟨⟨mt (c.critical _ _).mp hh.1, mt (c.critical _ _).mp hh.2⟩,
    (c.transverse _ _).mpr hb, ⟨c.branchChart b, c.transverseSheet b hm,
      (c.ordinary _).mpr ht⟩, c.multipleMap _ d, ?_, c.fixedMultiple hs,
        c.double D, c.double_morse D he⟩
  exact congrArg (c.ambient 2) hd

theorem contains {t : A.multiple 3} (h : FlagConfiguration.containsDoubleExtremum t) :
    FlagConfiguration.containsDoubleExtremum (c.multipleMap 3 t) := by
  obtain ⟨d, hd, hs, hr⟩ := h
  exact ⟨c.multipleMap 2 d, congrArg c.time hd, hs, c.regularDouble hr⟩

theorem mm6 {t : A.multiple 3} (h : FlagConfiguration.mm6Passage t) :
    FlagConfiguration.mm6Passage (c.multipleMap 3 t) := by
  obtain ⟨hfix, hne, pick, D, T, r, h0, hr, hg, hd, hc, ht⟩ := h
  refine ⟨c.fixedMultiple hfix, fun i => ⟨mt (c.branch _ _).mp (hne i).1,
    mt (c.critical _ _).mp (hne i).2⟩,
    pick, c.double D, c.chart c.multiple_iff T c.symm.linear, r ∘ c.symm.linear,
    by rw [comp_apply, map_zero, h0], ?_, ?_, c.double_morse D hd, ?_,
    fun i hi => c.transversePair (ht i hi)⟩
  · exact ContDiffAt.comp _ (by rwa [map_zero]) c.symm.linear.contDiff.contDiffAt
  · have hu : Tendsto c.symm.linear (𝓝 0) (𝓝 0) :=
      c.symm.linear.continuous.tendsto' _ _ (map_zero _)
    filter_upwards [hu.eventually hg] with u hu
    exact ⟨(congrArg c.time hu.1).trans (c.time_offset _ _), hu.2⟩
  · unfold FlagConfiguration.CrossesDoubleExtremum at *
    have e := deriv_comp_mul_left c.symm.slope
      (fun u => deriv (fun x => D.chart.height A 0 (u, x)) (r u)) 0
    rw [mul_zero, smul_eq_mul] at e
    erw [c.double_height D]
    exact e.trans_ne (mul_ne_zero c.symm.pos.ne' hc)

end ExoticS4.Movie.FlagFamily.AffineTime

/-! ## Ordinary events, distant interchanges and confluences -/

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A B : FlagFamily M}
  (c : AffineTime A B)

/-- The configuration with the original height and sources at the new time
(F l.587–601). -/
def config (a : FlagConfiguration A) : FlagConfiguration B where
  parameter := c.time a.parameter
  height := a.height
  sources := a.sources
  support_nonempty := a.support_nonempty
  in_core := by rw [c.core]; exact a.in_core
  height_eq p h := by rw [c.height]; exact a.height_eq p h

theorem ordinaryConfig {a : FlagConfiguration A} (h : a.IsOrdinary) :
    (c.config a).IsOrdinary := by
  rcases h with ⟨p, hp, hs⟩ | ⟨q, hq, hl, hd⟩ | ⟨q, hq, hl, hu, d, ht⟩
  · exact .inl ⟨p, hp, c.single hs⟩
  · exact .inr (.inl ⟨c.multipleMap _ q, congrArg c.time hq, hl, c.regularDouble hd⟩)
  · refine .inr (.inr ⟨c.multipleMap _ q, congrArg c.time hq, hl,
      fun i => ⟨mt (c.branch _ _).mp (hu i).1, mt (c.critical _ _).mp (hu i).2⟩,
      c.stratum d, ?_⟩)
    rw [c.stratum_time, c.deriv_comp]
    exact mul_ne_zero c.pos.ne' ht

theorem exchange {a : FlagConfiguration A} (h : a.IsExceptional .distantExchange) :
    (c.config a).IsExceptional .distantExchange := by
  obtain ⟨u, v, ho, hd, he, hp, hu, hv, hn⟩ := h
  let lift (w : ℝ → FlagConfiguration A) (s : ℝ) := c.config (w (c.time.symm s))
  have hl (w : ℝ → FlagConfiguration A) :
      lift w (c.time a.parameter) = c.config (w a.parameter) := by
    simp only [lift, Equiv.symm_apply_apply]
  have ht : Tendsto c.time.symm (𝓝 (c.time a.parameter)) (𝓝 a.parameter) :=
    c.symm.smooth.continuous.tendsto' _ _ (Equiv.symm_apply_apply _ _)
  have diff (w : ℝ → FlagConfiguration A)
      (hw : DifferentiableAt ℝ (fun t => (w t).height) a.parameter) :
      HasDerivAt (fun s => (lift w s).height)
        (deriv (fun t => (w t).height) a.parameter * c.symm.slope) (c.time a.parameter) :=
    hw.hasDerivAt.comp_of_eq _ (c.symm.hasDerivAt _) (Equiv.symm_apply_apply _ _).symm
  have d₁ := diff u hu
  have d₂ := diff v hv
  refine ⟨lift u, lift v, ?_, ?_, ?_, ?_, d₁.differentiableAt, d₂.differentiableAt, ?_⟩
  · filter_upwards [ht.eventually ho] with t h
    exact ⟨(congrArg c.time h.1).trans (c.time.apply_symm_apply _),
      (congrArg c.time h.2.1).trans (c.time.apply_symm_apply _), c.ordinaryConfig h.2.2.1,
      c.ordinaryConfig h.2.2.2⟩
  · simp only [config, hl]; exact hd
  · simp only [config, hl]; exact he
  · simp only [config, hl, c.projection]; exact hp
  · exact (d₁.deriv.trans_ne (mt (mul_right_cancel₀ c.symm.pos.ne') hn)).trans_eq d₂.deriv.symm

theorem branchConfluence {a : FlagConfiguration A} {P : ℝ → Prop}
    (scale : ∀ r > 0, ∀ x, P x → P (r * x)) (h : a.branchConfluence P) :
    (c.config a).branchConfluence P := by
  obtain ⟨p, hp, hb, hh, hr, b, hf, hs⟩ := h
  refine ⟨p, hp, (c.branch _ _).mpr hb, mt (c.critical _ _).mp hh,
    c.familyBranch hr, c.branchChart b, (c.fold _).mpr hf, ?_⟩
  simp only [branchChart, c.reduced_time, deriv_const_mul_field]
  convert scale _ (mul_pos c.pos c.pos) _ hs using 1
  ring

theorem definite {f : FlagSourcePlane → ℝ} (h : FlagDefinite f 0) :
    FlagDefinite (fun t => c.time (f t)) 0 := by
  simp only [FlagDefinite, c.hessian]
  exact h.imp (fun h v hv => mul_pos c.pos (h v hv))
    fun h v hv => mul_neg_of_pos_of_neg c.pos (h v hv)

theorem indefinite {f : FlagSourcePlane → ℝ} (h : FlagIndefinite f 0) :
    FlagIndefinite (fun t => c.time (f t)) 0 := by
  obtain ⟨⟨v, hv⟩, w, hw⟩ := h
  exact ⟨⟨v, (c.hessian f 0 v).trans_lt (mul_neg_of_pos_of_neg c.pos hv)⟩,
    ⟨w, (mul_pos c.pos hw).trans_eq (c.hessian f 0 w).symm⟩⟩

theorem doubleConfluence {a : FlagConfiguration A} {P : (FlagSourcePlane → ℝ) → Prop}
    (scale : ∀ f, P f → P (fun t => c.time (f t))) (h : a.doubleConfluence P) :
    (c.config a).doubleConfluence P := by
  obtain ⟨q, hq, hl, hr, hu, d, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨c.multipleMap _ q, congrArg c.time hq, hl, c.regularMultiple hr,
    fun i => ⟨mt (c.branch _ _).mp (hu i).1, mt (c.critical _ _).mp (hu i).2⟩,
    c.stratum d, ?_, ?_, scale _ h₃, ?_⟩
  · rw [c.stratum_time, c.fderiv_comp, h₁, smul_zero]
  · rwa [c.stratum_height]
  · rw [c.stratum_height, c.stratum_time]
    intro v hv h
    rw [c.hessian]
    exact mul_ne_zero c.pos.ne' (h₄ v hv h)

theorem mixedMorse {a : FlagConfiguration A} {j : Bool}
    {P : (FlagSourcePlane → ℝ) → FlagSourcePlane → Prop} (h : a.mixedMorse j P) :
    (c.config a).mixedMorse j P := by
  obtain ⟨p, hp, hm, h⟩ := h
  refine ⟨p, (c.critical _ _).mpr hp, ?_, ?_⟩
  · simpa only [config, c.heightInChart] using hm
  cases j
  · obtain ⟨q, he, hn, hq, h₁, h₂, h₃, h₄⟩ := h
    exact ⟨q, he, hn, by simpa only [config, c.projection] using hq,
      mt (c.branch _ _).mp h₁, mt (c.branch _ _).mp h₂, mt (c.critical _ _).mp h₃,
      c.morseSheet h₄⟩
  · obtain ⟨he, hb, hm⟩ := h
    exact ⟨he, (c.branch _ _).mpr hb, c.morseBranch hm⟩

end ExoticS4.Movie.FlagFamily.AffineTime

/-! ## Exceptional configurations in a subinterval -/

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A B : FlagFamily M}
  (c : AffineTime A B)

theorem second (f : ℝ → ℝ) :
    iteratedDeriv 2 (fun t => c.time (f t)) 0 = c.slope * iteratedDeriv 2 f 0 := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, funext (c.deriv_comp f),
    deriv_const_mul_field]

/-- An exceptional configuration has the same kind after an increasing affine
change of the parameter (F l.599–601, Carter–Rieger–Saito, Theorem 3.3.3). -/
theorem exceptional {a : FlagConfiguration A} {k : ExceptionalKind}
    (h : a.IsExceptional k) : (c.config a).IsExceptional k := by
  cases k
  · exact c.branchConfluence (P := (0 < ·)) (fun _ hr _ hx => mul_pos hr hx) h
  · exact c.branchConfluence (P := (· < 0)) (fun _ hr _ hx => mul_neg_of_pos_of_neg hr hx) h
  · exact c.doubleConfluence (P := fun f => FlagDefinite f 0) (fun _ => c.definite) h
  · exact c.doubleConfluence (P := fun f => FlagIndefinite f 0) (fun _ => c.indefinite) h
  · obtain ⟨q, he, hl, hr, ht, d, h₁, h₂, h₃⟩ := h
    refine ⟨c.multipleMap 3 q, congrArg c.time he, hl, c.regularMultiple hr,
      fun i => c.transversePair (ht i), c.stratum d, ?_, ?_, ?_⟩
    · rw [c.stratum_time, c.deriv_comp, h₁, mul_zero]
    · rw [c.stratum_time, c.second]
      exact mul_ne_zero c.pos.ne' h₂
    · rwa [c.stratum_height]
  · obtain ⟨q, he, hl, hm⟩ := h
    exact ⟨c.multipleMap 3 q, congrArg c.time he, hl, c.mm6 hm⟩
  · obtain ⟨⟨p, he, hb, hh, b, hh'⟩, ht⟩ := h
    exact ⟨⟨p, he, (c.branch _ _).mpr hb, mt (c.critical _ _).mp hh,
      c.branchChart b, (c.horizontal _).mpr hh'⟩, fun i hi => (c.transverse _ _).mpr (ht i hi)⟩
  · obtain ⟨p, q, he, hn, hp, hb, hq, h⟩ := h
    exact ⟨p, q, he, hn, by simpa only [config, c.projection] using hp,
      (c.branch _ _).mpr hb, mt (c.branch _ _).mp hq, c.mixedPassage h⟩
  · obtain ⟨q, he, hl, hu, d, hh⟩ := h
    exact ⟨c.multipleMap 2 q, congrArg c.time he, hl,
      fun i => ⟨mt (c.branch _ _).mp (hu i).1, mt (c.critical _ _).mp (hu i).2⟩,
      c.double d, c.cusp d hh⟩
  · obtain ⟨q, he, hl, hr⟩ := h
    exact ⟨c.multipleMap 4 q, congrArg c.time he, hl, c.regularMultiple hr⟩
  · obtain ⟨p, he, hh, hn⟩ := h
    exact ⟨p, he, c.birthDeath hh, mt (c.branch _ _).mp hn⟩
  · exact c.mixedMorse (j := true) (P := FlagDefinite) h
  · exact c.mixedMorse (j := true) (P := FlagIndefinite) h
  · exact c.mixedMorse (j := false) (P := FlagDefinite) h
  · exact c.mixedMorse (j := false) (P := FlagIndefinite) h
  · exact c.exchange h

/-- Include the events on the open subinterval into the full exceptional set
(F l.599–601). -/
def events (hi : MapsTo c.time (Ioo 0 1) (Ioo 0 1)) : ExceptionalPoint A ↪ ExceptionalPoint B where
  toFun a := ⟨c.config a.toFlagConfiguration, hi a.active, a.kind, c.exceptional a.incidence⟩
  inj' := by
    rintro ⟨⟨t, h, u, hu, ha, he⟩, ht, j, hj⟩ ⟨⟨s, l, v, hv, hb, hf⟩, hs, k, hk⟩
    simp only [ExceptionalPoint.mk.injEq, config, FlagConfiguration.mk.injEq,
      Equiv.apply_eq_iff_eq]
    exact id

theorem nonexceptional {s : ℝ}
    (h : A.IsNonexceptional s) (hi : c.time s ∈ Ioo 0 1 → s ∈ Ioo 0 1) :
    B.IsNonexceptional (c.time s) := by
  intro q hq
  have hm := hi (hq ▸ q.active)
  have ht : c.symm.time q.parameter = s := hq ▸ c.time.symm_apply_apply s
  exact h ⟨c.symm.config q.toFlagConfiguration,
    show c.symm.time q.parameter ∈ Ioo 0 1 from ht.symm ▸ hm, q.kind,
    c.symm.exceptional q.incidence⟩ ht

end ExoticS4.Movie.FlagFamily.AffineTime

/-! ## Regular slices in a rescaled interval -/

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A B : FlagFamily M}
  (c : AffineTime A B)
variable {s : ℝ} {k : ℕ}

include c in
theorem core_mem {p : M} : p ∈ B.core ↔ p ∈ A.core := by rw [c.core]

theorem time_symm (s : ℝ) : c.symm.time (c.time s) = s := c.time.symm_apply_apply s

theorem multiple_symm (q : A.multiple k) :
    c.symm.multipleMap k (c.multipleMap _ q) = q :=
  Subtype.ext (Prod.ext (c.time_symm _) rfl)

/-- Ordinary slices remain ordinary, including their height critical points, the
actual immersed incidence charts and the strict separation of event heights
(F l.587–601). -/
theorem regular (h : RegularFlagSlice A s) : RegularFlagSlice B (c.time s) where
  single p hp he := c.single <| h.single p ((c.core_mem).mp hp)
    (he.imp (c.branch _ _).mp (c.critical _ _).mp)
  isolated_height_critical p hp he := by
    simp only [c.critical]
    exact h.isolated_height_critical p (c.core_mem.mp hp) ((c.critical _ _).mp he)
  double q hq hu := by
    obtain ⟨x, rfl⟩ := (c.multipleMap _).surjective q
    obtain ⟨hn, d, hd⟩ := h.double x (c.time.injective hq) (fun i => c.core_mem.mp (hu i))
    refine ⟨fun i => ⟨mt (c.branch _ _).mp (hn i).1, mt (c.critical _ _).mp (hn i).2⟩,
      c.double d, ?_⟩
    rwa [c.fibre_height]
  triple q hq hu := by
    obtain ⟨x, rfl⟩ := (c.multipleMap _).surjective q
    obtain ⟨hn, d, hd⟩ := h.triple x (c.time.injective hq) (fun i => c.core_mem.mp (hu i))
    refine ⟨fun i => ⟨mt (c.branch _ _).mp (hn i).1, mt (c.critical _ _).mp (hn i).2⟩,
      c.stratum d, ?_⟩
    rw [c.stratum_time, c.deriv_comp]
    exact mul_ne_zero c.pos.ne' hd
  regular_multiple_at_time k hk h₂ q hq hu := by
    obtain ⟨x, rfl⟩ := (c.multipleMap _).surjective q
    exact c.fixedMultiple (h.regular_multiple_at_time _ hk h₂ x
      (c.time.injective hq) (fun i => c.core_mem.mp (hu i)))
  no_quadruple q hq hu := by
    obtain ⟨x, rfl⟩ := (c.multipleMap _).surjective q
    exact h.no_quadruple x (c.time.injective hq) (fun i => c.core_mem.mp (hu i))
  distinct_heights u v hu hv ou ov e :=
    h.distinct_heights (c.symm.config u) (c.symm.config v)
      ((congrArg c.symm.time hu).trans (c.time_symm _))
      ((congrArg c.symm.time hv).trans (c.time_symm _))
      (c.symm.ordinaryConfig ou) (c.symm.ordinaryConfig ov) e

theorem restrict_regular (h : FlagGeneric B)
    (hi : MapsTo c.time (Icc 0 1) (Icc 0 1)) (h₀ : B.IsNonexceptional (c.time 0))
    (h₁ : B.IsNonexceptional (c.time 1)) (hs : s ∈ Icc (0 : ℝ) 1)
    (hn : A.IsNonexceptional s) : RegularFlagSlice A s := by
  have h' : B.IsNonexceptional (c.time s) := by
    rcases hs.1.eq_or_lt with he | hl
    · rwa [← he]
    rcases hs.2.eq_or_lt with he | hr
    · rwa [he]
    exact c.nonexceptional hn (fun _ => ⟨hl, hr⟩)
  have e := c.symm.regular (h.ordinary_slice _ (hi hs) h')
  rwa [c.time_symm] at e

theorem charts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : A.multiple k}
    (h : Nonempty (FlagStratumChart (B.multiple k) (c.multipleMap k q) E)) :
    Nonempty (FlagStratumChart (A.multiple k) q E) := by
  have he := h.map (fun d => c.symm.stratum d)
  rwa [c.multiple_symm] at he

theorem backwardBranch {p : M} (h : Nonempty (FlagBranchChart B (c.time s) p)) :
    Nonempty (FlagBranchChart A s p) := by
  have he := h.map (fun b => c.symm.branchChart b)
  rwa [c.time_symm] at he

end ExoticS4.Movie.FlagFamily.AffineTime

/-! ## Genericity on a subinterval with regular endpoints -/

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A B : FlagFamily M}
  (c : AffineTime A B)
variable {s : ℝ} {k : ℕ}

theorem backPair {x : Fin 2 → M} (h : B.IsTransverseStillPair (c.time s) x) :
    A.IsTransverseStillPair s x := by
  have e := c.symm.transversePair h
  rwa [c.time_symm] at e

theorem backTriple {x : Fin 3 → M} (h : B.IsRegularTripleAtTime (c.time s) x) :
    A.IsRegularTripleAtTime s x := by
  have e := c.symm.fixedMultiple h
  rwa [c.time_symm] at e

include c in
theorem core_sources {x : Fin k → M} (h : ∀ i, x i ∈ A.core) : ∀ i, x i ∈ B.core :=
  fun i => c.core_mem.mpr (h i)

/-- Restricting to an interval whose endpoints contain no exceptional configurations
preserves the entire list of genericity tests (F l.587–601, CRS Theorem 3.3.3). -/
theorem restrict_generic (h : FlagGeneric B)
    (hi : MapsTo c.time (Icc 0 1) (Icc 0 1)) (ho : MapsTo c.time (Ioo 0 1) (Ioo 0 1))
    (h₀ : B.IsNonexceptional (c.time 0)) (h₁ : B.IsNonexceptional (c.time 1)) :
    FlagGeneric A where
  ordinary_slice _ := c.restrict_regular h hi h₀ h₁
  branch_charts t ht p hp hb := c.backwardBranch <|
    h.branch_charts _ (hi ht) _ (c.core_mem.mpr hp) ((c.branch _ _).mpr hb)
  double_charts q hq hu :=
    c.charts (h.double_charts (c.multipleMap _ q) (hi hq) (c.core_sources hu))
  triple_charts q hq hu :=
    c.charts (h.triple_charts (c.multipleMap _ q) (hi hq) (c.core_sources hu))
  regular_multiple k h₁ h₃ q hq hu := by
    have e := c.symm.regularMultiple
      (h.regular_multiple k h₁ h₃ (c.multipleMap _ q) (hi hq) (c.core_sources hu))
    rwa [c.multiple_symm] at e
  quadruple_triple_regular q hq hu i := c.backTriple <|
    h.quadruple_triple_regular (c.multipleMap _ q) (hi hq) (c.core_sources hu) i
  quadruple_still_transverse q hq hu i := c.backPair <|
    h.quadruple_still_transverse (c.multipleMap _ q) (hi hq) (c.core_sources hu) i
  no_quintuple q hq hu := h.no_quintuple (c.multipleMap _ q) (hi hq) (c.core_sources hu)
  branch_nondegenerate t ht p hp b := by
    have e := h.branch_nondegenerate _ (hi ht) _ (c.core_mem.mpr hp) (c.branchChart b)
    exact e.imp (c.ordinary _).mp ((Or.imp (c.fold _).mp (c.horizontal _).mp))
  branch_through_sheet_nondegenerate t ht p hp q hq hn hb hb' he := by
    have e := c.symm.mixedPassage (h.branch_through_sheet_nondegenerate _ (hi ht) p
      (c.core_mem.mpr hp) q (c.core_mem.mpr hq) hn ((c.branch _ _).mpr hb)
      (mt (c.branch _ _).mp hb') (by rwa [c.projection]))
    rwa [c.time_symm] at e
  mm6_passage q hq hu hc := by
    have e := c.symm.mm6 (h.mm6_passage (c.multipleMap _ q) (hi hq) (c.core_sources hu)
      (c.contains hc))
    rwa [c.multiple_symm] at e
  branch_fold_rank t ht p hp b hf := by
    have e := c.symm.familyBranch (h.branch_fold_rank _ (hi ht) _ (c.core_mem.mpr hp)
      (c.branchChart b) ((c.fold _).mpr hf))
    rwa [c.time_symm] at e
  triple_fold_pairs q hq hu d hd i :=
    c.backPair (h.triple_fold_pairs (c.multipleMap _ q) (hi hq) (c.core_sources hu)
      (c.stratum d) (by rw [c.stratum_time, c.deriv_comp, hd, mul_zero]) i)
  birth_death_immersed t ht p hp hbd := mt (c.branch _ _).mpr <|
    h.birth_death_immersed _ (hi ht) _ (c.core_mem.mpr hp) (c.birthDeath hbd)
  morse_branch_regular t ht p hp hc hb := by
    have e := c.symm.morseBranch (h.morse_branch_regular _ (hi ht) _ (c.core_mem.mpr hp)
      ((c.critical _ _).mpr hc) ((c.branch _ _).mpr hb))
    rwa [c.time_symm] at e
  horizontal_branch_regular t ht p hp hn b hh := (c.transverse _ _).mp <|
    h.horizontal_branch_regular _ (hi ht) _ (c.core_mem.mpr hp) (mt (c.critical _ _).mp hn)
      (c.branchChart b) ((c.horizontal _).mpr hh)
  morse_sheet_regular q hq hu hc := by
    have hx : B.MorseSheetRegular (c.time q.val.1) q.val.2 :=
      h.morse_sheet_regular (c.multipleMap _ q) (hi hq) (c.core_sources hu)
        ((c.critical _ _).mpr hc)
    have e := c.symm.morseSheet hx
    rwa [c.time_symm] at e
  confluence_height_tangent q hq hu d hd v hv hv' := by
    have e := h.confluence_height_tangent (c.multipleMap _ q) (hi hq) (c.core_sources hu)
      (c.stratum d) (by rw [c.stratum_time, c.fderiv_comp, hd, smul_zero]) v hv
      (by rwa [c.stratum_height])
    rw [c.stratum_time, c.hessian] at e
    exact right_ne_zero_of_mul e
  finite_exceptional := Set.Finite.of_injOn (mapsTo_univ _ _)
    (c.events ho).injective.injOn h.finite_exceptional
  separated_exceptional_times := fun _ _ he => (c.events ho).injective
    (h.separated_exceptional_times (congrArg c.time he))

end ExoticS4.Movie.FlagFamily.AffineTime

/-! ## Restriction to a single geometric movie move -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A : FlagFamily M}
  {s : ℝ}

/-- Affine time on a subinterval (F l.599–601). -/
def elapsed (a b t : ℝ) := a + (b - a) * t

theorem elapsed_zero (a b : ℝ) : elapsed a b 0 = a := by simp [elapsed]
theorem elapsed_one (a b : ℝ) : elapsed a b 1 = b := by unfold elapsed; ring

theorem elapsed_strict {a b : ℝ} (h : a < b) : StrictMono (elapsed a b) :=
  fun _ _ h' => add_lt_add_right (mul_lt_mul_of_pos_left h' (sub_pos.mpr h)) _

theorem elapsed_mem {a b : ℝ} (h : a < b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    elapsed a b t ∈ Icc a b :=
  ⟨(elapsed_zero a b).symm.trans_le ((elapsed_strict h).monotone ht.1),
   ((elapsed_strict h).monotone ht.2).trans_eq (elapsed_one _ _)⟩

theorem elapsed_open {a b : ℝ} (h : a < b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    elapsed a b t ∈ Ioo a b :=
  ⟨(elapsed_zero a b).symm.trans_lt (elapsed_strict h ht.1),
   (elapsed_strict h ht.2).trans_eq (elapsed_one _ _)⟩

/-- Restrict the family to a subinterval, retaining the smooth continuation
on the whole real line (F l.587–601). -/
def subinterval (A : FlagFamily M) (a b : ℝ) : FlagFamily M where
  embed t := A.embed (elapsed a b t)
  smooth := A.smooth.comp
    (((show ContDiff ℝ ∞ (elapsed a b) by unfold elapsed; fun_prop).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)
  embedding _ := A.embedding _
  immersion _ := A.immersion _
  core := A.core
  compact_core := A.compact_core

variable {a b : ℝ}

/-- The increasing affine identification of the continued parameters (F l.599–601). -/
def includeInterval (A : FlagFamily M) (h : a < b) :
    AffineTime (A.subinterval a b) A where
  time :=
    { toFun := elapsed a b
      invFun := fun t => (t - a) / (b - a)
      left_inv := fun t => by simp [elapsed, mul_div_cancel_left₀ _ (sub_pos.mpr h).ne']
      right_inv := fun t => by simp [elapsed, mul_div_cancel₀ _ (sub_pos.mpr h).ne'] }
  slope := b - a
  pos := sub_pos.mpr h
  add := fun s t => by change elapsed a b _ = elapsed a b _ + _; unfold elapsed; ring
  embed _ := rfl
  core := rfl

theorem openInterval (A : FlagFamily M) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1) :
    MapsTo (A.includeInterval h).time (Ioo 0 1) (Ioo 0 1) :=
  fun _ ht => ⟨ha.trans_lt (elapsed_open h ht).1, (elapsed_open h ht).2.trans_le hb⟩

theorem generic_subinterval (hg : FlagGeneric A) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1)
    (h₀ : A.IsNonexceptional a) (h₁ : A.IsNonexceptional b) :
    FlagGeneric (A.subinterval a b) := by
  apply (A.includeInterval h).restrict_generic hg _ (A.openInterval ha h hb)
  · change A.IsNonexceptional (elapsed a b 0)
    rwa [elapsed_zero]
  · change A.IsNonexceptional (elapsed a b 1)
    rwa [elapsed_one]
  · exact fun _ ht => ⟨ha.trans (elapsed_mem h ht).1, (elapsed_mem h ht).2.trans hb⟩

/-- If the subinterval contains at most one event, its restriction is elementary
in the sense of CRS Theorem 3.3.3 (F l.599–601). -/
theorem one_event (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1)
    (hu : ∀ p q : ExceptionalPoint A, p.parameter ∈ Ioo a b → q.parameter ∈ Ioo a b → p = q)
    (p q : ExceptionalPoint (A.subinterval a b)) : p = q :=
  ((A.includeInterval h).events (A.openInterval ha h hb)).injective
    (hu _ _ (elapsed_open h p.active) (elapsed_open h q.active))

end ExoticS4.Movie.FlagFamily

/-! ## Finite subdivision away from the exceptional times -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A : FlagFamily M}
  {s : ℝ}

/-- A cut between two different events can be chosen away from every event
in the family (F l.599–601). -/
theorem cut_between (hg : FlagGeneric A) {a b : ℝ}
    (h : ¬∀ p q : ExceptionalPoint A, p.parameter ∈ Ioo a b → q.parameter ∈ Ioo a b → p = q) :
    ∃ t ∈ Ioo a b, A.IsNonexceptional t ∧
      (∃ p : ExceptionalPoint A, p.parameter ∈ Ioo a t) ∧
      (∃ q : ExceptionalPoint A, q.parameter ∈ Ioo t b) := by
  have step (p q : ExceptionalPoint A) (hp : p.parameter ∈ Ioo a b)
      (hq : q.parameter ∈ Ioo a b) (hne : p.parameter < q.parameter) :
      ∃ t ∈ Ioo a b, A.IsNonexceptional t ∧
        (∃ p : ExceptionalPoint A, p.parameter ∈ Ioo a t) ∧
        (∃ q : ExceptionalPoint A, q.parameter ∈ Ioo t b) := by
    have hf := hg.finite_exceptional.image (fun r : ExceptionalPoint A => r.parameter)
    obtain ⟨t, ht, hn⟩ := not_subset.mp (fun hs => Ioo_infinite hne (hf.subset hs))
    exact ⟨t, ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩, fun r e => hn ⟨r, mem_univ _, e⟩,
      ⟨p, hp.1, ht.1⟩, ⟨q, ht.2, hq.2⟩⟩
  by_contra hn
  apply h
  intro p q hp hq
  rcases lt_trichotomy p.parameter q.parameter with h | h | h
  · exact (hn (step p q hp hq h)).elim
  · exact hg.separated_exceptional_times h
  · exact (hn (step q p hq hp h)).elim

/-- A transitive comparison proved for subintervals containing at most
one exceptional point holds for the full generic family. The induction
counts actual exceptional points, so no bound on the number of ordinary
events in a slice is needed (F l.599–601). -/
theorem subdivide (hg : FlagGeneric A) (P : ℝ → ℝ → Prop)
    (step : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → A.IsNonexceptional a → A.IsNonexceptional b →
      (∀ p q : ExceptionalPoint A, p.parameter ∈ Ioo a b → q.parameter ∈ Ioo a b → p = q) → P a b)
    (join : ∀ a t b, 0 ≤ a → a < t → t < b → b ≤ 1 → A.IsNonexceptional t →
      P a t → P t b → P a b) : P 0 1 := by
  let E (a b : ℝ) := {q : ExceptionalPoint A | q.parameter ∈ Ioo a b}
  have aux (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
      (h₀ : A.IsNonexceptional a) (h₁ : A.IsNonexceptional b) (he : (E a b).ncard = n) :
      P a b := by
    induction n using Nat.strong_induction_on generalizing a b with
    | ind n ih =>
      by_cases hu : ∀ p q : ExceptionalPoint A, p.parameter ∈ Ioo a b →
          q.parameter ∈ Ioo a b → p = q
      · exact step _ _ ha hab hb h₀ h₁ hu
      obtain ⟨t, ht, hne, ⟨p, hp⟩, q, hq⟩ := cut_between hg hu
      have hf : (E a b).Finite := hg.finite_exceptional.subset (subset_univ _)
      have hl : E a t ⊂ E a b := by
        apply (Set.ssubset_iff_of_subset (s := E a t) (t := E a b)
          (fun _ h => ⟨h.1, h.2.trans ht.2⟩)).mpr
        exact ⟨q, ⟨ht.1.trans hq.1, hq.2⟩, fun h => hq.1.not_gt h.2⟩
      have hr : E t b ⊂ E a b := by
        apply (Set.ssubset_iff_of_subset (s := E t b) (t := E a b)
          (fun _ h => ⟨ht.1.trans h.1, h.2⟩)).mpr
        exact ⟨p, ⟨hp.1, hp.2.trans ht.2⟩, fun h => hp.2.not_gt h.1⟩
      exact join _ _ _ ha ht.1 ht.2 hb hne
        (ih _ ((ncard_lt_ncard hl hf).trans_eq he) a t ha ht.1 (ht.2.le.trans hb) h₀ hne rfl)
        (ih _ ((ncard_lt_ncard hr hf).trans_eq he) t b (ha.trans ht.1.le) ht.2 hb hne h₁ rfl)
  exact aux _ 0 1 le_rfl zero_lt_one le_rfl (fun p => p.active.1.ne')
    (fun p => p.active.2.ne) rfl

end ExoticS4.Movie.FlagFamily
