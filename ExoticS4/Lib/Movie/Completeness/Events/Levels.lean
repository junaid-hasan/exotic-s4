module

public import ExoticS4.Lib.Movie.Completeness.Events.Exchange

/-! # Transversality to ordinary level exchanges (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Ambient" => FlagAmbientSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ} {m l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence

/-! ## Transport of a level to one fixed slice -/

section

open FrozenSheets

namespace Fixed

variable {C : FlagFamily M} {t : ℝ} {a : FlagConfiguration B}

/-- The same ordinary movie models all sheets at a given fixed height (F l.587–601). -/
def Models (B : FlagFamily M) (s h : ℝ) (C : FlagFamily M) (t : ℝ) : Prop :=
  ∀ p ∈ B.core, B.height s p = h → ∃ y ∈ C.core, Nonempty (Model B s p C t y)

/-- Two configurations have the same image in the ambient space (F l.587–601). -/
def Same (a : FlagConfiguration B) (d : FlagConfiguration C) : Prop :=
  B.embed a.parameter '' (a.sources : Set M) = C.embed d.parameter '' (d.sources : Set M)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem transfer_multiple {q : B.multiple (k + 1)}
    (hm : Models B a.parameter a.height C t) (he : q.val.1 = a.parameter)
    (hl : a.lists q.val.2) :
    ∃ (r : C.multiple (k + 1)) (hc : ∀ i, r.val.2 i ∈ C.core),
      r.val.1 = t ∧ (∀ i, Nonempty (Model B q.val.1 (q.val.2 i) C t (r.val.2 i))) ∧
      Same a (configuration r hc) ∧ (configuration r hc).height = a.height := by
  have hp (i : J) : q.val.2 i ∈ a.sources := hl.1.symm.subset (mem_range_self i)
  choose y hy hu using fun i => hm _ (a.in_core (hp i)) (a.height_eq _ (hp i))
  have e (i) : B.embed a.parameter (q.val.2 i) = C.embed t (y i) := (hu i).some.value
  have hi : Injective y := fun i j h => q.property.1 ((B.embedding _).injective
    ((e i).trans ((congrArg (C.embed t) h).trans (e j).symm)))
  have hq (i l) : C.projection t (y i) = C.projection t (y l) := by
    unfold projection
    rw [← e, ← e, ← he]
    exact q.property.2 _ _
  let r : C.multiple (k + 1) := ⟨(t, y), hi, hq⟩
  refine ⟨r, hy, rfl, fun i => he.symm ▸ hu i, ?_, ?_⟩
  · rw [Same, hl.1, (configuration_lists r hy).1, ← range_comp, ← range_comp]
    exact congrArg range (funext e)
  · exact (congrArg (fun v : Ambient => v.1.2.2) (e 0).symm).trans (a.height_eq _ (hp 0))

theorem transfer_single (hr : RegularFlagSlice C t) (hm : Models B a.parameter a.height C t)
    (hp : (a.sources : Set M) = {p}) (hs : regularSingle (A := B) a.parameter p) :
    ∃ d : FlagConfiguration C, d.parameter = t ∧ d.IsOrdinary ∧ Same a d ∧
      d.height = a.height := by
  have h : p ∈ a.sources := hp.symm.subset (mem_singleton _)
  obtain ⟨y, hy, ⟨u⟩⟩ := hm p (a.in_core h) (a.height_eq _ h)
  have ht := tangent_transfer (A := B) (B := C) (s := a.parameter) (t := t) (x := p) (y := y)
    fun v => ⟨_, DFunLike.congr_fun u.tangent v⟩
  have hd : C.IsBranch t y ∨ C.IsHeightCritical t y :=
    hs.elim (fun h => .inr (ht.1 h.1)) fun h => .inl (ht.2 h.1)
  let d := BirthDeath.onePoint t hy
  refine ⟨d, rfl, Or.inl ⟨y, BirthDeath.onePoint_sources _ hy, hr.single _ hy hd⟩, ?_, ?_⟩
  · rw [Same, hp, BirthDeath.onePoint_sources t hy, image_singleton, image_singleton, u.value]
    rfl
  · exact (congrArg (fun v : Ambient => v.1.2.2) u.value.symm).trans (a.height_eq _ h)

end Fixed

end

/-! ## Distinct ordinary levels in the fixed region -/

section

open FrozenSheets

namespace Fixed

variable {C : FlagFamily M} {t : ℝ} {a : FlagConfiguration B}

theorem transfer_double (hr : RegularFlagSlice C t) (hm : Models B a.parameter a.height C t)
    {q : B.multiple 2} (he : q.val.1 = a.parameter) (hl : a.lists q.val.2)
    (h : regularDouble q) :
    ∃ d : FlagConfiguration C, d.parameter = t ∧ d.IsOrdinary ∧ Same a d ∧
      d.height = a.height := by
  obtain ⟨r, hc, ht, hu, hs, hh⟩ := transfer_multiple hm he hl
  obtain ⟨hi, D, hD⟩ := hr.double r ht hc
  have hf : C.IsRegularMultipleAtTime t r.val.2 :=
    hr.regular_multiple_at_time 1 le_rfl (by decide) r ht hc
  have hT (i v) : ∃ u, B.tangentMap q.val.1 (q.val.2 i) u = C.tangentMap t (r.val.2 i) v :=
    ⟨_, DFunLike.congr_fun (hu i).some.tangent v⟩
  have hb := hf.of_tangents (A := B) (x := q.val.2) (s := q.val.1) hT
  have hz : fibre (D.chart.height C 0) 0 = 0 := by
    obtain ⟨_, d, hd, _⟩ := h
    by_contra hn
    have hs : C.IsTransverseStillPair t r.val.2 := by
      have hf' : C.IsRegularMultipleAtTime r.val.1 r.val.2 := ht.symm ▸ hf
      exact ht ▸ (still_iff_fibre_ne D hf').mpr hn
    exact (still_iff_fibre_ne d hb).mp (still_transfer hs hT) hd
  have heq (i) : ¬C.IsBranch r.val.1 (r.val.2 i) ∧ ¬C.IsHeightCritical r.val.1 (r.val.2 i) :=
    ht.symm ▸ hi i
  exact ⟨configuration r hc, ht, Or.inr (Or.inl ⟨r, rfl, configuration_lists _ _, heq, D, hz,
    hD.resolve_left (not_not.mpr hz)⟩), hs, hh⟩

theorem transfer (hr : RegularFlagSlice C t) (hm : Models B a.parameter a.height C t)
    (h : a.IsOrdinary) :
    ∃ d : FlagConfiguration C, d.parameter = t ∧ d.IsOrdinary ∧ Same a d ∧
      d.height = a.height := by
  rcases h with ⟨p, hp, hs⟩ | ⟨q, he, hl, hq⟩ | ⟨q, he, hl, _⟩
  · exact transfer_single hr hm hp hs
  · exact transfer_double hr hm he hl hq
  · obtain ⟨r, hc, ht, _, hs, hh⟩ := transfer_multiple hm he hl
    obtain ⟨hi, d, hd⟩ := hr.triple r ht hc
    exact ⟨configuration r hc, ht, Or.inr (Or.inr ⟨r, rfl, configuration_lists _ _,
      fun i => ht.symm ▸ hi i, d, hd⟩), hs, hh⟩

theorem distinct {d : FlagConfiguration B} (hm : Ordinary B s a.height)
    (ha : a.parameter = s) (hd : d.parameter = s)
    (h : a.IsOrdinary) (h' : d.IsOrdinary) (hh : a.height = d.height) :
    a.sources = d.sources := by
  obtain ⟨m, u⟩ := hm
  have h₁ : Models B a.parameter a.height m.surface.stationary 0 := ha.symm ▸ u
  have h₂ : Models B d.parameter d.height m.surface.stationary 0 := by rw [hd, ← hh]; exact u
  obtain ⟨a', ha', ho, he, hv⟩ := transfer m.generic h₁ h
  obtain ⟨d', hd', ho', he', hv'⟩ := transfer m.generic h₂ h'
  have hx := m.generic.distinct_heights a' d' ha' hd' ho ho' (hv.trans (hh.trans hv'.symm))
  have e : B.embed s '' (a.sources : Set M) = B.embed s '' (d.sources : Set M) := by
    rw [Same, ha, ha', hx] at he
    rw [Same, hd, hd'] at he'
    exact he.trans he'.symm
  exact Finset.coe_injective (Set.image_injective.mpr (B.embedding s).injective e)

end Fixed

end

/-! ## Distinct heights on nonexceptional slices -/

section

namespace Setup

variable (G : Setup B)

include G in
theorem same_support (hs : s ∈ Icc (0 : ℝ) 1) (ho : B.IsNonexceptional s)
    {a d : FlagConfiguration B} (ha : a.parameter = s) (hd : d.parameter = s)
    (h : a.IsOrdinary) (h' : d.IsOrdinary) {p q : M} (hp : p ∈ a.sources) (hq : q ∈ d.sources)
    (he : B.projection s p = B.projection s q) : a.sources = d.sources := by
  apply Finset.Subset.antisymm
  · intro z hz
    apply G.maximal hs ho hd h' (a.in_core hz)
    intro y hy
    exact (projected hd h' hy hq).trans (he.symm.trans (projected ha h hp hz))
  · intro z hz
    apply G.maximal hs ho ha h (d.in_core hz)
    intro y hy
    exact (projected ha h hy hp).trans (he.trans (projected hd h' hq hz))

theorem distinct_at (hr : G.ExchangeRank) (hs : s ∈ Icc (0 : ℝ) 1)
    (ho : ∀ᶠ t in 𝓝 s, B.IsNonexceptional t) {a d : FlagConfiguration B}
    (ha : a.parameter = s) (hd : d.parameter = s) (h : a.IsOrdinary) (h' : d.IsOrdinary)
    (hh : a.height = d.height) : a.sources = d.sources := by
  by_cases hm : G.moving s a.height
  · by_contra ne
    exact G.exchange hr ho a d ha hd h h' hh hm fun _ hp _ hq he =>
      ne (G.same_support hs ho.self_of_nhds ha hd h h' hp hq he)
  · exact Fixed.distinct (G.frozen s hs a.height hm) ha hd h h' hh

theorem distinctLevels (hr : G.ExchangeRank)
    (hf : (univ : Set (ExceptionalPoint B)).Finite) : DistinctLevels B :=
  fun _ hs ho _ _ ha hd h h' hh => G.distinct_at hr hs (near_regular hf ho) ha hd h h' hh

theorem generic (hr : G.ExchangeRank) (hp : ProtectedBranches B G.moving)
    (hf : (univ : Set (ExceptionalPoint B)).Finite)
    (hi : Injective (fun q : ExceptionalPoint B => q.parameter)) : FlagGeneric B :=
  G.tests.generic hp G.interior (G.distinctLevels hr hf) hf hi

end Setup

end

end ExoticS4.Movie.EventEquations

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M}

open MeasureTheory SpatialJets

local notation "V" => FlagAmbientSpace
variable {Φ : Diffeotopy 𝓘(ℝ, V) ∞ V} {h : m.surface.RealizesIsotopyRelEnds n.surface Φ}
  (w : (ofIsotopy Φ h).Window)

open BranchJet EventEquations

/-! ## Simultaneous regularity for a countable list of event equations -/

section

theorem Window.active_interior {s t : ℝ} (hs : w.Moving s t) : s ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_trans (by norm_num : (0 : ℝ) < 1/4) hs.1.1,
    lt_trans hs.1.2 (by norm_num : (3/4 : ℝ) < 1)⟩

theorem Window.active_core {u : ℝ × V → V} (hu : RelativeDisplacement u) {s : ℝ} {p : M}
    (hs : w.Moving s (((ofIsotopy Φ h).perturb hu).family.height s p)) :
    p ∈ (ofIsotopy Φ h).family.core :=
  (((ofIsotopy Φ h).perturb hu).band ⟨s, Ioo_subset_Icc_self (w.active_interior hs)⟩ p).mpr
    ⟨(w.pos.trans hs.2.1).le, hs.2.2.le.trans (sub_le_self _ w.pos.le)⟩

variable {ι : Type*} [Fintype ι] {d : ℕ}

theorem Window.ae_setup (hd : 11 ≤ d) (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι)
    {b : EuclideanSpace ℝ ι → ℝ} (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        ∃ G : Setup ((ofIsotopy Φ h).perturb hu).family,
          G.moving = w.Moving ∧ G.atlas = SpatialJets.cover (ofIsotopy Φ h).family := by
  let F := (ofIsotopy Φ h).family
  filter_upwards [w.ae_localTests hd e hb hs,
    ae_boundaryRank F e hb (d := d) (by omega)] with a ha hr
  intro hu hf
  let B := ((ofIsotopy Φ h).perturb hu).family
  have rank (t : ℝ) (p : M) (hp : w.Moving t (B.height t p)) :
      b (e (t, F.embed t p)) ≠ 0 := by
    change (t, F.embed t p) ∈ support (b ∘ e)
    rw [hs]
    exact (w.moving_iff hu hf (Ioo_subset_Icc_self (w.active_interior hp))
      (w.active_core hu hp)).mp hp
  exact ⟨⟨_, w.Moving, isOpen_Ioo.prod isOpen_Ioo, fun _ _ => w.active_interior,
    fun _ _ => w.active_core hu, fun _ => SpatialJets.covers F, ha hu hf,
    fun t p hp => hr hu t p (w.active_core hu hp) (rank t p hp),
    fun _ ht _ => w.ordinary hu hf ht⟩, rfl, rfl⟩

theorem Window.ae_tests {α : Type*} [Countable α] (D : α → Test)
    (hd : ∀ i, 6 * (D i).size ≤ d + 1) (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι)
    {b : EuclideanSpace ℝ ι → ℝ} (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        ∀ G : Setup ((ofIsotopy Φ h).perturb hu).family,
          G.moving = w.Moving → G.atlas = SpatialJets.cover (ofIsotopy Φ h).family →
          ∀ i, G.Regular (D i) := by
  let F := (ofIsotopy Φ h).family
  filter_upwards [ae_all_iff.mpr fun i => (D i).ae_regular F e hb (hd i)] with a ha
  intro hu hf G hm hG i j x t u hj hx hi hv
  apply ha i hu j x t u (hG ▸ hj) hx hi
  intro l
  have hp := hv l
  rw [Setup.active, hm] at hp
  change (t, F.embed t (x l)) ∈ support (b ∘ e)
  rw [hs]
  exact (w.moving_iff hu hf (Ioo_subset_Icc_self (w.active_interior hp))
    (w.active_core hu hp)).mp hp

end

end ExoticS4.Movie.SmoothDiagramMovie.Motion
