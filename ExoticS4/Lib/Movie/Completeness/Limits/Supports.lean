module

public import ExoticS4.Lib.Movie.Completeness.Limits.TripleCollision

/-! # Limiting support of ordinary events (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {j p : M} {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## The limiting support of an ordinary level -/

section

namespace Approach

variable {A : Approach G} {a b e : A.Sheet} {U U' : Set M}

/-- In a protected region the level is represented by an actual
ordinary configuration of the same family (F l.587–601). -/
def Frozen (a : A.Sheet) (U : Set M) : Prop :=
  ∃ x : FlagConfiguration B, x.parameter = A.t ∧ x.height = B.height A.t a.center ∧
    (x.sources : Set M) = U ∧ x.IsOrdinary

/-- The support of an approaching ordinary site at the limit. Its
equations may become exceptional through a collision (F l.587–601). -/
structure LevelSite (a : A.Sheet) (U : Set M) : Prop where
  member : a.center ∈ U
  projected : ∀ p ∈ U, B.projection A.t a.center = B.projection A.t p
  moving : G.active A.t a.center → Fits a U ∨ G.Local A.t U
  protected_site : ¬G.active A.t a.center → Frozen a U

theorem LevelSite.level (h : LevelSite a U) (p : M) (hp : p ∈ U) :
    B.height A.t p = B.height A.t a.center :=
  congrArg ht (h.projected p hp).symm

theorem LevelSite.meets (ha : LevelSite a U) (hb : LevelSite b U') (he : Tie a b) :
    ¬Disjoint U U' := by
  by_cases hm : G.active A.t a.center
  · have hl (p : M) (hp : p ∈ U') : B.height A.t p = B.height A.t a.center :=
      (hb.level p hp).trans he.limit.symm
    rcases ha.moving hm with h | ⟨i, hi⟩ <;>
      rcases hb.moving (he.moving hm) with h' | ⟨j, hj⟩
    · exact h.meets h' he
    · exact fun hd => G.meets_at_height A.transverse.separated ⟨.inl j, hj⟩ h.site hl
        ha.level hd.symm
    · exact G.meets_at_height A.transverse.separated ⟨.inl i, hi⟩ h'.site ha.level hl
    · exact G.simultaneous A.transverse.separated ⟨.inl i, hi⟩ ⟨.inl j, hj⟩
  · obtain ⟨x, hx, ex, rfl, ho⟩ := ha.protected_site hm
    obtain ⟨y, hy, ey, rfl, ho'⟩ := hb.protected_site (mt he.symm.moving hm)
    have ef : ¬G.moving A.t x.height := by rw [ex]; exact hm
    have e := Fixed.distinct (G.frozen _ A.interval _ ef) hx hy ho ho'
      (ex.trans (he.limit.trans ey.symm))
    exact not_disjoint_iff.mpr ⟨a.center, ha.member, e ▸ ha.member⟩

theorem full_local (h : G.Local A.t U) (ha : G.active A.t p)
    (he : ∀ y ∈ U, B.projection A.t p = B.projection A.t y) : p ∈ U := by
  obtain ⟨i, hi⟩ := h
  exact G.full_support hi i.count (A.transverse.separated.sheet i) ha he

theorem local_pair (ha : G.active A.t a.center) (h : Same a b) (hne : b.center ≠ a.center)
    (hs : G.OrdinarySite A.t {a.center}) : G.Local A.t {a.center, b.center} := by
  rw [Set.pair_comm]
  exact G.extra hs (h.tie.moving ha) hne (by rintro p rfl; exact h.limit.symm)

end Approach

end

/-! ## Single-sheet limits and ordinary mixed passages -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet}

theorem single_tangents (a : A.Sheet) (h : ¬G.active A.t a.center) :
    B.OrdinaryTangents A.t (fun _ : Fin 1 => a.center) := by
  let q : B.multiple 1 := ⟨(A.t, fun _ => a.center),
    fun i j _ => Subsingleton.elim i j, fun _ _ => rfl⟩
  exact frozen_tangents (q := q) (A := A) rfl (fun _ => a.core) h

theorem frozen_single (h : regularSingle (A := B) A.t a.center) : Frozen a {a.center} := by
  let q : B.multiple 1 := ⟨(A.t, fun _ => a.center),
    fun i j _ => Subsingleton.elim i j, fun _ _ => rfl⟩
  have hc (i : Fin 1) : q.val.2 i ∈ B.core := a.core
  have hu : ((configuration q hc).sources : Set M) = {a.center} :=
    (configuration_lists _ _).1.trans (Setup.range_one q.val.2).symm
  exact ⟨configuration q hc, rfl, rfl, hu, Or.inl ⟨a.center, hu, h⟩⟩

theorem Critical.site (h : Critical a) : LevelSite a {a.center} := by
  refine ⟨rfl, by rintro _ rfl; rfl, fun ha => .inl (fits_critical ha h), fun ha => ?_⟩
  have hm := (G.frozen _ A.interval _ ha).morse a.core h.limit
  exact frozen_single (.inl ⟨h.limit, (single_tangents a ha).no_critical_branch 0 h.limit,
    EndpointMorseHeight.signature hm⟩)

theorem Branch.site (h : Branch a) : LevelSite a {a.center} := by
  refine ⟨rfl, by rintro _ rfl; rfl, fun ha => .inl (h.fits ha), fun ha => ?_⟩
  obtain ⟨β, hβ⟩ := A.protected_charts _ A.interval _ a.core h.limit ha
  exact frozen_single (.inr ⟨h.limit, fun hc =>
    (single_tangents a ha).no_critical_branch 0 hc h.limit, β, hβ⟩)

theorem Cross.mixed (h : Cross a b) (hne : b.center ≠ a.center)
    (hb : B.IsBranch A.t a.center) :
    ¬B.IsBranch A.t b.center ∧ ordinaryMixedPassage (A := B) A.t a.center b.center :=
  (G.tests.passage _ A.interval _ a.core _ b.core (Ne.symm hne) hb h.same.limit).2

theorem Cross.ordinary (h : Cross a b) (hne : b.center ≠ a.center)
    (he : B.IsBranch A.t a.center ∨ B.IsHeightCritical A.t a.center) :
    regularSingle (A := B) A.t a.center := by
  have hm := h.moving hne he
  rcases he with hb | hc
  · obtain ⟨_, ⟨hn, _⟩, _, ⟨β, _, ht⟩, _⟩ := h.mixed hne hb
    exact .inr ⟨hb, hn, β, ht⟩
  · have ht := (A.controls.height _ _ hm hc).resolve_right fun h₀ =>
      hne (full_local (G.local_birth hm h₀) (h.same.tie.moving hm)
        (by rintro _ rfl; exact h.same.limit.symm))
    exact .inl ⟨hc, fun hb => (h.mixed hne hb).2.1.1 hc, EndpointMorseHeight.signature ht⟩

theorem Cross.local_mixed (h : Cross a b) (hne : b.center ≠ a.center)
    (he : B.IsBranch A.t a.center ∨ B.IsHeightCritical A.t a.center) :
    G.Local A.t {a.center, b.center} :=
  local_pair (h.moving hne he) h.same hne (G.mark_single (h.moving hne he) (h.ordinary hne he))

end Approach

end

/-! ## Limiting support of an R2 event -/

section

namespace Approach

variable {A : Approach G} {D : Test} {a b : A.Sheet}

theorem pair_range {α : Type*} (x : Fin 2 → α) : range x = {x 0, x 1} := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem Double.collapsed (h : Double a b) (he : b.center = a.center) :
    G.active A.t a.center ∧ G.Local A.t {a.center} := by
  have hb := h.cross.branch he
  obtain ⟨β⟩ := (classified hb).charts
  have hh := h.critical.horizontal h.cross he β
  have ha : G.active A.t a.center := by
    by_contra hn
    obtain ⟨α, ho⟩ := A.protected_charts _ A.interval _ a.core hb hn
    obtain ⟨u⟩ := change β α
    exact (u.ordinary ho).2 hh.2.1
  exact ⟨ha, G.local_horizontal ha hh⟩

theorem Double.protected_site (h : Double a b) (he : b.center ≠ a.center)
    (hn : ¬G.active A.t a.center) : Frozen a {a.center, b.center} := by
  let q : B.multiple 2 := ⟨_, pair_mem he.symm h.cross.same.limit⟩
  have hc := Cross.core (a := a) (b := b) (q := q) rfl
  have hf := frozen_tangents (A := A) (q := q) rfl hc hn
  have hr := hf.fixed_rank le_rfl
  obtain ⟨D⟩ := double_chart (p := q) hr
  have hz := h.critical.limit D.chart rfl Subset.rfl
  rw [(Chart.jac_fibre D).eq_of_nhds] at hz
  have hm := (G.frozen _ A.interval _ hn).double D hc hr
  exact ⟨configuration q hc, rfl, rfl, (configuration_lists _ _).1.trans (pair_range _),
    .inr (.inl ⟨q, rfl, configuration_lists _ _, hf.regular_pair, D, hz,
      hm.resolve_left (fun h => h hz)⟩)⟩

theorem Double.site (h : Double a b) : LevelSite a {a.center, b.center} := by
  have hh := h.cross.same
  by_cases he : b.center = a.center
  · obtain ⟨ha, hl⟩ := h.collapsed he
    rw [he, Set.insert_eq_of_mem (mem_singleton _)]
    exact ⟨rfl, by rintro _ rfl; rfl, fun _ => .inr hl, fun hn => (hn ha).elim⟩
  refine ⟨.inl rfl, ?_, ?_, h.protected_site he⟩
  · rintro p (rfl | rfl)
    · rfl
    · exact hh.limit
  intro ha
  by_cases hp : B.IsBranch A.t a.center ∨ B.IsHeightCritical A.t a.center
  · exact .inr (h.cross.local_mixed he hp)
  by_cases hq : B.IsBranch A.t b.center ∨ B.IsHeightCritical A.t b.center
  · rw [Set.pair_comm]
    exact .inr (h.cross.symm.local_mixed (Ne.symm he) hq)
  let q : B.multiple 2 := ⟨_, pair_mem (Ne.symm he) hh.limit⟩
  by_cases hr : B.IsRegularMultipleAtTime q.val.1 q.val.2
  · exact .inl (h.fits he ha hr (mt Or.inr hp) (mt Or.inr hq))
  have hl := G.local_doubleFold (q := q) (all_active ha) hr (mt Or.inr hp)
  rw [pair_range] at hl
  exact .inr hl

end Approach

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ} {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## Ordered triples and partial diagonals -/

section

namespace Approach

variable {A : Approach G} {a b d : A.Sheet}

/-- An ordered triple of approaching sheets with common projection (F l.587–601). -/
structure Triple (a b d : A.Sheet) : Prop where
  ab : Cross a b
  ad : Cross a d
  bd : Cross b d

theorem Triple.swap (h : Triple a b d) : Triple b a d := ⟨h.ab.symm, h.bd, h.ad⟩

theorem Triple.flip (h : Triple a b d) : Triple a d b := ⟨h.ad, h.ab, h.bd.symm⟩

theorem Triple.rotate (h : Triple a b d) : Triple b d a := h.swap.flip

theorem triple_range {α : Type*} (x : Fin 3 → α) : range x = {x 0, x 1, x 2} := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem triple_mem {x y z : M} (h₁ : y ≠ x) (h₂ : z ≠ x) (h₃ : z ≠ y)
    (he : B.projection s x = B.projection s y) (hf : B.projection s x = B.projection s z) :
    (s, ![x, y, z]) ∈ B.multiple 3 := by
  have hg := he.symm.trans hf
  refine ⟨fun i j h => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> first
      | rfl | exact (h₁ h).elim | exact (h₁ h.symm).elim | exact (h₂ h).elim
      | exact (h₂ h.symm).elim | exact (h₃ h).elim | exact (h₃ h.symm).elim
  · fin_cases i <;> fin_cases j <;> first
      | rfl | exact he | exact he.symm | exact hf | exact hf.symm | exact hg | exact hg.symm

theorem Triple.member (h : Triple a b d) :
    ∀ᶠ n in A.along, (A.time n, ![a.point n, b.point n, d.point n]) ∈ B.multiple 3 := by
  filter_upwards [h.ab.different, h.ad.different, h.bd.different, h.ab.same, h.ad.same]
    with n h₁ h₂ h₃ he hf
  exact triple_mem h₁.symm h₂.symm h₃.symm he hf

theorem triple_tends (a b d : A.Sheet) :
    Tendsto (fun n => (A.time n, ![a.point n, b.point n, d.point n])) A.along
      (𝓝 (A.t, ![a.center, b.center, d.center])) := by
  refine A.tends.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  fin_cases i
  · exact a.tends
  · exact b.tends
  · exact d.tends

theorem triple_core {q : B.multiple 3}
    (he : q.val = (A.t, ![a.center, b.center, d.center])) :
    ∀ i, q.val.2 i ∈ B.core := by
  rw [he]
  intro i
  fin_cases i
  · exact a.core
  · exact b.core
  · exact d.core

theorem Triple.separate (h : Triple a b d) (he : b.center = a.center) : d.center ≠ a.center :=
  fun hd => h.ab.only he hd (h.ad.member.mono fun _ h => subset_closure h) h.bd.different

theorem Triple.mixed (h : Triple a b d) (he : b.center = a.center) :
    ¬B.IsBranch A.t d.center ∧ ordinaryMixedPassage (A := B) A.t a.center d.center :=
  h.ad.mixed (h.separate he) (h.ab.branch he)

theorem Triple.local_mixed (h : Triple a b d) (he : b.center = a.center) :
    G.active A.t a.center ∧ G.Local A.t {a.center, d.center} :=
  ⟨h.ad.moving (h.separate he) (.inl (h.ab.branch he)),
    h.ad.local_mixed (h.separate he) (.inl (h.ab.branch he))⟩

end Approach

end

/-! ## The three-source limit of an approaching triple -/

section

namespace Approach

variable {A : Approach G} {a b d : A.Sheet}

/-- None of the three sources coalesces in the limiting slice (F l.587–601). -/
def Separate (a b d : A.Sheet) : Prop :=
  b.center ≠ a.center ∧ d.center ≠ a.center ∧ d.center ≠ b.center

theorem Separate.flip (h : Separate a b d) : Separate a d b :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem Triple.distinct (h : Triple a b d) (hs : Separate a b d) :
    (A.t, ![a.center, b.center, d.center]) ∈ B.multiple 3 :=
  triple_mem hs.1 hs.2.1 hs.2.2 h.ab.same.limit h.ad.same.limit

theorem Triple.fits (h : Triple a b d) (hs : Separate a b d) (ha : G.active A.t a.center) :
    Fits a {a.center, b.center, d.center} := by
  let x : Fin 3 → A.Sheet := ![a, b, d]
  have hi : Injective fun i => (x i).center := by
    have he : (fun i => (x i).center) = ![a.center, b.center, d.center] :=
      funext fun i => by fin_cases i <;> rfl
    rw [he]
    exact (h.distinct hs).1
  have hh (i j) : Same (x i) (x j) := by
    fin_cases i <;> fin_cases j <;> first
      | exact same_refl _ | exact h.ab.same | exact h.ab.same.symm | exact h.ad.same
      | exact h.ad.same.symm | exact h.bd.same | exact h.bd.same.symm
  have he := fits_triple hi hh ha
  rw [triple_range] at he
  exact he

theorem regular_at_triple {q : B.multiple 3} (ht : q.val.1 = A.t)
    (hc : ∀ i, q.val.2 i ∈ B.core) :
    ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i) ∧ ¬B.IsHeightCritical q.val.1 (q.val.2 i) := by
  by_cases hm : G.active q.val.1 (q.val.2 0)
  · exact (A.controls.triple q (all_active hm)).2.2.1
  intro i
  obtain ⟨j, hj⟩ := exists_ne i
  let r : B.multiple 2 := ⟨_, pair_mem (q.property.1.ne hj.symm) (q.property.2 i j)⟩
  have hv : ∀ k, r.val.2 k ∈ B.core := by
    intro k
    fin_cases k
    · exact hc i
    · exact hc j
  have he : B.height q.val.1 (q.val.2 i) = B.height q.val.1 (q.val.2 0) :=
    congrArg SpatialJets.ht (q.property.2 i 0)
  have hn : ¬G.active q.val.1 (q.val.2 i) := by unfold Setup.active at *; rwa [he]
  exact (frozen_tangents (A := A) (q := r) ht hv (by rwa [← ht])).regular_pair 0

theorem Triple.frozen (h : Triple a b d) (hs : Separate a b d)
    (hn : ¬G.active A.t a.center) : Frozen a {a.center, b.center, d.center} := by
  let q : B.multiple 3 := ⟨_, h.distinct hs⟩
  have hc := triple_core (a := a) (b := b) (d := d) (q := q) rfl
  have hf := frozen_tangents (A := A) (q := q) rfl hc hn
  obtain ⟨δ⟩ := G.tests.multiples.2.1 q A.interval hc
  exact ⟨configuration q hc, rfl, rfl, (configuration_lists _ _).1.trans (triple_range _),
    .inr (.inr ⟨q, rfl, configuration_lists _ _, regular_at_triple (A := A) rfl hc,
      δ, triple_time_regular (hf.fixed_rank (by decide)) δ⟩)⟩

end Approach

end

/-! ## Limiting support and exclusion of total triple collapse -/

section

namespace Approach

variable {A : Approach G} {a b d : A.Sheet}

theorem Triple.site (h : Triple a b d) : LevelSite a {a.center, b.center, d.center} := by
  have hp : ∀ p ∈ ({a.center, b.center, d.center} : Set M),
      B.projection A.t a.center = B.projection A.t p := by
    rintro _ (rfl | rfl | rfl)
    · rfl
    · exact h.ab.same.limit
    · exact h.ad.same.limit
  by_cases hs : Separate a b d
  · exact ⟨.inl rfl, hp, fun ha => .inl (h.fits hs ha), h.frozen hs⟩
  suffices G.active A.t a.center ∧ G.Local A.t {a.center, b.center, d.center} from
    ⟨.inl rfl, hp, fun _ => .inr this.2, fun hn => (hn this.1).elim⟩
  by_cases he : b.center = a.center
  · rw [he, Set.insert_idem]
    exact h.local_mixed he
  by_cases hf : d.center = a.center
  · rw [hf, Set.pair_comm b.center, Set.insert_idem]
    exact h.flip.local_mixed hf
  have hg : d.center = b.center := by_contra fun h => hs ⟨he, hf, h⟩
  obtain ⟨ha, hl⟩ := h.rotate.local_mixed hg
  rw [hg, Set.insert_eq_of_mem (mem_singleton b.center), Set.pair_comm]
  exact ⟨h.ab.same.tie.symm.moving ha, hl⟩

theorem Triple.no_critical (h : Triple a b d) : ¬B.IsHeightCritical A.t a.center := by
  by_cases he : b.center = a.center
  · exact (h.mixed he).2.1.1
  by_cases hf : d.center = a.center
  · exact (h.flip.mixed hf).2.1.1
  by_cases hg : d.center = b.center
  · exact (h.rotate.mixed hg).2.1.2
  let q : B.multiple 3 := ⟨_, h.distinct ⟨he, hf, hg⟩⟩
  exact (regular_at_triple (q := q) (A := A) rfl
    (triple_core (a := a) (b := b) (d := d) rfl) 0).2

theorem Triple.branch (h : Triple a b d) (hb : B.IsBranch A.t a.center) :
    b.center = a.center ∨ d.center = a.center := by
  by_cases he : b.center = a.center
  · exact .inl he
  by_cases hf : d.center = a.center
  · exact .inr hf
  by_cases hg : d.center = b.center
  · exact ((h.rotate.mixed hg).1 hb).elim
  let q : B.multiple 3 := ⟨_, h.distinct ⟨he, hf, hg⟩⟩
  exact ((regular_at_triple (q := q) (A := A) rfl
    (triple_core (a := a) (b := b) (d := d) rfl) 0).1 hb).elim

end Approach

end

end ExoticS4.Movie.EventLimits
