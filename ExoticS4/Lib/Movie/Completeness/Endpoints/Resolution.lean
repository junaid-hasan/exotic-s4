module

public import ExoticS4.Lib.Movie.Completeness.Endpoints.GeneralPosition

/-! # Reduction to resolving a single interior branch (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B : FlagFamily M} {s : ℝ} {j p y : M}

open SpatialJets FlagFamily BranchJet FlagConfiguration FrozenSheets
open EventEquations SmoothDiagramMovie.Motion FlagNormals Confluence

/-! ## An ordinary model for every level of a family -/

section

namespace OrdinaryFamily

variable {k : ℕ}

/-- Each level has the jets of a single ordinary stationary movie,
and every branch has an ordinary chart in the joint family (F l.587–601). -/
structure Models (B : FlagFamily M) : Prop where
  level : ∀ s ∈ Icc (0 : ℝ) 1, ∀ h, Ordinary B s h
  branch : ProtectedBranches B (fun _ _ => False)

variable (h : Models B)

include h

theorem tangent (q : B.multiple (k + 1)) (hs : q.val.1 ∈ Icc (0 : ℝ) 1)
    (hc : ∀ i, q.val.2 i ∈ B.core) : B.OrdinaryTangents q.val.1 q.val.2 :=
  Setup.tangents (q := q) (h.level _ hs _) hc

theorem regular {q : B.multiple (k + 1)} (hk : 1 ≤ k)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ B.core) :
    B.IsRegularMultiple q :=
  ((tangent h q hs hc).fixed_rank hk).isRegularMultiple

theorem no_quad (q : B.multiple 4) (hs : q.val.1 ∈ Icc (0 : ℝ) 1)
    (hc : ∀ i, q.val.2 i ∈ B.core) : False := by
  obtain ⟨m, y, hy, hi, he, _⟩ := tangent h q hs hc
  exact m.generic.no_quadruple ⟨(0, y), hi, he⟩ rfl hy

theorem multiples : B.TransverseMultiples := by
  refine ⟨fun q hs hc => (regular h (q := q) le_rfl hs hc).double_chart,
    fun q hs hc => (regular h (q := q) (by decide) hs hc).triple_chart,
    fun _ hk _ q hs hc => regular h hk hs hc,
    fun q hs hc => (no_quad h q hs hc).elim, fun q hs hc => (no_quad h q hs hc).elim, ?_, ?_⟩
  · intro q hs hc
    exact no_quad h ⟨(q.val.1, q.val.2 ∘ Fin.castSucc),
      q.property.1.comp (Fin.castSucc_injective 4), fun i j => q.property.2 _ _⟩ hs
        fun i => hc i.castSucc
  · intro q hs hc δ ht
    exact (triple_time_regular ((tangent h q hs hc).fixed_rank (by decide)) δ ht).elim

theorem projection (hs : s ∈ Icc (0 : ℝ) 1) : ProjectionSlice B s := by
  constructor
  · rintro k hk _ q rfl hc
    exact (tangent h q hs hc).fixed_rank hk
  · rintro q rfl hc
    exact no_quad h q hs hc
  · rintro q rfl hc
    obtain ⟨δ⟩ := (regular h (q := q) (by decide) hs hc).triple_chart
    have ht := tangent h q hs hc
    exact ⟨frozen_sources ht, δ, triple_time_regular (ht.fixed_rank (by decide)) δ⟩
  · rintro q rfl hc
    exact no_frozen (tangent h q hs hc)

end OrdinaryFamily

end

/-! ## The local flag conditions along an ordinary deformation -/

section

namespace OrdinaryFamily

variable (h : Models B)

include h

theorem no_critical_branch (hs : s ∈ Icc (0 : ℝ) 1) (hp : p ∈ B.core)
    (hc : B.IsHeightCritical s p) : ¬B.IsBranch s p := by
  let q : B.multiple 1 := ⟨(s, fun _ => p), fun i j _ => Subsingleton.elim i j, fun _ _ => rfl⟩
  exact (tangent h q hs (fun _ => hp)).no_critical_branch 0 hc

theorem tests : LocalTests B (fun _ _ => False) := by
  have critical : B.RegularCriticalPassages :=
    ⟨fun _ hs _ hp hb => no_critical_branch h hs hp hb.1,
      fun _ hs _ hp hc hb => (no_critical_branch h hs hp hc hb).elim,
      fun q hs hc hh => (((tangent h q hs hc).regular_pair 0).2 hh).elim⟩
  have proj : RegularProjection B :=
    ⟨multiples h, critical, fun q hs hc he => (no_frozen (tangent h q hs hc) he).elim,
      fun q hs hc δ hd => (singular_pair δ hd ((tangent h q hs hc).fixed_rank le_rfl)).elim,
      fun _ hs _ => projection h hs⟩
  have contacts : RegularContacts B := by
    constructor
    intro s hs p hp y hy hn hb he
    let q : B.multiple 2 := ⟨_, EventLimits.Approach.pair_mem hn he⟩
    have hc (i) : q.val.2 i ∈ B.core := by
      fin_cases i
      · exact hp
      · exact hy
    exact (((tangent h q hs hc).regular_pair 0).1 hb).elim
  refine ⟨proj, contacts, ?_, ?_, fun _ _ _ _ _ h => h.elim⟩
  · intro s hs _
    refine ⟨fun p hp hc =>
      ⟨(h.level _ hs _).morse hp hc, no_critical_branch h hs hp hc⟩, ?_⟩
    rintro q rfl hc i
    exact ((tangent h q hs hc).regular_pair i).2
  · rintro s hs _ q rfl hc _ D
    exact (h.level _ hs _).double D hc ((tangent h q hs hc).fixed_rank le_rfl)

theorem distinct (hs : s ∈ Icc (0 : ℝ) 1) {a d : FlagConfiguration B}
    (ha : a.parameter = s) (hd : d.parameter = s) (hoa : a.IsOrdinary) (hod : d.IsOrdinary)
    (he : a.height = d.height) : a.sources = d.sources :=
  Fixed.distinct (h.level _ hs _) ha hd hoa hod he

end OrdinaryFamily

end

/-! ## Ordinary deformations give generic families without exceptional points -/

section

namespace OrdinaryFamily

variable (h : Models B)

include h

theorem no_exception (x : ExceptionalPoint B) : False := by
  have hs := Ioo_subset_Icc_self x.active
  by_cases hd : x.kind = .distantExchange
  · have he : x.toFlagConfiguration.IsExceptional .distantExchange := hd ▸ x.incidence
    obtain ⟨f, g, hg, hD, hx, _⟩ := he
    obtain ⟨ha, hb, ho, ho'⟩ := hg.self_of_nhds
    have h₁ := Setup.same_height (a := x.toFlagConfiguration) ha
      (subset_union_left.trans hx.symm.subset)
    have h₂ := Setup.same_height (a := x.toFlagConfiguration) hb
      (subset_union_right.trans hx.symm.subset)
    have e := distinct h hs ha hb ho ho' (h₁.trans h₂.symm)
    rw [e] at hD
    obtain ⟨p, hp⟩ := (g x.parameter).support_nonempty
    exact disjoint_left.mp hD hp hp
  · let G : Setup B := ⟨SpatialJets.cover B, fun _ _ => False, isOpen_empty,
      fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ => SpatialJets.covers B, tests h,
      fun _ _ h => h.elim, fun _ ht _ _ => h.level _ ht _⟩
    exact (G.placed h.branch x.active x.incidence hd).1

theorem generic : FlagGeneric B := by
  let : IsEmpty (ExceptionalPoint B) := ⟨no_exception h⟩
  exact (tests h).generic h.branch (fun _ _ h => h.elim)
    (fun _ hs _ _ _ => distinct h hs) Set.finite_univ (fun x => isEmptyElim x)

end OrdinaryFamily

end

end ExoticS4.Movie.BranchEnd

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B C : FlagFamily M} {s : ℝ} {p y : M}

open SpatialJets FlagFamily BranchJet FlagConfiguration

/-! ## Comparing families with the same height and projection incidences -/

section

/-- The height, pairs over a projected point, and projection rank on
the diagonal stay fixed during a change of planar coordinates at a
branch. The tangent planes themselves can change (F l.587–601). -/
structure Incidence (B C : FlagFamily M) : Prop where
  core : B.core = C.core
  height : B.height = C.height
  same : ∀ s p q, B.projection s p = B.projection s q ↔ C.projection s p = C.projection s q
  branch : ∀ s p, p ∈ B.core → (B.IsBranch s p ↔ C.IsBranch s p)

namespace Incidence

variable (h : Incidence B C) {k : ℕ}

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem symm (h : Incidence B C) : Incidence C B :=
  ⟨h.core.symm, h.height.symm, fun s p q => (h.same s p q).symm,
    fun s p hp => (h.branch s p (h.core.symm ▸ hp)).symm⟩

include h

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem multiple (k : ℕ) : B.multiple k = C.multiple k := by
  ext q
  simp only [FlagFamily.multiple, mem_ofPred_eq, h.same]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem signature : B.heightInChart p s = C.heightInChart p s := by
  funext z
  rw [heightInChart, heightInChart, h.height]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem critical : B.IsHeightCritical s p ↔ C.IsHeightCritical s p := by
  rw [IsHeightCritical, IsHeightCritical, h.height]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem single (hp : p ∈ B.core) (hs : regularSingle (A := B) s p) :
    regularSingle (A := C) s p := by
  unfold regularSingle at hs ⊢
  rw [h.critical, h.branch s p hp, h.signature] at hs
  rcases hs with h' | ⟨hb, hc, β, hβ⟩
  · exact .inl h'
  · exact .inr ⟨hb, hc, Signed.of_incidence (B := B) ⟨β, hβ⟩
      (Eventually.of_forall fun _ => h.same _ _ _)
      (Eventually.of_forall fun _ => by rw [h.height])⟩

omit h [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem stratum {X Y : Set (ℝ × (Fin k → M))} (e : X = Y) {q : X} {q' : Y}
    (he : q.val = q'.val) {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : FlagStratumChart X q U) :
    ∃ d : FlagStratumChart Y q' U, d.time = δ.time ∧
      ∀ u, (d.chart u).val = (δ.chart u).val := by
  subst Y
  obtain rfl := Subtype.ext he
  exact ⟨δ, rfl, fun _ => rfl⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem double {q : B.multiple 2} {q' : C.multiple 2} (he : q.val = q'.val)
    (D : FlagDoubleTimeChart B q) :
    ∃ d : FlagDoubleTimeChart C q', d.chart.height C 0 = D.chart.height B 0 := by
  obtain ⟨δ, ht, hx⟩ := stratum (h.multiple 2) he D.chart
  have hh : ∀ᶠ z in 𝓝 0, δ.time z = q'.val.1 + z.1 := by rw [ht, ← he]; exact D.time_eq
  refine ⟨⟨δ, hh⟩, ?_⟩
  funext z
  change C.height (δ.time z) ((δ.chart z).val.2 0) = _
  rw [ht, hx, ← h.height]
  rfl

end Incidence

end

/-! ## Incidence-preserving changes and ordinary events -/

section

namespace Incidence

variable (h : Incidence B C) {k : ℕ}

/-- The unchanged ordered tuple, as an incidence of the second family (F l.587–601). -/
def point (q : B.multiple k) : C.multiple k :=
  ⟨q.val, (h.multiple k).subset q.property⟩

/-- The same sources at the same height in the changed projection (F l.587–601). -/
def configuration (a : FlagConfiguration B) : FlagConfiguration C where
  parameter := a.parameter
  height := a.height
  sources := a.sources
  support_nonempty := a.support_nonempty
  in_core := a.in_core.trans h.core.subset
  height_eq := by rw [← h.height]; exact a.height_eq

include h in
omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem sheets {x : Fin k → M} (hx : ∀ i, x i ∈ B.core)
    (h₁ : ∀ i, ¬B.IsBranch s (x i) ∧ ¬B.IsHeightCritical s (x i)) :
    ∀ i, ¬C.IsBranch s (x i) ∧ ¬C.IsHeightCritical s (x i) := by
  intro i
  rw [← h.branch s _ (hx i), ← h.critical]
  exact h₁ i

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem ordinary {a : FlagConfiguration B} (ho : a.IsOrdinary) :
    (h.configuration a).IsOrdinary := by
  have hc {k : ℕ} {x : Fin k → M} (hl : a.lists x) (i) : x i ∈ B.core :=
    a.in_core (hl.1.symm.subset (mem_range_self i))
  rcases ho with ⟨p, hp, hs⟩ | ⟨q, hq, hl, hi, D, hD⟩ | ⟨q, hq, hl, hi, δ, hδ⟩
  · exact .inl ⟨p, hp, h.single (a.in_core (hp.symm.subset rfl)) hs⟩
  · obtain ⟨d, he⟩ := h.double (q' := h.point q) rfl D
    exact .inr (.inl ⟨h.point q, hq, hl, h.sheets (hc hl) hi, d, he.symm ▸ hD⟩)
  · obtain ⟨d, he, _⟩ := stratum (h.multiple 3) (q := q) (q' := h.point q) rfl δ
    exact .inr (.inr ⟨h.point q, hq, hl, h.sheets (hc hl) hi, d, he.symm ▸ hδ⟩)

include h in
omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem regular (hr : RegularFlagSlice B s)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ q : C.multiple (k + 1),
      q.val.1 = s → (∀ i, q.val.2 i ∈ C.core) → C.IsRegularMultipleAtTime s q.val.2) :
    RegularFlagSlice C s := by
  refine ⟨?_, ?_, ?_, ?_, hf, ?_, ?_⟩
  · intro p hp hh
    have hc := h.core.symm.subset hp
    rw [← h.branch s p hc, ← h.critical] at hh
    exact h.single hc (hr.single p hc hh)
  · intro p hp
    simp only [← h.critical]
    exact hr.isolated_height_critical p (h.core.symm.subset hp)
  · intro q ht hc
    have hu := fun i => h.core.symm.subset (hc i)
    obtain ⟨hi, d, hd⟩ := hr.double (h.symm.point q) ht hu
    obtain ⟨D, he⟩ := h.double (q' := q) rfl d
    exact ⟨h.sheets hu hi, D, by rw [he]; exact hd⟩
  · intro q ht hc
    have hu := fun i => h.core.symm.subset (hc i)
    obtain ⟨hi, d, hd⟩ := hr.triple (h.symm.point q) ht hu
    obtain ⟨D, he, _⟩ := stratum (h.multiple 3) (q := h.symm.point q) (q' := q) rfl d
    exact ⟨h.sheets hu hi, D, he.symm ▸ hd⟩
  · exact fun q ht hc => hr.no_quadruple (h.symm.point q) ht (fun i => h.core.symm.subset (hc i))
  · intro x y hx hy ho ho' he
    exact hr.distinct_heights _ _ hx hy (h.symm.ordinary ho) (h.symm.ordinary ho') he

end Incidence

end

end ExoticS4.Movie.BranchEnd

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "Ambient" => FlagAmbientSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B C : FlagFamily M} {s t : ℝ} {p : M} {r : ℝ}

open SpatialJets FlagFamily BranchJet FlagConfiguration CriticalProjection FrozenSheets
open scoped unitInterval

variable {m n : SmoothDiagramMovie M}

/-! ## Changing the planar projection with fixed incidences -/

section

/-- A height-preserving ambient motion retaining the pairs of sheets,
the branch set and the rank of ordinary multiple points (F l.587–601). -/
structure Deformation (m : SmoothDiagramMovie M) where
  /-- The jointly smooth family, including a continuation in time. -/
  family : FlagFamily M
  same : Incidence m.surface.stationary family
  rank : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ q : family.multiple (k + 1),
    q.val.1 = s → (∀ i, q.val.2 i ∈ family.core) → family.IsRegularMultipleAtTime s q.val.2
  /-- The motion of the ambient four-space. -/
  ambient : Diffeotopy 𝓘(ℝ, Ambient) ∞ Ambient
  collars : ∃ ε : ℝ, 0 < ε ∧ ∀ u x,
    (x.1.2.2 ≤ ε ∨ 1 - ε ≤ x.1.2.2) → ambient (u, x) = x
  compact : ∃ K : Set Ambient, IsCompact K ∧ ∀ u x, x ∉ K → ambient (u, x) = x
  trace : ∀ u : I, ∀ x, family.embed u x = ambient.timeSlice u (m.surface.embed x)

namespace Deformation

variable (D : Deformation m)

theorem frozen (s : ℝ) : Incidence m.surface.stationary (D.family.freeze s) where
  core := D.same.core
  height := funext fun _ => congrFun D.same.height s
  same _ := D.same.same s
  branch _ := D.same.branch s

/-- A slice of the family with the original physical height (F l.587–601). -/
def surface (s : ℝ) : SmoothMovieSurface M where
  embed := D.family.embed s
  smooth := D.family.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  embedding := D.family.embedding s
  immersion := D.family.immersion s
  compact_band := by
    change IsCompact {x | D.family.height s x ∈ Icc (0 : ℝ) 1}
    rw [← D.same.height]
    exact m.surface.compact_band
  regular_ends := by
    change ∀ x, D.family.height s x = 0 ∨ D.family.height s x = 1 →
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (D.family.height s) x ≠ 0
    rw [← D.same.height]
    exact m.surface.regular_ends

theorem band (s : ℝ) : (D.surface s).band = m.surface.band := by
  change {x | D.family.height s x ∈ Icc (0 : ℝ) 1} = _
  rw [← D.same.height]
  rfl

theorem stationary (s : ℝ) : (D.surface s).stationary = D.family.freeze s := by
  unfold SmoothMovieSurface.stationary
  simp only [D.band]
  have he : m.surface.band = D.family.core := D.same.core
  simp only [he]
  rfl

/-- The movie at an ordinary time of this motion (F l.587–601). -/
def movie (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : SmoothDiagramMovie M where
  surface := D.surface s
  generic := by
    rw [D.stationary]
    apply (D.frozen s).regular m.generic
    intro k hk h₂ q _ hc
    exact D.rank s hs k hk h₂ (freeze.original q) rfl hc

end Deformation

end

/-! ## An ordinary comparison of the initial and final movies -/

section

namespace Deformation

variable (D : Deformation m)

theorem models : OrdinaryFamily.Models D.family where
  level s hs h := by
    refine ⟨D.movie s hs, fun x hx _ => ⟨x, ?_, model_of_germ (EventuallyEq.refl _ _)⟩⟩
    change x ∈ (D.surface s).band
    rw [D.band]
    exact D.same.core.symm.subset hx
  branch s _ x hx hb _ := by
    have hu := D.same.core.symm.subset hx
    have he := (D.same.branch s x hu).mpr hb
    exact (of_stationary m hu he s).of_incidence
      (Eventually.of_forall fun _ => D.same.same _ _ _)
      (Eventually.of_forall fun _ => by rw [D.same.height])

/-- The movie at the end of the motion (F l.587–601). -/
def result : SmoothDiagramMovie M := D.movie 1 (right_mem_Icc.mpr zero_le_one)

theorem relative : m.surface.RealizesIsotopyRelEnds D.result.surface D.ambient := by
  refine ⟨D.collars, D.compact, ?_⟩
  change D.family.embed 1 '' (D.surface 1).band = _
  rw [D.band, SmoothMovieSurface.carrier, Diffeotopy.final_def, Set.image_image]
  exact congrArg (fun f => f '' m.surface.band) (funext (D.trace 1))

/-- The relative motion producing this comparison (F l.587–601). -/
def motion : SmoothDiagramMovie.Motion m D.result :=
  ⟨D.ambient, D.relative, D.family, D.trace, D.same.core.symm⟩

theorem step : m.Step D.result := by
  refine ⟨⟨D.family, fun s hs => D.motion.band ⟨s, hs⟩, D.motion.left, D.motion.right, ?_,
    OrdinaryFamily.generic D.models, fun x _ => (OrdinaryFamily.no_exception D.models x).elim⟩⟩
  obtain ⟨ε, he, hε, hf⟩ := D.motion.collars
  refine ⟨ε, he, hε, fun s hs x _ hx => ?_⟩
  exact (hf 0 ⟨s, hs⟩ x hx).trans (hf 0 0 x hx).symm

end Deformation

end

/-! ## Removing one degenerate branch at a time -/

section

/-- Interior branch points at which the Whitney test fails (F l.587–601). -/
def weak (m : SmoothDiagramMovie M) : Set M :=
  {p | p ∈ m.surface.band ∧ m.surface.height p ∈ Ioo (0 : ℝ) 1 ∧
    m.surface.stationary.IsBranch 0 p ∧ ¬Whitney m.surface.stationary 0 p}

theorem finite_weak (m : SmoothDiagramMovie M) : (weak m).Finite :=
  (finite_branches m).subset fun _ h => ⟨h.1, h.2.2.1⟩

/-- The resolution changes just one of the branch germs (F l.587–601). -/
structure Resolves (D : Deformation m) (p : M) : Prop where
  whitney : Whitney D.family 1 p
  other : ∀ x ∈ m.surface.band, m.surface.stationary.IsBranch 0 x → x ≠ p →
    D.family.embed 1 =ᶠ[𝓝 x] m.surface.embed

theorem Resolves.fewer {D : Deformation m} (h : Resolves D p) (hp : p ∈ weak m) :
    weak D.result ⊂ weak m := by
  refine ⟨?_, fun he => (he hp).2.2.2 h.whitney⟩
  rintro x ⟨hx, hi, hb, hn⟩
  change x ∈ (D.surface 1).band at hx
  rw [D.band] at hx
  change D.family.height 1 x ∈ Ioo (0 : ℝ) 1 at hi
  rw [← D.same.height] at hi
  have h₁ : m.surface.stationary.IsBranch 0 x := (D.same.branch 1 x hx).mpr hb
  refine ⟨hx, hi, h₁, fun hw => hn ?_⟩
  have hx' : x ≠ p := by rintro rfl; exact hn h.whitney
  obtain ⟨a⟩ := model_of_germ (B := D.family) (C := m.surface.stationary) (s := 1) (t := 0)
    (h.other x hx h₁ hx')
  exact (show Whitney D.family 1 x from hw.transport a)

/-- Local resolution for the branch germs of ordinary movies (F l.587–601). -/
def Resolvable (M : Type*) [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] :
    Prop :=
  ∀ (m : SmoothDiagramMovie M) (p : M), p ∈ weak m → ∃ D : Deformation m, Resolves D p

open SmoothDiagramMovie

/-- Resolve one branch and continue on the movie with fewer weak
branches. The same induction applies with or without a prescribed
normal equation (F l.587–601). -/
theorem Resolvable.induction (h : Resolvable M) (P : SmoothDiagramMovie M → Prop)
    (base : ∀ m, Transverse m → P m)
    (step : ∀ m (D : Deformation m), P D.result → P m) (m : SmoothDiagramMovie M) : P m := by
  generalize he : (weak m).ncard = k
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    by_cases he' : (weak m).Nonempty
    · obtain ⟨p, hp⟩ := he'
      obtain ⟨D, hD⟩ := h m p hp
      exact step m D (ih _ ((ncard_lt_ncard (hD.fewer hp) (finite_weak m)).trans_eq he)
        D.result rfl)
    apply base
    intro p hp hi hb
    by_contra hn
    exact he' ⟨p, hp, hi, hb, hn⟩

theorem Resolvable.normalize (h : Resolvable M) (m : SmoothDiagramMovie M) :
    ∃ n, Transverse n ∧ m.surface.IsotopicRelEnds n.surface ∧ Relation.EqvGen Step m n := by
  induction m using h.induction with
  | base m hm => exact ⟨m, hm, SmoothMovieSurface.IsotopicRelEnds.refl _, .refl _⟩
  | step m D ih =>
    obtain ⟨n, hn, hn', e⟩ := ih
    exact ⟨n, hn, SmoothMovieSurface.IsotopicRelEnds.trans ⟨_, D.relative⟩ hn',
      .trans _ _ _ (.rel _ _ D.step) e⟩

theorem Resolvable.complete (h : Resolvable M) : Complete (M := M) := by
  intro m n hi
  obtain ⟨l, hl, h₁, e₁⟩ := h.normalize m
  obtain ⟨r, hr, h₂, e₂⟩ := h.normalize n
  exact .trans _ _ _ e₁ (.trans _ _ _ (hl.comparison hr (h₁.symm.trans (hi.trans h₂)))
    (.symm _ _ e₂))

end

end ExoticS4.Movie.BranchEnd
