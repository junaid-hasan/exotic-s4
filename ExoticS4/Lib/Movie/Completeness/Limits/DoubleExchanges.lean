module

public import ExoticS4.Lib.Movie.Completeness.Limits.Supports

/-! # Double extrema in distant exchanges (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {j p : M} {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## A third limiting sheet forces Morse height on the chosen pair -/

section

namespace Approach

variable {A : Approach G} {D : Test} {a b : A.Sheet}

/-- The first two sheets of an ordered triple (F l.587–601). -/
def firstTwo : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc, Fin.castSucc_injective _⟩

/-- The first and last sheets of an ordered triple (F l.587–601). -/
def outerTwo : Fin 2 ↪ Fin 3 :=
  ⟨![(0 : Fin 3), 2], by intro i j he; fin_cases i <;> fin_cases j <;> simp_all⟩

theorem outer_ne : range outerTwo ≠ range firstTwo := by
  intro he
  have hx : outerTwo 1 ∈ range firstTwo := he ▸ mem_range_self _
  obtain ⟨i, hi⟩ := hx
  fin_cases i <;> contradiction

theorem Double.no_still (h : Double a b) (he : b.center ≠ a.center) :
    ¬B.IsTransverseStillPair A.t ![a.center, b.center] := by
  let q : B.multiple 2 := ⟨_, pair_mem he.symm h.cross.same.limit⟩
  exact fun ht => h.not_still (q := q) rfl (Setup.still_regular ht).1 ht

theorem Double.extra (h : Double a b) (he : b.center ≠ a.center)
    (hp : p ∈ B.core) (ha : p ≠ a.center) (hb : p ≠ b.center)
    (hh : B.projection A.t a.center = B.projection A.t p) :
    G.active A.t a.center ∧ B.IsTransverseStillPair A.t ![a.center, p] ∧
    ∃ q : B.multiple 2, q.val = (A.t, ![a.center, b.center]) ∧
      regularDouble q := by
  let z : B.multiple 3 := ⟨_, triple_mem he ha hb h.cross.same.limit hh⟩
  have hc : ∀ i, z.val.2 i ∈ B.core := by
    intro i
    fin_cases i
    · exact a.core
    · exact b.core
    · exact hp
  have e₁ : z.val.2 ∘ firstTwo = ![a.center, b.center] := funext fun i => by fin_cases i <;> rfl
  have e₂ : z.val.2 ∘ outerTwo = ![a.center, p] := funext fun i => by fin_cases i <;> rfl
  have hm : G.active A.t a.center := by
    by_contra hn
    have hf := frozen_stills (q := z) (frozen_tangents (A := A) (q := z) rfl hc hn) firstTwo
    rw [e₁] at hf
    exact h.no_still he hf
  obtain ⟨_, hn, hi, hr⟩ := A.controls.triple z (all_active hm)
  have h₁ := hr firstTwo
  rw [e₁] at h₁
  let q : B.multiple 2 := ⟨_, pair_mem he.symm h.cross.same.limit⟩
  have hq (i) : ¬B.IsBranch A.t (q.val.2 i) ∧ ¬B.IsHeightCritical A.t (q.val.2 i) := by
    have hx := hi (firstTwo i)
    change ¬B.IsBranch z.val.1 ((z.val.2 ∘ firstTwo) i) ∧
      ¬B.IsHeightCritical z.val.1 ((z.val.2 ∘ firstTwo) i) at hx
    rw [e₁] at hx
    exact hx
  obtain ⟨D⟩ := double_chart (p := q) h₁
  have hz := h.critical.limit D.chart rfl Subset.rfl
  rw [(Chart.jac_fibre D).eq_of_nhds] at hz
  obtain ⟨w, hw, hw', ht⟩ := horizontal_of_fibre D (fun i => (hq i).1) hz
  have hw₁ (i) : w ∈ (B.projectedTangent z.val.1 (z.val.2 (firstTwo i))).range := by
    change w ∈ (B.projectedTangent z.val.1 ((z.val.2 ∘ firstTwo) i)).range
    rw [e₁]
    exact ht i
  have ho := other_stills hi hn hw hw' hw₁ outerTwo outer_ne
  rw [e₂] at ho
  refine ⟨hm, ho, q, rfl, hq, D, hz, ?_⟩
  intro h₂
  have hv := all_active (q := q) hm
  obtain ⟨_, hr, hf, _⟩ := A.controls.double q hv
  have hu := HeightCusp.cusp D h₁ (fun i => (hq i).1) (fun i => (hq i).2) hr hf hz h₂
  have hp' := (all_active (q := z) hm) 2
  obtain ⟨i, hi⟩ := full_local (G.local_cusp hv hq D hu) hp' (by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hh.symm
    · exact hh.symm.trans h.cross.same.limit)
  fin_cases i
  · exact ha hi.symm
  · exact hb hi.symm

end Approach

end

/-! ## Limiting pairs and extra sheets of equal projection -/

section

namespace Approach

variable {A : Approach G} {D : Test} {a b d e : A.Sheet}

theorem Double.second (h : Double a b) (k : Double d e) (ha : d.center = a.center) :
    e.center = b.center := by
  have hp := h.cross.same.limit
  have hq := k.cross.same.limit
  rw [ha] at hq
  by_cases he : b.center = a.center
  · obtain ⟨hm, hl⟩ := h.collapsed he
    have hd : G.active A.t d.center := ha.symm ▸ hm
    exact (show e.center = a.center from full_local hl (k.cross.same.tie.moving hd)
      (by rintro _ rfl; exact hq.symm)).trans he.symm
  by_cases hf : e.center = d.center
  · obtain ⟨hm, hl⟩ := k.collapsed hf
    rw [ha] at hm hl
    exact (he (full_local hl (h.cross.same.tie.moving hm)
      (by rintro _ rfl; exact hp.symm))).elim
  by_contra hn
  have hs := (h.extra he e.core (ha ▸ hf) hn hq).2.1
  apply k.no_still hf
  rwa [ha]

theorem Double.no_tie (h : Double a b) (k : Double d e) (ha : d.center = a.center)
    (ht : Tie a d) (hn : Different a d) (hm : Different a e) : False :=
  no_pair_tie h.cross h.critical k.critical ha (h.second k ha) ht hn hm

theorem Double.morse_extra (h : Double a b) (he : b.center ≠ a.center)
    (hp : p ∈ B.core) (ha : p ≠ a.center) (hb : p ≠ b.center)
    (hh : B.projection A.t a.center = B.projection A.t p) :
    Fits a {a.center, b.center} ∧
      ∃ q : B.multiple 2, q.val = (A.t, ![a.center, b.center]) ∧
        ∃ D : FlagDoubleTimeChart B q, IsMorseDoubleHeight (D.chart.height B 0) := by
  obtain ⟨hm, _, q, hq, hi, D, hd⟩ := h.extra he hp ha hb hh
  have hv := hi 0
  have hv' := hi 1
  have hr := G.fixed_double (q := q) (all_active (by rw [hq]; exact hm)) D
  rw [hq] at hv hv' hr
  exact ⟨h.fits he hm hr hv.2 hv'.2, q, hq, D, hd⟩

theorem Double.no_fourth (h : Double a b) (he : b.center ≠ a.center)
    {q : M} (hp : p ∈ B.core) (ha : p ≠ a.center) (hb : p ≠ b.center)
    (hh : B.projection A.t a.center = B.projection A.t p)
    (h₁ : q ≠ a.center) (h₂ : q ≠ b.center)
    (ht : B.projection A.t a.center = B.projection A.t q) : q = p := by
  have hm := (h.morse_extra he hp ha hb hh).1
  have act {x : M} (h : B.projection A.t a.center = B.projection A.t x) : G.active A.t x :=
    (congrArg (G.moving A.t) (congrArg SpatialJets.ht h)).mp hm.moving
  have hu := G.extra hm.site (act hh) (fun hd => Or.elim hd ha hb) (by
    rintro _ (rfl | rfl)
    · exact hh.symm
    · exact hh.symm.trans h.cross.same.limit)
  have hv := full_local hu (act ht) (by
    rintro _ (rfl | rfl | rfl)
    · exact ht.symm.trans hh
    · exact ht.symm
    · exact ht.symm.trans h.cross.same.limit)
  exact Or.resolve_right hv fun h => Or.elim h h₁ h₂

end Approach

end

/-! ## A double extremum and another sheet of the same projection -/

section

namespace Approach

variable {A : Approach G} {D : Test} {a b d e : A.Sheet}

/-- Nondegenerate fixed-time height at the limiting ordered pair (F l.587–601). -/
def MorsePair (a b : A.Sheet) : Prop :=
  ∃ q : B.multiple 2, q.val = (A.t, ![a.center, b.center]) ∧
    ∃ D : FlagDoubleTimeChart B q, IsMorseDoubleHeight (D.chart.height B 0)

theorem MorsePair.swap (h : MorsePair a b) : MorsePair b a := by
  obtain ⟨q, hq, D, hD⟩ := h
  let D' : FlagDoubleTimeChart B (Chart.reverse B q) :=
    ⟨Chart.permute (Equiv.swap 0 1) D.chart, D.time_eq⟩
  exact ⟨Chart.reverse B q, Chart.reverse_val hq, D',
    (congrArg IsMorseDoubleHeight (Chart.permute_height (Equiv.swap 0 1) D.chart 0)).mpr hD⟩

theorem MorsePair.same (h : MorsePair a b) (ha : Double a b) (hd : Cross d e)
    (h₁ : d.center = a.center) (h₂ : e.center = b.center) (he : Tie a d) :
    ∀ᶠ n in A.along, a.point n = d.point n ∧ b.point n = e.point n := by
  obtain ⟨_, hq, _, hm⟩ := h
  exact same_pair hq hm ha.critical hd h₁ h₂ he

theorem Cross.morse (h : Cross a b) (he : b.center ≠ a.center)
    (hb : B.IsBranch A.t a.center) : MorsePair a b := by
  obtain ⟨q, hq, _, hd⟩ := (h.mixed he hb).2.2.2.2
  exact ⟨q, hq, hd⟩

theorem Double.no_internal (h : Double a b) (he : b.center = a.center)
    (hd : d.center ≠ a.center) (hp : B.projection A.t a.center = B.projection A.t d.center) :
    False := by
  obtain ⟨hm, hl⟩ := h.collapsed he
  have ht : G.active A.t d.center :=
    (congrArg (G.moving A.t) (congrArg SpatialJets.ht hp)).mp hm
  exact hd (full_local hl ht (by rintro _ rfl; exact hp.symm))

theorem Double.no_triple (h : Double a b) (ht : Triple a b d) : False := by
  by_cases he : b.center = a.center
  · exact h.no_internal he (ht.separate he) ht.ad.same.limit
  by_cases ha : d.center = a.center
  · have hm := ht.ab.morse he (ht.ad.branch ha)
    obtain ⟨n, hn, h₁, _⟩ := (ht.ad.different.and
      (hm.same h ht.bd.symm ha rfl ht.ad.same.tie)).exists
    exact hn h₁
  by_cases hb : d.center = b.center
  · have hm := ht.ab.symm.morse (Ne.symm he) (ht.bd.branch hb)
    obtain ⟨n, hn, h₁, _⟩ := (ht.bd.different.and
      (hm.same h.swap ht.ad.symm hb rfl ht.bd.same.tie)).exists
    exact hn h₁
  have hu := (h.morse_extra he d.core ha hb ht.ad.same.limit).1
  exact Or.elim (hu.full ht.ad.same) ha hb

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

open SpatialJets CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {p : M}

open SmoothDiagramMovie.Motion Confluence EventEquations

variable {G : Setup B}

/-! ## The support of a triple near a partial diagonal -/

section

namespace Approach

variable {A : Approach G} {a b d e : A.Sheet} {U : Set M} {f : A.Sheet}

theorem local_member (h : G.Local A.t U) (ha : LevelSite a U) (hm : G.active A.t a.center)
    (hp : B.projection A.t a.center = B.projection A.t p) : p ∈ U := by
  have ht : G.active A.t p :=
    (congrArg (G.moving A.t) (congrArg SpatialJets.ht hp)).mp hm
  exact full_local h ht fun y hy => hp.symm.trans (ha.projected y hy)

theorem Triple.saturated (h : Triple a b d) (hs : ¬Separate a b d)
    (hp : B.projection A.t a.center = B.projection A.t p) :
    p ∈ ({a.center, b.center, d.center} : Set M) := by
  by_cases he : b.center = a.center
  · have hh := h.local_mixed he
    refine local_member ?_ h.site hh.1 hp
    rw [he, Set.insert_idem]
    exact hh.2
  by_cases hf : d.center = a.center
  · have hh := h.flip.local_mixed hf
    refine local_member ?_ h.site hh.1 hp
    rw [hf, Set.pair_comm b.center, Set.insert_idem]
    exact hh.2
  have hg : d.center = b.center := by_contra fun h => hs ⟨he, hf, h⟩
  obtain ⟨ha, hl⟩ := h.rotate.local_mixed hg
  refine local_member ?_ h.site (h.ab.same.tie.symm.moving ha) hp
  rw [hg, Set.insert_eq_of_mem (mem_singleton b.center), Set.pair_comm]
  exact hl

theorem Triple.some_other (h : Triple a b d) :
    ∃ y : A.Sheet, Cross a y ∧ y.center ≠ a.center := by
  by_cases he : b.center = a.center
  · exact ⟨d, h.ad, h.separate he⟩
  · exact ⟨b, h.ab, he⟩

theorem Double.other (h : Double a b) (k : Triple d e f) (hc : d.center = a.center) :
    b.center ≠ a.center ∧ (e.center = b.center ∨ f.center = b.center) := by
  have hb : b.center ≠ a.center := by
    obtain ⟨y, hy, hn⟩ := k.some_other
    have he := hy.same.limit
    rw [hc] at he hn
    exact fun h₀ => h.no_internal h₀ hn he
  refine ⟨hb, ?_⟩
  have he := h.cross.same.limit
  by_cases hs : Separate d e f
  · by_contra! hn
    obtain ⟨h₁, h₂, h₃⟩ := hs
    have hp := k.ab.same.limit
    have hq := k.ad.same.limit
    rw [hc] at h₁ h₂ hp hq
    exact h₃ (h.no_fourth hb e.core h₁ hn.1 hp h₂ hn.2 hq)
  rw [← hc] at he
  have hh := k.saturated hs he
  rcases hh with h₁ | h₁ | h₁
  · exact (hb (h₁.trans hc)).elim
  · exact .inl h₁.symm
  · exact .inr h₁.symm

end Approach

end

/-! ## Exclusion of double and triple ties at intersecting support -/

section

namespace Approach

variable {A : Approach G} {a b d e : A.Sheet} {U : Set M} {f : A.Sheet}

theorem Double.aligned (h : Double a b) (k : Triple d e f) (hc : d.center = a.center)
    (hb : b.center ≠ a.center) (he : e.center = b.center) : MorsePair a b := by
  by_cases ha : f.center = d.center
  · exact h.cross.morse hb (hc ▸ k.ad.branch ha)
  by_cases hf : f.center = e.center
  · exact (h.cross.symm.morse hb.symm (he ▸ k.bd.branch hf)).swap
  have hp := k.ad.same.limit
  rw [hc] at ha hp
  rw [he] at hf
  exact (h.morse_extra hb f.core ha hf hp).2

theorem Double.no_triple_tie (h : Double a b) (k : Triple d e f) (hc : d.center = a.center)
    (ht : Tie a d) (hn : Different a d) : False := by
  obtain ⟨hb, he | he⟩ := h.other k hc
  · obtain ⟨n, hn, he, _⟩ := (hn.and ((h.aligned k hc hb he).same h k.ab hc he ht)).exists
    exact hn he
  · obtain ⟨n, hn, he, _⟩ := (hn.and ((h.aligned k.flip hc hb he).same h k.ad hc he ht)).exists
    exact hn he

theorem no_mixed_tie
    (hp : CriticalPair a a (closure (B.multiple 2)))
    (k : Triple d e f) (hc : d.center = a.center) (he : e.center = d.center)
    (ht : Tie a d) : False := by
  obtain ⟨β, _, _, hr⟩ := (k.mixed he).2.2.2.1
  obtain ⟨U, hU, hi⟩ := β.exists_pair_neighborhood hr
  have h₁ := pair_tends a a
  have h₂ := pair_tends d e
  rw [← hc] at h₁
  rw [he] at h₂
  have eq : ![d.center, d.center] = fun _ : Fin 2 => d.center :=
    funext fun i => by fin_cases i <;> rfl
  rw [eq] at h₁ h₂
  unfold CriticalPair Seen at hp
  obtain ⟨n, ⟨y, hy, _⟩, ha, hb, hm, ht, hn⟩ := (hp.and ((h₁.eventually_mem hU).and
    ((h₂.eventually_mem hU).and (k.ab.member.and (ht.and k.ab.different))))).exists
  have hu := hi y ⟨_, subset_closure hm⟩ (hy.symm ▸ ha) hb (by rw [hy])
    (by rw [hy]; exact ht)
  rw [hy] at hu
  apply hn
  rcases hu with h | ⟨h₁, h₂⟩
  · exact (congrFun h 0).symm.trans (congrFun h 1)
  · exact h₂.symm.trans h₁

theorem Branch.no_triple_tie (h : Branch a)
    (hp : CriticalPair a a (closure (B.multiple 2)))
    (k : Triple d e f) (hc : d.center = a.center) (ht : Tie a d) : False := by
  rcases k.branch (hc.symm ▸ h.limit) with he | he
  · exact no_mixed_tie hp k hc he ht
  · exact no_mixed_tie hp k.flip hc he ht

end Approach

end

end ExoticS4.Movie.EventLimits
