module

public import ExoticS4.Lib.Movie.FlagStationaryRegular
public import ExoticS4.Lib.Movie.FlagSubinterval
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-! # Subdividing a relative movie isotopy (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Relative ambient motions and their intermediate movies -/

namespace ExoticS4.Movie.SmoothDiagramMovie

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M}

/-- A relative ambient isotopy together with its smooth family continued
in outer time. No genericity is imposed on the intermediate projections
(F l.587–601, Carter–Rieger–Saito Theorem 3.3.3). -/
structure Motion (m n : SmoothDiagramMovie M) where
  /-- The ambient motion, relative to the two physical end collars (F l.587–598). -/
  motion : Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace
  relative : m.surface.RealizesIsotopyRelEnds n.surface motion
  /-- A smooth continuation in outer time of these embeddings (F l.587–601). -/
  family : FlagFamily M
  trace : ∀ t : I, ∀ p, family.embed t p = motion.timeSlice t (m.surface.embed p)
  core : family.core = m.surface.band

namespace Motion

variable (D : Motion m n)

theorem left : D.family.embed 0 '' D.family.core = m.surface.carrier := by
  have e : D.family.embed 0 = m.surface.embed := funext fun p =>
    (D.trace 0 p).trans ((D.motion.timeSlice_apply 0 _).trans (D.motion.apply_zero _))
  rw [e, D.core]
  rfl

theorem image (t : I) :
    D.family.embed t '' D.family.core = D.motion.timeSlice t '' m.surface.carrier := by
  rw [D.core, SmoothMovieSurface.carrier, Set.image_image, funext (D.trace t)]

theorem right : D.family.embed 1 '' D.family.core = n.surface.carrier :=
  (D.image 1).trans (by rw [← D.motion.final_def]; exact D.relative.2.2.symm)

/-- A fixed end collar is also fixed by the inverse time slices, so a
moving point cannot enter it (F l.587–601). -/
theorem collars : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ (t u : I) p,
    (D.family.height t p ≤ ε ∨ 1 - ε ≤ D.family.height t p) →
    D.family.embed u p = m.surface.embed p := by
  obtain ⟨δ, hd, hf⟩ := D.relative.1
  let ε := min δ (1 / 4)
  refine ⟨ε, lt_min hd (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro t u p hp
  have hc : (D.family.embed t p).1.2.2 ≤ δ ∨ 1 - δ ≤ (D.family.embed t p).1.2.2 :=
    hp.imp (fun h => h.trans (min_le_left _ _))
      fun h => (sub_le_sub_left (min_le_left _ _) _).trans h
  have he : D.family.embed t p = m.surface.embed p :=
    (D.motion.timeSlice t).injective (((D.motion.timeSlice_apply _ _).trans (hf t _ hc)).trans
      (D.trace t p))
  rw [D.trace, ← he]
  exact (D.motion.timeSlice_apply _ _).trans (hf u _ hc)

theorem band (t : I) (p : M) :
    p ∈ D.family.core ↔ D.family.height t p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨ε, he, _, hf⟩ := D.collars
  rw [D.core]
  by_cases h : m.surface.height p ∈ Icc (0 : ℝ) 1
  · refine iff_of_true h ?_
    by_contra hn
    have hout : D.family.height t p ≤ ε ∨ 1 - ε ≤ D.family.height t p := by
      rcases not_and_or.mp hn with hl | hr
      · exact .inl ((not_le.mp hl).le.trans he.le)
      · exact .inr ((sub_le_self _ he.le).trans (not_le.mp hr).le)
    exact hn (by change (D.family.embed t p).1.2.2 ∈ _; rw [hf t t p hout]; exact h)
  · have e : D.family.height 0 p = m.surface.height p :=
      congrArg (fun x : FlagAmbientSpace => x.1.2.2)
        ((D.trace 0 p).trans ((D.motion.timeSlice_apply 0 _).trans (D.motion.apply_zero _)))
    have hout : D.family.height (0 : I) p ≤ ε ∨ 1 - ε ≤ D.family.height (0 : I) p := by
      rw [show ((0 : I) : ℝ) = 0 from rfl, e]
      rcases not_and_or.mp h with hl | hr
      · exact .inl ((not_le.mp hl).le.trans he.le)
      · exact .inr ((sub_le_self _ he.le).trans (not_le.mp hr).le)
    change _ ↔ (D.family.embed t p).1.2.2 ∈ _
    rw [hf 0 t p hout]
    rfl

theorem regular_ends (t : I) (p : M)
    (hp : D.family.height t p = 0 ∨ D.family.height t p = 1) :
    ¬D.family.IsHeightCritical t p := by
  obtain ⟨ε, he, _, hf⟩ := D.collars
  have hc : Continuous (D.family.height t) :=
    (D.family.embedding t).continuous.fst.snd.snd
  have hn : ∀ᶠ q in 𝓝 p, D.family.height t q ≤ ε ∨ 1 - ε ≤ D.family.height t q := by
    rcases hp with h | h
    · exact (hc.continuousAt.eventually (gt_mem_nhds (h.trans_lt he))).mono fun _ h =>
        .inl h.le
    · exact (hc.continuousAt.eventually
        (lt_mem_nhds ((sub_lt_self _ he).trans_eq h.symm))).mono fun _ h => .inr h.le
  have eqn : D.family.height t =ᶠ[𝓝 p] m.surface.height :=
    hn.mono fun q h => congrArg (fun x : FlagAmbientSpace => x.1.2.2) (hf t t q h)
  unfold FlagFamily.IsHeightCritical
  rw [eqn.mfderiv_eq]
  exact m.surface.height_regular_at_end _ (eqn.self_of_nhds ▸ hp)

end Motion

end ExoticS4.Movie.SmoothDiagramMovie

/-! ## Subdivision of a generic projection–height family -/

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M} (D : Motion m n)

open FlagFamily

/-- The intermediate surface, with the original continuation through the two
physical end levels (F l.587–601). -/
def surface (t : I) : SmoothMovieSurface M where
  embed := D.family.embed t
  smooth := D.family.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  embedding := D.family.embedding t
  immersion := D.family.immersion t
  compact_band := by
    change IsCompact {p | D.family.height t p ∈ Icc (0 : ℝ) 1}
    simp only [← D.band, ofPred_mem_eq]
    exact D.family.compact_core
  regular_ends := D.regular_ends t

theorem surface_band (t : I) : (D.surface t).band = D.family.core :=
  Set.ext fun p => (D.band t p).symm

theorem surface_carrier (t : I) :
    (D.surface t).carrier = D.family.embed t '' D.family.core := by
  rw [SmoothMovieSurface.carrier, D.surface_band]
  rfl

theorem stationary (t : I) : (D.surface t).stationary = D.family.freeze t := by
  unfold SmoothMovieSurface.stationary
  simp only [D.surface_band]
  rfl

/-- At a regular cut the intermediate movie satisfies the ordinary incidence
tests on its entire compact band (F l.587–601). -/
def slice (hg : FlagGeneric D.family) (t : I) (ht : D.family.IsNonexceptional t) :
    SmoothDiagramMovie M where
  surface := D.surface t
  generic := by
    rw [D.stationary]
    exact regular_freeze (hg.ordinary_slice _ t.property ht)

variable {a b : ℝ} {l r : SmoothDiagramMovie M}

/-- A subinterval with ordinary ends and at most one exceptional configuration
gives the analytic geometric comparison on the actual surfaces (F l.599–601). -/
def comparison (hg : FlagGeneric D.family) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h₀ : D.family.IsNonexceptional a) (h₁ : D.family.IsNonexceptional b)
    (hu : ∀ p q : ExceptionalPoint D.family, p.parameter ∈ Ioo a b → q.parameter ∈ Ioo a b → p = q)
    (hl : D.family.embed a '' D.family.core = l.surface.carrier)
    (hr : D.family.embed b '' D.family.core = r.surface.carrier) :
    ElementaryComparison l r where
  family := D.family.subinterval a b
  band t ht := D.band ⟨elapsed a b t,
    ⟨ha.trans (elapsed_mem hab ht).1, (elapsed_mem hab ht).2.trans hb⟩⟩
  left := by
    change D.family.embed (elapsed a b 0) '' D.family.core = _
    rwa [elapsed_zero]
  right := by
    change D.family.embed (elapsed a b 1) '' D.family.core = _
    rwa [elapsed_one]
  collars := by
    obtain ⟨ε, he, hε, hc⟩ := D.collars
    refine ⟨ε, he, hε, ?_⟩
    intro t ht p _ hp
    change D.family.height (elapsed a b 0) p ≤ ε ∨ 1 - ε ≤ D.family.height (elapsed a b 0) p at hp
    change D.family.embed (elapsed a b t) p = D.family.embed (elapsed a b 0) p
    rw [elapsed_zero] at hp ⊢
    let u : I := ⟨a, ha, hab.le.trans hb⟩
    let v : I := ⟨elapsed a b t, ha.trans (elapsed_mem hab ht).1, (elapsed_mem hab ht).2.trans hb⟩
    exact (hc u v p hp).trans (hc u u p hp).symm
  generic := generic_subinterval hg ha hab hb h₀ h₁
  unique_exception := one_event ha hab hb hu

/-- The full unframed geometric comparison follows from genericity of
a single continued relative motion. The intermediate movies are constructed
from its slices (CRS Theorem 3.3.3, F l.599–601). -/
theorem eqvGen (hg : FlagGeneric D.family) : Relation.EqvGen Step m n := by
  let P (s t : ℝ) := ∀ l r : SmoothDiagramMovie M,
    D.family.embed s '' D.family.core = l.surface.carrier →
    D.family.embed t '' D.family.core = r.surface.carrier → Relation.EqvGen Step l r
  suffices h : P 0 1 from h m n D.left D.right
  apply subdivide hg P
  · intro a b ha hab hb h₀ h₁ hu l r hl hr
    exact .rel _ _ ⟨D.comparison hg ha hab hb h₀ h₁ hu hl hr⟩
  · intro a t b ha hat htb hb ht hl hr l r hu hv
    let u : I := ⟨t, ha.trans hat.le, htb.le.trans hb⟩
    let x := D.slice hg u ht
    have e : D.family.embed t '' D.family.core = x.surface.carrier :=
      (D.surface_carrier u).symm
    exact .trans _ x _ (hl l x hu e) (hr x r e hv)

end ExoticS4.Movie.SmoothDiagramMovie.Motion

/-! ## Smooth continuation of a relative isotopy -/

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M} (D : Motion m n)

local notation "V" => FlagAmbientSpace

/-- Stop on the initial and final quarters of the parameter interval
(F l.587–601). -/
def stoppedTime : C^∞⟮𝓡∂ 1, I; 𝓡∂ 1, I⟯ :=
  ⟨fun t => collaredSmoothTransitionUnit t,
    (contMDiff_collaredSmoothTransitionUnit le_rfl).comp
      (contMDiff_subtypeVal_Icc (x := 0) (y := 1))⟩

theorem stoppedTime_zero : stoppedTime 0 = 0 :=
  collaredSmoothTransitionUnit_eq_zero_of_le (by norm_num)

theorem stoppedTime_one : stoppedTime 1 = 1 :=
  collaredSmoothTransitionUnit_eq_one_of_ge (by norm_num)

variable (Φ : Diffeotopy 𝓘(ℝ, V) ∞ V)

theorem stopped_final : (Φ.reparam stoppedTime).final = Φ.final := by
  rw [Φ.final_reparam, stoppedTime_zero, stoppedTime_one, Φ.timeSlice_zero, Φ.final_def]
  rfl

/-- The jointly smooth family on the continued surface, constant in the
parameter near both ends of the isotopy (F l.587–601). -/
def continuedFamily (m : SmoothDiagramMovie M) : FlagFamily M where
  embed t p := Φ.timeSlice (collaredSmoothTransitionUnit t) (m.surface.embed p)
  smooth := by
    simp only [Diffeotopy.timeSlice_apply]
    exact Φ.contMDiff.comp
      (((contMDiff_collaredSmoothTransitionUnit le_rfl).comp contMDiff_fst).prodMk
        (m.surface.smooth.comp contMDiff_snd))
  embedding t := (Φ.timeSlice _).toHomeomorph.isEmbedding.comp m.surface.embedding
  immersion t p := ((Φ.timeSlice _).mfderiv_diffeomorph_comp_injective_iff
    (K := 𝓘(ℝ, FlagSourcePlane)) (by simp)).mpr (m.surface.immersion p)
  core := m.surface.band
  compact_core := m.surface.compact_band

/-- Extend the given motion without altering the final ambient diffeomorphism,
its compact support bound, or its fixed physical collars (F l.587–601). -/
def ofIsotopy (h : m.surface.RealizesIsotopyRelEnds n.surface Φ) : Motion m n where
  motion := Φ.reparam stoppedTime
  relative := by
    obtain ⟨⟨ε, he, hf⟩, ⟨K, hk, hs⟩, hr⟩ := h
    exact ⟨⟨ε, he, fun t x hx =>
      (Φ.reparam_apply_of_map_zero stoppedTime_zero _).trans (hf _ _ hx)⟩,
      ⟨K, hk, fun t x hx =>
        (Φ.reparam_apply_of_map_zero stoppedTime_zero _).trans (hs _ _ hx)⟩,
      by rwa [stopped_final]⟩
  family := continuedFamily Φ m
  trace t p := by
    rw [Diffeotopy.timeSlice_apply, Φ.reparam_apply_of_map_zero stoppedTime_zero]
    exact Φ.timeSlice_apply _ _
  core := rfl

end ExoticS4.Movie.SmoothDiagramMovie.Motion
