module

public import ExoticS4.Lib.Movie.FlagStationaryRegular
public import ExoticS4.Lib.Movie.FlagFiniteSubdivision

/-! # Relative ambient motions and their intermediate movies (F l.587–601). -/

@[expose] public noncomputable section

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
