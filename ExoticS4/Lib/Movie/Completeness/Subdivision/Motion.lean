module

public import ExoticS4.Lib.Movie.Completeness.Subdivision.Stationary
public import ExoticS4.Lib.Movie.Completeness.Subdivision.Restriction
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import ExoticS4.Lib.Movie.RelativeFlagFamily
public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-! # Relative movies and supported perturbations (F l.587–601). -/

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

/-! ## An ambient perturbation preserving the two parameter ends -/

namespace ExoticS4.Movie

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti
open scoped NNReal unitInterval

local notation "V" => FlagAmbientSpace

/-- A smooth space-time displacement fixing the parameter ends and both
physical collars. The joint derivative bound ensures that it acts by a
diffeomorphism on the cylinder (F l.587–601). -/
structure RelativeDisplacement (u : ℝ × V → V) : Prop where
  smooth : ContDiff ℝ ∞ u
  small : ∀ q, ‖fderiv ℝ u q‖ ≤ 1 / 2
  compact : HasCompactSupport u
  left : ∀ x, u (0, x) = 0
  right : ∀ x, u (1, x) = 0
  collars : ∃ ε : ℝ, 0 < ε ∧ ∀ t x, x.1.2.2 ≤ ε ∨ 1 - ε ≤ x.1.2.2 → u (t, x) = 0

namespace RelativeDisplacement

variable {u : ℝ × V → V} (h : RelativeDisplacement u)

include h in
theorem lip : LipschitzWith (1 / 2 : ℝ≥0) u :=
  lipschitzWith_of_nnNorm_fderiv_le (h.smooth.differentiable (by simp))
    fun q => by exact_mod_cast h.small q

include h in
theorem spatial (s : ℝ) : ∃ φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ⇑φ = fun y => y + u (s, y) := by
  have hl : LipschitzWith (1 / 2 : ℝ≥0) (fun y => u (s, y)) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y => by
      simpa [Prod.dist_eq] using h.lip.dist_le_mul (s, x) (s, y)
  exact ⟨hl.idAddDiffeomorph (by norm_num)
    (h.smooth.comp (contDiff_const.prodMk contDiff_id)) (by simp),
      LipschitzWith.coe_idAddDiffeomorph _ _ _ _⟩

include h in
theorem joint : LipschitzWith (1 / 2 : ℝ≥0) (fun z => ((0, u z) : ℝ × V)) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y => by
    simpa [Prod.dist_eq] using h.lip.dist_le_mul x y

/-- The ambient diffeomorphism retaining outer time (F l.587–601). -/
def total : (ℝ × V) ≃ₘ^∞⟮𝓘(ℝ, ℝ × V), 𝓘(ℝ, ℝ × V)⟯ (ℝ × V) :=
  h.joint.idAddDiffeomorph (by norm_num) (contDiff_const.prodMk h.smooth) (by simp)

theorem total_apply (z : ℝ × V) : h.total z = (z.1, z.2 + u z) := by
  rw [total, LipschitzWith.coe_idAddDiffeomorph]
  change z + (0, u z) = _
  exact Prod.ext (add_zero _) rfl

theorem inverse_fst (z : ℝ × V) : (h.total.symm z).1 = z.1 :=
  (congrArg Prod.fst (h.total_apply (h.total.symm z))).symm.trans
    (congrArg Prod.fst (h.total.apply_symm_apply z))

/-- The actual smooth diffeotopy of the ambient space, including the
jointly smooth inverse on the cylinder (F l.587–601). -/
def motion : Diffeotopy 𝓘(ℝ, V) ∞ V :=
  have hinc : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ × V) ∞
      (fun p : I × V => ((p.1 : ℝ), p.2)) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd
  { toDiffeomorph :=
      { toFun := fun p => (p.1, p.2 + u (p.1, p.2))
        invFun := fun p => (p.1, (h.total.symm (p.1, p.2)).2)
        left_inv := fun p => by
          refine Prod.ext rfl ?_
          have e := congrArg Prod.snd ((congrArg h.total.symm (h.total_apply (p.1, p.2))).symm.trans
            (h.total.symm_apply_apply _))
          exact e
        right_inv := fun p => by
          have he := h.total_apply (h.total.symm (p.1, p.2))
          rw [h.total.apply_symm_apply] at he
          have hf : ((p.1 : ℝ), (h.total.symm (p.1, p.2)).2) = h.total.symm (p.1, p.2) :=
            Prod.ext (h.inverse_fst (p.1, p.2)).symm rfl
          refine Prod.ext rfl ?_
          change (h.total.symm (p.1, p.2)).2 + u (p.1, (h.total.symm (p.1, p.2)).2) = p.2
          rw [hf]
          exact congrArg Prod.snd he.symm
        contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.add
          (h.smooth.contMDiff.comp hinc))
        contMDiff_invFun := contMDiff_fst.prodMk
          ((contDiff_snd.contMDiff.comp h.total.symm.contMDiff).comp hinc) }
    fst_apply _ := rfl
    snd_apply_zero' x := by change x + u (0, x) = x; rw [h.left, add_zero] }

theorem motion_apply (s : I) (x : V) :
    h.motion (s, x) = x + u (s, x) := rfl

theorem final_apply (x : V) : h.motion.final x = x := by
  rw [Diffeotopy.final_def, Diffeotopy.timeSlice_apply, h.motion_apply,
    show ((1 : I) : ℝ) = 1 from rfl,
    h.right, add_zero]

end RelativeDisplacement

end ExoticS4.Movie

/-! ## Supported perturbations of continued movies -/

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M} (D : Motion m n)
local notation "V" => FlagAmbientSpace
variable {u : ℝ × V → V} (h : RelativeDisplacement u)

theorem final_perturb : (D.motion.trans h.motion).final = D.motion.final := by
  rw [Diffeotopy.final_trans]
  exact Diffeomorph.ext (fun x => h.final_apply _)

/-- A small space-time displacement gives an actual relative motion realizing
the perturbed family, including the ordered time parameter (F l.587–601). -/
def perturb : Motion m n where
  motion := D.motion.trans h.motion
  relative := by
    obtain ⟨⟨ε, he, hf⟩, ⟨K, hk, hs⟩, hr⟩ := D.relative
    obtain ⟨δ, hd, hg⟩ := h.collars
    have hc : IsCompact (tsupport u) := h.compact
    refine ⟨⟨min ε δ, lt_min he hd, ?_⟩,
      ⟨K ∪ Prod.snd '' tsupport u, hk.union (hc.image continuous_snd), ?_⟩, ?_⟩
    · intro t x hx
      have h₁ := hx.imp (fun he => he.trans (min_le_left _ _))
        fun he => (sub_le_sub_left (min_le_left _ _) _).trans he
      have h₂ := hx.imp (fun he => he.trans (min_le_right _ _))
        fun he => (sub_le_sub_left (min_le_right _ _) _).trans he
      rw [Diffeotopy.trans_apply, hf t x h₁, h.motion_apply, hg _ x h₂, add_zero]
    · intro t x hx
      rw [mem_union, not_or] at hx
      have hnot : ((t : ℝ), x) ∉ tsupport u := fun h' => hx.2 ⟨_, h', rfl⟩
      rw [Diffeotopy.trans_apply, hs t x hx.1, h.motion_apply,
        image_eq_zero_of_notMem_tsupport hnot, add_zero]
    · rwa [D.final_perturb]
  family := D.family.displace u h.smooth h.spatial
  trace t p := by
    rw [Diffeotopy.timeSlice_trans]
    change _ = h.motion.timeSlice t (D.motion.timeSlice t (m.surface.embed p))
    rw [← D.trace, Diffeotopy.timeSlice_apply, h.motion_apply]
    rfl
  core := D.core

/-- The relative general position problem for one given continued motion
(F l.587–601, CRS Theorem 3.3.3). -/
def AdmitsGenericPerturbation : Prop :=
  ∃ (u : ℝ × V → V) (h : RelativeDisplacement u),
    FlagGeneric (D.family.displace u h.smooth h.spatial)

/-- The geometry of subdivision and fixed ends reduces the comparison of
the two movies to relative general position for the continued motion
(F l.599–601, CRS Theorem 3.3.3). -/
theorem eqvGen_of_perturbation (hg : D.AdmitsGenericPerturbation) :
    Relation.EqvGen Step m n := by
  obtain ⟨u, h, hu⟩ := hg
  exact (D.perturb h).eqvGen hu

end ExoticS4.Movie.SmoothDiagramMovie.Motion
