/- Smooth projected surface cobordisms, F l.582–605, 1272–1302. -/
module

public import ExoticS4.Lib.Movie.FlagGeneric
public import ExoticS4.Lib.Movie.Contracts
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Orientation

/-!
# Smooth surfaces and their projected movies

Coordinates are `((x, (y, t)), z)`: `t` is movie height and `z` is depth.
The source is a smooth boundaryless continuation of the surface through its
boundary levels. Cutting out heights `[0,1]` gives the compact cobordism.
Genericity uses the existing actual incidence tests in `RegularFlagSlice`;
it is not an arbitrary predicate on a word of algebraic generators.

Carter–Rieger–Saito, *Adv. Math.* 127 (1997), Definition 3.3.1 and
Theorem 3.3.3, and Carter–Saito, *Knotted Surfaces and Their Diagrams*
(1998), Theorem 2.10 (p.44), concern these projection–height data. Translation into the
project's decorated finite words remains a separate requirement.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- A smooth embedded surface continued through the two end levels. Its
height band is compact and the end levels are regular (F l.582–598).
The coordinate projection, source manifold and depth are retained. -/
structure SmoothMovieSurface (M : Type*) [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] where
  /-- The actual embedded continuation in the chosen ambient coordinates. -/
  embed : M → FlagAmbientSpace
  smooth : ContMDiff 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagAmbientSpace) ∞ embed
  embedding : Topology.IsEmbedding embed
  immersion : ∀ p, Injective (mfderiv 𝓘(ℝ, FlagSourcePlane)
    𝓘(ℝ, FlagAmbientSpace) embed p)
  compact_band : IsCompact {p | (embed p).1.2.2 ∈ Icc (0 : ℝ) 1}
  regular_ends : ∀ p, (embed p).1.2.2 = 0 ∨ (embed p).1.2.2 = 1 →
    mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ) (fun q => (embed q).1.2.2) p ≠ 0

namespace SmoothMovieSurface

variable (S : SmoothMovieSurface M)

/-- The source of the compact cobordism. -/
def band : Set M := {p | (S.embed p).1.2.2 ∈ Icc (0 : ℝ) 1}

/-- The actual surface in `ℝ³ × [0,1]`, in the chosen coordinates. -/
def carrier : Set FlagAmbientSpace := S.embed '' S.band

/-- Its actual projection, retaining height and discarding depth. -/
def projection (p : M) : FlagProjectionSpace := (S.embed p).1

/-- Physical movie height. -/
def height (p : M) : ℝ := (S.projection p).2.2

/-- Over/under depth of the original embedding. -/
def depth (p : M) : ℝ := (S.embed p).2

/-- The fixed embedding as a constant outer-time family. This allows use of
the existing projection incidence tests without adding a second genericity
vocabulary (F l.587–601). -/
def stationary : FlagFamily M where
  embed _ := S.embed
  smooth := S.smooth.comp contMDiff_snd
  embedding _ := S.embedding
  immersion _ := S.immersion
  core := S.band
  compact_core := S.compact_band

/-- The cut surface is compact; compactness belongs to the actual embedding. -/
theorem isCompact_carrier : IsCompact S.carrier :=
  S.compact_band.image S.smooth.continuous

/-- Both boundary levels are transverse to the continued surface. -/
theorem height_regular_at_end (p : M) (hp : S.height p = 0 ∨ S.height p = 1) :
    mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ) S.height p ≠ 0 :=
  S.regular_ends p hp

/-- Ambient isotopy of the actual compact surfaces, fixed on neighborhoods
of both end levels, with one compact support for the entire motion.
No requirement is made that intermediate heights stay generic. -/
def RealizesIsotopyRelEnds (S' : SmoothMovieSurface M)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace) : Prop :=
    (∃ ε : ℝ, 0 < ε ∧ ∀ u x,
      (x.1.2.2 ≤ ε ∨ 1 - ε ≤ x.1.2.2) → Φ (u, x) = x) ∧
    (∃ K : Set FlagAmbientSpace, IsCompact K ∧ ∀ u x, x ∉ K → Φ (u, x) = x) ∧
    S'.carrier = Φ.final '' S.carrier

/-- Ambient isotopy relative to the two end collars, with its motion retained
by `RealizesIsotopyRelEnds`. -/
def IsotopicRelEnds (S' : SmoothMovieSurface M) : Prop :=
  ∃ Φ, S.RealizesIsotopyRelEnds S' Φ

/-- The identity isotopy preserves the two end collars. -/
theorem RealizesIsotopyRelEnds.refl :
    S.RealizesIsotopyRelEnds S (TauCeti.Diffeotopy.refl _ ∞ _) := by
  refine ⟨⟨1 / 4, by norm_num, fun _ _ _ => TauCeti.Diffeotopy.refl_apply _⟩,
    ⟨∅, isCompact_empty, fun _ _ _ => TauCeti.Diffeotopy.refl_apply _⟩, ?_⟩
  simp [TauCeti.Diffeotopy.final_refl]

/-- Inverting the actual ambient motion preserves compact support and both
fixed end collars. -/
theorem RealizesIsotopyRelEnds.symm {S S' : SmoothMovieSurface M}
    {Φ : TauCeti.Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace}
    (h : S.RealizesIsotopyRelEnds S' Φ) : S'.RealizesIsotopyRelEnds S Φ.symm := by
  obtain ⟨⟨ε, hε, hfix⟩, ⟨K, hK, hout⟩, hcarrier⟩ := h
  have hinv (u : unitInterval) (x : FlagAmbientSpace) (hx : Φ (u, x) = x) :
      Φ.symm (u, x) = x := by
    rw [← Φ.symm_timeSlice_apply]
    exact (congrArg (Φ.timeSlice u).symm ((Φ.timeSlice_apply u x).trans hx)).symm.trans
      ((Φ.timeSlice u).symm_apply_apply x)
  refine ⟨⟨ε, hε, fun u x hx => hinv u x (hfix u x hx)⟩,
    ⟨K, hK, fun u x hx => hinv u x (hout u x hx)⟩, ?_⟩
  rw [hcarrier, TauCeti.Diffeotopy.final_symm, Set.image_image]
  simp only [Diffeomorph.symm_apply_apply, Set.image_id']

/-- Composition of actual ambient motions preserves the relative isotopy
relation. The smaller end collars and the union of the two compact supports
work for the entire composite motion. -/
theorem RealizesIsotopyRelEnds.trans {S₀ S₁ S₂ : SmoothMovieSurface M}
    {Φ Ψ : TauCeti.Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace}
    (h₀₁ : S₀.RealizesIsotopyRelEnds S₁ Φ) (h₁₂ : S₁.RealizesIsotopyRelEnds S₂ Ψ) :
    S₀.RealizesIsotopyRelEnds S₂ (Φ.trans Ψ) := by
  obtain ⟨⟨ε, hε, hΦ⟩, ⟨K, hK, houtΦ⟩, hcΦ⟩ := h₀₁
  obtain ⟨⟨δ, hδ, hΨ⟩, ⟨L, hL, houtΨ⟩, hcΨ⟩ := h₁₂
  refine ⟨⟨min ε δ, lt_min hε hδ, ?_⟩,
    ⟨K ∪ L, hK.union hL, ?_⟩, ?_⟩
  · intro u x hx
    have hxe : x.1.2.2 ≤ ε ∨ 1 - ε ≤ x.1.2.2 :=
      hx.imp (fun h => h.trans (min_le_left ε δ))
        (fun h => (sub_le_sub_left (min_le_left ε δ) 1).trans h)
    have hxd : x.1.2.2 ≤ δ ∨ 1 - δ ≤ x.1.2.2 :=
      hx.imp (fun h => h.trans (min_le_right ε δ))
        (fun h => (sub_le_sub_left (min_le_right ε δ) 1).trans h)
    rw [TauCeti.Diffeotopy.trans_apply, hΦ u x hxe, hΨ u x hxd]
  · intro u x hx
    rw [mem_union, not_or] at hx
    rw [TauCeti.Diffeotopy.trans_apply, houtΦ u x hx.1, houtΨ u x hx.2]
  · rw [hcΨ, hcΦ, TauCeti.Diffeotopy.final_trans, Set.image_image]
    rfl

theorem IsotopicRelEnds.refl : S.IsotopicRelEnds S := ⟨_, RealizesIsotopyRelEnds.refl S⟩

theorem IsotopicRelEnds.symm {S S' : SmoothMovieSurface M}
    (h : S.IsotopicRelEnds S') : S'.IsotopicRelEnds S := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.symm⟩

theorem IsotopicRelEnds.trans {S₀ S₁ S₂ : SmoothMovieSurface M}
    (h₀₁ : S₀.IsotopicRelEnds S₁) (h₁₂ : S₁.IsotopicRelEnds S₂) :
    S₀.IsotopicRelEnds S₂ := by
  obtain ⟨_, h₁⟩ := h₀₁
  obtain ⟨_, h₂⟩ := h₁₂
  exact ⟨_, h₁.trans h₂⟩

end SmoothMovieSurface

/-- A generic smooth diagram movie is the actual embedding with its fixed
projection–height flag. Ordinary Morse, branch, double-curve and triple
incidences are tested on the whole compact band (CRS Definition 3.3.1).
This is geometric data, before a finite word or a chain map is chosen. -/
structure SmoothDiagramMovie (M : Type*) [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] where
  /-- The continued embedding and its compact regular height band. -/
  surface : SmoothMovieSurface M
  generic : RegularFlagSlice surface.stationary 0

namespace SmoothDiagramMovie

variable (m : SmoothDiagramMovie M)

/-- Source points at a specified physical movie height. -/
def Slice (t : ℝ) := {p : M // m.surface.height p = t}

/-- The planar point of a still, retaining its source point. -/
def point {t : ℝ} (p : m.Slice t) : FlagSourcePlane :=
  ((m.surface.projection p.val).1, (m.surface.projection p.val).2.1)

/-- Depth is inherited from the original embedding, including at crossings. -/
def depth {t : ℝ} (p : m.Slice t) : ℝ := m.surface.depth p.val

/-- The projected still. Depth is retained separately by `depth`. -/
def still (t : ℝ) : Set FlagSourcePlane := range (m.point (t := t))

/-- The spatial link in a still is the actual lift of the projected points. -/
def liftedStill (t : ℝ) : Set (FlagSourcePlane × ℝ) :=
  range (fun p : m.Slice t => (m.point p, m.depth p))

/-- Reinsert height and depth into a planar point. -/
def liftPoint (t : ℝ) (q : FlagSourcePlane) (z : ℝ) : FlagAmbientSpace :=
  ((q.1, (q.2, t)), z)

/-- Every source point of a still reconstructs the original embedded point.
This is the elementary translation from a smooth surface to its movie;
it does not assert finite elementary-event or framing classification. -/
theorem liftPoint_eq {t : ℝ} (p : m.Slice t) :
    liftPoint t (m.point p) (m.depth p) = m.surface.embed p.val := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact Prod.ext rfl p.property.symm
  · rfl

/-- Distinct source points over one planar point have distinct actual depths.
Thus no over/under information is invented by the induced movie. -/
theorem depth_ne_of_double {t : ℝ} {p q : m.Slice t}
    (hne : p ≠ q) (hpoint : m.point p = m.point q) : m.depth p ≠ m.depth q := by
  intro hdepth
  apply hne
  apply Subtype.ext
  apply m.surface.embedding.injective
  rw [← m.liftPoint_eq p, ← m.liftPoint_eq q, hpoint, hdepth]

/-- The entire surface is exactly the union of its lifted stills in the
specified height interval. This translation is proved without an admission. -/
theorem carrier_eq_trace :
    m.surface.carrier = {x | ∃ t ∈ Icc (0 : ℝ) 1,
      ∃ p : m.Slice t, liftPoint t (m.point p) (m.depth p) = x} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨m.surface.height p, hp, ⟨p, rfl⟩, m.liftPoint_eq ⟨p, rfl⟩⟩
  · rintro ⟨t, ht, p, rfl⟩
    rw [m.liftPoint_eq p]
    have hp : m.surface.height p.val ∈ Icc (0 : ℝ) 1 := by
      rw [p.property]
      exact ht
    exact ⟨p.val, hp, rfl⟩

/-- The lifted still is injectively parametrized by its actual source points. -/
theorem liftedStill_injective (t : ℝ) :
    Injective (fun p : m.Slice t => (m.point p, m.depth p)) := by
  intro p q h
  apply Subtype.ext
  apply m.surface.embedding.injective
  rw [← m.liftPoint_eq p, ← m.liftPoint_eq q]
  exact congrArg (fun w : FlagSourcePlane × ℝ => liftPoint t w.1 w.2) h

/-- Ordinary height critical points are finite in the actual compact band.
This differential-topology part of layer T follows from closedness of the
critical set and the isolation already tested by projection genericity
(F l.582–598); no movie theorem is admitted here. -/
theorem finite_heightCritical :
    {p | p ∈ m.surface.band ∧ m.surface.stationary.IsHeightCritical 0 p}.Finite := by
  let : T2Space M := m.surface.embedding.t2Space
  have hh : ContMDiff 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ) ∞ m.surface.height :=
    (show ContDiff ℝ ∞ (fun x : FlagAmbientSpace => x.1.2.2) by
      fun_prop).contMDiff.comp m.surface.smooth
  have hc : IsClosed {p | m.surface.stationary.IsHeightCritical 0 p} := by
    change IsClosed {p | mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ)
      m.surface.height p = 0}
    rw [← TauCeti.criticalPoints_eq_setOf_mfderiv_eq_zero]
    exact TauCeti.isClosed_criticalPoints (hh.of_le (by simp))
  have hk := m.surface.compact_band.inter_right hc
  apply hk.finite
  rw [isDiscrete_iff_nhdsNE]
  intro p hp
  rw [inf_principal_eq_bot]
  have he := m.generic.isolated_height_critical p hp.1 hp.2
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hne
  intro hmem
  exact hne (hq hmem.2)

/-- An elementary geometric comparison is a smooth projection–height family
with at most one exceptional configuration. `FlagGeneric` specifies the
analytic incidences of all fifteen Carter–Saito types and distant exchanges.
There is no further height imposed on the planar stills (CRS Theorem 3.3.3).

The endpoint equalities identify the actual embedded surfaces. Ordinary
families, with no exceptional configuration, are included. This analytic
relation still requires a local normal-form translation before it acts on
finite decorated words. -/
structure ElementaryComparison (n : SmoothDiagramMovie M) where
  /-- The jointly smooth family with the original projection and depth. -/
  family : FlagFamily M
  /-- The same compact source piece is the full height band at every time. -/
  band : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p,
    p ∈ family.core ↔ family.height s p ∈ Icc (0 : ℝ) 1
  left : family.embed 0 '' family.core = m.surface.carrier
  right : family.embed 1 '' family.core = n.surface.carrier
  /-- Both end collars are fixed throughout this comparison. -/
  collars : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ family.core,
    (family.height 0 p ≤ ε ∨ 1 - ε ≤ family.height 0 p) →
      family.embed s p = family.embed 0 p
  generic : FlagGeneric family
  unique_exception : ∀ p q : ExceptionalPoint family, p = q

/-- The independently defined smooth geometric generating relation. It does
not refer to ambient isotopy of the two endpoint surfaces. -/
def Step (m n : SmoothDiagramMovie M) : Prop := Nonempty (m.ElementaryComparison n)

/-- Geometric completeness for smooth projections, before any Khovanov
chain map is chosen (CRS Theorem 3.3.3, F l.599–605). The identification of
the analytic incidences with local decorated words is a separate input. -/
def Complete : Prop := ∀ m n : SmoothDiagramMovie M,
  m.surface.IsotopicRelEnds n.surface → Relation.EqvGen Step m n

/-- Realization up to ambient isotopy relative to the end collars. This
allows an interior generic perturbation to represent the original surface,
while retaining its actual boundary data (F l.587–598). -/
def toSyntax : Syntax (SmoothMovieSurface M) where
  Presentation := SmoothDiagramMovie M
  represents m S := m.surface.IsotopicRelEnds S
  step := Step

/-- Completeness for generic projections supplies the existing interface
for movies representing the original surfaces up to relative isotopy. -/
theorem toSyntax_complete (hG : Complete (M := M)) :
    (toSyntax (M := M)).Complete SmoothMovieSurface.IsotopicRelEnds := by
  intro m n S S' hm hn hSS'
  exact hG m n (hm.trans (hSS'.trans hn.symm))

/-- Layer A applied after a faithful translation of each elementary smooth
comparison gives isotopy invariance. G is used only for the geometric
finite comparison sequence (F l.599–605, 1272–1302). -/
theorem eval_eq_of_isotopic {V : Type*} (hG : Complete (M := M))
    (eval : SmoothDiagramMovie M → V)
    (hA : ∀ m n, Step m n → eval m = eval n)
    {m n : SmoothDiagramMovie M} (h : m.surface.IsotopicRelEnds n.surface) :
    eval m = eval n :=
  (toSyntax (M := M)).eval_eq_of_moves eval hA (hG m n h)

end SmoothDiagramMovie

end ExoticS4.Movie
