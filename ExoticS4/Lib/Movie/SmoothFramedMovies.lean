/- Full normal germs on smooth projected movies, F l.596–601, 1272–1302. -/
module

public import ExoticS4.Lib.Movie.SmoothDiagramMovies

/-!
# Framed smooth movies

Framings are retained as regular defining equations near the actual surface,
as in `SphericalCobordism.Isotopic`. An unframed completeness theorem does
not assert completeness of this relation. Queffelec–Walker, *Movie moves for
framed foams from multijet transversality*, Theorems 4.1 and 4.2, treat a
normal-vector framing with additional framing generators. Identifying that
presentation with these full defining germs and the project's fixed
spherical endpoints belongs to the translation to decorated words.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- Ordered normal coordinates near the actual continued surface. The
zero-set condition includes a neighborhood of both end levels, before
cutting the compact height band (F l.596–598). -/
structure SmoothNormalFraming (S : SmoothMovieSurface M) where
  /-- The ordered normal coordinates as a regular defining equation. -/
  equation : FlagAmbientSpace → FlagSourcePlane
  smooth : ∀ᶠ x in 𝓝ˢ S.carrier, ContDiffAt ℝ ∞ equation x
  zeros : ∀ᶠ x in 𝓝ˢ S.carrier, equation x = 0 ↔ x ∈ range S.embed
  regular : ∀ p ∈ S.band, Surjective (fderiv ℝ equation (S.embed p))

/-- A normal defining equation is smooth, vanishes and is regular at each
point of the actual cobordism. All three assertions concern the same map. -/
theorem SmoothNormalFraming.at_carrier {S : SmoothMovieSurface M}
    (f : SmoothNormalFraming S) (p : M) (hp : p ∈ S.band) :
    f.equation (S.embed p) = 0 ∧ ContDiffAt ℝ ∞ f.equation (S.embed p) ∧
      Surjective (fderiv ℝ f.equation (S.embed p)) := by
  have hmem : S.embed p ∈ S.carrier := ⟨p, hp, rfl⟩
  exact ⟨(subset_of_mem_nhdsSet f.zeros hmem).mpr ⟨p, rfl⟩,
    subset_of_mem_nhdsSet f.smooth hmem, f.regular p hp⟩

/-- A generic smooth diagram movie together with the original full normal
germ, rather than just its unframed carrier (F l.596–601). -/
structure FramedSmoothDiagramMovie (M : Type*) [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] where
  /-- The actual generic projected surface movie. -/
  movie : SmoothDiagramMovie M
  /-- The full normal equation near the continued surface. -/
  framing : SmoothNormalFraming movie.surface

namespace FramedSmoothDiagramMovie

/-- Framed isotopy relative to the ends, transporting the full normal
equation near the compact surface. This matches the germ convention of
`SphericalCobordism.Isotopic`, not merely the carrier convention. -/
def IsotopicRelEnds (m n : FramedSmoothDiagramMovie M) : Prop :=
  ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace,
    m.movie.surface.RealizesIsotopyRelEnds n.movie.surface Φ ∧
    ∀ᶠ x in 𝓝ˢ m.movie.surface.carrier,
      n.framing.equation (Φ.final x) = m.framing.equation x

/-- Forgetting the normal germ retains the original ambient isotopy. -/
theorem IsotopicRelEnds.forget {m n : FramedSmoothDiagramMovie M}
    (h : m.IsotopicRelEnds n) : m.movie.surface.IsotopicRelEnds n.movie.surface := by
  obtain ⟨Φ, hΦ, -⟩ := h
  exact ⟨Φ, hΦ⟩

theorem IsotopicRelEnds.refl (m : FramedSmoothDiagramMovie M) : m.IsotopicRelEnds m := by
  refine ⟨_, SmoothMovieSurface.RealizesIsotopyRelEnds.refl _, ?_⟩
  simp [TauCeti.Diffeotopy.final_refl]

theorem IsotopicRelEnds.symm {m n : FramedSmoothDiagramMovie M}
    (h : m.IsotopicRelEnds n) : n.IsotopicRelEnds m := by
  obtain ⟨Φ, hΦ, he⟩ := h
  refine ⟨_, hΦ.symm, ?_⟩
  have ht : Tendsto Φ.final.symm (𝓝ˢ n.movie.surface.carrier) (𝓝ˢ m.movie.surface.carrier) := by
    apply Φ.final.symm.continuous.tendsto_nhdsSet
    rw [hΦ.2.2]
    rintro _ ⟨x, hx, rfl⟩
    rwa [Diffeomorph.symm_apply_apply]
  filter_upwards [ht.eventually he] with x hx
  rw [TauCeti.Diffeotopy.final_symm, ← hx, Diffeomorph.apply_symm_apply]

theorem IsotopicRelEnds.trans {l m n : FramedSmoothDiagramMovie M}
    (h : l.IsotopicRelEnds m) (h' : m.IsotopicRelEnds n) : l.IsotopicRelEnds n := by
  obtain ⟨Φ, hΦ, he⟩ := h
  obtain ⟨Ψ, hΨ, he'⟩ := h'
  refine ⟨_, hΦ.trans hΨ, ?_⟩
  have ht : Tendsto Φ.final (𝓝ˢ l.movie.surface.carrier) (𝓝ˢ m.movie.surface.carrier) := by
    apply Φ.final.continuous.tendsto_nhdsSet
    rw [hΦ.2.2]
    exact mapsTo_image _ _
  filter_upwards [he, ht.eventually he'] with x hx hy
  rw [TauCeti.Diffeotopy.final_trans]
  exact hy.trans hx

/-- A single analytic movie change, with its actual ambient framed transport.
The family has at most one of the fifteen geometric exceptional types or a
distant exchange. The normal equation at every intermediate time is the
pullback of the initial one by `motion`; the endpoint germ is prescribed. -/
structure ElementaryComparison (m n : FramedSmoothDiagramMovie M) where
  /-- The underlying analytic geometric movie change. -/
  geometric : m.movie.ElementaryComparison n.movie
  /-- The ambient motion realizing this same geometric family. -/
  motion : TauCeti.Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace
  relative : m.movie.surface.RealizesIsotopyRelEnds n.movie.surface motion
  trace : ∀ s : unitInterval, ∀ p ∈ geometric.family.core,
    geometric.family.embed s p = motion (s, geometric.family.embed 0 p)
  normal : ∀ᶠ x in 𝓝ˢ m.movie.surface.carrier,
    n.framing.equation (motion.final x) = m.framing.equation x

/-- The normal equation transported by the very same ambient family. -/
def ElementaryComparison.transportedEquation {m n : FramedSmoothDiagramMovie M}
    (C : ElementaryComparison m n) (s : unitInterval) (x : FlagAmbientSpace) :
    FlagSourcePlane := m.framing.equation ((C.motion.timeSlice s).symm x)

/-- The transported defining equation on the actual intermediate trace
is the original equation at its original source point (F l.596–598). -/
theorem ElementaryComparison.transportedEquation_trace {m n : FramedSmoothDiagramMovie M}
    (C : ElementaryComparison m n) (s : unitInterval) (p : M)
    (hp : p ∈ C.geometric.family.core) :
    C.transportedEquation s (C.geometric.family.embed s p) =
      m.framing.equation (C.geometric.family.embed 0 p) := by
  unfold ElementaryComparison.transportedEquation
  rw [C.trace s p hp]
  simpa only [TauCeti.Diffeotopy.timeSlice_apply] using
    congrArg m.framing.equation ((C.motion.timeSlice s).symm_apply_apply
      (C.geometric.family.embed 0 p))

/-- The framed geometric generating relation. It includes the normal-germ
transport, not just the projection of an unframed comparison. -/
def Step (m n : FramedSmoothDiagramMovie M) : Prop := Nonempty (ElementaryComparison m n)

/-- The framed relative geometric theorem needed by spherical descent.
The normal equation travels with the ambient motion (F l.596–601).
The comparison with the generators of Queffelec–Walker Theorem 4.2
belongs to the separate translation to decorated words. -/
def Complete : Prop := ∀ m n : FramedSmoothDiagramMovie M,
  m.IsotopicRelEnds n → Relation.EqvGen Step m n

/-- A framed elementary comparison has the same unframed exceptional family. -/
theorem Step.forget {m n : FramedSmoothDiagramMovie M} (h : Step m n) :
    SmoothDiagramMovie.Step m.movie n.movie := by
  obtain ⟨h⟩ := h
  exact ⟨h.geometric⟩

/-- Its ambient motion transports both the carrier and full normal germ. -/
theorem Step.isotopic {m n : FramedSmoothDiagramMovie M} (h : Step m n) :
    m.IsotopicRelEnds n := by
  obtain ⟨h⟩ := h
  exact ⟨h.motion, h.relative, h.normal⟩

end FramedSmoothDiagramMovie

end ExoticS4.Movie
