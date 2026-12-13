/-
Unified assembly of polygonal/planar link presentations, straightened spherical
meridian atlases, pole-band/collar transport, and framed tube twists (GM.1, GM.4;
Paper F l.582–601, 1756–1762; MWW §3.1–3.2, Definition 4.10, Lemma 4.11).
-/
module

public import ExoticS4.Lib.Movie.CarrierTransport
public import ExoticS4.Lib.Movie.ComponentTwist
public import ExoticS4.Lib.Movie.LatitudePoleReading
public import ExoticS4.Lib.Movie.LinkExtensionStability
public import ExoticS4.Lib.Movie.PlanarLift
public import ExoticS4.Lib.Movie.PoleBandSlab
public import ExoticS4.Lib.Movie.PoleCollarHeight
public import ExoticS4.Lib.Movie.PoleGermComparison
public import ExoticS4.Lib.Movie.PoleMeridianProjection
public import ExoticS4.Lib.Movie.PolygonLink
public import ExoticS4.Lib.Movie.PrescribedPoleRotation
public import ExoticS4.Lib.Movie.RelativeCollarWinding
public import ExoticS4.Lib.Movie.SphericalMeridianChart
public import ExoticS4.Lib.Movie.TubeExistence

/-!
# Unified pole-meridian-tube assembly

This module unifies fourteen pure `ExoticS4.Lib.Movie` leaves into four cohesive
geometric packages and a master assembly theorem covering GM.1 and GM.4:

1. **`SphericalLinkPresentationPackage`** (`PolygonLink`, `PlanarLift`,
   `LinkExtensionStability`, `CarrierTransport`): finite polygonal link
   presentations with regular projections and finite double points, depth-bounded
   supported planar lifts with crossing-order and protected-region pullback
   invariance, relative smooth link-displacement extension stability, and
   functorial carrier diffeomorphisms (`refl`, `trans`, `symm`) for punctured
   filling surfaces.
2. **`SphericalMeridianAtlas`** (`SphericalMeridianChart`,
   `PoleMeridianProjection`): straightened spherical meridian charts with explicit
   groupoid transition laws, inversion-to-sphere reading agreement and coverage,
   additive group action of meridian reading shears, cut-slice identity on
   `{0, 1/2, 1}`, and open half-turn sheared projection regularity (at most one
   transverse double point with distinct depth, outer-ray injectivity, and front/back
   join crossings).
3. **`PoleTransportPackage`** (`PrescribedPoleRotation`, `PoleBandSlab`,
   `PoleCollarHeight`, `PoleGermComparison`, `LatitudePoleReading`,
   `RelativeCollarWinding`): prescribed link-disjoint pole rotations with
   post-chosen outer collars, `RelativeSlabRealization` of pole bands, punctured-cylinder
   identification, full-germ `fixedToCarried` comparisons stationary on the left end band,
   height-coordinate radial collars at motion endpoints, and fixed-exterior / collar-winding
   obstructions.
4. **`FramedTubeTwistPackage`** (`TubeExistence`, `ComponentTwist`,
   `RelativeCollarWinding`): framed tubular neighborhoods from normal-bundle
   framings, ambient diffeomorphism pushforward and constant normal-plane twists
   of framed tubes, oriented componentwise radial twist gauges with additive
   integer twist laws, unit normal determinant, and generalized collar-winding
   obstruction for every nonzero twist degree.
5. **Combined Assembly** (`PoleMeridianTubeMasterAssembly` and combined theorems):
   simultaneous construction and coherence tying all four packages together, plus a
   filling/tube/collar/carrier integration theorem and an obstruction dichotomy theorem.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.PoleMeridianTubeAssembly

open Set Filter Function Metric TauCeti Topology Manifold Bundle
open scoped Manifold ContDiff Topology

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere" => sphere (0 : E4) 1
local notation "AllTimes" => (⊤ : TopologicalSpace.Opens ℝ)

/-! ### Section 1: Spherical link presentations, planar lifts, extensions, and carrier transport -/

/-- A regular finite-crossing projection datum attached to a finite disjoint
polygonal link `L` in a 3-dimensional real normed space (F l.582–586). -/
structure PolygonalLinkPresentation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : PolygonLink V) (p₀ : V) where
  /-- Nonzero projection axis. -/
  dir : V
  /-- The projection axis is nonzero. -/
  dir_ne_zero : dir ≠ 0
  /-- The projection along `dir` is globally regular on the polygonal family. -/
  regular : L.toFamily.IsRegularProjection (Polygon.projAlong ℝ p₀ dir)
  /-- The projected link has only finitely many double points. -/
  finite_doublePoints : (L.toFamily.doublePoints (Polygon.projAlong ℝ p₀ dir)).Finite

namespace PolygonalLinkPresentation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every finite polygonal link in a 3-dimensional normed space admits a regular
finite-crossing projection presentation (F l.582–586). -/
theorem exists_of_finrank (L : PolygonLink V) (hV : Module.finrank ℝ V = 3) (p₀ : V) :
    Nonempty (PolygonalLinkPresentation L p₀) := by
  obtain ⟨d, hd, hreg, hfin⟩ := L.exists_ne_zero_isRegularProjection hV p₀
  exact ⟨⟨d, hd, hreg, hfin⟩⟩

/-- A polygonal link presentation bundles compact support, finitely many connected
components, a closed-embedding circle realization covering `L.support`, and a
globally regular projection with finitely many double points. -/
theorem support_topology {L : PolygonLink V} {p₀ : V}
    (P : PolygonalLinkPresentation L p₀) :
    IsCompact L.support ∧ Finite (ConnectedComponents L.support) ∧
      IsClosedEmbedding L.realize ∧ range L.realize = L.support ∧
      L.toFamily.IsRegularProjection (Polygon.projAlong ℝ p₀ P.dir) ∧
      (L.toFamily.doublePoints (Polygon.projAlong ℝ p₀ P.dir)).Finite :=
  ⟨L.isCompact_support, L.finite_connectedComponents_support,
    L.isClosedEmbedding_realize, L.range_realize, P.regular, P.finite_doublePoints⟩

/-- Realized points from distinct polygonal components are always distinct in `V`. -/
theorem component_separation (L : PolygonLink V) {i j : Fin L.count} {z w : Circle}
    (hij : i ≠ j) : L.realize (i, z) ≠ L.realize (j, w) :=
  fun h => hij (L.component_eq_of_realize_eq h)

end PolygonalLinkPresentation

/-- A compactly supported depth-bounded spatial lift of a planar diffeotopy
fixing the cylinder over a protected planar region `C` (F l.582–586, 596–601). -/
structure PlanarLiftPackage (Φ : Diffeotopy 𝓘(ℝ, E2) ∞ E2) (C : Set E2) (a b : ℝ) where
  /-- The lifted spatial diffeotopy on `ℝ × E2`. -/
  lift : Diffeotopy (𝓘(ℝ).prod 𝓘(ℝ, E2)) ∞ (ℝ × E2)
  /-- Compact spatial support outside which `lift` is stationary. -/
  support : Set (ℝ × E2)
  /-- Compactness of the support. -/
  isCompact_support : IsCompact support
  /-- Outside `support`, the lift is the identity at all times. -/
  eq_id_outside : ∀ t p, p ∉ support → lift (t, p) = p
  /-- Over the protected planar set `C`, the lift is the identity at all times. -/
  eq_id_protected : ∀ t p, p.2 ∈ C → lift (t, p) = p
  /-- Depth is preserved everywhere and at all times. -/
  depth_preserved : ∀ t p, (lift (t, p)).1 = p.1
  /-- On the active depth band `[a, b]`, the lift acts as `Φ` in the planar factor. -/
  band_action : ∀ t p, p.1 ∈ Icc a b → lift (t, p) = (p.1, Φ (t, p.2))

namespace PlanarLiftPackage

variable {Φ : Diffeotopy 𝓘(ℝ, E2) ∞ E2} {C : Set E2} {a b : ℝ}

/-- Every compactly supported planar diffeotopy fixing `C` lifts to a
`PlanarLiftPackage` on any prescribed depth band `[a, b]` (F l.582–586, 596–601). -/
theorem exists_of_compactSupport {K : Set E2} (hK : IsCompact K)
    (hout : ∀ t x, x ∉ K → Φ (t, x) = x) (hfix : ∀ t x, x ∈ C → Φ (t, x) = x) :
    Nonempty (PlanarLiftPackage Φ C a b) := by
  obtain ⟨Ψ, ⟨L, hL, hLout⟩, hC, hdepth, hband⟩ :=
    exists_supportedPlanarLift Φ hK hout hfix a b
  exact ⟨⟨Ψ, L, hL, hLout, hC, hdepth, hband⟩⟩

variable (P : PlanarLiftPackage Φ C a b)

/-- Membership in the active depth band is invariant under the spatial lift. -/
theorem preserves_band_membership (t : unitInterval) (p : ℝ × E2) :
    (P.lift (t, p)).1 ∈ Icc a b ↔ p.1 ∈ Icc a b := by
  rw [P.depth_preserved t p]

/-- The lifted diffeotopy preserves planar crossing coincidence and strict depth
order throughout the active band `[a, b]`. -/
theorem preserves_crossing_order (t : unitInterval) {p q : ℝ × E2}
    (hp : p.1 ∈ Icc a b) (hq : q.1 ∈ Icc a b) :
    ((P.lift (t, p)).2 = (P.lift (t, q)).2 ∧ (P.lift (t, p)).1 < (P.lift (t, q)).1) ↔
      p.2 = q.2 ∧ p.1 < q.1 :=
  planarLift_crossing Φ P.band_action t hp hq

/-- The inverse spatial diffeotopy also preserves depth everywhere. -/
theorem symm_depth_preserved (t : unitInterval) (p : ℝ × E2) :
    (P.lift.symm (t, p)).1 = p.1 := by
  have h := P.depth_preserved t (P.lift.symm (t, p))
  rw [P.lift.apply_mk_symm_apply t p] at h
  exact h.symm

/-- On the active depth band `[a, b]`, the inverse spatial lift acts by `Φ.symm`
in the planar coordinates. -/
theorem symm_band_action (t : unitInterval) {p : ℝ × E2} (hp : p.1 ∈ Icc a b) :
    P.lift.symm (t, p) = (p.1, Φ.symm (t, p.2)) := by
  apply EquivLike.injective (P.lift.timeSlice t)
  rw [Diffeotopy.timeSlice_apply, Diffeotopy.timeSlice_apply,
    P.lift.apply_mk_symm_apply, P.band_action t (p.1, Φ.symm (t, p.2)) hp,
    Φ.apply_mk_symm_apply]

/-- At final time `t = 1`, the lift acts as `Φ.final` on the active depth band. -/
theorem final_band_action {p : ℝ × E2} (hp : p.1 ∈ Icc a b) :
    P.lift.final p = (p.1, Φ.final p.2) := by
  simpa only [Diffeotopy.final_apply] using P.band_action 1 p hp

/-- The pushed-forward surface defining map evaluates back to `S.f p` at the
lifted point `P.lift (t, p)`. -/
theorem pullback_surface_eq (S : SurfaceData (ℝ × E2)) (t : unitInterval) (p : ℝ × E2) :
    (S.map (P.lift.timeSlice t).toEquiv).f (P.lift (t, p)) = S.f p :=
  planarLift_pullback S P.lift t p

/-- Carrier membership is preserved by every time slice of the lifted motion. -/
theorem pullback_surface_carrier_iff (S : SurfaceData (ℝ × E2))
    (t : unitInterval) (p : ℝ × E2) :
    P.lift (t, p) ∈ (S.map (P.lift.timeSlice t).toEquiv).carrier ↔ p ∈ S.carrier := by
  rw [← Diffeotopy.timeSlice_apply]
  exact ((P.lift.timeSlice t).toEquiv.injective.mem_set_image)

/-- Over the protected planar region `C`, both the carrier membership and the full
defining equation of any `SurfaceData` are preserved pointwise at all times. -/
theorem pullback_surface_fixed_on_protected (S : SurfaceData (ℝ × E2))
    (t : unitInterval) {p : ℝ × E2} (hp : p.2 ∈ C) :
    (p ∈ (S.map (P.lift.timeSlice t).toEquiv).carrier ↔ p ∈ S.carrier) ∧
      (S.map (P.lift.timeSlice t).toEquiv).f p = S.f p := by
  have hfix := P.eq_id_protected t p hp
  exact ⟨by simpa only [hfix] using P.pullback_surface_carrier_iff S t p,
    by simpa only [hfix] using P.pullback_surface_eq S t p⟩

/-- Outside the compact spatial support `P.support`, both carrier membership and
the defining equation are preserved pointwise at all times. -/
theorem pullback_surface_fixed_outside (S : SurfaceData (ℝ × E2))
    (t : unitInterval) {p : ℝ × E2} (hp : p ∉ P.support) :
    (p ∈ (S.map (P.lift.timeSlice t).toEquiv).carrier ↔ p ∈ S.carrier) ∧
      (S.map (P.lift.timeSlice t).toEquiv).f p = S.f p := by
  have hfix := P.eq_id_outside t p hp
  exact ⟨by simpa only [hfix] using P.pullback_surface_carrier_iff S t p,
    by simpa only [hfix] using P.pullback_surface_eq S t p⟩

end PlanarLiftPackage

/-- Relative ambient extension and small-amplitude diffeotopy realization package
for a smooth displacement `u` on a compact embedded source `f : M → V` avoiding
a closed protected set `C` (F l.582–586, 596–601). -/
structure RelativeExtensionStabilityPackage {E V H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
    (f u : M → V) (C : Set V) where
  /-- Compactly supported smooth ambient vector field extending `u`. -/
  ambientField : V → V
  /-- Smoothness of the ambient extension. -/
  ambientField_smooth : ContDiff ℝ ∞ ambientField
  /-- Compact support of the ambient extension. -/
  ambientField_compact : HasCompactSupport ambientField
  /-- Support of the ambient extension avoids the protected closed set `C`. -/
  ambientField_avoids : tsupport ambientField ⊆ Cᶜ
  /-- On `f`, the ambient extension agrees identically with `u`. -/
  ambientField_extends : ∀ x, ambientField (f x) = u x
  /-- Positive smallness threshold for ambient diffeotopy realization. -/
  threshold : ℝ
  /-- Positivity of the amplitude threshold. -/
  threshold_pos : 0 < threshold
  /-- Relative compactly supported ambient realization for every `‖a‖ < threshold`. -/
  realize : ∀ a : ℝ, ‖a‖ < threshold →
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, ∀ y ∈ C, Φ (t, y) = y) ∧
      (∀ t x, Φ (t, f x) =
        f x + (unitInterval.smoothTransition t : ℝ) • (a • u x)) ∧
      ∀ x, Φ.final (f x) = f x + a • u x

namespace RelativeExtensionStabilityPackage

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]

/-- Every smooth displacement supported away from a closed protected ambient set
admits a complete `RelativeExtensionStabilityPackage` (F l.582–586, 596–601). -/
theorem exists_of_smoothEmbedding {f u : M → V}
    (hf : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f) (hu : ContMDiff I 𝓘(ℝ, V) ∞ u)
    {C : Set V} (hC : IsClosed C) (hrel : Disjoint (f '' tsupport u) C) :
    Nonempty (RelativeExtensionStabilityPackage (I := I) f u C) := by
  obtain ⟨v, hv, hvc, hsupp, hvu⟩ := exists_relativeLinkExtension hf hu hC hrel
  obtain ⟨ε, hε, hreal⟩ := exists_pos_relativeLinkDisplacement hf hu hC hrel
  exact ⟨⟨v, hv, hvc, hsupp, hvu, ε, hε, hreal⟩⟩

/-- The ambient extension vanishes identically on the protected closed set `C`. -/
theorem ambientField_eq_zero_on_protected {f u : M → V} {C : Set V}
    (P : RelativeExtensionStabilityPackage (I := I) f u C) {y : V} (hy : y ∈ C) :
    P.ambientField y = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hmem => P.ambientField_avoids hmem hy)

/-- For every admissible amplitude `‖a‖ < P.threshold`, the realized ambient
diffeotopy transports any `SurfaceData V` while keeping its defining map fixed
pointwise on `C` and outside the compact support `K`. -/
theorem realize_surface_transport {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] {f u : M → V'} {C : Set V'}
    (P : RelativeExtensionStabilityPackage (I := I) f u C)
    (S : SurfaceData V') {a : ℝ} (ha : ‖a‖ < P.threshold) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V') ∞ V', ∃ K : Set V', IsCompact K ∧
      (∀ x, (S.map Φ.final.toEquiv).f (f x + a • u x) = S.f (f x)) ∧
      (∀ y ∈ C, (S.map Φ.final.toEquiv).f y = S.f y) ∧
      (∀ y ∉ K, (S.map Φ.final.toEquiv).f y = S.f y) := by
  obtain ⟨Φ, K, hK, hout, hfix, _, hfin⟩ := P.realize a ha
  refine ⟨Φ, K, hK, fun x => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · change S.f (Φ.final.symm (f x + a • u x)) = S.f (f x)
    rw [← hfin x, Φ.final.symm_apply_apply]
  · have hyf : Φ.final y = y := by
      rw [Diffeotopy.final_apply]
      exact hfix 1 y hy
    change S.f (Φ.final.symm y) = S.f y
    conv_lhs => rw [← hyf]
    rw [Φ.final.symm_apply_apply]
  · have hyf : Φ.final y = y := by
      rw [Diffeotopy.final_apply]
      exact hout 1 y hy
    change S.f (Φ.final.symm y) = S.f y
    conv_lhs => rw [← hyf]
    rw [Φ.final.symm_apply_apply]

end RelativeExtensionStabilityPackage

section CarrierTransportFunctoriality

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {c : SurfaceData W}

/-- Identity law for punctured carrier diffeomorphisms: restricting the ambient
identity diffeomorphism gives the identity diffeomorphism of the carrier. -/
theorem carrierDiffeomorph_refl (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    letI := FillingCut.chartedSpace F g C
    FillingCut.carrierDiffeomorph F F g g C C (Diffeomorph.refl (𝓡 4) W ∞)
        (by simp) = Diffeomorph.refl (𝓡∂ 2) F.surface.carrier ∞ := by
  let := FillingCut.chartedSpace F g C
  ext x
  exact rfl

/-- Composition law for punctured carrier diffeomorphisms: restricting a
composition of ambient diffeomorphisms equals composing the restricted carrier
diffeomorphisms (F l.596–601). -/
theorem carrierDiffeomorph_trans (F G K : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (h : ∀ i, InputBallFunction (G.chart i))
    (k : ∀ i, InputBallFunction (K.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1))
    (D : RegularContinuation G.surface (⋃ i, G.chart i '' ball (0 : E4) 1))
    (E : RegularContinuation K.surface (⋃ i, K.chart i '' ball (0 : E4) 1))
    (φ ψ : W ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ W)
    (hFG : G.surface.carrier = φ '' F.surface.carrier)
    (hGK : K.surface.carrier = ψ '' G.surface.carrier) :
    letI := FillingCut.chartedSpace F g C
    letI := FillingCut.chartedSpace G h D
    letI := FillingCut.chartedSpace K k E
    FillingCut.carrierDiffeomorph F K g k C E (φ.trans ψ)
        (by rw [hGK, hFG, ← Set.image_comp]; rfl) =
      (FillingCut.carrierDiffeomorph F G g h C D φ hFG).trans
        (FillingCut.carrierDiffeomorph G K h k D E ψ hGK) := by
  let := FillingCut.chartedSpace F g C
  let := FillingCut.chartedSpace G h D
  let := FillingCut.chartedSpace K k E
  ext x
  exact rfl

/-- Inverse law for punctured carrier diffeomorphisms: the inverse of a
restricted carrier diffeomorphism equals the restriction of `φ.symm`. -/
theorem carrierDiffeomorph_symm (F G : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (h : ∀ i, InputBallFunction (G.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1))
    (D : RegularContinuation G.surface (⋃ i, G.chart i '' ball (0 : E4) 1))
    (φ : W ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ W)
    (hFG : G.surface.carrier = φ '' F.surface.carrier) :
    letI := FillingCut.chartedSpace F g C
    letI := FillingCut.chartedSpace G h D
    (FillingCut.carrierDiffeomorph F G g h C D φ hFG).symm =
      FillingCut.carrierDiffeomorph G F h g D C φ.symm
        (by
          rw [hFG]
          ext y
          simp) := by
  let := FillingCut.chartedSpace F g C
  let := FillingCut.chartedSpace G h D
  ext x
  exact rfl

/-- Smoothness of maps into a punctured carrier is invariant under post-composition
with `FillingCut.carrierDiffeomorph` and equivalent to ambient smoothness. -/
theorem contMDiff_carrierDiffeomorph_comp_iff {E A X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A]
    {J : ModelWithCorners ℝ E A} [TopologicalSpace X] [ChartedSpace A X]
    (F G : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (h : ∀ i, InputBallFunction (G.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1))
    (D : RegularContinuation G.surface (⋃ i, G.chart i '' ball (0 : E4) 1))
    (φ : W ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ W)
    (hFG : G.surface.carrier = φ '' F.surface.carrier)
    (f : X → F.surface.carrier) :
    letI := FillingCut.chartedSpace F g C
    letI := FillingCut.chartedSpace G h D
    ContMDiff J (𝓡∂ 2) ∞ (FillingCut.carrierDiffeomorph F G g h C D φ hFG ∘ f) ↔
      ContMDiff J (𝓡 4) ∞ ((Subtype.val : F.surface.carrier → W) ∘ f) := by
  let := FillingCut.chartedSpace F g C
  let := FillingCut.chartedSpace G h D
  rw [FillingCut.contMDiff_iff_coe G h D]
  constructor
  · intro hf
    have hcomp : ((Subtype.val : F.surface.carrier → W) ∘ f) =
        φ.symm ∘ ((Subtype.val : G.surface.carrier → W) ∘
          (FillingCut.carrierDiffeomorph F G g h C D φ hFG ∘ f)) := by
      ext x
      simp [FillingCut.coe_carrierDiffeomorph_apply]
    rw [hcomp]
    exact φ.symm.contMDiff.comp hf
  · intro hf
    have hcomp : ((Subtype.val : G.surface.carrier → W) ∘
        (FillingCut.carrierDiffeomorph F G g h C D φ hFG ∘ f)) =
        φ ∘ ((Subtype.val : F.surface.carrier → W) ∘ f) := by
      ext x
      simp [FillingCut.coe_carrierDiffeomorph_apply]
    rw [hcomp]
    exact φ.contMDiff.comp hf

/-- Ambient action of `RealizesMotion.carrierDiffeomorph` on a closed smooth
4-manifold `X`: every carrier point moves by `Φ.final`, and fixed ambient points
remain fixed on the carrier. -/
theorem realizesMotion_carrierDiffeomorph_coe {X : ClosedSmooth4}
    {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    {F G : Filling H X o c} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X}
    {e : Fin F.n ≃ Fin G.n} (hFG : RealizesMotion F G Φ e)
    (g : ∀ i, InputBallFunction (F.chart i))
    (h : ∀ i, InputBallFunction (G.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1))
    (D : RegularContinuation G.surface (⋃ i, G.chart i '' ball (0 : E4) 1))
    (x : F.surface.carrier) :
    letI := FillingCut.chartedSpace F g C
    letI := FillingCut.chartedSpace G h D
    (RealizesMotion.carrierDiffeomorph hFG g h C D x : X) = Φ.final x := rfl

end CarrierTransportFunctoriality

/-- Unified GM.1 link presentation, planar lift, relative extension stability,
and punctured carrier transport package (F l.582–586, 596–601). -/
structure SphericalLinkPresentationPackage
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E' V' H' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    [TopologicalSpace M'] [ChartedSpace H' M'] [CompactSpace M']
    (L : PolygonLink V) (p₀ : V)
    (Φ : Diffeotopy 𝓘(ℝ, E2) ∞ E2) (Cplanar : Set E2) (a b : ℝ)
    (f u : M' → V') (Cext : Set V') where
  /-- Regular finite-crossing polygonal link presentation. -/
  polygon : PolygonalLinkPresentation L p₀
  /-- Depth-bounded supported planar diffeotopy lift. -/
  planar : PlanarLiftPackage Φ Cplanar a b
  /-- Smooth relative link displacement extension and small-amplitude stability. -/
  extension : RelativeExtensionStabilityPackage (I := I') f u Cext

/-- Construct a complete `SphericalLinkPresentationPackage` from polygonal,
planar-lift, and smooth-embedding hypotheses (F l.582–586, 596–601). -/
theorem SphericalLinkPresentationPackage.exists_of_data
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E' V' H' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    [TopologicalSpace M'] [ChartedSpace H' M'] [CompactSpace M']
    (L : PolygonLink V) (hV : Module.finrank ℝ V = 3) (p₀ : V)
    (Φ : Diffeotopy 𝓘(ℝ, E2) ∞ E2) {K Cplanar : Set E2} (hK : IsCompact K)
    (hout : ∀ t x, x ∉ K → Φ (t, x) = x) (hfix : ∀ t x, x ∈ Cplanar → Φ (t, x) = x)
    (a b : ℝ)
    {f u : M' → V'} (hf : IsSmoothEmbedding I' 𝓘(ℝ, V') ∞ f)
    (hu : ContMDiff I' 𝓘(ℝ, V') ∞ u) {Cext : Set V'} (hCext : IsClosed Cext)
    (hrel : Disjoint (f '' tsupport u) Cext) :
    Nonempty (SphericalLinkPresentationPackage (I' := I') L p₀ Φ Cplanar a b f u Cext) := by
  obtain ⟨Ppoly⟩ := PolygonalLinkPresentation.exists_of_finrank L hV p₀
  obtain ⟨Pplan⟩ := PlanarLiftPackage.exists_of_compactSupport (a := a) (b := b) hK hout hfix
  obtain ⟨Pext⟩ := RelativeExtensionStabilityPackage.exists_of_smoothEmbedding hf hu hCext hrel
  exact ⟨⟨Ppoly, Pplan, Pext⟩⟩

/-! ### Section 2: Straightened spherical meridian atlas and sheared meridian projections -/

section MeridianChartTransitions

variable {L : FramedLink} {p : LinkPole L}

/-- Transition diffeomorphism between two straightened spherical meridian charts
centered at points `x₁, x₂ : p.support` of the same pole chart. -/
def meridianChartTransition {x₁ x₂ : p.support}
    (C₁ : SphericalMeridianChart p x₁) (C₂ : SphericalMeridianChart p x₂) :
    E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3 :=
  C₁.coordinates.symm.trans C₂.coordinates

/-- Transitioning from a chart to itself is the identity diffeomorphism. -/
theorem meridianChartTransition_refl {x : p.support} (C : SphericalMeridianChart p x) :
    meridianChartTransition C C = Diffeomorph.refl 𝓘(ℝ, E3) E3 ∞ := by
  apply Diffeomorph.ext
  intro z
  exact C.coordinates.apply_symm_apply z

/-- Reversing a chart transition gives its inverse diffeomorphism. -/
theorem meridianChartTransition_symm {x₁ x₂ : p.support}
    (C₁ : SphericalMeridianChart p x₁) (C₂ : SphericalMeridianChart p x₂) :
    (meridianChartTransition C₁ C₂).symm = meridianChartTransition C₂ C₁ := by
  apply Diffeomorph.ext
  intro z
  rfl

/-- Cocycle identity for straightened spherical meridian chart transitions. -/
theorem meridianChartTransition_trans {x₁ x₂ x₃ : p.support}
    (C₁ : SphericalMeridianChart p x₁) (C₂ : SphericalMeridianChart p x₂)
    (C₃ : SphericalMeridianChart p x₃) :
    (meridianChartTransition C₁ C₂).trans (meridianChartTransition C₂ C₃) =
      meridianChartTransition C₁ C₃ := by
  apply Diffeomorph.ext
  intro z
  change C₃.coordinates (C₂.coordinates.symm (C₂.coordinates (C₁.coordinates.symm z))) =
    C₃.coordinates (C₁.coordinates.symm z)
  rw [C₂.coordinates.symm_apply_apply]

/-- Chart transitions commute with lifting to the unit 3-sphere `S³`. -/
theorem lift_meridianChartTransition {x₁ x₂ : p.support}
    (C₁ : SphericalMeridianChart p x₁) (C₂ : SphericalMeridianChart p x₂) (z : E3) :
    C₂.lift (meridianChartTransition C₁ C₂ z) = C₁.lift z := by
  change (stereographic' 3 p.point).symm
      (C₂.coordinates.symm (C₂.coordinates (C₁.coordinates.symm z))) =
    (stereographic' 3 p.point).symm (C₁.coordinates.symm z)
  rw [C₂.coordinates.symm_apply_apply]

/-- Chart transitions transport both the source carrier and the full normal
defining map of `SphericalMeridianChart.sourceData`. -/
theorem sourceData_meridianChartTransition {x₁ x₂ : p.support}
    (C₁ : SphericalMeridianChart p x₁) (C₂ : SphericalMeridianChart p x₂) (z : E3) :
    (meridianChartTransition C₁ C₂ z ∈ C₂.sourceData.carrier ↔ z ∈ C₁.sourceData.carrier) ∧
      C₂.sourceData.f (meridianChartTransition C₁ C₂ z) = C₁.sourceData.f z := by
  simp only [SphericalMeridianChart.sourceData, mem_ofPred_eq,
    lift_meridianChartTransition C₁ C₂ z, and_self]

/-- On the overlap of two straightened meridian balls, the chart transition
preserves the ordered `meridianNormal` coordinates verbatim. -/
theorem meridianNormal_on_chart_overlap {x₁ x₂ : p.support}
    (C₁ : SphericalMeridianChart p x₁) (C₂ : SphericalMeridianChart p x₂) {z : E3}
    (hz₁ : z ∈ ball 0 C₁.radius)
    (hz₂ : meridianChartTransition C₁ C₂ z ∈ ball 0 C₂.radius) :
    meridianNormal (meridianChartTransition C₁ C₂ z) = meridianNormal z := by
  calc
    meridianNormal (meridianChartTransition C₁ C₂ z)
        = p.equation (C₂.coordinates.symm (meridianChartTransition C₁ C₂ z)) :=
          (C₂.normal_on_ball _ hz₂).symm
    _ = p.equation (C₁.coordinates.symm z) := by
          change p.equation (C₂.coordinates.symm (C₂.coordinates (C₁.coordinates.symm z))) = _
          rw [C₂.coordinates.symm_apply_apply]
    _ = meridianNormal z := C₁.normal_on_ball z hz₁

end MeridianChartTransitions

section MeridianShearGroupAction

/-- Zero shear is the identity on the meridian reading chart. -/
theorem meridianReadingShear_zero (z : ℝ × ℝ × ℝ) :
    PolePlacement.meridianReadingShear 0 z = z := by
  simp [PolePlacement.meridianReadingShear]

/-- Meridian reading shears form an additive action of `ℝ` on `ℝ × ℝ × ℝ`. -/
theorem meridianReadingShear_add (ε₁ ε₂ : ℝ) (z : ℝ × ℝ × ℝ) :
    PolePlacement.meridianReadingShear (ε₁ + ε₂) z =
      PolePlacement.meridianReadingShear ε₁ (PolePlacement.meridianReadingShear ε₂ z) := by
  refine Prod.ext ?_ rfl
  dsimp only [PolePlacement.meridianReadingShear]
  ring

/-- Zero-amplitude sweep reading is the identity equivalence. -/
theorem meridianSweepReading_zero :
    PolePlacement.meridianSweepReading 0 = Equiv.refl _ := by
  ext z <;> simp [PolePlacement.meridianSweepReading, PolePlacement.meridianSweepCoefficient,
    PolePlacement.meridianReadingShear]

/-- Composing two meridian sweep readings adds their shear amplitudes. -/
theorem meridianSweepReading_trans (ε₁ ε₂ : ℝ) :
    (PolePlacement.meridianSweepReading ε₁).trans (PolePlacement.meridianSweepReading ε₂) =
      PolePlacement.meridianSweepReading (ε₁ + ε₂) := by
  ext z
  · rfl
  · change (PolePlacement.meridianReadingShear
      (PolePlacement.meridianSweepCoefficient ε₂ z.1)
      (PolePlacement.meridianReadingShear
        (PolePlacement.meridianSweepCoefficient ε₁ z.1) z.2)).1 =
      (PolePlacement.meridianReadingShear
        (PolePlacement.meridianSweepCoefficient (ε₁ + ε₂) z.1) z.2).1
    dsimp only [PolePlacement.meridianReadingShear, PolePlacement.meridianSweepCoefficient]
    ring
  · rfl
  · rfl

/-- Sequential transport of `SurfaceData` by two meridian sweep readings equals
transport by the summed shear amplitude. -/
theorem meridianSweepReading_map_comp (ε₁ ε₂ : ℝ) (S : SurfaceData (ℝ × (ℝ × ℝ × ℝ))) :
    (S.map (PolePlacement.meridianSweepReading ε₁)).map
        (PolePlacement.meridianSweepReading ε₂) =
      S.map (PolePlacement.meridianSweepReading (ε₁ + ε₂)) := by
  have htr := meridianSweepReading_trans ε₁ ε₂
  refine congrArg₂ SurfaceData.mk ?_ ?_
  · change PolePlacement.meridianSweepReading ε₂ ''
        (PolePlacement.meridianSweepReading ε₁ '' S.carrier) =
      PolePlacement.meridianSweepReading (ε₁ + ε₂) '' S.carrier
    rw [← Set.image_comp]
    exact congrArg (fun e : (ℝ × (ℝ × ℝ × ℝ)) ≃ (ℝ × (ℝ × ℝ × ℝ)) => e '' S.carrier) htr
  · funext z
    change S.f ((PolePlacement.meridianSweepReading ε₁).symm
        ((PolePlacement.meridianSweepReading ε₂).symm z)) =
      S.f ((PolePlacement.meridianSweepReading (ε₁ + ε₂)).symm z)
    exact congrArg S.f (by
      simpa only [Equiv.symm_trans_apply] using congrArg (fun e => e.symm z) htr)

/-- On either open half-turn `(0, 1/2)` or `(1/2, 1)`, `sin (2πt) ≠ 0`. -/
theorem sin_two_pi_mul_ne_zero_of_open_halfTurn {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1) :
    Real.sin (2 * Real.pi * t) ≠ 0 := by
  have hp : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  rcases ht with ht | ht
  · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hp ht.1)
      (by linarith [mul_lt_mul_of_pos_left ht.2 hp])).ne'
  · have hneg : Real.sin (2 * Real.pi * t) < 0 := by
      rw [show 2 * Real.pi * t = (2 * Real.pi * t - Real.pi) + Real.pi by ring,
        Real.sin_add_pi, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi
        (by linarith [mul_lt_mul_of_pos_left ht.1 hp])
        (by linarith [mul_lt_mul_of_pos_left ht.2 hp])
    exact hneg.ne

end MeridianShearGroupAction

/-- A straightened spherical meridian atlas at `x : p.support`, pairing a global
straightening chart, a round positive meridian disk whose moving pole matches
the model `meridianPole`, and a nonzero reading shear amplitude (F l.589–598,
MWW (3.1), Definition 4.10, Lemma 4.11). -/
structure SphericalMeridianAtlas {L : FramedLink} (p : LinkPole L) (x : p.support) where
  /-- The straightened spherical meridian chart around `x`. -/
  chart : SphericalMeridianChart p x
  /-- Radius of the round positive meridian disk inside the straightened ball. -/
  radius : ℝ
  /-- Positivity of the meridian disk radius. -/
  radius_pos : 0 < radius
  /-- The meridian disk lies strictly inside the straightened normal ball. -/
  radius_lt : radius < chart.radius
  /-- Positive meridian disk realizing the round pole motion. -/
  disk : PositiveMeridianDisk L
  /-- The moving pole of `disk.placement` matches the lifted model pole. -/
  pole_eq : ∀ t : AllTimes,
    disk.placement.pole disk.base.point t = chart.lift (PolePlacement.meridianPole radius t)
  /-- Nonzero shear amplitude resolving the quarter-turn double interval. -/
  shear : ℝ
  /-- The shear amplitude is nonzero. -/
  shear_ne_zero : shear ≠ 0

namespace SphericalMeridianAtlas

variable {L : FramedLink} {p : LinkPole L} {x : p.support}

/-- Existence of a `SphericalMeridianAtlas` given a link pole `p`, a link point `x : p.support`,
and a nonzero shear amplitude `hε : ε ≠ 0` (F l.589–598). -/
theorem exists_at (p : LinkPole L) (x : p.support) {ε : ℝ} (hε : ε ≠ 0) :
    ∃ A : SphericalMeridianAtlas p x, A.shear = ε := by
  obtain ⟨C⟩ := SphericalMeridianChart.exists_at p x
  have hr : 0 < C.radius / 2 := half_pos C.radius_pos
  have hlt : C.radius / 2 < C.radius := half_lt_self C.radius_pos
  obtain ⟨M, hM⟩ := C.exists_round_pole hr hlt
  exact ⟨⟨C, C.radius / 2, hr, hlt, M, hM, ε, hε⟩, rfl⟩

variable (A : SphericalMeridianAtlas p x)

/-- The inversion-to-sphere coordinate change is smooth everywhere away from `0`,
agrees with `meridianTrace` (both carrier and full defining map), and surjects
onto the entire projected link cylinder `(A.disk.placement.fixedLinkTrace A.disk.base).carrier`. -/
theorem inversionReading_bridge :
    (∀ y : AllTimes × E3, y.2 ≠ 0 →
      ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞
        (A.chart.inversionToSphereReading A.disk A.radius) y) ∧
    (∀ y : AllTimes × E3, y.2 ≠ 0 →
      (A.chart.inversionToSphereReading A.disk A.radius y ∈
          (A.disk.placement.fixedLinkTrace A.disk.base).carrier ↔
        ((y.1 : ℝ), y.2) ∈ (PolePlacement.meridianTrace A.chart.sourceData A.radius).carrier) ∧
      (A.disk.placement.fixedLinkTrace A.disk.base).f
          (A.chart.inversionToSphereReading A.disk A.radius y) =
        (PolePlacement.meridianTrace A.chart.sourceData A.radius).f ((y.1 : ℝ), y.2)) ∧
    (A.chart.inversionToSphereReading A.disk A.radius) ''
      {y | ((y.1 : ℝ), y.2) ∈ (PolePlacement.meridianTrace A.chart.sourceData A.radius).carrier} =
        (A.disk.placement.fixedLinkTrace A.disk.base).carrier :=
  ⟨fun _ hy => A.chart.contMDiffAt_inversionToSphereReading A.disk A.pole_eq hy,
   fun _ hy => A.chart.inversionToSphereReading_agrees A.disk A.pole_eq hy,
   A.chart.inversionToSphereReading_covers A.disk A.pole_eq⟩

/-- At every open half-turn still `t ∈ (0, 1/2) ∪ (1/2, 1)`, the sheared
meridian projection of the atlas has at most one unordered double point, distinct
depths and transverse tangents at any double point, and injectivity on `(r, ∞)`. -/
theorem open_halfTurn_sheared_regularity {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1) :
    let c := PolePlacement.meridianSweepCoefficient A.shear t
    (∀ {u v w z : ℝ}, u ≠ v → w ≠ z →
      PolePlacement.meridianProjection c A.radius u t =
        PolePlacement.meridianProjection c A.radius v t →
      PolePlacement.meridianProjection c A.radius w t =
        PolePlacement.meridianProjection c A.radius z t →
      (u = w ∧ v = z) ∨ (u = z ∧ v = w)) ∧
    (∀ {u v : ℝ}, u ≠ v →
      PolePlacement.meridianProjection c A.radius u t =
        PolePlacement.meridianProjection c A.radius v t →
      (PolePlacement.meridianArc A.radius u t).2.2 ≠
        (PolePlacement.meridianArc A.radius v t).2.2 ∧
      let U := deriv (fun s => PolePlacement.meridianProjection c A.radius s t) u
      let V := deriv (fun s => PolePlacement.meridianProjection c A.radius s t) v
      U.1 * V.2 - V.1 * U.2 ≠ 0) ∧
    InjOn (fun u => PolePlacement.meridianProjection c A.radius u t) (Ioi A.radius) := by
  have hsin := sin_two_pi_mul_ne_zero_of_open_halfTurn ht
  have hc : PolePlacement.meridianSweepCoefficient A.shear t *
      Real.sin (2 * Real.pi * t) ≠ 0 := by
    unfold PolePlacement.meridianSweepCoefficient
    exact mul_ne_zero (mul_ne_zero A.shear_ne_zero hsin) hsin
  exact ⟨fun huv hwz h₁ h₂ =>
      PolePlacement.meridianProjection_unique_double A.radius_pos hc huv hwz h₁ h₂,
    fun huv h => ⟨PolePlacement.meridianProjection_double_depth_ne A.radius_pos huv h,
      PolePlacement.meridianProjection_double_transverse A.radius_pos hc huv h⟩,
    PolePlacement.meridianProjection_injOn_outer A.radius_pos _ t⟩

/-- On the three cuts `t ∈ {0, 1/2, 1}`, the atlas sweep reading fixes every
spatial point; and for every outer core end `|u| > A.radius`, the reciprocal
inner strand `|v| < A.radius` crosses `u` once in front (`t ∈ (0, 1/2)`, depth
`> 0`) and once behind (`t ∈ (1/2, 1)`, depth `< 0`). -/
theorem cuts_and_front_back_join_crossings {u : ℝ} (hu : A.radius < |u|) :
    (∀ z : ℝ × ℝ × ℝ,
      PolePlacement.meridianSweepReading A.shear (0, z) = (0, z) ∧
      PolePlacement.meridianSweepReading A.shear (1 / 2, z) = (1 / 2, z) ∧
      PolePlacement.meridianSweepReading A.shear (1, z) = (1, z)) ∧
    ∃ v : ℝ, |v| < A.radius ∧
      (∃ t ∈ Ioo (0 : ℝ) (1 / 2),
        PolePlacement.meridianProjection
            (PolePlacement.meridianSweepCoefficient A.shear t) A.radius u t =
          PolePlacement.meridianProjection
            (PolePlacement.meridianSweepCoefficient A.shear t) A.radius v t ∧
        0 < (PolePlacement.meridianArc A.radius u t).2.2) ∧
      (∃ t ∈ Ioo (1 / 2 : ℝ) 1,
        PolePlacement.meridianProjection
            (PolePlacement.meridianSweepCoefficient A.shear t) A.radius u t =
          PolePlacement.meridianProjection
            (PolePlacement.meridianSweepCoefficient A.shear t) A.radius v t ∧
        (PolePlacement.meridianArc A.radius u t).2.2 < 0) := by
  refine ⟨PolePlacement.meridianSweepReading_cuts A.shear, ?_⟩
  obtain ⟨v, hv, ⟨tf, htf, hcf⟩, ⟨tb, htb, hcb⟩⟩ :=
    PolePlacement.meridianSweepReading_join A.radius_pos hu A.shear
  exact ⟨v, hv,
    ⟨tf, htf, hcf, PolePlacement.meridianArc_front A.radius_pos htf⟩,
    ⟨tb, htb, hcb, PolePlacement.meridianArc_behind A.radius_pos htb⟩⟩

/-- Contrast with the unsheared projection (`ε = 0`): for any core half-length
`a > A.radius`, every outer parameter `u ∈ (A.radius, a)` is doubled at the
front quarter-turn `t = 1/4` against a reciprocal inner parameter in `(0, r)`. -/
theorem unsheared_quarterTurn_doubled_interval {a u : ℝ} (hu : u ∈ Ioo A.radius a) :
    ∃ v ∈ Ioo (0 : ℝ) A.radius,
      PolePlacement.meridianProjection 0 A.radius u (1 / 4) =
        PolePlacement.meridianProjection 0 A.radius v (1 / 4) :=
  PolePlacement.meridianProjection_doubled_core A.radius_pos hu

end SphericalMeridianAtlas

/-! ### Section 3: Pole transport, band slabs, collar height, germ comparison, and obstructions -/

/-- A complete pole-transport package connecting two link poles `p, q : LinkPole L`
along a prescribed orientation-preserving rotation `Q ∈ SO(4)` with a
post-chosen outer collar ball `ball 0 outerRadius` and a compact band-slab
realization (F l.590–598, 1756–1762). -/
structure PoleTransportPackage {L : FramedLink} (p q : LinkPole L)
    (Q : E4 ≃ₗᵢ[ℝ] E4) where
  /-- The link-disjoint 4-dimensional reading rotation path. -/
  rotation : ReadingRotation
  /-- Stationary left end band `s ≤ 1/4` equal to the identity frame. -/
  left_band : ∀ s ≤ (1 / 4 : ℝ), rotation.frame s = .refl ℝ E4
  /-- Stationary right end band `s ≥ 3/4` equal to `Q`. -/
  right_band : ∀ s ≥ (3 / 4 : ℝ), rotation.frame s = Q
  /-- The physical moving pole avoids `linkSupport L` at all times. -/
  avoids_link : ∀ s : ℝ, rotation.frame s p.point ∉ linkSupport L
  /-- Radius of the common outer collar ball chosen after the motion. -/
  outerRadius : ℝ
  /-- Positivity of the outer collar radius. -/
  outerRadius_pos : 0 < outerRadius
  /-- The band transport on `[0, 1]` fixing `(ball 0 outerRadius)ᶜ`. -/
  bandTransport :
    (rotation.polePlacement AllTimes).BandTransport p 0 1 (ball 0 outerRadius)ᶜ
  /-- The spatial motion support stays inside `ball 0 outerRadius`. -/
  support_subset : bandTransport.motion.support ⊆ ball 0 outerRadius
  /-- The entire projected link track on `[0, 1]` stays inside `ball 0 outerRadius`. -/
  track_subset : ∀ (t : AllTimes), (t : ℝ) ∈ Icc (0 : ℝ) 1 → ∀ x : p.support,
    (rotation.polePlacement AllTimes).project p.point (t, PolePlacement.spherePoint p x) ∈
      ball 0 outerRadius
  /-- Actual compact relative ambient slab realization of the transported band. -/
  slabRealization :
    RelativeSlabRealization
      ((rotation.polePlacement AllTimes).bandLowerProduct p 0 1)
      ((rotation.polePlacement AllTimes).bandTrace p 0 1)
      (univ ×ˢ (ball 0 outerRadius)ᶜ)

namespace PoleTransportPackage

variable {L : FramedLink} {p q : LinkPole L} {Q : E4 ≃ₗᵢ[ℝ] E4}

/-- Existence of a `PoleTransportPackage` given two link poles `p, q : LinkPole L` and an
isometry `Q ∈ SO(4)` (`hQ : det Q = 1`) sending `p.point` to `q.point` (`hpq`), connecting
`PrescribedPoleRotation` with `PoleBandSlab` (F l.590–598). -/
theorem exists_of_prescribed (p q : LinkPole L) (Q : E4 ≃ₗᵢ[ℝ] E4)
    (hQ : (LinearEquiv.det Q.toLinearEquiv : ℝ) = 1)
    (hpq : Q.unitSphereEquiv p.point = q.point) :
    Nonempty (PoleTransportPackage p q Q) := by
  obtain ⟨R, hleft, hright, hsafe, r, hr, B, hsupp, htrack⟩ :=
    p.exists_outerBandTransport q Q hQ hpq
  obtain ⟨S⟩ := B.exists_realization (show (0 : unitInterval) ≤ 1 by exact zero_le_one)
  exact ⟨⟨R, hleft, hright, hsafe, r, hr, B, hsupp, htrack, S⟩⟩

variable (P : PoleTransportPackage p q Q)

/-- The `PolePlacement` on `AllTimes` associated with `P.rotation`. -/
def placement : PolePlacement AllTimes := P.rotation.polePlacement AllTimes

/-- The pole of `P.placement` avoids `linkSupport L` at every time `t : AllTimes`. -/
theorem pole_avoids (t : AllTimes) :
    (P.placement.pole p.point t : E4) ∉ linkSupport L := by
  have h : (P.placement.pole p.point t : E4) = P.rotation.frame t p.point :=
    LinearIsometryEquiv.coe_unitSphereEquiv_apply (P.rotation.frame t) p.point
  rw [h]
  exact P.avoids_link t

/-- On the left end band `t ≤ 1/4`, the pole placement motion is the identity
on every spherical point. -/
theorem motion_eq_id_on_left_band {t : AllTimes} (ht : (t : ℝ) ≤ 1 / 4) (u : Sphere) :
    P.placement.motion (t, u) = (t, u) := by
  change (t, (P.rotation.frame t).unitSphereEquiv u) = (t, u)
  simp [P.left_band t ht]

/-- On the right end band `t ≥ 3/4`, the moving pole rests identically at `q.point`. -/
theorem pole_eq_target_on_right_band (hpq : Q.unitSphereEquiv p.point = q.point)
    {t : AllTimes} (ht : (3 / 4 : ℝ) ≤ t) :
    P.placement.pole p.point t = q.point := by
  change (P.rotation.frame t).unitSphereEquiv p.point = q.point
  rw [P.right_band t ht, hpq]

/-- The transported pole band trace equals the restriction of the punctured
fixed-link cylinder of MWW Definition 4.10 with its original defining map. -/
theorem bandTrace_eq_puncturedCylinder :
    P.placement.bandTrace p 0 1 =
      ⟨{z | z.1 ∈ Icc (0 : ℝ) 1 ∧
        (P.placement.lift p.point (⟨z.1, mem_univ _⟩, z.2) : E4) ∈ linkSupport L},
        fun z => P.placement.equation L p.point (⟨z.1, mem_univ _⟩, z.2)⟩ :=
  P.placement.bandTrace_eq_puncturedCylinder p (fun t _ => P.pole_avoids t)

/-- Full-germ comparison bridge (`PoleGermComparison`): `fixedToCarried` covers
the complete fixed link trace, maps it onto the product `carriedLinkTrace`,
yields `SameGerm` with the pullback equation, and restricts to the identity on
the entire left stationary band `t ≤ 1/4` (F l.596–598). -/
theorem germComparison_bridge :
    ((P.placement.fixedLinkTrace p).carrier ⊆ (P.placement.fixedToCarried p).source ∧
      (P.placement.fixedToCarried p) '' (P.placement.fixedLinkTrace p).carrier =
        (P.placement.carriedLinkTrace p).carrier) ∧
    (P.placement.fixedLinkTrace p).SameGerm
      ⟨(P.placement.fixedLinkTrace p).carrier,
        (P.placement.carriedLinkTrace p).f ∘ P.placement.fixedToCarried p⟩ ∧
    (∀ z : AllTimes × E3, (z.1 : ℝ) ≤ 1 / 4 → P.placement.fixedToCarried p z = z) :=
  ⟨P.placement.fixedToCarried_carrier p P.pole_avoids,
   P.placement.fixedToCarried_sameGerm p P.pole_avoids,
   fun z hz => P.placement.fixedToCarried_at_fixed p z (P.motion_eq_id_on_left_band hz _)⟩

end PoleTransportPackage

/-- A height-reparametrized radial pole collar at the endpoint `G.chart (e i)` of
a `RealizesMotion F G Φ e` (F l.587–598). -/
structure EndpointPoleCollarHeightPackage {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X} {F G : Filling H X o c}
    {Φ : Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    (i : Fin F.n) (p : LinkPole (F.link i)) (height : X → ℝ) (a : ℝ) where
  /-- The dependent tag is preserved across the motion. -/
  tag_eq : G.tag (e i) = F.tag i
  /-- Partial diffeomorphism trading radial coordinate for `height`. -/
  reparam : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ))
    (E3 × ℝ) (E3 × ℝ) ∞
  /-- Open spatial neighborhood of `p.support`. -/
  spatialOpen : Set E3
  /-- Open height interval around `a`. -/
  heightOpen : Set ℝ
  /-- `spatialOpen` is open. -/
  isOpen_spatial : IsOpen spatialOpen
  /-- `heightOpen` is open. -/
  isOpen_height : IsOpen heightOpen
  /-- `p.support` lies in `spatialOpen`. -/
  support_subset : p.support ⊆ spatialOpen
  /-- `a` lies in `heightOpen`. -/
  height_mem : a ∈ heightOpen
  /-- The product neighborhood lies in `reparam.target`. -/
  target_subset : spatialOpen ×ˢ heightOpen ⊆ reparam.target
  /-- The boundary link at height `a` pulls back to radius `1`. -/
  boundary_at_cut : ∀ x ∈ p.support, reparam.symm (x, a) = (x, 1)
  /-- Full transport, height, normal-equation, half-product carrier, and local
  diffeomorphism properties on `spatialOpen ×ˢ heightOpen`. -/
  collar_data : ∀ z ∈ spatialOpen ×ˢ heightOpen,
    let y := poleProductChart p (G.chart (e i)) (reparam.symm z)
    y = Φ.final (poleProductChart p (F.chart i) (reparam.symm z)) ∧
      height y = z.2 ∧ G.surface.f y = p.equation z.1 ∧
      (y ∈ G.surface.carrier ↔ z.1 ∈ p.support ∧ a ≤ z.2) ∧
      IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
        (poleProductChart p (G.chart (e i)) ∘ reparam.symm) z

namespace EndpointPoleCollarHeightPackage

/-- Construct an `EndpointPoleCollarHeightPackage` from `RealizesMotion` and
transverse radial height hypotheses (F l.587–598). -/
theorem exists_of_realizesMotion {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X} {F G : Filling H X o c}
    {Φ : Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) (i : Fin F.n) (p : LinkPole (F.link i))
    (height : X → ℝ) (a : ℝ) {O : Set (E3 × ℝ)}
    (hO : IsOpen O) (hCore : p.support ×ˢ ({1} : Set ℝ) ⊆ O)
    (hSmooth : ContDiffOn ℝ ∞ (height ∘ poleProductChart p (G.chart (e i))) O)
    (hPos : ∀ x ∈ p.support,
      0 < fderiv ℝ (height ∘ poleProductChart p (G.chart (e i))) (x, 1) (0, 1))
    (hBoundary : ∀ x ∈ p.support,
      height (poleProductChart p (G.chart (e i)) (x, 1)) = a) :
    Nonempty (EndpointPoleCollarHeightPackage (Φ := Φ) (e := e) i p height a) := by
  obtain ⟨hTag, D, W, I, hW, hI, hKW, hAI, hWI, hCut, hData⟩ :=
    h.exists_endpoint_poleCollar_at_height i p height a hO hCore hSmooth hPos hBoundary
  exact ⟨⟨hTag, D, W, I, hW, hI, hKW, hAI, hWI, hCut, hData⟩⟩

/-- On the boundary slice `z = (x, a)` for `x ∈ p.support`, the height-collared
endpoint point lies on `G.surface.carrier`, has height `a`, and has zero normal
defining value. -/
theorem boundary_slice_on_carrier {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X} {F G : Filling H X o c}
    {Φ : Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    {i : Fin F.n} {p : LinkPole (F.link i)} {height : X → ℝ} {a : ℝ}
    (C : EndpointPoleCollarHeightPackage (Φ := Φ) (e := e) i p height a)
    {x : E3} (hx : x ∈ p.support) :
    let y := poleProductChart p (G.chart (e i)) (x, 1)
    y = Φ.final (poleProductChart p (F.chart i) (x, 1)) ∧
      height y = a ∧ G.surface.f y = 0 ∧ y ∈ G.surface.carrier := by
  have hz : (x, a) ∈ C.spatialOpen ×ˢ C.heightOpen := ⟨C.support_subset hx, C.height_mem⟩
  have hdata := C.collar_data (x, a) hz
  rw [C.boundary_at_cut x hx] at hdata
  refine ⟨hdata.1, hdata.2.1, hdata.2.2.1.trans ((F.link i).f_eq_zero _ hx.1),
    hdata.2.2.2.1.mpr ⟨hx, le_rfl⟩⟩

end EndpointPoleCollarHeightPackage

section WindingAndExteriorObstructions

/-- Generalized relative collar winding obstruction: two distinct integer
normal-rotation degrees `m ≠ n` on the inner and outer boundaries of a radial
collar cannot be joined by a continuous closed loop family (F l.596–598). -/
theorem no_closed_relativeCollar_winding_mismatch (m n : ℤ) (hmn : m ≠ n)
    (F : C(unitInterval × unitInterval, Circle))
    (inner : ∀ t, F (0, t) = normalRotationLoop m t)
    (outer : ∀ t, F (1, t) = normalRotationLoop n t)
    (closed : ∀ r, F (r, 0) = F (r, 1)) : False :=
  hmn (normalRotationLoop_index_eq_of_homotopy m n F inner outer closed)

/-- No nonzero integer rotation `n ≠ 0` on the inner boundary of a radial collar
can close against a stationary outer frame `F (1, t) = 1` (generalizing
`no_closed_relativeCollar_rotation`). -/
theorem no_closed_relativeCollar_nonzero_rotation {n : ℤ} (hn : n ≠ 0)
    (F : C(unitInterval × unitInterval, Circle))
    (inner : ∀ t, F (0, t) = normalRotationLoop n t)
    (outer : ∀ t, F (1, t) = 1)
    (closed : ∀ r, F (r, 0) = F (r, 1)) : False :=
  no_closed_relativeCollar_winding_mismatch n 0 hn F inner
    (fun t => (outer t).trans (by simp [normalRotationLoop])) closed

/-- Reversed relative collar obstruction: a fixed inner frame cannot close
against a once-rotating outer frame across a protected radial collar. -/
theorem no_closed_relativeCollar_outer_rotation
    (F : C(unitInterval × unitInterval, Circle))
    (inner : ∀ t, F (0, t) = 1)
    (outer : ∀ t, F (1, t) = normalRotationLoop 1 t)
    (closed : ∀ r, F (r, 0) = F (r, 1)) : False :=
  let G : C(unitInterval × unitInterval, Circle) :=
    ⟨fun p => F (unitInterval.symm p.1, p.2),
      F.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
  no_closed_relativeCollar_rotation G
    (fun t => by simpa [G] using outer t)
    (fun t => by simpa [G] using inner t)
    (fun r => closed (unitInterval.symm r))

/-- Sharp obstruction from `LatitudePoleReading` combined with `PoleGermComparison`:
the latitude circle separates its antipodal Euclidean supports at radii `1` and
`4` across `paddedExterior` (preventing fixed-exterior transport), while any
slice half-turn prevents a stationary `SameGerm` identification. -/
theorem pole_obstruction_summary {H : FramedLink → Type} (v : H LatitudePoleReading.link) :
    (∃ (F : BallFilling H LatitudePoleReading.link) (i : Fin F.n)
        (p q : LinkPole (F.link i)),
      F.tag i = ⟨LatitudePoleReading.link, v⟩ ∧ p.support.Nonempty ∧
      IsClosed LatitudePoleReading.paddedExterior ∧
      Disjoint p.support LatitudePoleReading.paddedExterior ∧
      Disjoint q.support LatitudePoleReading.paddedExterior ∧
      (∀ z ∈ (p.transition q).source, q.equation (p.transition q z) = p.equation z) ∧
      ∀ z ∈ p.support,
        ¬ Relation.EqvGen (exteriorTransportStep LatitudePoleReading.paddedExterior)
          z (p.transition q z)) ∧
    (∀ (S : TopologicalSpace.Opens ℝ) (L : FramedLink) (A : PolePlacement S)
        (p : LinkPole L) (t : S) {x : E3}, x ∈ p.support →
      (fun y => (A.fixedLinkTrace p).f (t, y)) =ᶠ[𝓝 x] -p.equation →
      ¬ (A.fixedLinkTrace p).SameGerm (A.carriedLinkTrace p)) :=
  ⟨LatitudePoleReading.radial_input_obstruction v,
    fun _ _ A p t _ hx h => A.not_sameGerm_of_halfTurn p t hx h⟩

end WindingAndExteriorObstructions

/-! ### Section 4: Framed tubes, ambient tube transport, and componentwise normal twists -/

section FramedTubeConstructions

variable {W M : Type} [TopologicalSpace W] [ChartedSpace E4 W]
  [TopologicalSpace M] [ChartedSpace (Fin 2 → ℝ) M]

/-- Nonzero complex multiplication on the normal plane `E2` as a smooth
diffeomorphism (with inverse `normalMul a⁻¹`). -/
def normalMulDiffeomorph {a : ℂ} (ha : a ≠ 0) :
    E2 ≃ₘ^∞⟮𝓘(ℝ, E2), 𝓘(ℝ, E2)⟯ E2 where
  toFun := normalMul a
  invFun := normalMul a⁻¹
  left_inv := normalMul_inv_cancel ha
  right_inv v := by
    simpa only [inv_inv] using normalMul_inv_cancel (inv_ne_zero ha) v
  contMDiff_toFun := (normalMul a).contDiff.contMDiff
  contMDiff_invFun := (normalMul a⁻¹).contDiff.contMDiff

/-- Push a `FramedTube ι` forward along an ambient diffeomorphism `φ : W ≃ₘ W`
to obtain a `FramedTube (φ ∘ ι)` on the image open neighborhood (F l.596–598). -/
def framedTubePushforward {ι : M → W} (T : FramedTube ι)
    (φ : W ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ W) : FramedTube (φ ∘ ι) where
  domain := ⟨φ '' (T.domain : Set W), φ.toHomeomorph.isOpenMap _ T.domain.isOpen⟩
  coordinates :=
    let U : TopologicalSpace.Opens W :=
      ⟨φ '' (T.domain : Set W), φ.toHomeomorph.isOpenMap _ T.domain.isOpen⟩
    let eDom : T.domain ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U :=
      { toFun := fun x => ⟨φ x.val, ⟨x.val, x.property, rfl⟩⟩
        invFun := fun y => ⟨φ.symm y.val, by
          rcases y.property with ⟨x, hx, hxy⟩
          change φ.symm y.val ∈ (T.domain : Set W)
          simpa only [← hxy, φ.symm_apply_apply] using hx⟩
        left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.val)
        right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.val)
        contMDiff_toFun := fun x =>
          (ContMDiffAt.subtypeVal_comp_iff U _ x).mp
            ((φ.contMDiff.comp contMDiff_subtypeVal) x)
        contMDiff_invFun := fun y =>
          (ContMDiffAt.subtypeVal_comp_iff T.domain _ y).mp
            ((φ.symm.contMDiff.comp contMDiff_subtypeVal) y) }
    T.coordinates.trans eDom
  zero x := by
    change φ (T.coordinates (x, 0) : W) = φ (ι x)
    rw [T.zero x]

/-- Pushing a framed tube forward along `φ` pulls back the defining map
identically at every point of `W` (including outside the tube). -/
theorem definingMap_framedTubePushforward {ι : M → W} (T : FramedTube ι)
    (φ : W ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ W) (y : W) :
    (framedTubePushforward T φ).definingMap (φ y) = T.definingMap y := by
  by_cases hy : y ∈ T.domain
  · have hφy : φ y ∈ (framedTubePushforward T φ).domain := ⟨y, hy, rfl⟩
    rw [FramedTube.definingMap_on (framedTubePushforward T φ) ⟨φ y, hφy⟩,
      FramedTube.definingMap_on T ⟨y, hy⟩]
    change (T.coordinates.symm ⟨φ.symm (φ y), _⟩).2 = (T.coordinates.symm ⟨y, hy⟩).2
    congr 2
    exact Subtype.ext (φ.symm_apply_apply y)
  · have hφy : φ y ∉ (framedTubePushforward T φ).domain := by
      intro hmem
      rcases hmem with ⟨z, hz, hzy⟩
      exact hy ((φ.injective hzy) ▸ hz)
    simp only [FramedTube.definingMap, hy, hφy, ↓reduceDIte]

/-- Pushing a framed tube forward along `φ` commutes with cutting by an open
hole and `SurfaceData.map`. -/
theorem cutSurface_framedTubePushforward {ι : M → W} (T : FramedTube ι)
    (φ : W ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ W) (hole : Set W) :
    (framedTubePushforward T φ).cutSurface (φ '' hole) =
      (T.cutSurface hole).map φ.toEquiv := by
  refine congrArg₂ SurfaceData.mk ?_ ?_
  · change range (φ ∘ ι) \ φ '' hole = φ '' (range ι \ hole)
    rw [Set.range_comp, Set.image_sdiff (f := φ) φ.injective]
  · funext y
    change (framedTubePushforward T φ).definingMap y = T.definingMap (φ.symm y)
    simpa only [φ.apply_symm_apply] using definingMap_framedTubePushforward T φ (φ.symm y)

/-- Rotate/rescale the normal fiber of a framed tube by a nonzero complex
constant `a : ℂ`, multiplying its defining map by `normalMul a` everywhere
while preserving the open tube domain and zero section (F l.596–598). -/
def framedTubeTwistConst {ι : M → W} (T : FramedTube ι) {a : ℂ} (ha : a ≠ 0) :
    FramedTube ι where
  domain := T.domain
  coordinates :=
    ((Diffeomorph.refl 𝓘(ℝ, Fin 2 → ℝ) M ∞).prodCongr
      (normalMulDiffeomorph (inv_ne_zero ha))).trans T.coordinates
  zero x := by
    change (T.coordinates (x, normalMul a⁻¹ 0) : W) = ι x
    rw [map_zero]
    exact T.zero x

/-- Twisting a framed tube by `a ≠ 0` multiplies its defining map by
`normalMul a` at every point `y : W`, preserving normal orientation
(`det (normalMul a) = ‖a‖^2 > 0`). -/
theorem definingMap_framedTubeTwistConst {ι : M → W} (T : FramedTube ι)
    {a : ℂ} (ha : a ≠ 0) (y : W) :
    (framedTubeTwistConst T ha).definingMap y = normalMul a (T.definingMap y) := by
  by_cases hy : y ∈ T.domain
  · rw [FramedTube.definingMap_on (framedTubeTwistConst T ha) ⟨y, hy⟩,
      FramedTube.definingMap_on T ⟨y, hy⟩]
    change normalMul a⁻¹⁻¹ (T.coordinates.symm ⟨y, hy⟩).2 =
      normalMul a (T.coordinates.symm ⟨y, hy⟩).2
    rw [inv_inv]
  · simp only [FramedTube.definingMap, framedTubeTwistConst, hy, ↓reduceDIte, map_zero]

/-- Constructing a `FramedTube` from normal-bundle coordinates (`TubeExistence`)
together with its cut-surface `IsFramedSurface` and pushed-forward tube under
any ambient diffeomorphism `φ` (F l.596–598). -/
theorem exists_framedTube_and_pushforward [IsManifold (𝓡 4) ∞ W] [T2Space W]
    [SecondCountableTopology W] [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M]
    (ι : SmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ M W) :
    let := ι.instTopologicalSpaceNormalBundle (K := E2) (by simp)
    let := ι.normalSpaceFiberBundle (P := E2) (by simp) (by simp)
    ∀ (τ : TotalSpace E2 (fun x => ι.isImmersion.NormalSpace x (by simp)) ≃ₘ^∞⟮
        (𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2),
        (𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2)⟯ (M × E2)),
      (∀ x, τ (Bundle.zeroSection E2
        (fun x => ι.isImmersion.NormalSpace x (by simp)) x) = (x, 0)) →
      ∀ (hole : Set W), IsClosed (range ι \ hole) →
      ∀ (φ : W ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ W),
      ∃ T : FramedTube (ι : M → W),
        IsFramedSurface (T.cutSurface hole) hole ∧
        IsFramedSurface ((framedTubePushforward T φ).cutSurface (φ '' hole)) (φ '' hole) ∧
        (framedTubePushforward T φ).cutSurface (φ '' hole) =
          (T.cutSurface hole).map φ.toEquiv := by
  let := ι.instTopologicalSpaceNormalBundle (K := E2) (by simp)
  let := ι.normalSpaceFiberBundle (P := E2) (by simp) (by simp)
  dsimp only
  intro τ hτ hole hclosed φ
  obtain ⟨T⟩ := exists_framedTube_of_normalCoordinates ι τ hτ
  have hclosed' : IsClosed (range (φ ∘ (ι : M → W)) \ φ '' hole) := by
    rw [Set.range_comp, ← Set.image_sdiff (f := φ) φ.injective]
    exact φ.toHomeomorph.isClosedMap _ hclosed
  exact ⟨T, T.isFramedSurface_cut hole hclosed,
    (framedTubePushforward T φ).isFramedSurface_cut (φ '' hole) hclosed',
    cutSurface_framedTubePushforward T φ hole⟩

end FramedTubeConstructions

section ComponentTwistPackageSection

/-- The original link atlas is used for the spherical link carrier. -/
local instance (L : FramedLink) : ChartedSpace (Fin 1 → ℝ) (linkSupport L) :=
  framedLinkChartedSpace L
/-- The original spherical link is a smooth 1-manifold. -/
local instance (L : FramedLink) : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkSupport L) :=
  isManifold_framedLink L
/-- Each connected component inherits the original link atlas. -/
local instance (L : FramedLink) (x : linkSupport L) :
    ChartedSpace (Fin 1 → ℝ) (linkComponent L x) :=
  linkComponentChartedSpace L x
/-- Each connected component of the spherical link is a smooth 1-manifold. -/
local instance (L : FramedLink) (x : linkSupport L) :
    IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkComponent L x) :=
  isManifold_linkComponent L x
/-- The complex unit circle has real codimension one. -/
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

/-- Complete oriented componentwise twist package for a chosen component of an
actual spherical framed link `L` (F l.582–586, 596–598). -/
structure ComponentTwistPackage (L : FramedLink) (x : linkSupport L) where
  /-- Oriented smooth circle parametrization of the chosen link component. -/
  param : Circle ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ, Fin 1 → ℝ)⟯ (linkComponent L x)
  /-- The parametrization sends `1 : Circle` to the chosen basepoint `x`. -/
  basepoint : param 1 = ⟨x, mem_connectedComponent⟩
  /-- The parametrization preserves the link component orientation everywhere. -/
  oriented : ∀ z, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
    circleOrientation (linkComponentOrientation L x) param z
  /-- Degree-one radial unit normal gauge extending the componentwise phase. -/
  gauge : NormalGauge L
  /-- On the chosen component, the gauge reads the circle parameter with degree `1`. -/
  gauge_on_component : ∀ z : Circle,
    gauge.value (linkComponentInclusion L x (param z)) = (z : ℂ)
  /-- The gauge has unit complex norm everywhere in `E4`. -/
  gauge_unit : ∀ y : E4, ‖gauge.value y‖ = 1
  /-- Every integer twist preserves the full normal germ near every other component. -/
  fixes_other_components : ∀ y : linkSupport L, y ∉ linkComponent L x → ∀ n : ℤ,
    (gauge.twist n).f =ᶠ[𝓝 (y : E4)] L.f

namespace ComponentTwistPackage

variable {L : FramedLink} {x : linkSupport L}

/-- Existence of a `ComponentTwistPackage` at any point `x : linkSupport L` of a framed link `L`
(F l.596–598). -/
theorem exists_at (L : FramedLink) (x : linkSupport L) :
    Nonempty (ComponentTwistPackage L x) := by
  obtain ⟨e, g, hbase, hori, hval, hunit, hother⟩ :=
    exists_oriented_componentTwistGauge L x
  exact ⟨⟨e, hbase, hori, g, hval, hunit, hother⟩⟩

variable (P : ComponentTwistPackage L x)

/-- The unit gauge value is everywhere nonzero in `E4`. -/
theorem gauge_ne_zero (y : E4) : P.gauge.value y ≠ 0 :=
  norm_ne_zero_iff.mp ((P.gauge_unit y).trans_ne one_ne_zero)

/-- The zero twist recovers the original defining equation identically. -/
theorem twist_zero_f : (P.gauge.twist 0).f = L.f := by
  funext y
  apply normalComplex.injective
  rw [NormalGauge.twist, NormalGauge.f_reframe, NormalGauge.normalComplex_equation,
    NormalGauge.value_zpow]
  simp

/-- Additive integer composition law for componentwise normal twists on `E4`:
twisting by `m + n` equals applying `normalMul (gauge ^ (-m))` to the `n`-twist. -/
theorem twist_add_f (m n : ℤ) (y : E4) :
    (P.gauge.twist (m + n)).f y =
      normalMul (P.gauge.value y ^ (-m)) ((P.gauge.twist n).f y) := by
  apply normalComplex.injective
  simp only [NormalGauge.twist, NormalGauge.f_reframe, NormalGauge.normalComplex_equation,
    NormalGauge.value_zpow, normalComplex_normalMul]
  rw [← mul_assoc, ← zpow_add₀ (P.gauge_ne_zero y), neg_add]

/-- Every integer component twist has unit normal determinant (`= 1 > 0`) at
every point `y : E4`, certifying orientation preservation of the normal plane. -/
theorem det_twist_multiplier_eq_one (n : ℤ) (y : E4) :
    (normalMul (P.gauge.value y ^ (-n))).det = 1 := by
  rw [det_normalMul, norm_zpow, P.gauge_unit y, one_zpow, one_pow]

/-- Derivative composition law along the parametrized component: the normal
differential of the `(m + n)`-twist composes the `m`-twist rotation with the
`n`-twist differential. -/
theorem fderiv_twist_add_component (m n : ℤ) (z : Circle) :
    fderiv ℝ (P.gauge.twist (m + n)).f (linkComponentInclusion L x (P.param z)) =
      (normalMul ((z : ℂ) ^ (-m))).comp
        (fderiv ℝ (P.gauge.twist n).f (linkComponentInclusion L x (P.param z))) := by
  rw [fderiv_twist_component L x P.param P.gauge P.gauge_on_component (m + n) z,
    fderiv_twist_component L x P.param P.gauge P.gauge_on_component n z,
    ← ContinuousLinearMap.comp_assoc]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  apply normalComplex.injective
  simp only [ContinuousLinearMap.comp_apply, normalComplex_normalMul, ← mul_assoc,
    ← zpow_add₀ (Circle.coe_ne_zero z), neg_add]

/-- Winding quantization & relative collar obstruction bridge (`ComponentTwist` +
`RelativeCollarWinding`): for every nonzero integer twist `n ≠ 0`, the gauge
phase loop along the parametrized component has degree `n` and CANNOT close
continuously against a stationary outer collar frame (F l.596–598). -/
theorem twist_winding_obstructed {n : ℤ} (hn : n ≠ 0)
    (F : C(unitInterval × unitInterval, Circle))
    (inner : ∀ t, (F (0, t) : ℂ) =
      P.gauge.value (linkComponentInclusion L x (P.param (Circle.expLoop t))) ^ n)
    (outer : ∀ t, F (1, t) = 1)
    (closed : ∀ r, F (r, 0) = F (r, 1)) : False := by
  have hinner : ∀ t, F (0, t) = normalRotationLoop n t := fun t => by
    apply Subtype.ext
    rw [inner t, coe_normalRotationLoop_component L x P.param P.gauge P.gauge_on_component n t]
  exact no_closed_relativeCollar_nonzero_rotation hn F hinner outer closed

end ComponentTwistPackage

/-- Combined framed-tube and component-twist package (GM.1/GM.4; F l.582–598). -/
structure FramedTubeTwistPackage {W M : Type} [TopologicalSpace W] [ChartedSpace E4 W]
    [TopologicalSpace M] [ChartedSpace (Fin 2 → ℝ) M]
    (ι : M → W) (L : FramedLink) (x : linkSupport L) where
  /-- Framed product tube around the embedded surface `ι`. -/
  tube : FramedTube ι
  /-- Oriented componentwise twist package for the chosen spherical link component. -/
  componentTwist : ComponentTwistPackage L x

/-- Construct a `FramedTubeTwistPackage` given normal-bundle coordinates (`TubeExistence`) for a
smooth surface embedding `ι` and a point `x` of a spherical framed link `L`
(`ComponentTwist`). -/
theorem FramedTubeTwistPackage.exists_of_normalCoordinates
    {W M : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    [T2Space W] [SecondCountableTopology W]
    [TopologicalSpace M] [ChartedSpace (Fin 2 → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M]
    (ι : SmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ M W) :
    let := ι.instTopologicalSpaceNormalBundle (K := E2) (by simp)
    let := ι.normalSpaceFiberBundle (P := E2) (by simp) (by simp)
    ∀ (τ : TotalSpace E2 (fun x => ι.isImmersion.NormalSpace x (by simp)) ≃ₘ^∞⟮
        (𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2),
        (𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2)⟯ (M × E2)),
      (∀ x, τ (Bundle.zeroSection E2
        (fun x => ι.isImmersion.NormalSpace x (by simp)) x) = (x, 0)) →
      ∀ (L : FramedLink) (x : linkSupport L),
      Nonempty (FramedTubeTwistPackage (ι : M → W) L x) := by
  let := ι.instTopologicalSpaceNormalBundle (K := E2) (by simp)
  let := ι.normalSpaceFiberBundle (P := E2) (by simp) (by simp)
  dsimp only
  intro τ hτ L x
  obtain ⟨T⟩ := exists_framedTube_of_normalCoordinates ι τ hτ
  obtain ⟨C⟩ := ComponentTwistPackage.exists_at L x
  exact ⟨⟨T, C⟩⟩

end ComponentTwistPackageSection

/-! ### Section 5: Master unifying assembly and coherence theorems -/

/-- Master GM.1/GM.4 assembly unifying a straightened spherical meridian atlas,
a prescribed pole-rotation transport package with band-slab realization and
germ comparison, and an oriented componentwise twist package at the same base
point `x : p.support` (F l.582–601, 1756–1762; MWW §3.1–3.2, 4.10–4.11). -/
structure PoleMeridianTubeMasterAssembly {L : FramedLink} (p q : LinkPole L)
    (Q : E4 ≃ₗᵢ[ℝ] E4) (x : p.support) where
  /-- Straightened spherical meridian atlas with round pole disk and shear. -/
  meridianAtlas : SphericalMeridianAtlas p x
  /-- Prescribed pole rotation, outer collar, band transport, and slab realization. -/
  poleTransport : PoleTransportPackage p q Q
  /-- Oriented componentwise twist gauge at the spherical point corresponding to `x`. -/
  componentTwist : ComponentTwistPackage L ⟨(PolePlacement.spherePoint p x : E4), x.property⟩

namespace PoleMeridianTubeMasterAssembly

variable {L : FramedLink}

/-- Existence of `PoleMeridianTubeMasterAssembly` given a framed link `L`, a pair of admissible
poles `p, q : LinkPole L`, `Q ∈ SO(4)` with `Q p = q`, a link basepoint `x : p.support`, and a
nonzero shear amplitude `hε : ε ≠ 0`. -/
theorem exists_master (p q : LinkPole L) (Q : E4 ≃ₗᵢ[ℝ] E4)
    (hQ : (LinearEquiv.det Q.toLinearEquiv : ℝ) = 1)
    (hpq : Q.unitSphereEquiv p.point = q.point)
    (x : p.support) {ε : ℝ} (hε : ε ≠ 0) :
    ∃ A : PoleMeridianTubeMasterAssembly p q Q x, A.meridianAtlas.shear = ε := by
  obtain ⟨MA, hMA⟩ := SphericalMeridianAtlas.exists_at p x hε
  obtain ⟨PT⟩ := PoleTransportPackage.exists_of_prescribed p q Q hQ hpq
  obtain ⟨CT⟩ := ComponentTwistPackage.exists_at L
    ⟨(PolePlacement.spherePoint p x : E4), x.property⟩
  exact ⟨⟨MA, PT, CT⟩, hMA⟩

/-- Master coherence theorem tying together the meridian atlas, pole band-slab
transport, full-germ comparison, and quantized componentwise twists. -/
theorem master_coherence {p q : LinkPole L} {Q : E4 ≃ₗᵢ[ℝ] E4} {x : p.support}
    (hpq : Q.unitSphereEquiv p.point = q.point)
    (A : PoleMeridianTubeMasterAssembly p q Q x) :
    -- (1) Meridian atlas inversion-to-sphere coverage & cut-slice identity
    ((A.meridianAtlas.chart.inversionToSphereReading
        A.meridianAtlas.disk A.meridianAtlas.radius) ''
      {y | ((y.1 : ℝ), y.2) ∈
        (PolePlacement.meridianTrace A.meridianAtlas.chart.sourceData
          A.meridianAtlas.radius).carrier} =
      (A.meridianAtlas.disk.placement.fixedLinkTrace
        A.meridianAtlas.disk.base).carrier) ∧
    (∀ z : ℝ × ℝ × ℝ,
      PolePlacement.meridianSweepReading A.meridianAtlas.shear (0, z) = (0, z) ∧
      PolePlacement.meridianSweepReading A.meridianAtlas.shear (1 / 2, z) = (1 / 2, z) ∧
      PolePlacement.meridianSweepReading A.meridianAtlas.shear (1, z) = (1, z)) ∧
    -- (2) Pole transport: avoids link, reaches target pole on right band,
    -- matches punctured cylinder, and `fixedToCarried` is `SameGerm` & `id` on left band
    (∀ t : AllTimes, (A.poleTransport.placement.pole p.point t : E4) ∉ linkSupport L) ∧
    (∀ t : AllTimes, (3 / 4 : ℝ) ≤ t → A.poleTransport.placement.pole p.point t = q.point) ∧
    ((A.poleTransport.placement.fixedLinkTrace p).SameGerm
      ⟨(A.poleTransport.placement.fixedLinkTrace p).carrier,
        (A.poleTransport.placement.carriedLinkTrace p).f ∘
          A.poleTransport.placement.fixedToCarried p⟩) ∧
    (∀ z : AllTimes × E3, (z.1 : ℝ) ≤ 1 / 4 →
      A.poleTransport.placement.fixedToCarried p z = z) ∧
    -- (3) Component twist: unit determinant, additive twist law, preserves other components
    (∀ (n : ℤ) (y : E4), (normalMul (A.componentTwist.gauge.value y ^ (-n))).det = 1) ∧
    (∀ (m n : ℤ) (y : E4),
      (A.componentTwist.gauge.twist (m + n)).f y =
        normalMul (A.componentTwist.gauge.value y ^ (-m))
          ((A.componentTwist.gauge.twist n).f y)) ∧
    (∀ (y : linkSupport L),
      y ∉ linkComponent L ⟨(PolePlacement.spherePoint p x : E4), x.property⟩ →
      ∀ n : ℤ, (A.componentTwist.gauge.twist n).f =ᶠ[𝓝 (y : E4)] L.f) :=
  ⟨A.meridianAtlas.inversionReading_bridge.2.2,
   PolePlacement.meridianSweepReading_cuts A.meridianAtlas.shear,
   A.poleTransport.pole_avoids,
   fun _ ht => A.poleTransport.pole_eq_target_on_right_band hpq ht,
   A.poleTransport.germComparison_bridge.2.1,
   A.poleTransport.germComparison_bridge.2.2,
   A.componentTwist.det_twist_multiplier_eq_one,
   A.componentTwist.twist_add_f,
   A.componentTwist.fixes_other_components⟩

end PoleMeridianTubeMasterAssembly

/-- Master integration theorem on a closed smooth 4-manifold `X`: given a
realized filling motion `RealizesMotion F G Φ e`, a framed tube `T` for a
surface `ι : M → X`, a ball index `i`, a pole `p : LinkPole (F.link i)`, and a
radially increasing boundary height function `height`, simultaneously produces:
(1) the smooth punctured carrier diffeomorphism `RealizesMotion.carrierDiffeomorph`
    tracking `Φ.final`,
(2) the height-reparametrized endpoint pole collar with preserved tag `G.tag (e i) = F.tag i`,
(3) the pushed-forward framed tube along `Φ.final` commuting with `cutSurface`
    and `SurfaceData.map`, and
(4) a `SphericalMeridianAtlas` at every point `x : p.support` (F l.582–601). -/
theorem master_filling_tube_collar_transport {X : ClosedSmooth4} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin 2 → ℝ) M]
    {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    {F G : Filling H X o c} {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X}
    {e : Fin F.n ≃ Fin G.n} (hFG : RealizesMotion F G Φ e)
    (g : ∀ j, InputBallFunction (F.chart j)) (h : ∀ j, InputBallFunction (G.chart j))
    (C : RegularContinuation F.surface (⋃ j, F.chart j '' ball (0 : E4) 1))
    (D : RegularContinuation G.surface (⋃ j, G.chart j '' ball (0 : E4) 1))
    {ι : M → X} (T : FramedTube ι) (hole : Set X) (hclosed : IsClosed (range ι \ hole))
    (i : Fin F.n) (p : LinkPole (F.link i)) (x : p.support) {ε : ℝ} (hε : ε ≠ 0)
    (height : X → ℝ) (a : ℝ) {O : Set (E3 × ℝ)}
    (hO : IsOpen O) (hCore : p.support ×ˢ ({1} : Set ℝ) ⊆ O)
    (hSmooth : ContDiffOn ℝ ∞ (height ∘ poleProductChart p (G.chart (e i))) O)
    (hPos : ∀ z ∈ p.support,
      0 < fderiv ℝ (height ∘ poleProductChart p (G.chart (e i))) (z, 1) (0, 1))
    (hBoundary : ∀ z ∈ p.support,
      height (poleProductChart p (G.chart (e i)) (z, 1)) = a) :
    letI := FillingCut.chartedSpace F g C
    letI := FillingCut.chartedSpace G h D
    (∀ y : F.surface.carrier,
      (RealizesMotion.carrierDiffeomorph hFG g h C D y : X) = Φ.final y) ∧
    Nonempty (EndpointPoleCollarHeightPackage (Φ := Φ) (e := e) i p height a) ∧
    IsFramedSurface
      ((framedTubePushforward T Φ.final).cutSurface (Φ.final '' hole)) (Φ.final '' hole) ∧
    (framedTubePushforward T Φ.final).cutSurface (Φ.final '' hole) =
      (T.cutSurface hole).map Φ.final.toEquiv ∧
    ∃ A : SphericalMeridianAtlas p x, A.shear = ε := by
  let := FillingCut.chartedSpace F g C
  let := FillingCut.chartedSpace G h D
  have hclosed' : IsClosed (range (Φ.final ∘ ι) \ Φ.final '' hole) := by
    rw [Set.range_comp, ← Set.image_sdiff (f := Φ.final) Φ.final.injective]
    exact Φ.final.toHomeomorph.isClosedMap _ hclosed
  exact ⟨realizesMotion_carrierDiffeomorph_coe hFG g h C D,
    EndpointPoleCollarHeightPackage.exists_of_realizesMotion hFG i p height a
      hO hCore hSmooth hPos hBoundary,
    (framedTubePushforward T Φ.final).isFramedSurface_cut (Φ.final '' hole) hclosed',
    cutSurface_framedTubePushforward T Φ.final hole,
    SphericalMeridianAtlas.exists_at p x hε⟩

/-- Master obstruction dichotomy theorem (GM.4; F l.590–601):
(1) Fixing a separating annulus `LatitudePoleReading.paddedExterior` *before*
    pole transport obstructs every exterior-fixed comparison between the
    antipodal poles `southPole` and `northPole` of `LatitudePoleReading.link`,
    whereas choosing the outer collar ball *after* constructing the link-disjoint
    rotation succeeds for every `Q ∈ SO(4)` sending `southPole` to `northPole`.
(2) On a fixed radial collar, every nonzero integer normal rotation `n ≠ 0` is
    obstructed from closing against a stationary outer frame, whereas
    `ComponentTwistPackage` realizes arbitrary integer twists `n : ℤ` on any
    chosen component while fixing the full normal germ on all other components. -/
theorem master_obstruction_dichotomy {H : FramedLink → Type}
    (v : H LatitudePoleReading.link)
    (Q : E4 ≃ₗᵢ[ℝ] E4) (hQ : (LinearEquiv.det Q.toLinearEquiv : ℝ) = 1)
    (hpq : Q.unitSphereEquiv LatitudePoleReading.southPole.point =
      LatitudePoleReading.northPole.point) :
    (∃ (F : BallFilling H LatitudePoleReading.link) (i : Fin F.n)
        (p q : LinkPole (F.link i)),
      F.tag i = ⟨LatitudePoleReading.link, v⟩ ∧ p.support.Nonempty ∧
      IsClosed LatitudePoleReading.paddedExterior ∧
      Disjoint p.support LatitudePoleReading.paddedExterior ∧
      Disjoint q.support LatitudePoleReading.paddedExterior ∧
      (∀ z ∈ (p.transition q).source, q.equation (p.transition q z) = p.equation z) ∧
      ∀ z ∈ p.support,
        ¬ Relation.EqvGen (exteriorTransportStep LatitudePoleReading.paddedExterior)
          z (p.transition q z)) ∧
    (∀ {C : Set E3}, sphere (0 : E3) 2 ⊆ C →
      ∀ z ∈ LatitudePoleReading.southPole.support,
        ¬ Relation.EqvGen (exteriorTransportStep C)
          z (LatitudePoleReading.southPole.transition LatitudePoleReading.northPole z)) ∧
    Nonempty (PoleTransportPackage
      LatitudePoleReading.southPole LatitudePoleReading.northPole Q) ∧
    (∀ {n : ℤ}, n ≠ 0 →
      ∀ (F : C(unitInterval × unitInterval, Circle)),
        (∀ t, F (0, t) = normalRotationLoop n t) →
        (∀ t, F (1, t) = 1) →
        (∀ r, F (r, 0) = F (r, 1)) → False) ∧
    (∃ (x : linkSupport LatitudePoleReading.link),
      Nonempty (ComponentTwistPackage LatitudePoleReading.link x)) := by
  obtain ⟨z, hz⟩ := LatitudePoleReading.support_nonempty
  refine ⟨LatitudePoleReading.radial_input_obstruction v,
    fun hC w hw => LatitudePoleReading.no_fixed_exterior_comparison hC
      (.refl ℝ E3) (.refl ℝ E3) hw
      (LatitudePoleReading.southPole.transition_mem_support LatitudePoleReading.northPole hw),
    PoleTransportPackage.exists_of_prescribed
      LatitudePoleReading.southPole LatitudePoleReading.northPole Q hQ hpq,
    fun hn F hin hout hcl => no_closed_relativeCollar_nonzero_rotation hn F hin hout hcl,
    ⟨⟨z, hz⟩, ComponentTwistPackage.exists_at LatitudePoleReading.link ⟨z, hz⟩⟩⟩

end ExoticS4.Movie.PoleMeridianTubeAssembly
