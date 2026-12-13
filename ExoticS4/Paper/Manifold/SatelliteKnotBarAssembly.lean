/-
Satellite 3-manifold `KnotBarPiece` and all-three-bars `MarkedBarSpace` assembly (C6).
-/
import ExoticS4.Paper.Manifold.SatelliteCompactBarPresentation
import ExoticS4.Paper.Manifold.SatelliteVanKampen
import ExoticS4.Paper.Manifold.SatelliteCompanionCoverWords
import ExoticS4.Paper.Manifold.SatelliteBarOrientation
import ExoticS4.Paper.Manifold.SatelliteCuffClass
import ExoticS4.Paper.Manifold.MarkedBarCompletionGroup
import ExoticS4.Paper.Manifold.CollaredEndEuler
import ExoticS4.Paper.Manifold.RoundedProductBarAttachment
import ExoticS4.Paper.Manifold.FourBarStationaryClosure
import ExoticS4.Paper.Manifold.PrintedFourBarHausdorff

/-!
# Satellite `KnotBarPiece` and all-three-bars `MarkedBarSpace` assembly

This file assembles the three-dimensional satellite knot-bar pieces and the three marked bar
spaces matching `satelliteBarGroups p₁ p₂ hp₁ hp₂` (paper X l.618–656, 857–907, 926–963):

1. **Functoriality of `Pi1.KnotBarGroup` & `satelliteBarPresentationEquiv`**:
   * `knotBarGroupMap` and `knotBarGroupEquiv` establish functoriality of `Pi1.KnotBarGroup`
     under meridian-preserving homomorphisms and isomorphisms `G₁ ≃* G₂`, specializing at `p = 1`
     to `satelliteBarOneEquiv : SatelliteBarGroup 1 ≃* FreeGroup (Fin 2)`.
   * `peripheralMarkingOfLink` combines a link-side marking of `exteriorTorusCover`
     with the companion words of `SatelliteCompanionCoverWords` to produce a `PeripheralMarking`.
   * `satelliteBarPresentationEquiv` compares `PathGroup (MarkedSatellite.Bar p hp)` with
     `SatelliteBarGroup p`, preserving `selfA`, `selfB`, the external commutator word (including
     the pulled-back separating-slit return of `SatelliteCuffClass`), and all constituent
     inclusions (`free`, `exterior`, `link`, `companion`, and the gluing meridian `λ_J = μ_T`).

2. **Completed satellite `KnotBarPiece` with `IsClosedRays` & `HasEulerCharacteristic`**:
   * Manifold topology of `MarkedSatellite.Bar p hp` (`PathConnectedSpace`, nonempty boundary and
     interior, smooth boundary collar, and smooth orientation) feeds into
     `CompactBarCompletion.knotBarPieceFromCore` to build `satelliteKnotBarPiece`.
   * `satelliteKnotBarPiece_isClosedRays` (via `CompactBarCompletion.collaredEnd_isClosedRays`)
     and `satelliteKnotBarPiece_euler` (via `CollaredGenusTwoEnd.exists_hasEulerCharacteristic`)
     discharge the Hausdorff hypotheses of `FourBarAttachment` / `PrintedFourBar` and the rational
     Euler characteristic `χ = 2` of `FourBarEuler`.

3. **All-three-bars `MarkedBarSpace` assembly**:
   * `productMarkedBarSpace` builds `MarkedBarSpace (satelliteBarGroups p₁ p₂ hp₁ hp₂) 2` from
     `roundedProductBarPiece` and `roundedProductBarPiece_external`.
   * `satelliteMarkedBarSpaceZero`, `satelliteMarkedBarSpaceOne`, and `satelliteMarkedBarSpace`
     supply all three `MarkedBarSpace` records needed by `KnotBarSphere.placedBar`.
-/

set_option autoImplicit false

open Set Topology TauCeti
open OAI.AlgebraicTopology.AugmentedSingular
open scoped Manifold ContDiff unitInterval commutatorElement

namespace ExoticS4.KnotBar.Satellite

noncomputable section

/-! ### 1. Functoriality of `Pi1.KnotBarGroup` -/

/-- Functorial action of a meridian-preserving homomorphism `f : G₁ →* G₂` on `Pi1.KnotBarGroup`,
fixing the free pair `F(a, b)` and acting by `f` on the knot-exterior factor. -/
def knotBarGroupMap {G₁ G₂ : Type*} [Group G₁] [Group G₂] {μ₁ : G₁} {μ₂ : G₂}
    (f : G₁ →* G₂) (hμ : f μ₁ = μ₂) :
    Pi1.KnotBarGroup G₁ μ₁ →* Pi1.KnotBarGroup G₂ μ₂ :=
  Pi1.KnotBarGroup.lift μ₁ (Pi1.KnotBarGroup.pants μ₂)
    ((Pi1.KnotBarGroup.exterior μ₂).comp f)
    (by
      rw [MonoidHom.comp_apply, hμ]
      exact Pi1.KnotBarGroup.pants_ab μ₂)

/-- `knotBarGroupMap` fixes every word in the free-pair pants constituent. -/
theorem knotBarGroupMap_pants {G₁ G₂ : Type*} [Group G₁] [Group G₂] {μ₁ : G₁} {μ₂ : G₂}
    (f : G₁ →* G₂) (hμ : f μ₁ = μ₂) (x : FreeGroup (Fin 2)) :
    knotBarGroupMap f hμ (Pi1.KnotBarGroup.pants μ₁ x) = Pi1.KnotBarGroup.pants μ₂ x :=
  Pi1.KnotBarGroup.lift_pants μ₁ _ _ _ x

/-- `knotBarGroupMap` acts by `f` on the knot-exterior constituent. -/
theorem knotBarGroupMap_exterior {G₁ G₂ : Type*} [Group G₁] [Group G₂] {μ₁ : G₁} {μ₂ : G₂}
    (f : G₁ →* G₂) (hμ : f μ₁ = μ₂) (g : G₁) :
    knotBarGroupMap f hμ (Pi1.KnotBarGroup.exterior μ₁ g) =
      Pi1.KnotBarGroup.exterior μ₂ (f g) :=
  Pi1.KnotBarGroup.lift_exterior μ₁ _ _ _ g

/-- `knotBarGroupMap` preserves the identity homomorphism. -/
theorem knotBarGroupMap_id {G : Type*} [Group G] (μ : G) :
    knotBarGroupMap (MonoidHom.id G) rfl = MonoidHom.id (Pi1.KnotBarGroup G μ) := by
  apply Pi1.KnotBarGroup.hom_ext μ
  · apply MonoidHom.ext
    intro x
    exact knotBarGroupMap_pants (MonoidHom.id G) rfl x
  · apply MonoidHom.ext
    intro g
    exact knotBarGroupMap_exterior (MonoidHom.id G) rfl g

/-- `knotBarGroupMap` preserves composition of meridian-preserving homomorphisms. -/
theorem knotBarGroupMap_comp {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    {μ₁ : G₁} {μ₂ : G₂} {μ₃ : G₃} (f : G₁ →* G₂) (g : G₂ →* G₃)
    (hf : f μ₁ = μ₂) (hg : g μ₂ = μ₃) :
    knotBarGroupMap (g.comp f) (by rw [MonoidHom.comp_apply, hf, hg]) =
      (knotBarGroupMap g hg).comp (knotBarGroupMap f hf) := by
  have hfg : (g.comp f) μ₁ = μ₃ := by rw [MonoidHom.comp_apply, hf, hg]
  apply Pi1.KnotBarGroup.hom_ext μ₁
  · apply MonoidHom.ext
    intro x
    change knotBarGroupMap (g.comp f) hfg (Pi1.KnotBarGroup.pants μ₁ x) =
      knotBarGroupMap g hg (knotBarGroupMap f hf (Pi1.KnotBarGroup.pants μ₁ x))
    rw [knotBarGroupMap_pants, knotBarGroupMap_pants, knotBarGroupMap_pants]
  · apply MonoidHom.ext
    intro x
    change knotBarGroupMap (g.comp f) hfg (Pi1.KnotBarGroup.exterior μ₁ x) =
      knotBarGroupMap g hg (knotBarGroupMap f hf (Pi1.KnotBarGroup.exterior μ₁ x))
    rw [knotBarGroupMap_exterior, knotBarGroupMap_exterior, knotBarGroupMap_exterior]
    rfl

/-- Functorial isomorphism of `Pi1.KnotBarGroup` induced by a meridian-preserving group
isomorphism `e : G₁ ≃* G₂`. -/
def knotBarGroupEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] {μ₁ : G₁} {μ₂ : G₂}
    (e : G₁ ≃* G₂) (hμ : e μ₁ = μ₂) :
    Pi1.KnotBarGroup G₁ μ₁ ≃* Pi1.KnotBarGroup G₂ μ₂ :=
  MonoidHom.toMulEquiv
    (knotBarGroupMap e.toMonoidHom hμ)
    (knotBarGroupMap e.symm.toMonoidHom (e.symm_apply_eq.mpr hμ.symm))
    (by
      have hcomp := knotBarGroupMap_comp e.toMonoidHom e.symm.toMonoidHom hμ
        (e.symm_apply_eq.mpr hμ.symm)
      have hid : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G₁ := by
        ext x
        exact e.symm_apply_apply x
      rw [← hcomp]
      simpa only [hid] using knotBarGroupMap_id μ₁)
    (by
      have hcomp := knotBarGroupMap_comp e.symm.toMonoidHom e.toMonoidHom
        (e.symm_apply_eq.mpr hμ.symm) hμ
      have hid : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id G₂ := by
        ext x
        exact e.apply_symm_apply x
      rw [← hcomp]
      simpa only [hid] using knotBarGroupMap_id μ₂)

/-- `knotBarGroupEquiv` fixes every word in the free-pair pants constituent. -/
theorem knotBarGroupEquiv_pants {G₁ G₂ : Type*} [Group G₁] [Group G₂] {μ₁ : G₁} {μ₂ : G₂}
    (e : G₁ ≃* G₂) (hμ : e μ₁ = μ₂) (x : FreeGroup (Fin 2)) :
    knotBarGroupEquiv e hμ (Pi1.KnotBarGroup.pants μ₁ x) = Pi1.KnotBarGroup.pants μ₂ x :=
  knotBarGroupMap_pants e.toMonoidHom hμ x

/-- `knotBarGroupEquiv` acts by `e` on the knot-exterior constituent. -/
theorem knotBarGroupEquiv_exterior {G₁ G₂ : Type*} [Group G₁] [Group G₂] {μ₁ : G₁} {μ₂ : G₂}
    (e : G₁ ≃* G₂) (hμ : e μ₁ = μ₂) (g : G₁) :
    knotBarGroupEquiv e hμ (Pi1.KnotBarGroup.exterior μ₁ g) =
      Pi1.KnotBarGroup.exterior μ₂ (e g) :=
  knotBarGroupMap_exterior e.toMonoidHom hμ g

/-- `knotBarGroupEquiv` fixes the first self circle `a`. -/
theorem knotBarGroupEquiv_selfA {G₁ G₂ : Type*} [Group G₁] [Group G₂] {μ₁ : G₁} {μ₂ : G₂}
    (e : G₁ ≃* G₂) (hμ : e μ₁ = μ₂) :
    knotBarGroupEquiv e hμ (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (0 : Fin 2)))) =
      QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (0 : Fin 2))) :=
  knotBarGroupEquiv_pants e hμ (FreeGroup.of 0)

/-- `knotBarGroupEquiv` fixes the second self circle `b`. -/
theorem knotBarGroupEquiv_selfB {G₁ G₂ : Type*} [Group G₁] [Group G₂] {μ₁ : G₁} {μ₂ : G₂}
    (e : G₁ ≃* G₂) (hμ : e μ₁ = μ₂) :
    knotBarGroupEquiv e hμ (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (1 : Fin 2)))) =
      QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (1 : Fin 2))) :=
  knotBarGroupEquiv_pants e hμ (FreeGroup.of 1)

/-- Specialization at `p = 1`: functoriality of `Pi1.KnotBarGroup` composed with
`unknotBarGroupEquiv` identifies `SatelliteBarGroup 1` with `FreeGroup (Fin 2)` (X l.867, 961). -/
def satelliteBarOneEquiv : SatelliteBarGroup 1 ≃* FreeGroup (Fin 2) :=
  (knotBarGroupEquiv satelliteOneEquiv satelliteOneEquiv_meridian).trans unknotBarGroupEquiv

/-- `satelliteBarOneEquiv` sends the first self circle `a` to `FreeGroup.of 0`. -/
theorem satelliteBarOneEquiv_selfA :
    satelliteBarOneEquiv (satelliteSelfA 1) = FreeGroup.of 0 := by
  change unknotBarGroupEquiv (knotBarGroupEquiv satelliteOneEquiv satelliteOneEquiv_meridian
    (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 0)))) = FreeGroup.of 0
  rw [knotBarGroupEquiv_selfA, unknotBarGroupEquiv_selfA]

/-- `satelliteBarOneEquiv` sends the second self circle `b` to `FreeGroup.of 1`. -/
theorem satelliteBarOneEquiv_selfB :
    satelliteBarOneEquiv (satelliteSelfB 1) = FreeGroup.of 1 := by
  change unknotBarGroupEquiv (knotBarGroupEquiv satelliteOneEquiv satelliteOneEquiv_meridian
    (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 1)))) = FreeGroup.of 1
  rw [knotBarGroupEquiv_selfB, unknotBarGroupEquiv_selfB]

/-! ### 2. Link-side bridge to `PeripheralMarking` and `satelliteBarPresentationEquiv` -/

/-- Assemble a `PeripheralMarking` on `MarkedSatellite.exteriorTorusCover p hp` given the
link-region presentation and its two crossing-circle slopes (`linkEquiv`, `linkMeridian`,
`linkLongitude`), constructing the companion side via
`MarkedSatellite.exists_companionCover_words`. -/
def peripheralMarkingOfLink (p : ℕ) (hp : Odd p)
    (linkEquiv : FundamentalGroup (MarkedSatellite.exteriorTorusCover p hp).linkRegion
      (MarkedSatellite.exteriorTorusCover p hp).linkBase ≃* LinkGroup)
    (linkMeridian : linkEquiv ((MarkedSatellite.exteriorTorusCover p hp).intoLink
      ((MarkedSatellite.exteriorTorusCover p hp).basis.symm
        (Multiplicative.ofAdd 1, 1))) = LinkGroup.mJ)
    (linkLongitude : linkEquiv ((MarkedSatellite.exteriorTorusCover p hp).intoLink
      ((MarkedSatellite.exteriorTorusCover p hp).basis.symm
        (1, Multiplicative.ofAdd 1))) = LinkGroup.lJ) :
    PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p where
  linkEquiv := linkEquiv
  companionEquiv := (MarkedSatellite.exists_companionCover_words p hp).choose
  link_meridian := linkMeridian
  link_longitude := linkLongitude
  companion_longitude := (MarkedSatellite.exists_companionCover_words p hp).choose_spec.1
  companion_meridian := (MarkedSatellite.exists_companionCover_words p hp).choose_spec.2

/-- Transport the based van Kampen isomorphism of a `PeripheralMarking` on
`MarkedSatellite.Exterior p hp` to the path-order fundamental group at the attaching-annulus
basepoint `meridionalAnnulus p hp (1, t)` along a chosen basepoint path `γ`. -/
def exteriorPathEquiv (p : ℕ) (hp : Odd p) (t : I)
    (M : PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p)
    (γ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.meridionalAnnulus p hp (1, t))) :
    PathGroup (MarkedSatellite.Exterior p hp)
      (MarkedSatellite.meridionalAnnulus p hp (1, t)) ≃* SatelliteKnotGroup p :=
  (PathGroup.conjPath γ).trans (pathGroupEquiv.trans M.groupEquiv)

/-- Marked presentation of the actual compact satellite bar `MarkedSatellite.Bar p hp` in
`SatelliteBarGroup p`, induced from a `PeripheralMarking` on `MarkedSatellite.Exterior p hp`
whose basepoint transport calibrates the geometric annulus meridian to `satelliteMeridian p`
(X l.857–898, 956–961). -/
def satelliteBarPresentationEquiv (p : ℕ) (hp : Odd p) (t : I)
    (M : PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p)
    (γ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.meridionalAnnulus p hp (1, t)))
    (hmer : exteriorPathEquiv p hp t M γ (MarkedSatellite.compactBarMeridian p hp t) =
      satelliteMeridian p) :
    PathGroup (MarkedSatellite.Bar p hp)
      (MarkedSatellite.compactBarBase p hp (1, t)) ≃* SatelliteBarGroup p :=
  (MarkedSatellite.compactBarGroupEquiv p hp t).trans
    (knotBarGroupEquiv (exteriorPathEquiv p hp t M γ) hmer)

/-- `satelliteBarPresentationEquiv` sends the first compact-bar self cuff to `satelliteSelfA p`. -/
theorem satelliteBarPresentationEquiv_selfA (p : ℕ) (hp : Odd p) (t : I)
    (M : PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p)
    (γ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.meridionalAnnulus p hp (1, t)))
    (hmer : exteriorPathEquiv p hp t M γ (MarkedSatellite.compactBarMeridian p hp t) =
      satelliteMeridian p) :
    satelliteBarPresentationEquiv p hp t M γ hmer
      (MarkedSatellite.compactBarSelfClass p hp t 0) = satelliteSelfA p := by
  change knotBarGroupEquiv (exteriorPathEquiv p hp t M γ) hmer
    (MarkedSatellite.compactBarGroupEquiv p hp t
      (MarkedSatellite.compactBarSelfClass p hp t 0)) = satelliteSelfA p
  rw [MarkedSatellite.compactBarGroupEquiv_self, knotBarGroupEquiv_pants]
  rfl

/-- `satelliteBarPresentationEquiv` sends the second compact-bar self cuff to `satelliteSelfB p`. -/
theorem satelliteBarPresentationEquiv_selfB (p : ℕ) (hp : Odd p) (t : I)
    (M : PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p)
    (γ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.meridionalAnnulus p hp (1, t)))
    (hmer : exteriorPathEquiv p hp t M γ (MarkedSatellite.compactBarMeridian p hp t) =
      satelliteMeridian p) :
    satelliteBarPresentationEquiv p hp t M γ hmer
      (MarkedSatellite.compactBarSelfClass p hp t 1) = satelliteSelfB p := by
  change knotBarGroupEquiv (exteriorPathEquiv p hp t M γ) hmer
    (MarkedSatellite.compactBarGroupEquiv p hp t
      (MarkedSatellite.compactBarSelfClass p hp t 1)) = satelliteSelfB p
  rw [MarkedSatellite.compactBarGroupEquiv_self, knotBarGroupEquiv_pants]
  rfl

/-- `satelliteBarPresentationEquiv` preserves the entire free-pair pants constituent inclusion
`satelliteFreeIncl p : FreeGroup (Fin 2) →* SatelliteBarGroup p`. -/
theorem satelliteBarPresentationEquiv_pants (p : ℕ) (hp : Odd p) (t : I)
    (M : PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p)
    (γ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.meridionalAnnulus p hp (1, t)))
    (hmer : exteriorPathEquiv p hp t M γ (MarkedSatellite.compactBarMeridian p hp t) =
      satelliteMeridian p)
    (g : PathGroup (MarkedSatellite.Pants × I) (MarkedSatellite.outerCuff 1, t)) :
    satelliteBarPresentationEquiv p hp t M γ hmer
      (PathGroup.mapOfEq (MarkedSatellite.fromPants p hp).hom
        (MarkedSatellite.fromPants_base_eq p hp (1, t)) g) =
      satelliteFreeIncl p
        (MarkedSatellite.pantsProductOrdinaryGroupEquiv t (pathGroupEquiv g)) := by
  let E := satelliteBarPresentationEquiv p hp t M γ hmer
  let ep := MarkedSatellite.pantsProductOrdinaryGroupEquiv t
  let fromP : PathGroup (MarkedSatellite.Pants × I) (MarkedSatellite.outerCuff 1, t) →*
      PathGroup (MarkedSatellite.Bar p hp) (MarkedSatellite.compactBarBase p hp (1, t)) :=
    PathGroup.mapOfEq (MarkedSatellite.fromPants p hp).hom
      (MarkedSatellite.fromPants_base_eq p hp (1, t))
  let φ : FreeGroup (Fin 2) →*
      PathGroup (MarkedSatellite.Bar p hp) (MarkedSatellite.compactBarBase p hp (1, t)) :=
    fromP.comp (pathGroupEquiv.symm.toMonoidHom.comp ep.symm.toMonoidHom)
  have hφ : E.toMonoidHom.comp φ = satelliteFreeIncl p := by
    apply FreeGroup.ext_hom
    intro i
    have hself : ep.symm (FreeGroup.of i) =
        pathGroupEquiv (pathClass (MarkedSatellite.pantsProductSelfLoop t i)) :=
      ep.symm_apply_eq.mpr (MarkedSatellite.pantsProductOrdinaryGroupEquiv_self t i).symm
    have hval : φ (FreeGroup.of i) = MarkedSatellite.compactBarSelfClass p hp t i := by
      change fromP (pathGroupEquiv.symm (ep.symm (FreeGroup.of i))) = _
      rw [hself, MulEquiv.symm_apply_apply]
      rfl
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hval]
    fin_cases i
    · exact satelliteBarPresentationEquiv_selfA p hp t M γ hmer
    · exact satelliteBarPresentationEquiv_selfB p hp t M γ hmer
  have hg := DFunLike.congr_fun hφ (ep (pathGroupEquiv g))
  change E (fromP (pathGroupEquiv.symm (ep.symm (ep (pathGroupEquiv g))))) = _ at hg
  rwa [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply] at hg

/-- `satelliteBarPresentationEquiv` preserves the knot-exterior constituent inclusion
`satelliteKnotIncl p : SatelliteKnotGroup p →* SatelliteBarGroup p`. -/
theorem satelliteBarPresentationEquiv_exterior (p : ℕ) (hp : Odd p) (t : I)
    (M : PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p)
    (γ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.meridionalAnnulus p hp (1, t)))
    (hmer : exteriorPathEquiv p hp t M γ (MarkedSatellite.compactBarMeridian p hp t) =
      satelliteMeridian p)
    (g : PathGroup (MarkedSatellite.Exterior p hp)
      (MarkedSatellite.meridionalAnnulus p hp (1, t))) :
    satelliteBarPresentationEquiv p hp t M γ hmer
      (PathGroup.mapOfEq (MarkedSatellite.fromExterior p hp).hom
        (MarkedSatellite.fromExterior_base_eq p hp (1, t)) g) =
      satelliteKnotIncl p (exteriorPathEquiv p hp t M γ g) := by
  change knotBarGroupEquiv (exteriorPathEquiv p hp t M γ) hmer
    (MarkedSatellite.compactBarGroupEquiv p hp t
      (PathGroup.mapOfEq (MarkedSatellite.fromExterior p hp).hom
        (MarkedSatellite.fromExterior_base_eq p hp (1, t)) g)) = _
  rw [MarkedSatellite.compactBarGroupEquiv_exterior, knotBarGroupEquiv_exterior]
  rfl

/-- `satelliteBarPresentationEquiv` preserves the link-region constituent inclusion
`(satelliteKnotIncl p).comp (satelliteLinkHom p) : LinkGroup →* SatelliteBarGroup p`. -/
theorem satelliteBarPresentationEquiv_link (p : ℕ) (hp : Odd p) (t : I)
    (M : PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p)
    (γ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.meridionalAnnulus p hp (1, t)))
    (hmer : exteriorPathEquiv p hp t M γ (MarkedSatellite.compactBarMeridian p hp t) =
      satelliteMeridian p)
    (g : FundamentalGroup (MarkedSatellite.exteriorTorusCover p hp).linkRegion
      (MarkedSatellite.exteriorTorusCover p hp).linkBase) :
    satelliteBarPresentationEquiv p hp t M γ hmer
      (PathGroup.mapOfEq (MarkedSatellite.fromExterior p hp).hom
        (MarkedSatellite.fromExterior_base_eq p hp (1, t))
        ((PathGroup.conjPath γ).symm
          (pathGroupEquiv.symm ((MarkedSatellite.exteriorTorusCover p hp).fromLink g)))) =
      satelliteKnotIncl p (satelliteLinkHom p (M.linkEquiv g)) := by
  rw [satelliteBarPresentationEquiv_exterior]
  change satelliteKnotIncl p (M.groupEquiv (pathGroupEquiv (PathGroup.conjPath γ
    ((PathGroup.conjPath γ).symm
      (pathGroupEquiv.symm ((MarkedSatellite.exteriorTorusCover p hp).fromLink g)))))) = _
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, M.groupEquiv_link]

/-- `satelliteBarPresentationEquiv` preserves the companion-region constituent inclusion
`(satelliteKnotIncl p).comp (satelliteCompanionHom p) : TorusKnotGroup p →* SatelliteBarGroup p`. -/
theorem satelliteBarPresentationEquiv_companion (p : ℕ) (hp : Odd p) (t : I)
    (M : PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p)
    (γ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.meridionalAnnulus p hp (1, t)))
    (hmer : exteriorPathEquiv p hp t M γ (MarkedSatellite.compactBarMeridian p hp t) =
      satelliteMeridian p)
    (g : FundamentalGroup (MarkedSatellite.exteriorTorusCover p hp).companionRegion
      (MarkedSatellite.exteriorTorusCover p hp).companionBase) :
    satelliteBarPresentationEquiv p hp t M γ hmer
      (PathGroup.mapOfEq (MarkedSatellite.fromExterior p hp).hom
        (MarkedSatellite.fromExterior_base_eq p hp (1, t))
        ((PathGroup.conjPath γ).symm
          (pathGroupEquiv.symm ((MarkedSatellite.exteriorTorusCover p hp).fromCompanion g)))) =
      satelliteKnotIncl p (satelliteCompanionHom p (M.companionEquiv g)) := by
  rw [satelliteBarPresentationEquiv_exterior]
  change satelliteKnotIncl p (M.groupEquiv (pathGroupEquiv (PathGroup.conjPath γ
    ((PathGroup.conjPath γ).symm
      (pathGroupEquiv.symm ((MarkedSatellite.exteriorTorusCover p hp).fromCompanion g)))))) = _
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, M.groupEquiv_companion]

/-- `satelliteBarPresentationEquiv` sends the geometric crossing-circle longitude to the shared
gluing meridian `λ_J = μ_T` inside `SatelliteBarGroup p`. -/
theorem satelliteBarPresentationEquiv_gluingMeridian (p : ℕ) (hp : Odd p) (t : I)
    (M : PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p)
    (γ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.meridionalAnnulus p hp (1, t)))
    (hmer : exteriorPathEquiv p hp t M γ (MarkedSatellite.compactBarMeridian p hp t) =
      satelliteMeridian p) :
    let S := MarkedSatellite.exteriorTorusCover p hp
    satelliteBarPresentationEquiv p hp t M γ hmer
      (PathGroup.mapOfEq (MarkedSatellite.fromExterior p hp).hom
        (MarkedSatellite.fromExterior_base_eq p hp (1, t))
        ((PathGroup.conjPath γ).symm
          (pathGroupEquiv.symm (S.fromLink (S.intoLink
            (S.basis.symm (1, Multiplicative.ofAdd 1))))))) =
      satelliteKnotIncl p (satelliteGluingMeridian p) := by
  dsimp only
  rw [satelliteBarPresentationEquiv_link, M.link_longitude]
  rfl

/-- `satelliteBarPresentationEquiv` sends the commutator of the first self cuff with any
calibrated preferred-longitude class in `Exterior p hp` to `satelliteExternal p`. -/
theorem satelliteBarPresentationEquiv_external (p : ℕ) (hp : Odd p) (t : I)
    (M : PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p)
    (γ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.meridionalAnnulus p hp (1, t)))
    (hmer : exteriorPathEquiv p hp t M γ (MarkedSatellite.compactBarMeridian p hp t) =
      satelliteMeridian p)
    (longClass : PathGroup (MarkedSatellite.Exterior p hp)
      (MarkedSatellite.meridionalAnnulus p hp (1, t)))
    (hlong : exteriorPathEquiv p hp t M γ longClass = satelliteLongitude p) :
    satelliteBarPresentationEquiv p hp t M γ hmer
      ⁅MarkedSatellite.compactBarSelfClass p hp t 0,
        PathGroup.mapOfEq (MarkedSatellite.fromExterior p hp).hom
          (MarkedSatellite.fromExterior_base_eq p hp (1, t)) longClass⁆ =
      satelliteExternal p := by
  rw [map_commutatorElement, satelliteBarPresentationEquiv_selfA,
    satelliteBarPresentationEquiv_exterior, hlong]
  rfl

private theorem meridionalAnnulus_zero_eq_torusStart (p : ℕ) (hp : Odd p) :
    MarkedSatellite.meridionalAnnulus p hp (1, 0) =
      MarkedSatellite.knotBoundary p hp MarkedSatellite.DrilledTube.torusStart := by
  apply congrArg (MarkedSatellite.knotBoundary p hp)
  exact Prod.ext Circle.exp_zero.symm (by simp [MarkedSatellite.longitudeArc])

/-- The preferred-longitude loop on `MarkedSatellite.Exterior p hp` at the low attaching-annulus
basepoint `meridionalAnnulus p hp (1, 0)`, representing the closing loop of `DrilledBarBoundary`. -/
def compactBarLongitudeLoop (p : ℕ) (hp : Odd p) :
    Path (MarkedSatellite.meridionalAnnulus p hp (1, 0))
      (MarkedSatellite.meridionalAnnulus p hp (1, 0)) :=
  ((MarkedSatellite.DrilledTube.closingLoop
      MarkedSatellite.DrilledTube.longitudeWinding).map
    (MarkedSatellite.knotBoundary p hp).continuous).cast
    (meridionalAnnulus_zero_eq_torusStart p hp)
    (meridionalAnnulus_zero_eq_torusStart p hp)

/-- Path-order class of the preferred longitude in `MarkedSatellite.Exterior p hp` at height `0`. -/
def compactBarLongitude (p : ℕ) (hp : Odd p) :
    PathGroup (MarkedSatellite.Exterior p hp)
      (MarkedSatellite.meridionalAnnulus p hp (1, 0)) :=
  pathClass (compactBarLongitudeLoop p hp)

private theorem physicalBar_compactBarBase_zero (p : ℕ) (hp : Odd p) :
    MarkedSatellite.DrilledTube.physicalBar p hp (MarkedSatellite.compactBarBase p hp (1, 0)) =
      MarkedSatellite.DrilledTube.endBase p hp 0 := by
  rw [← MarkedSatellite.fromPants_base_eq p hp (1, 0)]
  rfl

/-- Pull back a based loop class from the physical drilled satellite exterior to
`MarkedSatellite.Bar p hp` at `compactBarBase p hp (1, 0)`. -/
def fromPhysicalBarGroup (p : ℕ) (hp : Odd p) :
    PathGroup (MarkedSatellite.DrilledTube.physicalExterior p hp)
      (MarkedSatellite.DrilledTube.endBase p hp 0) ≃*
    PathGroup (MarkedSatellite.Bar p hp)
      (MarkedSatellite.compactBarBase p hp (1, 0)) :=
  ((FundamentalGroup.homeomorphMulEquivOfEq
    (MarkedSatellite.DrilledTube.physicalBar p hp)
    (physicalBar_compactBarBase_zero p hp)).symm).op

private theorem fromPhysicalBarGroup_endWord_one (p : ℕ) (hp : Odd p) :
    fromPhysicalBarGroup p hp
      (MarkedSatellite.DrilledTube.endWord p hp 0 MarkedSatellite.innerMeridianOne) =
      MarkedSatellite.compactBarSelfClass p hp 0 0 := by
  have hbase : (MarkedSatellite.DrilledTube.physicalBar p hp).toContinuousMap
      (MarkedSatellite.compactBarBase p hp (1, 0)) =
      MarkedSatellite.DrilledTube.endBase p hp 0 :=
    physicalBar_compactBarBase_zero p hp
  have hpf : (MarkedSatellite.fromPants p hp).hom (MarkedSatellite.outerCuff 1, 0) =
      MarkedSatellite.compactBarBase p hp (1, 0) :=
    MarkedSatellite.fromPants_base_eq p hp (1, 0)
  have heq : (fromPhysicalBarGroup p hp).symm (MarkedSatellite.compactBarSelfClass p hp 0 0) =
      MarkedSatellite.DrilledTube.endWord p hp 0 MarkedSatellite.innerMeridianOne := by
    change PathGroup.mapOfEq (MarkedSatellite.DrilledTube.physicalBar p hp).toContinuousMap hbase
      (PathGroup.mapOfEq (MarkedSatellite.fromPants p hp).hom hpf
        (pathClass (MarkedSatellite.pantsProductSelfLoop 0 0))) = _
    rw [PathGroup.mapOfEq_pathClass, PathGroup.mapOfEq_pathClass,
      MarkedSatellite.DrilledTube.endWord, ← MarkedSatellite.oneCuff_based,
      PathGroup.map_conjPath, PathGroup.map_pathClass, PathGroup.conjPath_pathClass,
      Path.map_symm, ← Path.map_trans, ← Path.map_trans]
    apply congrArg pathClass
    ext s
    rfl
  exact ((fromPhysicalBarGroup p hp).symm_apply_eq.mp heq).symm

private theorem fromPhysicalBarGroup_peripheral (p : ℕ) (hp : Odd p) :
    fromPhysicalBarGroup p hp
      (pathClass (MarkedSatellite.DrilledTube.peripheralLoop p hp
        (MarkedSatellite.DrilledTube.closingLoop
          MarkedSatellite.DrilledTube.longitudeWinding))) =
      PathGroup.mapOfEq (MarkedSatellite.fromExterior p hp).hom
        (MarkedSatellite.fromExterior_base_eq p hp (1, 0))
        (compactBarLongitude p hp) := by
  have hbase : (MarkedSatellite.DrilledTube.physicalBar p hp).toContinuousMap
      (MarkedSatellite.compactBarBase p hp (1, 0)) =
      MarkedSatellite.DrilledTube.endBase p hp 0 :=
    physicalBar_compactBarBase_zero p hp
  have heq : (fromPhysicalBarGroup p hp).symm
      (PathGroup.mapOfEq (MarkedSatellite.fromExterior p hp).hom
        (MarkedSatellite.fromExterior_base_eq p hp (1, 0))
        (compactBarLongitude p hp)) =
      pathClass (MarkedSatellite.DrilledTube.peripheralLoop p hp
        (MarkedSatellite.DrilledTube.closingLoop
          MarkedSatellite.DrilledTube.longitudeWinding)) := by
    change PathGroup.mapOfEq (MarkedSatellite.DrilledTube.physicalBar p hp).toContinuousMap hbase
      (PathGroup.mapOfEq (MarkedSatellite.fromExterior p hp).hom
        (MarkedSatellite.fromExterior_base_eq p hp (1, 0))
        (pathClass (compactBarLongitudeLoop p hp))) = _
    rw [PathGroup.mapOfEq_pathClass, PathGroup.mapOfEq_pathClass]
    apply congrArg pathClass
    ext s
    rfl
  exact ((fromPhysicalBarGroup p hp).symm_apply_eq.mp heq).symm

/-- The geometric separating-slit external return of `SatelliteCuffClass` pulled back into
`PathGroup (MarkedSatellite.Bar p hp) (compactBarBase p hp (1, 0))`. -/
def barExternalReturn (p : ℕ) (hp : Odd p) :
    PathGroup (MarkedSatellite.Bar p hp) (MarkedSatellite.compactBarBase p hp (1, 0)) :=
  fromPhysicalBarGroup p hp
    (PathGroup.map (ContinuousMap.subtypeVal _) _
      (PathGroup.conjPath (MarkedSatellite.SeparatingSlit.perimeterAccess p hp)
        (pathClass (MarkedSatellite.SeparatingSlit.perimeter p hp
          MarkedSatellite.DrilledTube.longitudeWinding))))

/-- The geometric separating-slit return class equals `⁅selfA, λ⁻¹⁆` in `Bar p hp`. -/
theorem barExternalReturn_eq_commutator (p : ℕ) (hp : Odd p) :
    barExternalReturn p hp =
      ⁅MarkedSatellite.compactBarSelfClass p hp 0 0,
        (PathGroup.mapOfEq (MarkedSatellite.fromExterior p hp).hom
          (MarkedSatellite.fromExterior_base_eq p hp (1, 0))
          (compactBarLongitude p hp))⁻¹⁆ := by
  rw [barExternalReturn, MarkedSatellite.SeparatingSlit.perimeter_preferred_commutator,
    map_commutatorElement, map_inv, fromPhysicalBarGroup_endWord_one,
    fromPhysicalBarGroup_peripheral]

/-- Reversing the separating-slit return and shifting its base tail by the preferred longitude
gives a based external class on `Bar p hp` whose commutator word is `⁅selfA, λ⁆`. -/
def barExternalClass (p : ℕ) (hp : Odd p) :
    PathGroup (MarkedSatellite.Bar p hp) (MarkedSatellite.compactBarBase p hp (1, 0)) :=
  let lam := PathGroup.mapOfEq (MarkedSatellite.fromExterior p hp).hom
    (MarkedSatellite.fromExterior_base_eq p hp (1, 0)) (compactBarLongitude p hp)
  lam * (barExternalReturn p hp)⁻¹ * lam⁻¹

/-- Under `satelliteBarPresentationEquiv`, the reversed longitude-shifted separating-slit class
reads `satelliteExternal p = ⁅a, λ⁆` whenever `compactBarLongitude p hp` reads
`satelliteLongitude p`. -/
theorem satelliteBarPresentationEquiv_barExternalClass (p : ℕ) (hp : Odd p)
    (M : PeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p)
    (γ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.meridionalAnnulus p hp (1, 0)))
    (hmer : exteriorPathEquiv p hp 0 M γ (MarkedSatellite.compactBarMeridian p hp 0) =
      satelliteMeridian p)
    (hlong : exteriorPathEquiv p hp 0 M γ (compactBarLongitude p hp) =
      satelliteLongitude p) :
    satelliteBarPresentationEquiv p hp 0 M γ hmer (barExternalClass p hp) =
      satelliteExternal p := by
  have heq : barExternalClass p hp =
      ⁅MarkedSatellite.compactBarSelfClass p hp 0 0,
        PathGroup.mapOfEq (MarkedSatellite.fromExterior p hp).hom
          (MarkedSatellite.fromExterior_base_eq p hp (1, 0))
          (compactBarLongitude p hp)⁆ := by
    rw [barExternalClass, barExternalReturn_eq_commutator]
    group
  rw [heq]
  exact satelliteBarPresentationEquiv_external p hp 0 M γ hmer (compactBarLongitude p hp) hlong

/-! ### 3. Smooth manifold data on `MarkedSatellite.Bar p hp` -/

/-- The compact satellite bar `MarkedSatellite.Bar p hp` is path connected. -/
theorem barPathConnected (p : ℕ) (hp : Odd p) :
    PathConnectedSpace (MarkedSatellite.Bar p hp) := by
  let _ : PathConnectedSpace StandardMarking.planarPants :=
    inferInstanceAs (PathConnectedSpace TauCeti.ThricePuncturedSphere)
  let _ : PathConnectedSpace MarkedSatellite.Pants :=
    StandardMarking.compactPantsHomotopyEquiv.symm.pathConnectedSpace
  let _ : PathConnectedSpace (MarkedSatellite.Exterior p hp) :=
    MarkedSatellite.exterior_pathConnected p hp
  have hP : IsPathConnected (range (MarkedSatellite.fromPants p hp)) :=
    isPathConnected_range (MarkedSatellite.fromPants p hp).hom.continuous
  have hE : IsPathConnected (range (MarkedSatellite.fromExterior p hp)) :=
    isPathConnected_range (MarkedSatellite.fromExterior p hp).hom.continuous
  have hcov : range (MarkedSatellite.fromPants p hp) ∪
      range (MarkedSatellite.fromExterior p hp) = univ :=
    TauCeti.TopCat.range_union_range_of_isPushout
      (CategoryTheory.IsPushout.of_hasPushout
        (TopCat.ofHom MarkedSatellite.pantsAnnulus)
        (TopCat.ofHom (MarkedSatellite.meridionalAnnulus p hp)))
  have hmeet : (range (MarkedSatellite.fromPants p hp) ∩
      range (MarkedSatellite.fromExterior p hp)).Nonempty :=
    ⟨MarkedSatellite.compactBarBase p hp (1, 0),
      ⟨MarkedSatellite.pantsAnnulus (1, 0), MarkedSatellite.fromPants_base_eq p hp (1, 0)⟩,
      ⟨MarkedSatellite.meridionalAnnulus p hp (1, 0),
        MarkedSatellite.fromExterior_base_eq p hp (1, 0)⟩⟩
  exact pathConnectedSpace_iff_univ.mpr (hcov ▸ hP.union hE hmeet)

/-- The compact satellite bar `MarkedSatellite.Bar p hp` is connected. -/
theorem barConnected (p : ℕ) (hp : Odd p) :
    ConnectedSpace (MarkedSatellite.Bar p hp) := by
  let _ := barPathConnected p hp
  infer_instance

/-- The intrinsic smooth boundary of `MarkedSatellite.Bar p hp` is nonempty. -/
theorem barNonemptyBoundary (p : ℕ) (hp : Odd p) :
    Nonempty ↥((𝓡∂ 3).boundary (MarkedSatellite.Bar p hp)) := by
  let _ := MarkedSatellite.BarAtlas.boundary_pathConnectedSpace p hp
  infer_instance

/-- The intrinsic smooth interior of `MarkedSatellite.Bar p hp` is nonempty (for example, the
mid-height point of the attaching annulus lies in the interior). -/
theorem barNonemptyInterior (p : ℕ) (hp : Odd p) :
    Nonempty ↥((𝓡∂ 3).interior (MarkedSatellite.Bar p hp)) := by
  let mid : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have hnot : ¬ (𝓡∂ 3).IsBoundaryPoint
      (MarkedSatellite.fromPants p hp (MarkedSatellite.pantsAnnulus (1, mid))) := by
    rw [MarkedSatellite.BarAtlas.fromPants_boundary_iff]
    rintro (h0 | h1 | h0' | h1')
    · exact (by norm_num : ((1 / 2 : ℝ)) ≠ 0) (congrArg Subtype.val h0)
    · exact (by norm_num : ((1 / 2 : ℝ)) ≠ 1) (congrArg Subtype.val h1)
    · have hnorm : ‖(MarkedSatellite.outerCuff 1 : ℂ)‖ = 2 := by
        change ‖2 * ((1 : Circle) : ℂ)‖ = 2
        simp
      change ‖(MarkedSatellite.outerCuff 1 : ℂ)‖ = 1 / 4 at h0'
      linarith
    · have hnorm : ‖(MarkedSatellite.outerCuff 1 : ℂ) - 1‖ = 1 := by
        change ‖2 * ((1 : Circle) : ℂ) - 1‖ = 1
        norm_num
      change ‖(MarkedSatellite.outerCuff 1 : ℂ) - 1‖ = 1 / 4 at h1'
      linarith
  exact ⟨⟨_, ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr hnot⟩⟩

/-- The compact bar atlas in the successor dimension `2 + 1` matching `SmoothCollar 2`. -/
local instance satelliteBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (MarkedSatellite.Bar p hp) :=
  MarkedSatellite.BarAtlas.barChartedSpace p hp

/-- Smooth manifold structure in the successor dimension `2 + 1`. -/
local instance satelliteBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (MarkedSatellite.Bar p hp) :=
  MarkedSatellite.BarAtlas.barIsManifold p hp

/-- Smooth surface structure on the intrinsic boundary of `MarkedSatellite.Bar p hp`. -/
local instance satelliteBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (MarkedSatellite.Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (MarkedSatellite.Bar p hp)

/-- Canonical smooth inward collar of the boundary of `MarkedSatellite.Bar p hp`. -/
def barSmoothCollar (p : ℕ) (hp : Odd p) :
    TauCeti.SmoothCollar 2 ∞ (MarkedSatellite.Bar p hp) :=
  (TauCeti.nonempty_smoothCollar (n := 2) (M := MarkedSatellite.Bar p hp)).some

/-- Canonical smooth orientation of `MarkedSatellite.Bar p hp` matching the outward orientation
of the rounded pants product. -/
def barOrientation (p : ℕ) (hp : Odd p) :
    TauCeti.Manifold.Orientation (𝓡∂ 3) (MarkedSatellite.Bar p hp) (Fin 3) :=
  (MarkedSatellite.BarAtlas.exists_barOrientation p hp).choose

/-! ### 4. Completed satellite `KnotBarPiece`, `IsClosedRays`, and `HasEulerCharacteristic` -/

/-- A `PeripheralMarking` on a torus cover `S` of a knot exterior `X`, equipped with a basepoint
path from `S.base` to a chosen annulus basepoint calibrating the geometric meridian to
`satelliteMeridian p`. -/
structure CalibratedPeripheralMarking {X : Type} [TopologicalSpace X]
    (S : TorusCover X) (p : ℕ) (annulusBase : X) (meridian : PathGroup X annulusBase) where
  /-- The marked torus-cover presentation of the satellite exterior. -/
  peripheral : PeripheralMarking S p
  /-- Basepoint path from `S.base` to the attaching-annulus basepoint. -/
  basePath : Path S.base annulusBase
  /-- Calibration sending the geometric attaching meridian to `satelliteMeridian p`. -/
  meridianCalibrated :
    ((PathGroup.conjPath basePath).trans (pathGroupEquiv.trans peripheral.groupEquiv)) meridian =
      satelliteMeridian p

/-- A smooth genus-two boundary marking on a compact 3-manifold `M` with boundary, together with
basing paths from `base : M` to its three cuffs whose first two cuff classes realize `selfA` and
`selfB`. -/
structure SmoothBoundaryMarking {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M]
    (base : M) (selfA selfB : PathGroup M base) where
  /-- The smooth genus-two boundary marking of the bar. -/
  boundary : GenusTwoMarking
  /-- Smooth diffeomorphism identifying `boundary.carrier` with the intrinsic boundary `∂M`. -/
  boundaryDiffeo : boundary.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ ↥((𝓡∂ 3).boundary M)
  /-- Basing paths in `M` from `base` to the three marked boundary cuffs. -/
  tails : ∀ i : Fin 3, Path base (boundaryDiffeo (boundary.cuff i 1)).val
  /-- The first based boundary cuff realizes the first self circle `selfA`. -/
  selfACuff : pathClass (CompactBarCompletion.coreBasedCuff boundaryDiffeo base tails 0) = selfA
  /-- The second based boundary cuff realizes the second self circle `selfB`. -/
  selfBCuff : pathClass (CompactBarCompletion.coreBasedCuff boundaryDiffeo base tails 1) = selfB

/-- Shorthand for a calibrated peripheral marking on `MarkedSatellite.exteriorTorusCover p hp` at
annulus height `t`. -/
abbrev SatellitePeripheralMarking (p : ℕ) (hp : Odd p) (t : I) :=
  CalibratedPeripheralMarking (MarkedSatellite.exteriorTorusCover p hp) p
    (MarkedSatellite.meridionalAnnulus p hp (1, t))
    (MarkedSatellite.compactBarMeridian p hp t)

/-- Shorthand for a smooth genus-two boundary marking on `MarkedSatellite.Bar p hp` based at
`compactBarBase p hp (1, t)` matching the two compact self circles. -/
abbrev SatelliteBoundaryMarking (p : ℕ) (hp : Odd p) (t : I) :=
  SmoothBoundaryMarking (M := MarkedSatellite.Bar p hp)
    (MarkedSatellite.compactBarBase p hp (1, t))
    (MarkedSatellite.compactBarSelfClass p hp t 0)
    (MarkedSatellite.compactBarSelfClass p hp t 1)

/-- The completed satellite 3-manifold `KnotBarPiece` for odd `p`, obtained by outward
completion of `MarkedSatellite.Bar p hp` via `CompactBarCompletion.knotBarPieceFromCore`
(X l.618–656, 857–898). -/
def satelliteKnotBarPiece (p : ℕ) (hp : Odd p) (t : I)
    (P : SatellitePeripheralMarking p hp t)
    (B : SatelliteBoundaryMarking p hp t) : KnotBarPiece :=
  let _ : Nonempty ↥((𝓡∂ 3).boundary (MarkedSatellite.Bar p hp)) := barNonemptyBoundary p hp
  let _ : Nonempty ↥((𝓡∂ 3).interior (MarkedSatellite.Bar p hp)) := barNonemptyInterior p hp
  let _ : ConnectedSpace (MarkedSatellite.Bar p hp) := barConnected p hp
  CompactBarCompletion.knotBarPieceFromCore
    (barSmoothCollar p hp) B.boundaryDiffeo (barOrientation p hp)
    (MarkedSatellite.compactBarBase p hp (1, t)) B.tails
    (satelliteMeridian p) (normalClosure_satelliteMeridian hp)
    (satelliteBarPresentationEquiv p hp t P.peripheral P.basePath P.meridianCalibrated)
    (by
      rw [B.selfACuff]
      exact satelliteBarPresentationEquiv_selfA p hp t
        P.peripheral P.basePath P.meridianCalibrated)
    (by
      rw [B.selfBCuff]
      exact satelliteBarPresentationEquiv_selfB p hp t
        P.peripheral P.basePath P.meridianCalibrated)

/-- The completed satellite `KnotBarPiece` has closed outward rays, discharging the Hausdorff
hypothesis of `FourBarHausdorff` and `PrintedFourBarHausdorff`. -/
theorem satelliteKnotBarPiece_isClosedRays (p : ℕ) (hp : Odd p) (t : I)
    (P : SatellitePeripheralMarking p hp t)
    (B : SatelliteBoundaryMarking p hp t) :
    (satelliteKnotBarPiece p hp t P B).space.IsClosedRays := by
  let _ : Nonempty ↥((𝓡∂ 3).boundary (MarkedSatellite.Bar p hp)) := barNonemptyBoundary p hp
  let _ : Nonempty ↥((𝓡∂ 3).interior (MarkedSatellite.Bar p hp)) := barNonemptyInterior p hp
  let _ : ConnectedSpace (MarkedSatellite.Bar p hp) := barConnected p hp
  exact CompactBarCompletion.collaredEnd_isClosedRays
    (barSmoothCollar p hp) B.boundaryDiffeo (barOrientation p hp) _ _

/-- The completed satellite `KnotBarPiece` has finite rational singular Euler characteristic,
discharging `FourBarEuler`. -/
theorem satelliteKnotBarPiece_euler (p : ℕ) (hp : Odd p) (t : I)
    (P : SatellitePeripheralMarking p hp t)
    (B : SatelliteBoundaryMarking p hp t) :
    ∃ e : ℤ, HasEulerCharacteristic ℚ (satelliteKnotBarPiece p hp t P B).space.carrier e :=
  (satelliteKnotBarPiece p hp t P B).space.exists_hasEulerCharacteristic
    (satelliteKnotBarPiece_isClosedRays p hp t P B)

/-- The four-bar space built from two completed satellite knot bars is Hausdorff. -/
theorem fourBar_t2Space_of_satellite {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    {t₁ t₂ : I}
    (P₁ : SatellitePeripheralMarking p₁ hp₁ t₁) (B₁ : SatelliteBoundaryMarking p₁ hp₁ t₁)
    (P₂ : SatellitePeripheralMarking p₂ hp₂ t₂) (B₂ : SatelliteBoundaryMarking p₂ hp₂ t₂)
    (a b c d i j : Fin 2 → ℤ) :
    T2Space (FourBarAttachment.Space (satelliteKnotBarPiece p₁ hp₁ t₁ P₁ B₁)
      (satelliteKnotBarPiece p₂ hp₂ t₂ P₂ B₂) a b c d i j) :=
  FourBarAttachment.t2Space_of_closedRays _ _ a b c d i j
    (satelliteKnotBarPiece_isClosedRays p₁ hp₁ t₁ P₁ B₁)
    (satelliteKnotBarPiece_isClosedRays p₂ hp₂ t₂ P₂ B₂)

/-- The printed-order four-bar space built from two completed satellite knot bars is Hausdorff. -/
theorem printedFourBar_t2Space_of_satellite {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    {t₁ t₂ : I}
    (P₁ : SatellitePeripheralMarking p₁ hp₁ t₁) (B₁ : SatelliteBoundaryMarking p₁ hp₁ t₁)
    (P₂ : SatellitePeripheralMarking p₂ hp₂ t₂) (B₂ : SatelliteBoundaryMarking p₂ hp₂ t₂)
    (a b c d i j : Fin 2 → ℤ) :
    T2Space (PrintedFourBar.Space (satelliteKnotBarPiece p₁ hp₁ t₁ P₁ B₁)
      (satelliteKnotBarPiece p₂ hp₂ t₂ P₂ B₂) a b c d i j) :=
  PrintedFourBar.t2Space_of_closedRays _ _ a b c d i j
    (satelliteKnotBarPiece_isClosedRays p₁ hp₁ t₁ P₁ B₁)
    (satelliteKnotBarPiece_isClosedRays p₂ hp₂ t₂ P₂ B₂)

/-- The four-bar space built from two completed satellite knot bars has rational singular Euler
characteristic `2` (X l.902–904). -/
theorem fourBar_euler_of_satellite {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    {t₁ t₂ : I}
    (P₁ : SatellitePeripheralMarking p₁ hp₁ t₁) (B₁ : SatelliteBoundaryMarking p₁ hp₁ t₁)
    (P₂ : SatellitePeripheralMarking p₂ hp₂ t₂) (B₂ : SatelliteBoundaryMarking p₂ hp₂ t₂)
    (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ) :
    HasEulerCharacteristic ℚ
      (FourBarAttachment.Space (satelliteKnotBarPiece p₁ hp₁ t₁ P₁ B₁)
        (satelliteKnotBarPiece p₂ hp₂ t₂ P₂ B₂) a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) 2 :=
  FourBarAttachment.hasEulerCharacteristic_of_closedRays _ _ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
    (satelliteKnotBarPiece_isClosedRays p₁ hp₁ t₁ P₁ B₁)
    (satelliteKnotBarPiece_isClosedRays p₂ hp₂ t₂ P₂ B₂)

/-! ### 5. All-three-bars `MarkedBarSpace` assembly -/

/-- `MarkedBarSpace` for the product handle bar `45` (index `2`) of
`satelliteBarGroups p₁ p₂ hp₁ hp₂`, assembled from `roundedProductBarPiece` and
`roundedProductBarPiece_external` for any odd `p₁, p₂` (X l.624–632, 718–732). -/
def productMarkedBarSpace (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) :
    MarkedBarSpace (satelliteBarGroups p₁ p₂ hp₁ hp₂) 2 where
  space := ProductBar.roundedProductBarPiece.space
  groupEquiv := ProductBar.roundedProductBarPiece.groupEquiv.trans unknotBarGroupEquiv
  selfA_eq := by
    have hA : ProductBar.roundedProductBarPiece.groupEquiv
        (ProductBar.roundedProductBarPiece.space.cuffClass 0) =
        (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 0)) :
          Pi1.KnotBarGroup (Multiplicative ℤ) (Multiplicative.ofAdd 1)) :=
      ProductBar.roundedProductBarPiece.selfA_eq
    change unknotBarGroupEquiv
      (ProductBar.roundedProductBarPiece.groupEquiv
        (ProductBar.roundedProductBarPiece.space.cuffClass 0)) = FreeGroup.of 0
    rw [hA, unknotBarGroupEquiv_selfA]
  selfB_eq := by
    have hB : ProductBar.roundedProductBarPiece.groupEquiv
        (ProductBar.roundedProductBarPiece.space.cuffClass 1) =
        (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 1)) :
          Pi1.KnotBarGroup (Multiplicative ℤ) (Multiplicative.ofAdd 1)) :=
      ProductBar.roundedProductBarPiece.selfB_eq
    change unknotBarGroupEquiv
      (ProductBar.roundedProductBarPiece.groupEquiv
        (ProductBar.roundedProductBarPiece.space.cuffClass 1)) = FreeGroup.of 1
    rw [hB, unknotBarGroupEquiv_selfB]
  external_eq := by
    let a : Pi1.KnotBarGroup (Multiplicative ℤ) (Multiplicative.ofAdd 1) :=
      ProductBar.roundedProductBarPiece.groupEquiv
        (ProductBar.roundedProductBarPiece.space.cuffClass 0)
    let b : Pi1.KnotBarGroup (Multiplicative ℤ) (Multiplicative.ofAdd 1) :=
      ProductBar.roundedProductBarPiece.groupEquiv
        (ProductBar.roundedProductBarPiece.space.cuffClass 1)
    have hE : (ProductBar.roundedProductBarPiece.groupEquiv
        (ProductBar.roundedProductBarPiece.space.cuffClass 2) :
          Pi1.KnotBarGroup (Multiplicative ℤ) (Multiplicative.ofAdd 1)) = ⁅a, b⁆ :=
      ProductBar.roundedProductBarPiece_external
    have hA : a = QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 0)) :=
      ProductBar.roundedProductBarPiece.selfA_eq
    have hB : b = QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 1)) :=
      ProductBar.roundedProductBarPiece.selfB_eq
    change unknotBarGroupEquiv
      (ProductBar.roundedProductBarPiece.groupEquiv
        (ProductBar.roundedProductBarPiece.space.cuffClass 2)) =
      FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹
    rw [hE, map_commutatorElement, hA, hB, unknotBarGroupEquiv_selfA, unknotBarGroupEquiv_selfB,
      commutatorElement_def]

/-- The product `MarkedBarSpace` has closed outward rays. -/
theorem productMarkedBarSpace_isClosedRays (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) :
    (productMarkedBarSpace p₁ p₂ hp₁ hp₂).space.IsClosedRays :=
  fun r _ ↦ ProductBar.roundedEnd_isClosed_ray r

/-- Helper transporting an external cuff reading from the compact core of
`satelliteKnotBarPiece` to its outward completion. -/
private theorem satelliteKnotBarPiece_external (p : ℕ) (hp : Odd p) (t : I)
    (P : SatellitePeripheralMarking p hp t) (B : SatelliteBoundaryMarking p hp t)
    (hext : satelliteBarPresentationEquiv p hp t P.peripheral P.basePath
      P.meridianCalibrated (pathClass (CompactBarCompletion.coreBasedCuff B.boundaryDiffeo
        (MarkedSatellite.compactBarBase p hp (1, t)) B.tails 2)) =
      satelliteExternal p) :
    (satelliteKnotBarPiece p hp t P B).groupEquiv
      ((satelliteKnotBarPiece p hp t P B).space.cuffClass 2) = satelliteExternal p := by
  let _ : Nonempty ↥((𝓡∂ 3).boundary (MarkedSatellite.Bar p hp)) := barNonemptyBoundary p hp
  let _ : Nonempty ↥((𝓡∂ 3).interior (MarkedSatellite.Bar p hp)) := barNonemptyInterior p hp
  let _ : ConnectedSpace (MarkedSatellite.Bar p hp) := barConnected p hp
  change satelliteBarPresentationEquiv p hp t P.peripheral P.basePath P.meridianCalibrated
    ((CompactBarCompletion.corePathGroupEquiv
      (MarkedSatellite.compactBarBase p hp (1, t))).symm
      ((CompactBarCompletion.collaredEndFromCore (barSmoothCollar p hp) B.boundaryDiffeo
        (barOrientation p hp) (MarkedSatellite.compactBarBase p hp (1, t))
        B.tails).cuffClass 2)) = satelliteExternal p
  rw [← CompactBarCompletion.corePathGroupEquiv_cuffClass, MulEquiv.symm_apply_apply]
  exact hext

/-- `MarkedBarSpace` for the first satellite knot bar `03` (index `0`) of
`satelliteBarGroups p₁ p₂ hp₁ hp₂`. -/
def satelliteMarkedBarSpaceZero (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) (t₁ : I)
    (P₁ : SatellitePeripheralMarking p₁ hp₁ t₁) (B₁ : SatelliteBoundaryMarking p₁ hp₁ t₁)
    (hext₁ : satelliteBarPresentationEquiv p₁ hp₁ t₁ P₁.peripheral P₁.basePath
      P₁.meridianCalibrated (pathClass (CompactBarCompletion.coreBasedCuff B₁.boundaryDiffeo
        (MarkedSatellite.compactBarBase p₁ hp₁ (1, t₁)) B₁.tails 2)) =
      satelliteExternal p₁) :
    MarkedBarSpace (satelliteBarGroups p₁ p₂ hp₁ hp₂) 0 where
  space := (satelliteKnotBarPiece p₁ hp₁ t₁ P₁ B₁).space
  groupEquiv := (satelliteKnotBarPiece p₁ hp₁ t₁ P₁ B₁).groupEquiv
  selfA_eq := (satelliteKnotBarPiece p₁ hp₁ t₁ P₁ B₁).selfA_eq
  selfB_eq := (satelliteKnotBarPiece p₁ hp₁ t₁ P₁ B₁).selfB_eq
  external_eq := satelliteKnotBarPiece_external p₁ hp₁ t₁ P₁ B₁ hext₁

/-- `MarkedBarSpace` for the second satellite knot bar `12` (index `1`) of
`satelliteBarGroups p₁ p₂ hp₁ hp₂`. -/
def satelliteMarkedBarSpaceOne (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) (t₂ : I)
    (P₂ : SatellitePeripheralMarking p₂ hp₂ t₂) (B₂ : SatelliteBoundaryMarking p₂ hp₂ t₂)
    (hext₂ : satelliteBarPresentationEquiv p₂ hp₂ t₂ P₂.peripheral P₂.basePath
      P₂.meridianCalibrated (pathClass (CompactBarCompletion.coreBasedCuff B₂.boundaryDiffeo
        (MarkedSatellite.compactBarBase p₂ hp₂ (1, t₂)) B₂.tails 2)) =
      satelliteExternal p₂) :
    MarkedBarSpace (satelliteBarGroups p₁ p₂ hp₁ hp₂) 1 where
  space := (satelliteKnotBarPiece p₂ hp₂ t₂ P₂ B₂).space
  groupEquiv := (satelliteKnotBarPiece p₂ hp₂ t₂ P₂ B₂).groupEquiv
  selfA_eq := (satelliteKnotBarPiece p₂ hp₂ t₂ P₂ B₂).selfA_eq
  selfB_eq := (satelliteKnotBarPiece p₂ hp₂ t₂ P₂ B₂).selfB_eq
  external_eq := satelliteKnotBarPiece_external p₂ hp₂ t₂ P₂ B₂ hext₂

/-- Unified assembly of all three `MarkedBarSpace` records (`i = 0, 1, 2`) for
`satelliteBarGroups p₁ p₂ hp₁ hp₂`, supplying the three marked bar factors required by
`KnotBarSphere.placedBar`. -/
def satelliteMarkedBarSpace (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) (t₁ t₂ : I)
    (P₁ : SatellitePeripheralMarking p₁ hp₁ t₁) (B₁ : SatelliteBoundaryMarking p₁ hp₁ t₁)
    (P₂ : SatellitePeripheralMarking p₂ hp₂ t₂) (B₂ : SatelliteBoundaryMarking p₂ hp₂ t₂)
    (hext₁ : satelliteBarPresentationEquiv p₁ hp₁ t₁ P₁.peripheral P₁.basePath
      P₁.meridianCalibrated (pathClass (CompactBarCompletion.coreBasedCuff B₁.boundaryDiffeo
        (MarkedSatellite.compactBarBase p₁ hp₁ (1, t₁)) B₁.tails 2)) =
      satelliteExternal p₁)
    (hext₂ : satelliteBarPresentationEquiv p₂ hp₂ t₂ P₂.peripheral P₂.basePath
      P₂.meridianCalibrated (pathClass (CompactBarCompletion.coreBasedCuff B₂.boundaryDiffeo
        (MarkedSatellite.compactBarBase p₂ hp₂ (1, t₂)) B₂.tails 2)) =
      satelliteExternal p₂) :
    ∀ i : Fin 3, MarkedBarSpace (satelliteBarGroups p₁ p₂ hp₁ hp₂) i
  | ⟨0, _⟩ => satelliteMarkedBarSpaceZero p₁ p₂ hp₁ hp₂ t₁ P₁ B₁ hext₁
  | ⟨1, _⟩ => satelliteMarkedBarSpaceOne p₁ p₂ hp₁ hp₂ t₂ P₂ B₂ hext₂
  | ⟨2, _⟩ => productMarkedBarSpace p₁ p₂ hp₁ hp₂

/-- Every bar in the assembled three-bar family has closed outward rays. -/
theorem satelliteMarkedBarSpace_isClosedRays (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
    (t₁ t₂ : I)
    (P₁ : SatellitePeripheralMarking p₁ hp₁ t₁) (B₁ : SatelliteBoundaryMarking p₁ hp₁ t₁)
    (P₂ : SatellitePeripheralMarking p₂ hp₂ t₂) (B₂ : SatelliteBoundaryMarking p₂ hp₂ t₂)
    (hext₁ : satelliteBarPresentationEquiv p₁ hp₁ t₁ P₁.peripheral P₁.basePath
      P₁.meridianCalibrated (pathClass (CompactBarCompletion.coreBasedCuff B₁.boundaryDiffeo
        (MarkedSatellite.compactBarBase p₁ hp₁ (1, t₁)) B₁.tails 2)) =
      satelliteExternal p₁)
    (hext₂ : satelliteBarPresentationEquiv p₂ hp₂ t₂ P₂.peripheral P₂.basePath
      P₂.meridianCalibrated (pathClass (CompactBarCompletion.coreBasedCuff B₂.boundaryDiffeo
        (MarkedSatellite.compactBarBase p₂ hp₂ (1, t₂)) B₂.tails 2)) =
      satelliteExternal p₂)
    (i : Fin 3) :
    (satelliteMarkedBarSpace p₁ p₂ hp₁ hp₂ t₁ t₂ P₁ B₁ P₂ B₂ hext₁ hext₂ i).space.IsClosedRays := by
  fin_cases i
  · exact satelliteKnotBarPiece_isClosedRays p₁ hp₁ t₁ P₁ B₁
  · exact satelliteKnotBarPiece_isClosedRays p₂ hp₂ t₂ P₂ B₂
  · exact productMarkedBarSpace_isClosedRays p₁ p₂ hp₁ hp₂

/-- Every bar in the assembled three-bar family has finite rational singular Euler
characteristic. -/
theorem satelliteMarkedBarSpace_euler (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
    (t₁ t₂ : I)
    (P₁ : SatellitePeripheralMarking p₁ hp₁ t₁) (B₁ : SatelliteBoundaryMarking p₁ hp₁ t₁)
    (P₂ : SatellitePeripheralMarking p₂ hp₂ t₂) (B₂ : SatelliteBoundaryMarking p₂ hp₂ t₂)
    (hext₁ : satelliteBarPresentationEquiv p₁ hp₁ t₁ P₁.peripheral P₁.basePath
      P₁.meridianCalibrated (pathClass (CompactBarCompletion.coreBasedCuff B₁.boundaryDiffeo
        (MarkedSatellite.compactBarBase p₁ hp₁ (1, t₁)) B₁.tails 2)) =
      satelliteExternal p₁)
    (hext₂ : satelliteBarPresentationEquiv p₂ hp₂ t₂ P₂.peripheral P₂.basePath
      P₂.meridianCalibrated (pathClass (CompactBarCompletion.coreBasedCuff B₂.boundaryDiffeo
        (MarkedSatellite.compactBarBase p₂ hp₂ (1, t₂)) B₂.tails 2)) =
      satelliteExternal p₂)
    (i : Fin 3) :
    ∃ e : ℤ, HasEulerCharacteristic ℚ
      (satelliteMarkedBarSpace p₁ p₂ hp₁ hp₂ t₁ t₂ P₁ B₁ P₂ B₂ hext₁ hext₂ i).space.carrier e :=
  (satelliteMarkedBarSpace p₁ p₂ hp₁ hp₂ t₁ t₂ P₁ B₁ P₂ B₂
    hext₁ hext₂ i).space.exists_hasEulerCharacteristic
    (satelliteMarkedBarSpace_isClosedRays p₁ p₂ hp₁ hp₂ t₁ t₂ P₁ B₁ P₂ B₂ hext₁ hext₂ i)

end

end ExoticS4.KnotBar.Satellite
