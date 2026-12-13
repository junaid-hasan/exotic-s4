import ExoticS4.Paper.Manifold.SatelliteVanKampen

/-!
# Simultaneous inversion of the crossing-circle peripheral pair

The two bottom-cap relations for the crossing-circle link (X, lines 1034–1039)
give a presentation automorphism that inverts both marked slopes of its
crossing-circle torus. This lets the satellite gluing use a link equivalence
that identifies both geometric slopes with the inverse presentation classes.
-/

open Multiplicative

namespace ExoticS4.KnotBar.Satellite

namespace LinkGroup

private def peripheralInversionGen : Fin 3 → LinkGroup
  | 0 => c * v * c⁻¹
  | 1 => c * u * c⁻¹
  | 2 => mJ⁻¹

private theorem peripheralInversionGen_twist :
    FreeGroup.lift peripheralInversionGen linkTwistWord = c⁻¹ := by
  simp only [linkTwistWord, map_mul, map_inv, FreeGroup.lift_apply_of,
    peripheralInversionGen, c, pow_two]
  group

private def peripheralInversionHom : LinkGroup →* LinkGroup :=
  PresentedGroup.toGroup (f := peripheralInversionGen) (by
    rintro _ (rfl | rfl)
    · have h : mJ⁻¹ * (c * v * c⁻¹) * mJ = c * u * c⁻¹ := by
        rw [← conj_mJ_second_pos]
        group
      simp only [linkRelatorOne, map_mul, map_inv, FreeGroup.lift_apply_of, peripheralInversionGen,
        inv_inv, h, mul_inv_cancel]
    · have h : mJ⁻¹ * v⁻¹ * mJ = u⁻¹ := by
        rw [← conj_mJ_u]
        group
      simp only [linkRelatorTwo, map_mul, map_inv, FreeGroup.lift_apply_of,
        peripheralInversionGen_twist, peripheralInversionGen, inv_inv]
      calc
        _ = (mJ⁻¹ * v⁻¹ * mJ) * u := by group
        _ = 1 := by rw [h, inv_mul_cancel])

@[simp] private theorem peripheralInversionHom_u : peripheralInversionHom u = c * v * c⁻¹ :=
  PresentedGroup.toGroup.of _

@[simp] private theorem peripheralInversionHom_v : peripheralInversionHom v = c * u * c⁻¹ :=
  PresentedGroup.toGroup.of _

@[simp] private theorem peripheralInversionHom_mJ : peripheralInversionHom mJ = mJ⁻¹ :=
  PresentedGroup.toGroup.of _

@[simp] private theorem peripheralInversionHom_c : peripheralInversionHom c = c⁻¹ := by
  simp only [c, map_mul, map_inv, peripheralInversionHom_u, peripheralInversionHom_v,
    pow_two]
  group

private theorem peripheralInversionHom_comp :
    peripheralInversionHom.comp peripheralInversionHom = MonoidHom.id LinkGroup := by
  apply PresentedGroup.ext
  intro i
  fin_cases i
  · change peripheralInversionHom (peripheralInversionHom u) = u
    simp only [peripheralInversionHom_u, peripheralInversionHom_v, peripheralInversionHom_c,
      map_mul, map_inv]
    group
  · change peripheralInversionHom (peripheralInversionHom v) = v
    simp only [peripheralInversionHom_u, peripheralInversionHom_v, peripheralInversionHom_c,
      map_mul, map_inv]
    group
  · change peripheralInversionHom (peripheralInversionHom mJ) = mJ
    simp

/-- The involution exchanges the two top-cap letters up to conjugation by the twist word
and reverses the crossing-circle slopes (X, lines 1034–1039). -/
def peripheralInversion : LinkGroup ≃* LinkGroup :=
  MonoidHom.toMulEquiv peripheralInversionHom peripheralInversionHom
    peripheralInversionHom_comp peripheralInversionHom_comp

/-- The involution sends the first top-cap meridian to the second conjugated by the twist word
(X, lines 1034–1039). -/
@[simp] theorem peripheralInversion_u : peripheralInversion u = c * v * c⁻¹ :=
  peripheralInversionHom_u

/-- The involution sends the second top-cap meridian to the first conjugated by the twist word
(X, lines 1034–1039). -/
@[simp] theorem peripheralInversion_v : peripheralInversion v = c * u * c⁻¹ :=
  peripheralInversionHom_v

/-- The involution inverts the middle-twist conjugating word (X, lines 1034–1039). -/
@[simp] theorem peripheralInversion_c : peripheralInversion c = c⁻¹ :=
  peripheralInversionHom_c

/-- The involution inverts the crossing-circle meridian (X, lines 953–958 and 1037–1039). -/
@[simp] theorem peripheralInversion_mJ : peripheralInversion mJ = mJ⁻¹ :=
  peripheralInversionHom_mJ

/-- The involution inverts the preferred crossing-circle longitude
(X, lines 953–958 and 1036–1039). -/
@[simp] theorem peripheralInversion_lJ : peripheralInversion lJ = lJ⁻¹ := by
  simp only [lJ, map_mul, map_inv, peripheralInversion_u, peripheralInversion_c]
  simp only [c, pow_two]
  group

/-- The peripheral inversion has square equal to the identity (X, lines 1034–1039). -/
theorem peripheralInversion_involutive : Function.Involutive peripheralInversion := fun x ↦
  DFunLike.congr_fun peripheralInversionHom_comp x

end LinkGroup

namespace PeripheralMarking

/-- Given link and companion presentation equivalences, inverse link slopes at the common
basepoint, and the stated companion slope identifications, construct the satellite marking
(X, lines 953–961 and 1034–1039). -/
noncomputable def ofInverseLinkSlopes {X : Type} [TopologicalSpace X] {S : TorusCover X}
    {p : ℕ} (linkEquiv : FundamentalGroup _ S.linkBase ≃* LinkGroup)
    (companionEquiv : FundamentalGroup _ S.companionBase ≃* TorusKnotGroup p)
    (hm : linkEquiv (S.intoLink (S.basis.symm (ofAdd 1, 1))) = LinkGroup.mJ⁻¹)
    (hl : linkEquiv (S.intoLink (S.basis.symm (1, ofAdd 1))) = LinkGroup.lJ⁻¹)
    (hLongitude :
      companionEquiv (S.intoCompanion (S.basis.symm (ofAdd 1, 1))) = companionLongitude p)
    (hMeridian :
      companionEquiv (S.intoCompanion (S.basis.symm (1, ofAdd 1))) = companionMeridian p) :
    PeripheralMarking S p where
  linkEquiv := linkEquiv.trans LinkGroup.peripheralInversion
  companionEquiv := companionEquiv
  link_meridian := by
    change LinkGroup.peripheralInversion (linkEquiv _) = LinkGroup.mJ
    rw [hm, map_inv, LinkGroup.peripheralInversion_mJ, inv_inv]
  link_longitude := by
    change LinkGroup.peripheralInversion (linkEquiv _) = LinkGroup.lJ
    rw [hl, map_inv, LinkGroup.peripheralInversion_lJ, inv_inv]
  companion_longitude := hLongitude
  companion_meridian := hMeridian

end PeripheralMarking

end ExoticS4.KnotBar.Satellite
