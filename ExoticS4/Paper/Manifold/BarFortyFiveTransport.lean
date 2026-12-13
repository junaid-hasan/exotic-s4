module

public import ExoticS4.Paper.Manifold.BarFortyFiveMarking
public import ExoticS4.Paper.Manifold.BarOppositeSeam

/-!
# Bar 45 self-transport based at the external leg

Paper X l.746–760, 800–815. The local self-transport is based at one of the two
self legs, whereas the opposite-seam comparison is based at the external cuff.
The projection condition is stated for the actual cuff paths, and the proof gives
both commutation relations for the same self-transport that satisfies the match.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open scoped unitInterval

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment

/-- At the bar end with index 1, identify a path in the attaching pants with its image
in the bar using the overlap identifications. -/
private theorem barCollarPath_of_seam (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Fin 2) {p q : Domain} (δ : Path p q) :
    barCollarPath barFortyFiveSeamPair H a b i i (δ.map (barPantsMap H i (a i) (b i)).continuous) =
      δ.map (seamMap barFortyFiveSeamPair H a b i).continuous :=
  Path.ext (funext fun t ↦ barMap_collar_eq_seamMap barFortyFiveSeamPair H a b i (δ t))

/-- Transport from the points on the external cuff to the first C self leg and back
along the same path. The monodromy at the first self leg is computed by the actual
transverse cuff path. It fixes the external leg provided that its projection after
returning to the B end lies in the B pants image and that seam image is abelian
(X l.750–758). -/
theorem barFortyFive_selfTransport_of_projection {G : Type*} [Group G]
    (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (ρ : Path (legParamBase 2) (legParamBase 0))
    (δ : Path (legParamBase 0) (legParamBase 1))
    (φ : PathGroup (BarFortyFiveSpace H a b)
      (seamMap barFortyFiveSeamPair H a b 1 (legParamBase 2)) →* G)
    (hproj : ∀ (β : Path (collar H 0 (a 0) (b 0) (legParamBase 2))
        (collar H 1 (a 1) (b 1) (legParamBase 2)))
      (γ : Path (collar H 1 (a 1) (b 1) (legParamBase 0))
        (collar H 1 (a 1) (b 1) (legParamBase 1))),
      (∀ t, (β t).2 = cuffAcrossPath H 2 (-1) 1 t) →
      (∀ t, (γ t).2 = cuffAcrossPath H 1 (-1) 1 t) →
      let c := barPantsMap H 1 (a 1) (b 1)
      let η := β.trans (ρ.map c.continuous)
      let τ := (δ.map c.continuous).trans γ.symm
      PathGroup.map (barProjection H) (collar H 0 (a 0) (b 0) (legParamBase 2))
          (PathGroup.conjPath η (pathClass τ)) ∈
        (PathGroup.map ((barProjection H).comp (barPantsMap H 0 (a 0) (b 0)))
          (legParamBase 2)).range)
    (hcomm : ∀ (β : Path (seamMap barFortyFiveSeamPair H a b 0 (legParamBase 2))
        (seamMap barFortyFiveSeamPair H a b 1 (legParamBase 2)))
      (u v : PathGroup Domain (legParamBase 2)),
      let ψ := φ.comp (PathGroup.conjPath β.symm).toMonoidHom
      let B := PathGroup.map (seamMap barFortyFiveSeamPair H a b 0) (legParamBase 2)
      Commute (ψ (B u)) (ψ (B v))) :
    let C := seamMap barFortyFiveSeamPair H a b 1
    let F := φ (seamFiberClass barFortyFiveSeamPair H a b 1 (legParamBase 2))
    let L₀ := φ (PathGroup.conjPath (ρ.map C.continuous)
      (seamLegClass barFortyFiveSeamPair H a b 1 0))
    let L₁ := φ (PathGroup.conjPath ((ρ.trans δ).map C.continuous)
      (seamLegClass barFortyFiveSeamPair H a b 1 1))
    let z := φ (seamLegClass barFortyFiveSeamPair H a b 1 2)
    ∃ τ : G, Commute τ F ∧ Commute τ z ∧ τ * L₀ * τ⁻¹ = F ^ (a 1 + b 1) * L₁⁻¹ := by
  let S := barFortyFiveSeamPair
  obtain ⟨β, hβ, -, hβL⟩ := externalTransport_legSection_eq_of_strip S H a b
  obtain ⟨γ, hγ, hγF, hγL⟩ := selfTransport_legSection_eq_of_strip S H a b 1 δ
  let C := seamMap S H a b 1
  let c := barPantsMap H 1 (a 1) (b 1)
  let βS := barCollarPath S H a b 0 1 β
  let ρS := ρ.map C.continuous
  let η := β.trans (ρ.map c.continuous)
  let τ := (δ.map c.continuous).trans γ.symm
  let τS := seamSelfLoop S H a b 1 δ γ
  let Z := seamLegClass S H a b 1 2
  let B := PathGroup.map (seamMap S H a b 0) (legParamBase 2)
  have hη : barCollarPath S H a b 0 1 η = βS.trans ρS := by
    apply Path.ext
    funext t
    simp only [η, βS, ρS, barCollarPath, Path.map_coe, Path.cast_coe, Function.comp_apply,
      Path.trans_apply]
    split_ifs
    · rfl
    · exact barMap_collar_eq_seamMap S H a b 1 _
  have hτ : barCollarPath S H a b 1 1 τ = τS := by
    apply Path.ext
    funext t
    simp only [τ, τS, seamSelfLoop, barCollarPath, Path.map_coe, Path.cast_coe,
      Function.comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact barMap_collar_eq_seamMap S H a b 1 _
    · rfl
  have hF : seamFiberClass S H a b 0 (legParamBase 2) ∈ B.range :=
    ⟨pathClass (circleFiberAt (legParamBase 2)), PathGroup.map_pathClass _ _⟩
  have hL : seamLegClass S H a b 0 2 ∈ B.range :=
    ⟨pathClass (legSectionLoop 2), PathGroup.map_pathClass _ _⟩
  have hZ : PathGroup.conjPath (barCollarPath S H a b 0 1 η)
      (PathGroup.conjPath ρS.symm Z) ∈ B.range := by
    rw [hη, PathGroup.conjPath_trans, PathGroup.conjPath_symm, MulEquiv.apply_symm_apply]
    have heq := congrArg Inv.inv (inv_mul_eq_iff_eq_mul.mpr hβL)
    rw [inv_inv] at heq
    exact heq ▸ inv_mem (mul_mem (inv_mem (zpow_mem hF _)) hL)
  let ψ := φ.comp (PathGroup.conjPath βS.symm).toMonoidHom
  have hcommZ := commute_of_oppositeSeam_projection S H a b 0 1
    (legParamBase 2) (legParamBase 0) η τ (PathGroup.conjPath ρS.symm Z) ψ
    (hproj β γ hβ hγ) hZ (hcomm βS)
  change Commute (φ (PathGroup.conjPath βS.symm
      (PathGroup.conjPath (barCollarPath S H a b 0 1 η)
        (pathClass (barCollarPath S H a b 1 1 τ)))))
    (φ (PathGroup.conjPath βS.symm
      (PathGroup.conjPath (barCollarPath S H a b 0 1 η) (PathGroup.conjPath ρS.symm Z)))) at hcommZ
  rw [hη, hτ, PathGroup.conjPath_trans, PathGroup.conjPath_trans, PathGroup.conjPath_symm βS,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, PathGroup.conjPath_symm ρS,
    MulEquiv.apply_symm_apply] at hcommZ
  refine ⟨φ (PathGroup.conjPath ρS (pathClass τS)), ?_, hcommZ, ?_⟩
  · have hf := hγF.map (φ.comp (PathGroup.conjPath ρS).toMonoidHom)
    change Commute _ (φ (PathGroup.conjPath ρS (seamFiberClass S H a b 1 (legParamBase 0)))) at hf
    rwa [seamFiber_transport_in_seam S H a b 1 ρ] at hf
  · have he := congrArg (φ.comp (PathGroup.conjPath ρS).toMonoidHom) hγL
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, map_inv, map_zpow] at he
    rw [seamFiber_transport_in_seam S H a b 1 ρ, ← PathGroup.conjPath_trans, ← Path.map_trans] at he
    exact he

end ExoticS4.KnotBar
