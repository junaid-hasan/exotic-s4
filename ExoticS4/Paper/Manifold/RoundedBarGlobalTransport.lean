module

public import ExoticS4.Paper.Manifold.ProductBarNormalizedReturn
public import ExoticS4.Paper.Manifold.RoundedProductBarAttachment
public import ExoticS4.Paper.Manifold.SeamFiveImage
public import ExoticS4.Paper.Manifold.SeamFourBasing

/-!
# The global transport stage for the rounded product bar

The based cable relation makes the two seam images abelian. The opposite-pants return
then yields a single transport element with both commutation relations and the marked
conjugacy equation of X l.800–815.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

namespace ExoticS4.KnotBar.ProductBar

open BarAttachment

private theorem commute_rebased {X G : Type*} [TopologicalSpace X] [Group G] {x y z : X}
    (φ : PathGroup X x →* G) (η : Path x y) (β : Path y z) (u v : PathGroup X z)
    (h : Commute (φ (PathGroup.conjPath (η.trans β) u)) (φ (PathGroup.conjPath (η.trans β) v))) :
    Commute (φ (PathGroup.conjPath η (PathGroup.conjPath β u)))
      (φ (PathGroup.conjPath η (PathGroup.conjPath β v))) := by
  simpa only [PathGroup.conjPath_trans] using h

/-- The conditional bar-45 input of `Pi1.BarTransport.of_stages` for the rounded product
bar, evaluated at the common core basepoint (X l.746–760, 800–815). -/
theorem roundedBar_globalTransport {G : Type*} [Group G] (a b : Fin 2 → ℤ)
    (hframing : a 1 + b 1 = 1)
    (φ : PathGroup (BarFortyFiveSpace roundedProductBarPiece a b)
      (coreMap barFortyFiveSeamPair roundedProductBarPiece a b oBase) →* G) :
    let i := φ.comp (PathGroup.map (coreMap barFortyFiveSeamPair roundedProductBarPiece a b) oBase)
    let p := i (pathClass oLoopP)
    let q := i (pathClass oLoopQ)
    let y := i (pathClass oLoopY)
    let x₅ := i (pathClass oLoopX5)
    Commute (i (pathClass oLoopB)) (p ^ 2) →
      ∃ τ : G, Commute τ x₅ ∧ Commute τ (p * q * y)⁻¹ ∧ τ * p * τ⁻¹ = x₅ ^ 2 * q ^ 2 := by
  intro i p q y x₅ hbp
  let H := roundedProductBarPiece
  let S := barFortyFiveSeamPair
  let f := coreMap S H a b
  let C := seamInCore S 1
  let D := seamMap S H a b 1
  obtain ⟨ρ, δ, hproj⟩ := roundedBar_projectionReturn H rfl a b
  obtain ⟨η, marks⟩ := seamFive_tableOneBasing_of_cable i hbp
  let ψ := φ.comp (PathGroup.conjPath (η.map f.continuous)).toMonoidHom
  have read (u : PathGroup BarPantsCollar.Domain (legParamBase 2)) :
      i (PathGroup.conjPath η (PathGroup.map C _ u)) = ψ (PathGroup.map D _ u) := by
    change φ (PathGroup.map f _ (PathGroup.conjPath η _)) = _
    rw [PathGroup.map_conjPath]
    exact congrArg ψ (DFunLike.congr_fun (PathGroup.map_comp f C _) u).symm
  obtain ⟨hF, hNode, hP, hZ⟩ := marks ρ δ
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hF hNode hP hZ
  rw [read] at hF hZ
  rw [read, read] at hNode
  rw [read] at hP
  apply barFortyFive_globalTransport H a b hframing η ρ δ φ
  · rw [PathGroup.map_pathClass] at hF
    exact hF
  · simp only [PathGroup.map_conjPath, PathGroup.map_pathClass] at hNode
    exact hNode
  · simp only [PathGroup.map_conjPath, PathGroup.map_pathClass] at hP
    exact hP
  · simp only [PathGroup.map_pathClass, map_inv, map_mul] at hZ
    exact hZ
  · apply barFortyFive_selfTransport_of_projection H a b ρ δ ψ hproj
    intro β u v
    let B := PathGroup.map (seamMap S H a b 0) (legParamBase 2)
    exact commute_rebased φ (η.map f.continuous) β.symm (B u) (B v)
      (barFortyFive_B_image_abelian H a b φ hbp ((η.map f.continuous).trans β.symm) u v)

end ExoticS4.KnotBar.ProductBar
