module

public import ExoticS4.Paper.Manifold.BarTwelveGlobalTransport
public import ExoticS4.Paper.Manifold.RoundedBarGlobalTransport

/-!
# Both handle-bar transports in the sequential attachment

Bars 12 and 45 meet the same marked core. The map from the single bar-45
attachment to the sequential attachment agrees on the core with the two
successive core inclusions (X l.718–760, 800–839).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ExoticS4.KnotBar

open BarAttachment ProductBar

variable (H₁₂ H₄₅ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ : Fin 2 → ℤ)

/-- Inclusion of the original core through the actual two successive attachments. -/
def twoHandleCoreMap : C(OSpace, TwoHandleBarsSpace H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅) :=
  (coreMap (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂) H₄₅ a₄₅ b₄₅).comp
    (coreMap barTwelveSeamPair H₁₂ a₁₂ b₁₂)

private theorem barFortyFive_agrees (x : OSpace) (hx : x ∈ (attachment barFortyFiveSeamPair H₄₅ a₄₅ b₄₅).source) :
    barMap (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂) H₄₅ a₄₅ b₄₅
      (attachment barFortyFiveSeamPair H₄₅ a₄₅ b₄₅ x) = twoHandleCoreMap H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅ x := by
  let S := barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂
  obtain ⟨t, rfl⟩ : x ∈ Set.range barFortyFiveSeamPair.chart := by
    rwa [← SeamPair.target_eq_range, ← attachment_source barFortyFiveSeamPair H₄₅ a₄₅ b₄₅]
  rw [attachment_chart]
  exact ((core_eq_bar_iff S H₄₅ a₄₅ b₄₅ _ _).2 ⟨t, rfl, rfl⟩).symm

/-- The single bar-45 attachment maps into the sequential attachment by the
two core inclusions on `O` and the second bar inclusion on the bar itself. -/
def barFortyFiveToTwoHandleBars :
    C(BarFortyFiveSpace H₄₅ a₄₅ b₄₅, TwoHandleBarsSpace H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅) :=
  let f := twoHandleCoreMap H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅
  let g := barMap (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂) H₄₅ a₄₅ b₄₅
  let h := barFortyFive_agrees H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅
  ⟨OpenGlue.lift f g h, OpenGlue.continuous_lift h f.continuous g.continuous⟩

/-- Both routes from the core to the sequential attachment agree as continuous maps. -/
@[simp] theorem barFortyFiveToTwoHandleBars_comp_core :
    (barFortyFiveToTwoHandleBars H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅).comp (coreMap barFortyFiveSeamPair H₄₅ a₄₅ b₄₅) =
      twoHandleCoreMap H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅ :=
  ContinuousMap.ext fun x ↦ OpenGlue.lift_inl _ _ (barFortyFive_agrees H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅) x

/-- On the bar piece the comparison is the actual second bar inclusion. -/
@[simp] theorem barFortyFiveToTwoHandleBars_comp_bar :
    (barFortyFiveToTwoHandleBars H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅).comp (barMap barFortyFiveSeamPair H₄₅ a₄₅ b₄₅) =
      barMap (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂) H₄₅ a₄₅ b₄₅ :=
  ContinuousMap.ext fun y ↦ OpenGlue.lift_inr _ _ (barFortyFive_agrees H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅) y

/-- Attaching bar 12 introduces no additional identifications inside the single
bar-45 attachment. -/
theorem barFortyFiveToTwoHandleBars_injective :
    Function.Injective (barFortyFiveToTwoHandleBars H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅) := by
  let e := attachment barFortyFiveSeamPair H₄₅ a₄₅ b₄₅
  let S := barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂
  let j := barFortyFiveToTwoHandleBars H₁₂ H₄₅ a₁₂ b₁₂ a₄₅ b₄₅
  have cross (x : OSpace) (y : H₄₅.Bar) (h : j (OpenGlue.inl e x) = j (OpenGlue.inr e y)) :
      OpenGlue.inl e x = OpenGlue.inr e y := by
    obtain ⟨t, ht, hy⟩ := (core_eq_bar_iff S H₄₅ a₄₅ b₄₅ _ _).1 h
    exact (core_eq_bar_iff barFortyFiveSeamPair H₄₅ a₄₅ b₄₅ x y).2 ⟨t, OpenGlue.inl_injective ht, hy⟩
  intro u v h
  obtain ⟨x | x, rfl⟩ := OpenGlue.mk_surjective (e := e) u
  all_goals obtain ⟨y | y, rfl⟩ := OpenGlue.mk_surjective (e := e) v
  · exact congrArg (OpenGlue.inl e) (OpenGlue.inl_injective (OpenGlue.inl_injective h))
  · exact cross _ _ h
  · exact (cross _ _ h.symm).symm
  · exact congrArg (OpenGlue.inr e) (OpenGlue.inr_injective h)

/-- Restriction of a based homomorphism along two inclusions agrees with
restriction along their composite, using its equality at the core basepoint. -/
theorem PathGroup.restrict_core_comp_of_eq {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    (c : C(OSpace, X)) (f : C(X, Y)) (g : C(OSpace, Y)) (h : f.comp c = g) (φ : PathGroup Y (g oBase) →* G) :
    (φ.comp (PathGroup.mapOfEq f (congrArg (fun k : C(OSpace, Y) ↦ k oBase) h))).comp (PathGroup.map c oBase) =
      φ.comp (PathGroup.map g oBase) := by
  subst g
  ext γ
  obtain ⟨γ, rfl⟩ := pathClass_surjective oBase γ
  simp only [MonoidHom.comp_apply, PathGroup.map_pathClass, PathGroup.mapOfEq_pathClass, Path.cast_rfl_rfl, Path.map_map]

/-- A single based homomorphism on the two-bar space supplies the conditional bar-45
transport and the late bar-12 transport, with the same marked core elements. -/
theorem twoHandleBars_transportStages {G : Type*} [Group G]
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1)
    (φ : PathGroup (TwoHandleBarsSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅)
      (twoHandleCoreMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ oBase) →* G) :
    let i := φ.comp (PathGroup.map (twoHandleCoreMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅) oBase)
    let p := i (pathClass oLoopP)
    let q := i (pathClass oLoopQ)
    let y := i (pathClass oLoopY)
    let B := i (pathClass oLoopB)
    let x := i (pathClass oLoopX5)
    (Commute B (p ^ 2) → ∃ τ : G, Commute τ x ∧ Commute τ (p * q * y)⁻¹ ∧ τ * p * τ⁻¹ = x ^ 2 * q ^ 2) ∧
      (p = q → Commute p y → Commute p B → Commute y B →
        ∃ τ : G, Commute τ (Pi1.slope p y B 2) ∧ τ * Pi1.slope p y B 4 * τ⁻¹ = (Pi1.slope p y B 5)⁻¹) := by
  let H := roundedProductBarPiece
  let c₁₂ := coreMap barTwelveSeamPair H₁₂ a₁₂ b₁₂
  let c₄₅ := coreMap barFortyFiveSeamPair H a₄₅ b₄₅
  let f₁₂ := coreMap (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂) H a₄₅ b₄₅
  let f₄₅ := barFortyFiveToTwoHandleBars H₁₂ H a₁₂ b₁₂ a₄₅ b₄₅
  let i := φ.comp (PathGroup.map (twoHandleCoreMap H₁₂ H a₁₂ b₁₂ a₄₅ b₄₅) oBase)
  let g := twoHandleCoreMap H₁₂ H a₁₂ b₁₂ a₄₅ b₄₅
  have eq₄₅ : f₄₅.comp c₄₅ = g := barFortyFiveToTwoHandleBars_comp_core _ _ _ _ _ _
  let φ₁ := φ.comp (PathGroup.mapOfEq f₁₂ (x := c₁₂ oBase) (y := g oBase) rfl)
  let φ₂ := φ.comp (PathGroup.mapOfEq f₄₅ (x := c₄₅ oBase) (congrArg (fun k ↦ DFunLike.coe k oBase) eq₄₅))
  have e₁₂ : φ₁.comp (PathGroup.map c₁₂ oBase) = i := PathGroup.restrict_core_comp_of_eq c₁₂ f₁₂ g rfl φ
  have e₄₅ : φ₂.comp (PathGroup.map c₄₅ oBase) = i := PathGroup.restrict_core_comp_of_eq c₄₅ f₄₅ g eq₄₅ φ
  have h₁ := barTwelve_globalTransport H₁₂ a₁₂ b₁₂ h₁₂ φ₁
  have h₂ := roundedBar_globalTransport a₄₅ b₄₅ h₄₅ φ₂
  dsimp only at h₁ h₂
  rw [e₁₂] at h₁
  rw [e₄₅] at h₂
  exact ⟨h₂, h₁⟩

end ExoticS4.KnotBar
