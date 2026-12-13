module

public import ExoticS4.Paper.Manifold.BarZeroThreeGlobalTransport
public import ExoticS4.Paper.Manifold.CableHandleAttachment

/-!
# Core collapse after four successive bar attachments

The normalized bar-03 pair lies in the open copy of O inside the attachment
with bars 12 and 45 and the tapered cable. The single bar-03 attachment maps
into this four-bar space over the same marked core. Restricting one based
homomorphism along these two routes supplies all stages of the core collapse
(X l.761–839).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology

namespace ExoticS4.KnotBar.BarAttachment

open BarPantsCollar

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  (S : SeamPair M) (T : SeamPair N) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
  (f : C(M,N)) (hf : ∀ p, f (S.chart p) = T.chart p)

include hf

private theorem mapAlong_agrees (x : M) (hx : x ∈ (attachment S H a b).source) :
    barMap T H a b (attachment S H a b x) = coreMap T H a b (f x) := by
  obtain ⟨p,rfl⟩ : x ∈ range S.chart := by
    rwa [← SeamPair.target_eq_range,← attachment_source S H a b]
  rw [attachment_chart,hf]
  exact ((core_eq_bar_iff T H a b _ _).mpr ⟨p,rfl,rfl⟩).symm

/-- Map a bar attachment along a compatible map of the two receiving
seam charts, by the given map on the core and the identity on the bar. -/
def mapAlong : C(Space S H a b, Space T H a b) :=
  let c := (coreMap T H a b).comp f
  let g := barMap T H a b
  let h := mapAlong_agrees S T H a b f hf
  ⟨OpenGlue.lift c g h, OpenGlue.continuous_lift h c.continuous g.continuous⟩

@[simp] theorem mapAlong_comp_core :
    (mapAlong S T H a b f hf).comp (coreMap S H a b) = (coreMap T H a b).comp f :=
  ContinuousMap.ext fun x ↦ OpenGlue.lift_inl _ _ (mapAlong_agrees S T H a b f hf) x

@[simp] theorem mapAlong_comp_bar :
    (mapAlong S T H a b f hf).comp (barMap S H a b) = barMap T H a b :=
  ContinuousMap.ext fun y ↦ OpenGlue.lift_inr _ _ (mapAlong_agrees S T H a b f hf) y

end ExoticS4.KnotBar.BarAttachment

namespace ExoticS4.KnotBar.FourBarAttachment

open BarAttachment ProductBar

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

local notation "X" => CableHandleAttachment.Space H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ CableBar.taperedEndCollars
local notation "ι" => CableHandleAttachment.coreMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ CableBar.taperedEndCollars

private theorem core_open : IsOpenEmbedding ι :=
  OpenGlue.isOpenEmbedding_inl.comp <|
    (BarAttachment.isOpenEmbedding_core _ roundedProductBarPiece a₄₅ b₄₅).comp
      (BarAttachment.isOpenEmbedding_core _ H₁₂ a₁₂ b₁₂)

/-- The marked bar-03 seam pair in the open copy of the core inside the
three-bar space. -/
def seamPair : SeamPair X where
  chart := barZeroThreeMarkedSeamPair.chart.trans ((core_open H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).toOpenPartialHomeomorph ι)
  source := by
    rw [OpenPartialHomeomorph.trans_source, barZeroThreeMarkedSeamPair.source]
    exact eq_univ_of_forall fun _ ↦ ⟨trivial, trivial⟩

/-- The result of gluing bar 03 after bars 12 and 45 and the tapered cable. -/
abbrev Space := BarAttachment.Space (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃

local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- The inclusion of the tapered three-bar space into the four-bar space. -/
def threeBarMap : C(X, Y) := BarAttachment.coreMap _ H₀₃ a₀₃ b₀₃

/-- The original core inclusion through all four attachments. -/
def coreMap : C(OSpace, Y) := (threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).comp ι

local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "S" => seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅
local notation "e" => attachment barZeroThreeMarkedSeamPair H₀₃ a₀₃ b₀₃

/-- The single bar-03 attachment maps into the four-bar space by the common
core inclusion and the new bar inclusion. -/
def barZeroThreeMap : C(BarAttachment.Space barZeroThreeMarkedSeamPair H₀₃ a₀₃ b₀₃, Y) :=
  mapAlong barZeroThreeMarkedSeamPair S H₀₃ a₀₃ b₀₃ ι (fun _ ↦ rfl)

/-- The two core markings agree in the four-bar attachment. -/
@[simp] theorem barZeroThreeMap_comp_core :
    (barZeroThreeMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).comp
      (BarAttachment.coreMap barZeroThreeMarkedSeamPair H₀₃ a₀₃ b₀₃) = j :=
  mapAlong_comp_core _ _ _ _ _ _ _

/-- On the bar itself the comparison is the actual fourth bar inclusion. -/
@[simp] theorem barZeroThreeMap_comp_bar :
    (barZeroThreeMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).comp
      (barMap barZeroThreeMarkedSeamPair H₀₃ a₀₃ b₀₃) = barMap S H₀₃ a₀₃ b₀₃ :=
  mapAlong_comp_bar _ _ _ _ _ _ _

/-- The core collapse uses the three-bar stage and the single bar-03
comparison through their common core. Only the second seam chart enters
the bar-03 transport, so the first seam may be relabeled. -/
theorem core_trivial_of_last_marking {Z : Type} [TopologicalSpace Z] {G : Type*} [Group G]
    (Q : SeamPair OSpace) (hQ : seamInCore Q 1 = seamInCore barZeroThreeMarkedSeamPair 1)
    (F : C(X,Z)) (f : C(BarAttachment.Space Q H₀₃ a₀₃ b₀₃,Z))
    (he : f.comp (BarAttachment.coreMap Q H₀₃ a₀₃ b₀₃) = F.comp ι)
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)
    (φ : PathGroup Z ((F.comp ι) oBase) →* G) :
    ∀ z, φ (PathGroup.map (F.comp ι) oBase z) = 1 := by
  let cS := BarAttachment.coreMap Q H₀₃ a₀₃ b₀₃
  let φ₃ := φ.comp (PathGroup.mapOfEq F (x := ι oBase) (y := (F.comp ι) oBase) rfl)
  let φ₀₃ := φ.comp (PathGroup.mapOfEq f (x := cS oBase) (congrArg (fun k ↦ DFunLike.coe k oBase) he))
  have eq₃ : φ₃.comp (PathGroup.map ι oBase) = φ.comp (PathGroup.map (F.comp ι) oBase) :=
    PathGroup.restrict_core_comp_of_eq ι F (F.comp ι) rfl φ
  have eq₀₃ : φ₀₃.comp (PathGroup.map cS oBase) = φ.comp (PathGroup.map (F.comp ι) oBase) :=
    PathGroup.restrict_core_comp_of_eq cS f (F.comp ι) he φ
  have ht := barZeroThree_globalTransport_of_right Q hQ H₀₃ a₀₃ b₀₃ h₀₃ φ₀₃
  have hc := CableHandleAttachment.taperedCore_trivial_of_bar03_stage H₁₂ a₁₂ b₁₂ a₄₅ b₄₅ h₁₂ h₄₅ φ₃
  dsimp only [CableHandleAttachment.coreRead] at hc
  dsimp only at ht
  rw [eq₃] at hc
  rw [eq₀₃] at ht
  exact hc ht

/-- Every based homomorphism on the four-bar model kills the image of the
original core. The bar-03 shear sum is measured in raw section coordinates
(X l.816–839). -/
theorem core_trivial {G : Type*} [Group G]
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)
    (φ : PathGroup Y (j oBase) →* G) :
    ∀ z, φ (PathGroup.map j oBase z) = 1 :=
  core_trivial_of_last_marking H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ barZeroThreeMarkedSeamPair rfl
    (threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) (barZeroThreeMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
    (barZeroThreeMap_comp_core _ _ _ _ _ _ _ _) h₁₂ h₄₅ h₀₃ φ

/-- In particular, the core inclusion induces the trivial homomorphism on
fundamental groups. -/
theorem map_core_eq_one
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0) :
    PathGroup.map j oBase = 1 := by
  apply MonoidHom.ext
  intro z
  exact core_trivial H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃ (MonoidHom.id _) z

end ExoticS4.KnotBar.FourBarAttachment
