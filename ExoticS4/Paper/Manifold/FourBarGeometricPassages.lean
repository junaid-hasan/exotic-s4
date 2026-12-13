module

public import ExoticS4.Paper.Manifold.FourBarPolygonCrossings
public import ExoticS4.Lib.HomotopySphere.VanKampen.BasedSubdivision

/-!
# Reading polygon subpaths in the open images of the bars

A path carried by a bar and approaches carried by the original core lift
through their open inclusions. Their based class is thus the class of a
native crossing, with its sign determined by the two overlap components
(X l.844–855).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped unitInterval OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.FourBarAttachment

local notation "cl" => Path.Homotopic.Quotient.mk

private theorem lift_path {A W : Type} [TopologicalSpace A] [TopologicalSpace W]
    {f : A → W} (hf : IsEmbedding f) {a b : A} {x y : W}
    (γ : Path x y) (ha : f a = x) (hb : f b = y) (hγ : ∀ t, γ t ∈ range f) :
    ∃ δ : Path a b, ∀ t, f (δ t) = γ t := by
  choose g hg using hγ
  have hc : Continuous g := hf.isInducing.continuous_iff.mpr (by
    convert γ.continuous using 1
    exact funext hg)
  exact ⟨⟨⟨g, hc⟩, hf.injective ((hg 0).trans (γ.source.trans ha.symm)),
    hf.injective ((hg 1).trans (γ.target.trans hb.symm))⟩, hg⟩

namespace CoreBasedCover

variable {M N Y : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Y]
    {e : OpenPartialHomeomorph M N} {ι : C(OSpace, M)} (C : CoreBasedCover e ι)
    (f : C(OpenGlue e, Y))

/-- The selected common overlap, as seen from the native bar inside the final space. -/
def overlapImage (i : Fin 2) : Set Y :=
  range (fun u : C.overlaps.regions i ↦ f (OpenGlue.inr e (e u.val)))

private theorem overlap_eq (i : Fin 2) (u : C.overlaps.regions i) :
    (f.comp C.nextCore) (C.overlapInCore i u) = f (OpenGlue.inr e (e u.val)) := by
  have h : ι (C.overlapInCore i u) = u.val := DFunLike.congr_fun (C.core_comp_overlapInCore i) u
  change f (OpenGlue.inl e (ι (C.overlapInCore i u))) = _
  rw [h, OpenGlue.inl_eq_inr (C.overlaps.region_subset_source i u.property)]

/-- Both sides of the actual overlap belong to the image of the original core. -/
theorem overlapImage_subset_core (i : Fin 2) : C.overlapImage f i ⊆ range (f.comp C.nextCore) := by
  rintro _ ⟨u, rfl⟩
  exact ⟨_, C.overlap_eq f i u⟩

/-- A bar subpath and core approaches specified pointwise in the final space
lift to a native crossing with the same based class. -/
theorem exists_crossing_of_mem (hf : IsOpenEmbedding f) {i k : Fin 2} {x y : Y}
    (hx : x ∈ C.overlapImage f i) (hy : y ∈ C.overlapImage f k)
    (α : Path (f (C.nextCore oBase)) x) (γ : Path x y) (β : Path (f (C.nextCore oBase)) y)
    (hα : ∀ t, α t ∈ range (f.comp C.nextCore)) (hγ : ∀ t, γ t ∈ range (f ∘ OpenGlue.inr e))
    (hβ : ∀ t, β t ∈ range (f.comp C.nextCore)) :
    ∃ d : C.Crossing i k, mapLoops f (C.nextCore oBase) d.loop =
      toLoop (cl α ▷ cl γ ▷ (cl β).symm) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have hcore : IsOpenEmbedding (f.comp C.nextCore) :=
    hf.comp (OpenGlue.isOpenEmbedding_inl.comp C.coreOpen)
  obtain ⟨a, ha⟩ := lift_path hcore.isEmbedding α rfl (C.overlap_eq f i u) hα
  obtain ⟨b, hb⟩ := lift_path hcore.isEmbedding β rfl (C.overlap_eq f k v) hβ
  obtain ⟨g, hg⟩ := lift_path (hf.comp OpenGlue.isOpenEmbedding_inr).isEmbedding γ rfl rfl hγ
  refine ⟨⟨u, v, a, b, g⟩, ?_⟩
  rw [mapLoops_eq_pathGroupMap]
  change PathGroup.map f _ (pathClass _) = pathClass (α.trans (γ.trans β.symm))
  erw [PathGroup.map_pathClass]
  apply congrArg pathClass
  apply Path.ext
  funext t
  change f ((Path.trans _ (Path.trans _ _)) t) = _
  simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply]
  split_ifs <;> first | apply ha | apply hg | apply hb

end CoreBasedCover
open BarAttachment ProductBar

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)
    (p : CableBar.Section × CableBar.Band)
local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "C₁" => barTwelveBasedCover H₁₂ a₁₂ b₁₂
local notation "C₂" => barFortyFiveBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅
local notation "C₃" => cableBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅ p
local notation "C₄" => barZeroThreeBasedCover H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
local notation "f₃" => threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "A" => CableHandleAttachment.handlesMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ CableBar.taperedEndCollars
local notation "I₂" =>
  BarAttachment.coreMap (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
    roundedProductBarPiece a₄₅ b₄₅
local notation "f₂" => ContinuousMap.comp f₃ A
local notation "f₁" => ContinuousMap.comp f₂ I₂

/-- The selected attaching overlap of a bar in the final four-bar space. -/
def barOverlapImage (b : Pi1.Bar) (i : Fin 2) : Set Y :=
  match b with
  | .b03 => (C₄).overlapImage (ContinuousMap.id Y) i
  | .b12 => (C₁).overlapImage f₁ i
  | .b45 => (C₂).overlapImage f₂ i
  | .b67 => (C₃).overlapImage f₃ i

/-- The open image of the specified right piece in the successive four-bar gluing. -/
def barPassageImage (b : Pi1.Bar) : Set Y :=
  match b with
  | .b03 => range (finalBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
  | .b12 => range (barTwelveMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
  | .b45 => range (barFortyFiveMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
  | .b67 => range (cylinderMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)

local notation "overlap" => barOverlapImage H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
local notation "barImage" => barPassageImage H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "readPassage" => polygonPassageValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p

private theorem exists_barCrossing_of_mem (b : Pi1.Bar) {i k : Fin 2} {x y : Y}
    (hx : x ∈ overlap b i) (hy : y ∈ overlap b k)
    (α : Path (j oBase) x) (γ : Path x y) (β : Path (j oBase) y)
    (hα : ∀ t, α t ∈ range j) (hγ : ∀ t, γ t ∈ barImage b) (hβ : ∀ t, β t ∈ range j) :
    ∃ d : BarCrossing H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p b i k,
      barCrossingValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p b d = toLoop (cl α ▷ cl γ ▷ (cl β).symm) := by
  have h₃ : IsOpenEmbedding f₃ := OpenGlue.isOpenEmbedding_inl
  have h₂ : IsOpenEmbedding f₂ := h₃.comp OpenGlue.isOpenEmbedding_inl
  cases b with
  | b03 =>
    obtain ⟨d, hd⟩ := (C₄).exists_crossing_of_mem (ContinuousMap.id Y) IsOpenEmbedding.id
      hx hy α γ β hα hγ hβ
    have hid : mapLoops (ContinuousMap.id Y) ((C₄).nextCore oBase) = MonoidHom.id _ :=
      (mapLoops_eq_pathGroupMap _ _).trans (PathGroup.map_id _)
    exact ⟨d, (DFunLike.congr_fun hid d.loop).symm.trans hd⟩
  | b12 => exact (C₁).exists_crossing_of_mem f₁ (h₂.comp OpenGlue.isOpenEmbedding_inl) hx hy α γ β hα hγ hβ
  | b45 => exact (C₂).exists_crossing_of_mem f₂ h₂ hx hy α γ β hα hγ hβ
  | b67 => exact (C₃).exists_crossing_of_mem f₃ h₃ hx hy α γ β hα hγ hβ

variable (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)

include h₁₂ h₄₅ h₀₃ in
/-- A based directed segment in the actual bar image reads the Table 2
word as soon as the endpoints lie in its two indicated overlaps and the tails
lie in the original core. -/
theorem stripPassage_of_mem (m : Fin 11) (forward : Bool) {x y : Y}
    (hx : x ∈ overlap (stripBar m) (stripSides m forward).1)
    (hy : y ∈ overlap (stripBar m) (stripSides m forward).2)
    (α : Path (j oBase) x) (γ : Path x y) (β : Path (j oBase) y)
    (hα : ∀ t, α t ∈ range j) (hγ : ∀ t, γ t ∈ barImage (stripBar m))
    (hβ : ∀ t, β t ∈ range j) :
    toLoop (cl α ▷ cl γ ▷ (cl β).symm) = readPassage (.strip m forward) := by
  obtain ⟨d, hd⟩ := exists_barCrossing_of_mem _ _ _ _ _ _ _ _ p (stripBar m) hx hy α γ β hα hγ hβ
  exact hd.symm.trans (barCrossingValue_eq_strip h₁₂ h₄₅ h₀₃ m forward d)


/-- A path and its two basing tails inside an embedded vertex have
trivial based class whenever the vertex group maps trivially. -/
theorem coreConnector_reading_of_map_eq_one {T Z : Type} [TopologicalSpace T] [TopologicalSpace Z]
    (f : C(T,Z)) (hf : IsEmbedding f) (z : T) (hk : PathGroup.map f z = 1) {x y : Z}
    (α : Path (f z) x) (γ : Path x y) (β : Path (f z) y)
    (hα : ∀ t, α t ∈ range f) (hγ : ∀ t, γ t ∈ range f) (hβ : ∀ t, β t ∈ range f) :
    toLoop (cl α ▷ cl γ ▷ (cl β).symm) = 1 := by
  let δ := α.trans (γ.trans β.symm)
  have hh (t) : δ t ∈ range f := by
    simp only [δ, Path.trans_apply, Path.symm_apply, Function.comp_apply]
    split_ifs <;> first | apply hα | apply hγ | apply hβ
  obtain ⟨l, hl⟩ := lift_path hf δ rfl rfl hh
  have h : l.map f.continuous = δ := Path.ext (funext hl)
  change pathClass δ = 1
  rw [← h, ← PathGroup.map_pathClass, hk]
  rfl

include p h₁₂ h₄₅ h₀₃ in
/-- A connector with its two basing tails in the original core contributes the identity. -/
theorem coreConnector_reading {x y : Y}
    (α : Path (j oBase) x) (γ : Path x y) (β : Path (j oBase) y)
    (hα : ∀ t, α t ∈ range j) (hγ : ∀ t, γ t ∈ range j) (hβ : ∀ t, β t ∈ range j) :
    toLoop (cl α ▷ cl γ ▷ (cl β).symm) = 1 := by
  exact coreConnector_reading_of_map_eq_one j (OpenGlue.isOpenEmbedding_inl.comp (C₄).coreOpen).isEmbedding
    oBase (map_core_eq_one _ _ _ _ _ _ _ _ h₁₂ h₄₅ h₀₃) α γ β hα hγ hβ

/-- Pointwise placement of a polygon segment in the marked four-bar space.
A strip lies in the open image of its bar and joins its indicated overlaps.
A midpoint change takes place in the original core. -/
def PassagePlacement {x y : Y} (γ : Path x y) : PolygonPassage → Prop
  | .strip m forward => x ∈ overlap (stripBar m) (stripSides m forward).1 ∧
      y ∈ overlap (stripBar m) (stripSides m forward).2 ∧ ∀ t, γ t ∈ barImage (stripBar m)
  | .midpoint _ => ∀ t, γ t ∈ range j

private theorem barOverlapImage_subset_core (b : Pi1.Bar) (i : Fin 2) : overlap b i ⊆ range j := by
  cases b with
  | b03 => exact (C₄).overlapImage_subset_core (ContinuousMap.id Y) i
  | b12 => exact (C₁).overlapImage_subset_core f₁ i
  | b45 => exact (C₂).overlapImage_subset_core f₂ i
  | b67 => exact (C₃).overlapImage_subset_core f₃ i

/-- All segment endpoints admit basing tails in the original core. -/
theorem PassagePlacement.mem_core_ends {x y : Y} {γ : Path x y} {passage : PolygonPassage}
    (hp : PassagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p γ passage) :
    x ∈ range j ∧ y ∈ range j := by
  cases passage with
  | strip m forward =>
    exact ⟨barOverlapImage_subset_core _ _ _ _ _ _ _ _ p _ _ hp.1,
      barOverlapImage_subset_core _ _ _ _ _ _ _ _ p _ _ hp.2.1⟩
  | midpoint i =>
    exact ⟨by simpa only [Path.source] using hp 0, by simpa only [Path.target] using hp 1⟩

include h₁₂ h₄₅ h₀₃ in
/-- The based class of a native strip or midpoint arc, with any core tails. -/
theorem PassagePlacement.read {x y : Y} {γ : Path x y} {passage : PolygonPassage}
    (hp : PassagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p γ passage)
    (α : Path (j oBase) x) (β : Path (j oBase) y)
    (hα : ∀ t, α t ∈ range j) (hβ : ∀ t, β t ∈ range j) :
    toLoop (cl α ▷ cl γ ▷ (cl β).symm) = readPassage passage := by
  cases passage with
  | strip m forward =>
    exact stripPassage_of_mem _ _ _ _ _ _ _ _ p h₁₂ h₄₅ h₀₃ m forward
      hp.1 hp.2.1 _ _ _ hα hp.2.2 hβ
  | midpoint i =>
    change _ = FreeGroup.lift _ 1
    rw [map_one]
    exact coreConnector_reading _ _ _ _ _ _ _ _ p h₁₂ h₄₅ h₀₃ _ _ _ hα hp hβ

include h₁₂ h₄₅ h₀₃ in
/-- The subpath reading required by a meridian subdivision follows from the
placement of its image and endpoints and from basing tails in the core. -/
theorem basedSubpath_eq_polygonPassage {x y : Y} (γ : Path x y) {n : ℕ}
    (time : Fin (n + 1) → I) (tail : ∀ q, Path (j oBase) (γ (time q))) (k : Fin n)
    (passage : PolygonPassage)
    (hp : PassagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
      (γ.subpath (time k.castSucc) (time k.succ)) passage)
    (hα : ∀ t, tail k.castSucc t ∈ range j) (hβ : ∀ t, tail k.succ t ∈ range j) :
    basedSubpath γ time tail k = readPassage passage := by
  exact PassagePlacement.read _ _ _ _ _ _ _ _ p h₁₂ h₄₅ h₀₃ hp _ _ hα hβ

include h₁₂ h₄₅ h₀₃ in
/-- Following a placed path by a core connector preserves its based reading.
The terminal point of the connector is free to lie in the next bar. -/
theorem PassagePlacement.read_trans_core {x y z : Y} {γ : Path x y} {passage : PolygonPassage}
    (hp : PassagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p γ passage)
    (η : Path y z) (hc : ∀ t, η t ∈ range j)
    (α : Path (j oBase) x) (β : Path (j oBase) z)
    (hα : ∀ t, α t ∈ range j) (hβ : ∀ t, β t ∈ range j) :
    toLoop (cl α ▷ cl (γ.trans η) ▷ (cl β).symm) = readPassage passage := by
  obtain ⟨m, hm⟩ := (PassagePlacement.mem_core_ends _ _ _ _ _ _ _ _ p hp).2
  let middle := ((PathConnectedSpace.somePath oBase m).map (j).continuous).cast rfl hm.symm
  have he : toLoop (cl α ▷ cl γ ▷ (cl middle).symm) *
      toLoop (cl middle ▷ cl η ▷ (cl β).symm) = toLoop (cl α ▷ cl (γ.trans η) ▷ (cl β).symm) := by
    apply toPathClass_injective _
    simp only [toPathClass_mul, toPathClass_toLoop, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc, left_cancelled]
  have hmid (t : I) : middle t ∈ range j := ⟨_, rfl⟩
  rw [← he, PassagePlacement.read _ _ _ _ _ _ _ _ p h₁₂ h₄₅ h₀₃ hp _ _ hα hmid,
    coreConnector_reading _ _ _ _ _ _ _ _ p h₁₂ h₄₅ h₀₃ middle η _ hmid hc hβ, mul_one]

include h₁₂ h₄₅ h₀₃ in
/-- A placed subarc followed by a core subarc still reads the placed
passage. Its final endpoint may lie in a different bar's overlap. -/
theorem basedSubpath_eq_polygonPassage_of_core_connector {x y : Y} (γ : Path x y) {n : ℕ}
    (time : Fin (n + 1) → I) (tail : ∀ q, Path (j oBase) (γ (time q))) (k : Fin n)
    (cut : I) (passage : PolygonPassage)
    (hp : PassagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
      (γ.subpath (time k.castSucc) cut) passage)
    (hc : ∀ t, γ.subpath cut (time k.succ) t ∈ range j)
    (hα : ∀ t, tail k.castSucc t ∈ range j)
    (hβ : ∀ t, tail k.succ t ∈ range j) :
    basedSubpath γ time tail k = readPassage passage := by
  have hr := PassagePlacement.read_trans_core _ _ _ _ _ _ _ _ p h₁₂ h₄₅ h₀₃ hp
    (γ.subpath cut (time k.succ)) hc _ _ hα hβ
  simpa only [basedSubpath, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.mk_subpath_trans_mk_subpath] using hr

end ExoticS4.KnotBar.FourBarAttachment
