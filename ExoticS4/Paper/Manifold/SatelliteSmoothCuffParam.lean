import ExoticS4.Paper.Manifold.SatelliteSmoothEmbeddedCuff
import TauCeti.Geometry.Manifold.Immersion.ModelChange
import TauCeti.Geometry.Manifold.Orientation.Cover.Character
import TauCeti.Geometry.Manifold.Orientation.OneDimensional
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic
import TauCeti.Topology.Circle.Lift

/-!
# A smooth based parametrization of the external satellite cuff

The smooth circle parametrization fixes the marked corner and has the based
homotopy class of the original perimeter. The choice of orientation is detected
by the degree of the resulting self-homeomorphism of the parameter circle.
This concerns the external circle of Paper X, §2.4, lines 864–883, with
the inverse-longitude convention of lines 876–883.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding
open BarAtlas DrilledTube

private theorem circle_orientable {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℝ X] [IsManifold 𝓘(ℝ) ∞ X] [ConnectedSpace X] (c : X ≃ₜ Circle) (x : X) :
    Nonempty (TauCeti.Manifold.Orientation 𝓘(ℝ) X (Fin 1)) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℝ X
  let e := c.trans (AddCircle.diffeomorphCircle (1:ℝ) ∞).symm.toHomeomorph
  let o := (AddCircle.orientation (1:ℝ)).toHomologicalOrientation (n := 0) (by simp)
  have hc := (o.comap e.isOpenEmbedding).orientationCharacter_eq_one (by simp) x
  rw [TauCeti.Manifold.OrientationCover.orientationCharacter_eq_orientationCharacter_tangentSpace (by simp : Module.finrank ℝ ℝ = 1) x] at hc
  have ht := (VectorBundleOrientation.nonempty_iff_orientationCharacter_eq_one
    (F := ℝ) (E := (TangentSpace 𝓘(ℝ) : X → Type)) (Fintype.card_fin _) x).mpr hc
  obtain ⟨O⟩ := ht
  let o' := TauCeti.Manifold.Orientation.ofVectorBundleOrientation
    (Module.finBasis ℝ ℝ).orientation (Fintype.card_fin _) O
  exact ⟨Eq.mp (congrArg (fun d : ℕ ↦ TauCeti.Manifold.Orientation 𝓘(ℝ) X (Fin d))
    (Module.finrank_self ℝ)) o'⟩

private def reflection : Circle ≃ₘ⟮𝓡 1,𝓡 1⟯ Circle where
  toEquiv := (Homeomorph.inv Circle).toEquiv
  contMDiff_toFun := contMDiff_inv (𝓡 1) ∞
  contMDiff_invFun := contMDiff_inv (𝓡 1) ∞

private theorem degree_one_relative {f : C(Circle,Circle)} (h1 : f 1 = 1)
    (hd : f.circleDegree = 1) : f.HomotopicRel (ContinuousMap.id Circle) {1} := by
  obtain ⟨H⟩ := (ContinuousMap.homotopic_iff_joined.mpr (Circle.joined_iff_circleDegree_eq.mpr
    (hd.trans ContinuousMap.circleDegree_id.symm)))
  refine ⟨{ toFun := fun q ↦ (H (q.1,1))⁻¹ * H q
            continuous_toFun := (H.continuous.comp (continuous_fst.prodMk continuous_const)).inv.mul H.continuous
            map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro z
    simp [h1]
  · intro z
    simp
  · intro t z hz
    obtain rfl : z = 1 := hz
    simp [h1]

private theorem marked_circle_param {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℝ X] [IsManifold 𝓘(ℝ) ∞ X] [CompactSpace X] [ConnectedSpace X] (m : Circle ≃ₜ X) :
    ∃ d : Circle ≃ₘ⟮𝓡 1,𝓘(ℝ)⟯ X, d 1 = m 1 ∧ d.toHomeomorph.toContinuousMap.HomotopicRel m.toContinuousMap {1} := by
  obtain ⟨o⟩ := circle_orientable m.symm (m 1)
  obtain ⟨d,h1,-⟩ := exists_diffeomorph_circle_apply_one_eq_and_isOrientationPreservingAt o (m 1)
  let f := d.toHomeomorph.trans m.symm
  have finish (g : Circle ≃ₘ⟮𝓡 1,𝓘(ℝ)⟯ X) (h : g 1 = m 1)
      (hd : (g.toHomeomorph.trans m.symm).toContinuousMap.circleDegree = 1) :
      g.toHomeomorph.toContinuousMap.HomotopicRel m.toContinuousMap {1} := by
    let j := g.toHomeomorph.trans m.symm
    have hj : j 1 = 1 := by change m.symm (g 1) = 1; rw [h,m.symm_apply_apply]
    obtain ⟨H⟩ := degree_one_relative hj hd
    have e₀ : m.toContinuousMap.comp j.toContinuousMap = g.toHomeomorph.toContinuousMap :=
      ContinuousMap.ext fun z ↦ m.apply_symm_apply _
    exact ⟨(H.compContinuousMap m.toContinuousMap).cast e₀ (ContinuousMap.comp_id _)⟩
  rcases f.circleDegree_eq_one_or_eq_neg_one with h | h
  · exact ⟨d,h1,finish d h1 h⟩
  let g := reflection.trans d
  have hbase : g 1 = m 1 := by change d ((1:Circle)⁻¹) = _; rw [inv_one,h1]
  refine ⟨g,hbase,finish g hbase ?_⟩
  change (f.toContinuousMap.comp (Homeomorph.inv Circle).toContinuousMap).circleDegree = 1
  simp [ContinuousMap.circleDegree_comp,h,ContinuousMap.circleDegree_inv]

/-- The compact bar atlas in the successor dimension of the intrinsic boundary. -/
local instance paramBarCharts (p : ℕ) (hp : Odd p) : ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) :=
  barChartedSpace p hp
local instance paramBarManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) :=
  barIsManifold p hp
local instance paramBoundaryManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- Given an odd `p` and a winding `n`, the external cuff of Paper X, §2.4,
lines 864–883 has a smooth based parametrization homotopic inside the cuff
to its original parametrization. -/
theorem exists_smoothParam_roundedCuffRel (p : ℕ) (hp : Odd p) (n : ℤ) :
    ∃ d : Circle ≃ₜ smoothCuffSet p hp n,
      IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
        ((ContinuousMap.subtypeVal _).comp d.toContinuousMap) ∧
      d 1 = roundedCuffHomeomorph p hp n 1 ∧
      d.toContinuousMap.HomotopicRel (roundedCuffHomeomorph p hp n).toContinuousMap {1} := by
  obtain ⟨C, hX, hi⟩ := exists_isSmoothEmbedding_roundedCuff p hp n
  let := C
  let := hX
  let m := roundedCuffHomeomorph p hp n
  let : CompactSpace (smoothCuffSet p hp n) :=
    Function.Surjective.compactSpace m.continuous m.surjective
  let : ConnectedSpace (smoothCuffSet p hp n) := m.surjective.connectedSpace m.continuous
  obtain ⟨d, hbase, ⟨H⟩⟩ := marked_circle_param m
  refine ⟨d.toHomeomorph, ?_, hbase, ⟨H⟩⟩
  have A : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine ⟨isImmersion_iff_forall_isImmersionAt.mpr (fun z ↦ ?_),
    hi.isEmbedding.comp d.toHomeomorph.isEmbedding⟩
  exact isImmersionAt_comp_diffeomorph_of_image_range_eq A (by simp [A.surjective.range_eq]) d le_rfl
    (hi.isImmersion.isImmersionAt (d z))

/-- The marked external perimeter has a smoothly embedded circle representative on the
intrinsic boundary, with the same image and the same homotopy class relative to its basepoint. -/
theorem exists_smoothParam_roundedCuff (p : ℕ) (hp : Odd p) (n : ℤ) :
    ∃ f : C(Circle,(𝓡∂ 3).boundary (Bar p hp)),
      IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = smoothCuffSet p hp n ∧
      f 1 = (roundedCuffHomeomorph p hp n 1).val ∧
      f.HomotopicRel ((ContinuousMap.subtypeVal _).comp (roundedCuffHomeomorph p hp n).toContinuousMap) {1} := by
  obtain ⟨d, hs, hb, ⟨H⟩⟩ := exists_smoothParam_roundedCuffRel p hp n
  let i := ContinuousMap.subtypeVal (smoothCuffSet p hp n)
  refine ⟨i.comp d.toContinuousMap, hs, ?_, congrArg Subtype.val hb, ⟨H.compContinuousMap i⟩⟩
  change range (Subtype.val ∘ (d : Circle → smoothCuffSet p hp n)) = _
  rw [d.surjective.range_comp, Subtype.range_coe]

open SeparatingSlit OneHoleContour
open scoped commutatorElement

/-- A smooth parametrization of the external circle of Paper X, §2.4,
lines 864–883, together with its basepoint, homotopy class inside the cuff,
and the inverse-longitude commutator of lines 876–883. -/
structure PreferredSmoothCuff (p : ℕ) (hp : Odd p) where
  /-- Homeomorphism onto the embedded cuff; `homotopic` fixes its orientation
  relative to the chosen perimeter in Paper X, §2.4, lines 876–883. -/
  param : Circle ≃ₜ smoothCuffSet p hp longitudeWinding
  smooth : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
    ((ContinuousMap.subtypeVal _).comp param.toContinuousMap)
  base : param 1 = roundedCuffHomeomorph p hp longitudeWinding 1
  homotopic : param.toContinuousMap.HomotopicRel
    (roundedCuffHomeomorph p hp longitudeWinding).toContinuousMap {1}
  /-- The boundary loop induced by the marked circle parametrization,
  as in Paper X, §2.4, lines 873–883. -/
  loop : Path (endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut))
    (endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut))
  loop_apply : ∀ t, (loop t).val = physicalBar p hp (param (unitToCircle t)).val.val
  commutator : PathGroup.map (ContinuousMap.subtypeVal _) _
    (PathGroup.conjPath (perimeterAccess p hp) (pathClass loop)) =
      ⁅endWord p hp 0 innerMeridianOne,
        (pathClass (peripheralLoop p hp (closingLoop longitudeWinding)))⁻¹⁆

/-- Given a preferred smooth cuff, include its parametrization into the
intrinsic boundary of the bar (Paper X, §2.4, lines 864–883). -/
def PreferredSmoothCuff.toContinuousMap {p : ℕ} {hp : Odd p} (D : PreferredSmoothCuff p hp) :
    C(Circle, (𝓡∂ 3).boundary (Bar p hp)) :=
  (ContinuousMap.subtypeVal _).comp D.param.toContinuousMap

/-- Given a preferred smooth cuff, its parametrization covers the intrinsic
rounded cuff (Paper X, §2.4, lines 873–883). -/
theorem PreferredSmoothCuff.range_toContinuousMap {p : ℕ} {hp : Odd p}
    (D : PreferredSmoothCuff p hp) :
    range D.toContinuousMap = smoothCuffSet p hp longitudeWinding := by
  change range (Subtype.val ∘ (D.param : Circle → smoothCuffSet p hp longitudeWinding)) = _
  rw [D.param.surjective.range_comp, Subtype.range_coe]

/-- Given a preferred smooth cuff, its parametrization in the ambient boundary
has the original basepoint and is homotopic relative to that point to the
rounded perimeter (Paper X, §2.4, lines 873–883). -/
theorem PreferredSmoothCuff.based_homotopicRel {p : ℕ} {hp : Odd p}
    (D : PreferredSmoothCuff p hp) :
    D.toContinuousMap 1 = (roundedCuffHomeomorph p hp longitudeWinding 1).val ∧
      D.toContinuousMap.HomotopicRel
        ((ContinuousMap.subtypeVal _).comp
          (roundedCuffHomeomorph p hp longitudeWinding).toContinuousMap) {1} := by
  exact ⟨congrArg Subtype.val D.base,
    D.homotopic.comp_continuousMap (ContinuousMap.subtypeVal _)⟩

private theorem nonempty_preferredSmoothCuff (p : ℕ) (hp : Odd p) :
    Nonempty (PreferredSmoothCuff p hp) := by
  obtain ⟨d, hs, hbase, ⟨H⟩⟩ := exists_smoothParam_roundedCuffRel p hp longitudeWinding
  let i := ContinuousMap.subtypeVal (smoothCuffSet p hp longitudeWinding)
  let f := i.comp d.toContinuousMap
  have hfbase : f 1 = (roundedCuffHomeomorph p hp longitudeWinding 1).val :=
    congrArg Subtype.val hbase
  let H' := H.compContinuousMap i
  let m := roundedCuffHomeomorph p hp longitudeWinding
  let g := (physicalBoundary p hp).toContinuousMap
  let c := roundedPerimeter p hp longitudeWinding 1
  have he (t : I) : g (m (unitToCircle t)).val = c t := Subtype.ext <|
    (roundedCuffHomeomorph_physical p hp longitudeWinding _).trans
      (roundedCuff_unitToCircle p hp longitudeWinding 1 t)
  have he₀ : g (f 1) = c 0 := by simpa only [unitToCircle_zero,hfbase] using he 0
  let q : Path _ _ :=
    { toFun := fun t ↦ g (f (unitToCircle t))
      continuous_toFun := g.continuous.comp (f.continuous.comp unitToCircle.continuous)
      source' := (congrArg (fun z ↦ g (f z)) unitToCircle_zero).trans (he₀.trans c.source)
      target' := (congrArg (fun z ↦ g (f z)) unitToCircle_one).trans (he₀.trans c.source) }
  have hqc : q.Homotopic c := by
    refine ⟨{ toFun := fun y ↦ g (H' (y.1,unitToCircle y.2))
              continuous_toFun := g.continuous.comp (H'.continuous.comp (continuous_fst.prodMk
                (unitToCircle.continuous.comp continuous_snd)))
              map_zero_left := fun t ↦ congrArg g (H'.apply_zero _)
              map_one_left := fun t ↦ (congrArg g (H'.apply_one _)).trans (he t)
              prop' := ?_ }⟩
    rintro u t (rfl | rfl) <;> apply congrArg g
    · exact H'.prop u _ (Set.mem_singleton_iff.mpr unitToCircle_zero)
    · exact H'.prop u _ (Set.mem_singleton_iff.mpr unitToCircle_one)
  exact ⟨⟨d, hs, hbase, ⟨H⟩, q, fun _ ↦ rfl, by
    rw [pathClass_eq hqc]
    exact roundedPerimeter_preferred_commutator p hp⟩⟩

/-- Given an odd `p`, select a smooth cuff with its based homotopy class and
peripheral commutator (Paper X, §2.4, lines 864–883). -/
def preferredSmoothCuff (p : ℕ) (hp : Odd p) : PreferredSmoothCuff p hp :=
  Classical.choice (nonempty_preferredSmoothCuff p hp)

/-- At the preferred longitude winding, the smooth representative traverses a physical
boundary loop whose based image in the drilled satellite is the marked commutator. -/
theorem exists_smoothParam_preferred_commutator (p : ℕ) (hp : Odd p) :
    ∃ (f : C(Circle,(𝓡∂ 3).boundary (Bar p hp)))
      (q : Path (endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut))
                (endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut))),
      IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = smoothCuffSet p hp longitudeWinding ∧
      (∀ t, (q t).val = physicalBar p hp (f (unitToCircle t)).val) ∧
      PathGroup.map (ContinuousMap.subtypeVal _) _
        (PathGroup.conjPath (perimeterAccess p hp) (pathClass q)) =
        ⁅endWord p hp 0 innerMeridianOne,
          (pathClass (peripheralLoop p hp (closingLoop longitudeWinding)))⁻¹⁆ := by
  let D := preferredSmoothCuff p hp
  exact ⟨D.toContinuousMap, D.loop, D.smooth, D.range_toContinuousMap, D.loop_apply, D.commutator⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding
