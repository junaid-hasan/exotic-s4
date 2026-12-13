module

import all ExoticS4.Paper.Manifold.SeamSevenCable
import all ExoticS4.Paper.Manifold.SeamSevenFilling

public import ExoticS4.Paper.Manifold.CableSquare
public import ExoticS4.Paper.Manifold.CableTaper

/-!
# Based cable transport through the tapered attachment

At fixed section coordinates, the matched C collar occurs inside the tapered
collar at a different radius. Sliding to it transports every section loop
with the same basing path (X l.619–623, 786–792).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

noncomputable section

private def matchedRawRadius (z : ℂ) (r : Band) : ℝ :=
  r.val * (1 + 400 * Complex.normSq z)

private theorem matchedRawRadius_mem (z : ℂ) (r : Band) :
    (z, matchedRawRadius z r) ∈ TaperedRadii := by
  change 1 / 2 + 200 * Complex.normSq z < r.val * (1 + 400 * Complex.normSq z) ∧ _
  constructor
  · have hs : 0 < 1 + 400 * Complex.normSq z := by linarith [Complex.normSq_nonneg z]
    nlinarith [mul_pos (sub_pos.mpr r.property.1) hs]
  · by_cases hz : z = 0
    · exact Or.inr (by simpa [matchedRawRadius, hz] using r.property.2)
    · exact Or.inl hz

private def matchedRadialData (p : Section × Band) : TaperedRadii :=
  ⟨(sectionOrbit p.1.val, matchedRawRadius (sectionOrbit p.1.val) p.2), matchedRawRadius_mem _ _⟩

private theorem continuous_matchedRadialData : Continuous matchedRadialData := by
  have hz := continuous_sectionOrbit.comp (continuous_subtypeVal.comp
    (continuous_fst : Continuous (Prod.fst : Section × Band → Section)))
  have hr := continuous_subtypeVal.comp
    (continuous_snd : Continuous (Prod.snd : Section × Band → Band))
  exact (hz.prodMk (hr.mul (continuous_const.add
    (continuous_const.mul (Complex.continuous_normSq.comp hz))))).subtype_mk _

private def matchedTaperParameter (p : Section × Band) : Band :=
  (taperRadiiHomeomorph.symm (matchedRadialData p)).2

private theorem taperedRightCollar_at_matched (p : Section × Band) :
    taperedRightCollar (p.1, matchedTaperParameter p) = rightCollar p := by
  let z := sectionOrbit p.1.val
  let s := 1 + 400 * Complex.normSq z
  have hs : 0 < s := by dsimp [s]; linarith [Complex.normSq_nonneg z]
  have hr : 0 ≤ p.2.val := le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) p.2.property.1)
  have he := congrArg (fun q : TaperedRadii ↦ q.val.2)
    (taperRadiiHomeomorph.apply_symm_apply (matchedRadialData p))
  change taperedRadius z (matchedTaperParameter p) = p.2.val * s at he
  let a := p.1.val.1
  let u := (p.1.val.2 : ℂ)
  let q : ℂ × ℂ := (a / (Real.sqrt p.2.val : ℂ), (p.2.val : ℂ) * u)
  have horb : seamSevenOrbitValue q = z := by
    change (a / (Real.sqrt p.2.val : ℂ)) ^ 2 * ((p.2.val : ℂ) * u) = a ^ 2 * u
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr]
    field_simp [Complex.ofReal_ne_zero.mpr (lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
      p.2.property.1).ne']
  change seamSevenWeightedChart.symm
    (a / (Real.sqrt (taperedRadius z (matchedTaperParameter p)) : ℂ),
      (taperedRadius z (matchedTaperParameter p) : ℂ) * u) =
    seamSevenWeightedChart.symm
      (q.1 / (Real.sqrt (1 + 400 * Complex.normSq (seamSevenOrbitValue q)) : ℂ),
        ((1 + 400 * Complex.normSq (seamSevenOrbitValue q) : ℝ) : ℂ) * q.2)
  rw [he, horb, Real.sqrt_mul hr]
  congr 1
  apply Prod.ext
  · simp [q, s, div_div]
  · simp [q, s, mul_left_comm, mul_assoc]

/-- In the filled core the tapered C attachment slides to the matched collar through
the same section coordinates, including on the exceptional axis. -/
def taperedRightCollarHomotopy :
    ContinuousMap.Homotopy
      ⟨taperedRightCollar, isOpenEmbedding_taperedRightCollar.continuous⟩
      ⟨rightCollar, isOpenEmbedding_rightCollar.continuous⟩ := by
  let radius (x : I × (Section × Band)) : Band :=
    ⟨AffineMap.lineMap x.2.2.val (matchedTaperParameter x.2).val x.1.val,
      (convex_Ioo (1 / 2 : ℝ) 2).lineMap_mem x.2.2.property (matchedTaperParameter x.2).property
        x.1.property⟩
  have hpar : Continuous matchedTaperParameter :=
    (taperRadiiHomeomorph.symm.continuous.comp continuous_matchedRadialData).snd
  have hrad : Continuous radius := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply, smul_eq_mul]
    fun_prop (disch := assumption)
  refine ⟨⟨fun x ↦ taperedRightCollar (x.2.1, radius x),
    isOpenEmbedding_taperedRightCollar.continuous.comp (continuous_snd.fst.prodMk hrad)⟩, ?_, ?_⟩
  · intro p
    have h : radius (0, p) = p.2 := Subtype.ext (by simp [radius])
    exact congrArg (fun r ↦ taperedRightCollar (p.1, r)) h
  · intro p
    have h : radius (1, p) = matchedTaperParameter p := Subtype.ext (by simp [radius])
    exact (congrArg (fun r ↦ taperedRightCollar (p.1, r)) h).trans (taperedRightCollar_at_matched p)

/-- Basing along the radial slide simultaneously compares every loop in the two
right sections. -/
theorem taperedRightCollar_conjPath (p : Section) (r : Band) (v : PathGroup Section p) :
    PathGroup.conjPath (taperedRightCollarHomotopy.evalAt (p, r))
      (PathGroup.map (rightCoreSlice matchedEndCollars r) p v) =
      PathGroup.map (rightCoreSlice taperedEndCollars r) p v := by
  obtain ⟨γ, rfl⟩ := pathClass_surjective p v
  rw [PathGroup.map_pathClass, PathGroup.map_pathClass]
  apply conjPath_eq_of_homotopic
  let H : C(I × I, OSpace) := ⟨fun st ↦ taperedRightCollarHomotopy (st.2, γ st.1, r),
    taperedRightCollarHomotopy.continuous.comp
      (continuous_snd.prodMk ((γ.continuous.comp continuous_fst).prodMk continuous_const))⟩
  exact homotopic_of_square H _ _ _ _
    (fun s ↦ (taperedRightCollarHomotopy.apply_zero (γ s, r)).symm)
    (fun t ↦ congrArg (fun a ↦ taperedRightCollarHomotopy (t, a, r)) γ.target.symm)
    (fun t ↦ congrArg (fun a ↦ taperedRightCollarHomotopy (t, a, r)) γ.source.symm)
    (fun s ↦ (taperedRightCollarHomotopy.apply_one (γ s, r)).symm)

/-- In every based image of the open tapered cable, crossing the actual cylinder
and following the radial slide gives the common cable conjugator of X l.786–792. -/
theorem taperedCable_globalTransport {G : Type*} [Group G]
    (φ : PathGroup TaperedSpace (coreMap taperedEndCollars oBase) →* G) :
    let i := φ.comp (PathGroup.map (coreMap taperedEndCollars) oBase)
    let p := i (pathClass oLoopP)
    let q := i (pathClass oLoopQ)
    let y := i (pathClass oLoopY)
    let b := i (pathClass oLoopB)
    ∃ g, ∃ p' ∈ Pi1.seamJ q y, ∃ j ∈ Pi1.seamJ q y,
      p = g * p' * g⁻¹ ∧ b = g * (j * (y * q ^ 2) * j⁻¹) * g⁻¹ := by
  let f := coreMap taperedEndCollars
  let slide : Path (rightCoreSlice taperedEndCollars matchedBNode.2 matchedBNode.1)
      (rightCoreSlice matchedEndCollars matchedBNode.2 matchedBNode.1) :=
    taperedRightCollarHomotopy.evalAt matchedBNode
  let across := coreAcross taperedEndCollars matchedBNode.1 matchedBNode.2
  apply cable_globalTransport_of_crossing f (across.trans (slide.map f.continuous)) _ φ
  intro v
  change PathGroup.conjPath (across.trans (slide.map f.continuous))
    (PathGroup.map (f.comp (rightCoreSlice matchedEndCollars matchedBNode.2)) matchedBNode.1 v) =
    PathGroup.map (f.comp (leftCoreSlice taperedEndCollars matchedBNode.2)) matchedBNode.1 v
  rw [PathGroup.conjPath_trans, PathGroup.map_comp, MonoidHom.comp_apply, ← PathGroup.map_conjPath]
  have h := taperedRightCollar_conjPath matchedBNode.1 matchedBNode.2 v
  change PathGroup.conjPath slide _ = _ at h
  rw [h]
  simpa only [PathGroup.map_comp, MonoidHom.comp_apply] using
    coreAcross_conjPath taperedEndCollars matchedBNode.1 matchedBNode.2 v

end

end ExoticS4.KnotBar.CableBar
