module

public import ExoticS4.Paper.Manifold.AEndMiddleLeg
public import ExoticS4.Paper.Manifold.AEndOuterLeg
public import ExoticS4.Paper.Manifold.BarTwelveGlobalTransport
public import ExoticS4.Paper.Manifold.BarZeroThreeMarking
public import ExoticS4.Paper.Manifold.SeamThreeFiber

/-!
# The late bar-03 transport

The normalized seam-three self cuffs read the raw middle leg and the exterior
leg. The marked row-8 section adds one positive fiber turn to the first of
these loops (X l.525–535, 592–593, 800–839).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval IsMulCommutative

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment

private theorem pantsImage_same_class (J : C(BundleBasePants, OSpace)) {x y : BundleBasePants}
    (γ : Path x x) (δ : Path y y) (α : Path oBase (J x)) (β : Path oBase (J y))
    (hB : Circle.degree (γ.map (basePuncturePhase 0 (.inl rfl)).continuous) =
      Circle.degree (δ.map (basePuncturePhase 0 (.inl rfl)).continuous))
    (hC : Circle.degree (γ.map (basePuncturePhase 1 (.inr rfl)).continuous) =
      Circle.degree (δ.map (basePuncturePhase 1 (.inr rfl)).continuous)) :
    oLoopClass (basedLoop α (γ.map J.continuous)) = oLoopClass (basedLoop β (δ.map J.continuous)) := by
  let : PathConnectedSpace BundleBasePants := pantsPathConnected
  let connect (e : BundleBasePants) := PathConnectedSpace.somePath projectedBasepoint e
  let c := α.trans ((connect x).symm.map J.continuous)
  let φ := (basedHurewicz c).comp (FundamentalGroup.map J projectedBasepoint)
  let g := basedLoop (connect x) γ
  let d := basedLoop (connect y) δ
  have move {e : BundleBasePants} (η : Path e e) (b : Path oBase (J e)) :
      (φ (FundamentalGroup.fromPath (.mk (basedLoop (connect e) η)))).toAdd =
        oLoopClass (basedLoop b (η.map J.continuous)) := by
    change (basedHurewicz c (FundamentalGroup.map J projectedBasepoint
      (FundamentalGroup.fromPath (.mk (basedLoop (connect e) η))))).toAdd = _
    rw [TauCeti.FundamentalGroup.map_fromPath, basedHurewicz_apply, path_map_basedLoop]
    exact (congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq
      (basedLoop_nested_exterior c ((connect e).map J.continuous) _))).trans
      (oLoopClass_based_independent _ b _)
  have he : φ (FundamentalGroup.fromPath (.mk g)) = φ (FundamentalGroup.fromPath (.mk d)) := by
    rw [baseLoop_abelian_reading φ g, baseLoop_abelian_reading φ d]
    dsimp only [g, d]
    simp only [degree_basedLoop_map]
    rw [hB, hC]
  exact (move γ α).symm.trans ((congrArg Multiplicative.toAdd he).trans (move δ β))

private theorem pantsLeg_windings (r : Fin 3) :
    Circle.degree ((BarPantsCollar.legLoop r).map (basePuncturePhase 0 (.inl rfl)).continuous) =
      (![1, 0, -1] : Fin 3 → ℤ) r ∧
    Circle.degree ((BarPantsCollar.legLoop r).map (basePuncturePhase 1 (.inr rfl)).continuous) =
      (![0, 1, -1] : Fin 3 → ℤ) r := by
  constructor
  · refine (Circle.degree_congr _ (PantsShear.phaseLoop (PantsShear.legLoop r)
      (fun t ↦ (PantsShear.legLoop_mem r t).1)) ?_).trans (PantsShear.degree_leg_zero r)
    intro t
    apply Circle.ext
    change PantsShear.phase (PantsShear.legLoop r t - 0) = PantsShear.phase (PantsShear.legLoop r t)
    rw [sub_zero]
  · exact (Circle.degree_congr _ (PantsShear.phaseLoop (PantsShear.subOneLoop (PantsShear.legLoop r))
      (fun t ↦ sub_ne_zero.mpr (PantsShear.legLoop_mem r t).2)) (fun _ ↦ rfl)).trans (PantsShear.degree_leg_one r)

private abbrev markedSeam := seamInCore barZeroThreeMarkedSeamPair 1
private theorem markedSeam_apply (p : Domain) :
    markedSeam p = seamThreeBarCollar (collarBelow barZeroThreeHeight (barZeroThreeDomainSwap p)) := by
  change barZeroThreeMarkedSeamPair.chart (.inr p) = _
  exact barZeroThreeMarkedSeamPair_inr p

private abbrev markedHeight := barZeroThreeHeight - Real.exp (-(0 : ℝ))

private def nativeSection : C(BundleBasePants, OSpace) :=
  ⟨fun z ↦ seamThreeBarCollar (1, (z : pants), markedHeight),
    isOpenEmbedding_seamThreeBarCollar.continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))⟩

private theorem swapLeg_class (r s : Fin 3)
    (α : Path oBase (markedSeam (legParamBase r))) (β : Path oBase (nativeSection (BarPantsCollar.legBase s)))
    (hw : (![1, 0, -1] : Fin 3 → ℤ) r - (![0, 1, -1] : Fin 3 → ℤ) r = (![1, 0, -1] : Fin 3 → ℤ) s)
    (hw' : -(![0, 1, -1] : Fin 3 → ℤ) r = (![0, 1, -1] : Fin 3 → ℤ) s) :
    oLoopClass (basedLoop α ((legSectionLoop r).map markedSeam.continuous)) =
      oLoopClass (basedLoop β ((BarPantsCollar.sectionLoop (Path.refl (1 : Circle)) s markedHeight).map
        isOpenEmbedding_seamThreeBarCollar.continuous)) := by
  let δ := (BarPantsCollar.legLoop r).map barZeroThreePantsSwap.continuous
  have h := barZeroThreePantsSwap_degrees (BarPantsCollar.legLoop r)
  have hb := h.1.trans ((congrArg₂ (· - ·) (pantsLeg_windings r).1 (pantsLeg_windings r).2).trans
    (hw.trans (pantsLeg_windings s).1.symm))
  have hc := h.2.trans ((congrArg Neg.neg (pantsLeg_windings r).2).trans (hw'.trans (pantsLeg_windings s).2.symm))
  have e : markedSeam (legParamBase r) = nativeSection (barZeroThreePantsSwap (BarPantsCollar.legBase r)) :=
    markedSeam_apply _
  let α' := α.cast rfl e.symm
  refine (basedClass_of_pointwise α α' (γ := (legSectionLoop r).map _) (δ := δ.map nativeSection.continuous)
    (fun t ↦ markedSeam_apply _)).trans ?_
  exact pantsImage_same_class nativeSection δ (BarPantsCollar.legLoop s) α' β hb hc

private theorem markedFiber_read (p : Domain) (α : Path oBase (markedSeam p)) :
    oLoopClass (basedLoop α ((circleFiberAt p).map markedSeam.continuous)) = tableOneImage 3 := by
  let q := collarBelow barZeroThreeHeight (barZeroThreeDomainSwap p)
  let β := α.cast rfl (markedSeam_apply p).symm
  exact (basedClass_of_pointwise α β (γ := (circleFiberAt p).map markedSeam.continuous)
    (δ := (circleFiberAt q).map isOpenEmbedding_seamThreeBarCollar.continuous)
    (fun t ↦ markedSeam_apply (circleFiberAt p t))).trans (seamThree_regularFiber_tableOne q β)

private theorem markedExterior_read (α : Path oBase (markedSeam (legParamBase 1))) :
    oLoopClass (basedLoop α ((legSectionLoop 1).map markedSeam.continuous)) = tableOneImage 9 := by
  let β := PathConnectedSpace.somePath oBase (nativeSection (BarPantsCollar.legBase 2))
  exact (swapLeg_class 1 2 α β (by decide) (by decide)).trans (seamThree_outerLeg_tableOne _ β)

private theorem markedMiddle_read (α : Path oBase (markedSeam (legParamBase 0))) :
    oLoopClass (basedLoop α (((circleFiberAt (legParamBase 0)).trans (legSectionLoop 0)).map markedSeam.continuous)) =
      tableOneImage 8 := by
  let p : Domain := (1, BarPantsCollar.legBase 0, markedHeight)
  let β := PathConnectedSpace.somePath oBase (nativeSection (BarPantsCollar.legBase 0))
  let F := (circleFiberAt (legParamBase 0)).map markedSeam.continuous
  let L := (legSectionLoop 0).map markedSeam.continuous
  have hh := basedLoop_trans α F L
  rw [Path.map_trans]
  calc
    _ = oLoopClass ((basedLoop α F).trans (basedLoop α L)) :=
      congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq hh.symm)
    _ = _ := oLoopClass_trans _ _
    _ = _ := by
      rw [markedFiber_read _ α, swapLeg_class 0 0 α β (by decide) (by decide),
        ← seamThree_regularFiber_tableOne p β]
      exact (seamThree_middleLeg_decomposition markedHeight β).symm.trans (seamThree_middleLeg_tableOne markedHeight β)

/-- The late bar-03 transport uses only the seam-three marking. It applies
unchanged to each first-side parametrization with the same marked second chart. -/
theorem barZeroThree_globalTransport_of_right {G : Type*} [Group G]
    (S : SeamPair OSpace) (hS : seamInCore S 1 = seamInCore barZeroThreeMarkedSeamPair 1) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (hframing : a 1 + b 1 = 0)
    (φ : PathGroup (Space S H a b) (coreMap S H a b oBase) →* G) :
    let i := φ.comp (PathGroup.map (coreMap S H a b) oBase)
    let p := i (pathClass oLoopP)
    let q := i (pathClass oLoopQ)
    let y := i (pathClass oLoopY)
    let B := i (pathClass oLoopB)
    p = q → Commute p y → Commute p B → Commute y B →
      ∃ τ : G, Commute τ (Pi1.slope p y B 3) ∧
        τ * Pi1.slope p y B 8 * τ⁻¹ = Pi1.slope p y B 3 * (Pi1.slope p y B 9)⁻¹ := by
  intro i p q y B hpq hpy hpB hyB
  let m := seamInCore S 1
  let Reads (k : C(Domain,OSpace)) : Prop :=
    (∀ (p : Domain) (η : Path oBase (k p)),
      oLoopClass (basedLoop η ((circleFiberAt p).map k.continuous)) = tableOneImage 3) ∧
    (∀ η : Path oBase (k (legParamBase 0)),
      oLoopClass (basedLoop η (((circleFiberAt (legParamBase 0)).trans (legSectionLoop 0)).map k.continuous)) =
        tableOneImage 8) ∧
    (∀ η : Path oBase (k (legParamBase 1)),
      oLoopClass (basedLoop η ((legSectionLoop 1).map k.continuous)) = tableOneImage 9)
  have hread : Reads m := by
    rw [show m = markedSeam from hS]
    exact ⟨markedFiber_read,markedMiddle_read,markedExterior_read⟩
  obtain ⟨hfiber,hmid,hext⟩ := hread
  let f := coreMap S H a b
  let C := seamMap S H a b 1
  let : IsMulCommutative i.range := ospace_range_commutative_of_generators i hpq hpy hpB hyB
  let η : Path oBase (m (legParamBase 0)) := PathConnectedSpace.somePath _ _
  let δ : Path (legParamBase 0) (legParamBase 1) := PathConnectedSpace.somePath _ _
  let η₀ : Path (f oBase) (C (legParamBase 0)) := η.map f.continuous
  let ψ := φ.comp (PathGroup.conjPath η₀).toMonoidHom
  let F := seamFiberClass S H a b 1 (legParamBase 0)
  let L := seamLegClass S H a b 1 0
  have hF : ψ F = Pi1.slope p y B 3 :=
    seamRead_of_tableOneImage f φ m η _ 3 (hfiber _ η)
  have hM : ψ F * ψ L = Pi1.slope p y B 8 := by
    have h := seamRead_of_tableOneImage f φ m η _ 8 (hmid η)
    change ψ (PathGroup.map C (legParamBase 0) (pathClass ((circleFiberAt (legParamBase 0)).trans (legSectionLoop 0)))) =
      Pi1.slope p y B 8 at h
    rw [pathClass_trans, map_mul, map_mul] at h
    exact h
  let η' := η.trans (δ.map m.continuous)
  have hE : ψ (PathGroup.conjPath (δ.map C.continuous) (seamLegClass S H a b 1 1)) = Pi1.slope p y B 9 := by
    have h := seamRead_of_tableOneImage f φ m η' _ 9 (hext η')
    change φ (PathGroup.conjPath η₀
      (PathGroup.conjPath (δ.map C.continuous) (seamLegClass S H a b 1 1))) = _
    rw [← PathGroup.conjPath_trans η₀ (δ.map C.continuous)]
    have he : η₀.trans (δ.map C.continuous) = η'.map f.continuous :=
      (Path.map_trans η (δ.map m.continuous) f.continuous).symm
    rw [he]
    exact h
  obtain ⟨τ, hτF, hτL⟩ := selfTransport_legSection_eq S H a b 1 δ
  have hcomm : Commute (ψ (pathClass τ)) (ψ F) := hτF.map ψ
  refine ⟨ψ (pathClass τ), hF ▸ hcomm, ?_⟩
  rw [hframing, zpow_zero, one_mul] at hτL
  have hraw : ψ (pathClass τ) * ψ L * (ψ (pathClass τ))⁻¹ = (Pi1.slope p y B 9)⁻¹ := by
    rw [← map_inv ψ, ← map_mul ψ, ← map_mul ψ]
    rw [hτL, map_inv ψ, hE]
  rw [← hM, ← hF, ← mul_assoc (ψ (pathClass τ)), hcomm.eq, mul_assoc (ψ F), mul_assoc (ψ F), hraw]

/-- The actual marked bar-03 attachment supplies its late-stage conjugator when
the core image is abelian. The two raw product sections have total framing
zero. Adding the positive fiber to the middle section gives the marked
self-match coefficient one in Table 2 (X l.610–656, 800–839). -/
theorem barZeroThree_globalTransport {G : Type*} [Group G] (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (hframing : a 1 + b 1 = 0)
    (φ : PathGroup (Space barZeroThreeMarkedSeamPair H a b) (coreMap barZeroThreeMarkedSeamPair H a b oBase) →* G) :
    let i := φ.comp (PathGroup.map (coreMap barZeroThreeMarkedSeamPair H a b) oBase)
    let p := i (pathClass oLoopP)
    let q := i (pathClass oLoopQ)
    let y := i (pathClass oLoopY)
    let B := i (pathClass oLoopB)
    p = q → Commute p y → Commute p B → Commute y B →
      ∃ τ : G, Commute τ (Pi1.slope p y B 3) ∧
        τ * Pi1.slope p y B 8 * τ⁻¹ = Pi1.slope p y B 3 * (Pi1.slope p y B 9)⁻¹ :=
  barZeroThree_globalTransport_of_right barZeroThreeMarkedSeamPair rfl H a b hframing φ

end ExoticS4.KnotBar
