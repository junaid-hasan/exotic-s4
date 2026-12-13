module

/-
A common real four-dimensional atlas for knot bars and their open attachments.
-/
public import ExoticS4.Paper.Manifold.BarAttachment
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-!
# Four-dimensional knot-bar atlases

The bars of X l.636–656 are products `S¹ × H` with a three-dimensional native model.
To apply `OpenGlue.isManifold` to `W = O ∪ bars` (X l.692–709), both pieces must have
atlases in one model. We transport the existing product atlas to `EuclideanSpace ℝ (Fin 4)`;
the identity is a diffeomorphism between the two atlases. The same construction supplies
an atlas for the Route B `OSpace` in this model.

The atlas transport introduces no new geometric inputs. The conditional gluing still needs
an actual certified bar, smooth seam collar parameters, and the separate Hausdorff certificate
from `BarAttachment`. No knot-bar instance, full seam marking, orientation or cap is asserted.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.BarFourModel

open BarPantsCollar BarAttachment

/-- The standard real four-dimensional chart space. -/
abbrev Four := EuclideanSpace ℝ (Fin 4)

/-- The existing vector-space model of `Circle × H`. -/
abbrev Native := EuclideanSpace ℝ (Fin 1) × (ℂ × ℝ)

/-- The bar's product model, before transporting its charts. -/
noncomputable abbrev nativeModel := (𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)

/-- Both vector-space models have real dimension four. -/
theorem finrank_native : Module.finrank ℝ Native = Module.finrank ℝ Four := by
  simp [Native, Four, Module.finrank_prod]

/-- A linear change of model coordinates; it does not change the bar's points or topology. -/
noncomputable def linearModel : Native ≃L[ℝ] Four :=
  ContinuousLinearEquiv.ofFinrankEq finrank_native

/-- The linear change of coordinates is a smooth diffeomorphism of native and standard models. -/
noncomputable def modelDiffeomorph :
    ModelProd (EuclideanSpace ℝ (Fin 1)) (ℂ × ℝ) ≃ₘ⟮nativeModel, 𝓡 4⟯ Four where
  toEquiv := linearModel.toEquiv
  contMDiff_toFun := by
    rw [nativeModel, ← modelWithCornersSelf_prod]
    exact linearModel.contDiff.contMDiff
  contMDiff_invFun := by
    rw [nativeModel, ← modelWithCornersSelf_prod]
    exact linearModel.symm.contDiff.contMDiff

/-- The bar's actual product atlas, with every chart followed by the model diffeomorphism. -/
@[instance_reducible]
noncomputable def barChartedSpace (H : KnotBarPiece) : ChartedSpace Four H.Bar :=
  modelDiffeomorph.toHomeomorph.chartedSpaceComp H.Bar

/-- A certified geometric knot bar is a smooth four-manifold in the standard model. -/
theorem barIsManifold (H : KnotBarPiece) :
    letI := barChartedSpace H
    IsManifold (𝓡 4) ∞ H.Bar :=
  modelDiffeomorph.isManifold_chartedSpaceComp H.Bar

/-- The identity identifies the transported atlas with the original smooth product atlas. -/
noncomputable def barBridge (H : KnotBarPiece) :
    letI := barChartedSpace H
    H.Bar ≃ₘ⟮𝓡 4, nativeModel⟯ H.Bar :=
  modelDiffeomorph.chartedSpaceCompDiffeomorph H.Bar

/-- The bridge fixes every point of the bar. -/
@[simp]
theorem barBridge_apply (H : KnotBarPiece) (p : H.Bar) :
    letI := barChartedSpace H
    barBridge H p = p := by
  exact congrFun (Diffeomorph.coe_chartedSpaceCompDiffeomorph modelDiffeomorph H.Bar) p

/-- The inverse bridge also fixes every point. -/
@[simp]
theorem barBridge_symm_apply (H : KnotBarPiece) (p : H.Bar) :
    letI := barChartedSpace H
    (barBridge H).symm p = p := by
  exact congrFun (Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm modelDiffeomorph H.Bar) p

/-- The native coordinates of `OSpace` also have real dimension four. -/
noncomputable def coreLinearModel : (ℂ × ℂ) ≃L[ℝ] Four :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Four, Module.finrank_prod])

/-- The Route B bundle-and-corner space in the same standard four-dimensional chart space. -/
@[instance_reducible]
noncomputable def coreChartedSpace : ChartedSpace Four OSpace :=
  coreLinearModel.toDiffeomorph.toHomeomorph.chartedSpaceComp OSpace

/-- Transporting coordinates makes `OSpace` a smooth manifold modelled on `𝓡 4`. -/
theorem coreIsManifold :
    letI := coreChartedSpace
    IsManifold (𝓡 4) ∞ OSpace :=
  coreLinearModel.toDiffeomorph.isManifold_chartedSpaceComp OSpace

/-- The identity compares the standard-model atlas with the existing `ℂ × ℂ` atlas. -/
noncomputable def coreBridge :
    letI := coreChartedSpace
    OSpace ≃ₘ⟮𝓡 4, 𝓘(ℝ, ℂ × ℂ)⟯ OSpace :=
  coreLinearModel.toDiffeomorph.chartedSpaceCompDiffeomorph OSpace

section Attachment

variable {M : Type} [TopologicalSpace M] [ChartedSpace Four M]

/-- The simultaneous attaching map is smooth in the common four-dimensional model. -/
theorem attachment_smooth_four (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (hS : ContMDiffOn (𝓡 4) model ∞ S.chart.symm S.chart.target) :
    letI := barChartedSpace H
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (attachment S H a b) (attachment S H a b).source :=
  letI := barChartedSpace H
  by simpa only [Function.comp_def, barBridge_symm_apply] using
    (barBridge H).symm.contMDiff.comp_contMDiffOn
      (BarAttachment.attachment_smooth (𝓡 4) S H a b hS)

/-- The inverse attaching map is smooth in the same standard model. -/
theorem attachment_symm_smooth_four (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (hS : ContMDiff model (𝓡 4) ∞ S.chart) :
    letI := barChartedSpace H
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (attachment S H a b).symm (attachment S H a b).target :=
  letI := barChartedSpace H
  by simpa only [barBridge, Diffeomorph.coe_chartedSpaceCompDiffeomorph,
    Function.comp_id, Set.preimage_id] using
    (BarAttachment.attachment_symm_smooth (𝓡 4) S H a b hS).comp
      (barBridge H).contMDiff.contMDiffOn (fun _ hp ↦ hp)

/-- The actual open attachment, with both pieces charted in real dimension four. -/
@[instance_reducible]
noncomputable def chartedSpace (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    ChartedSpace Four (Space S H a b) :=
  letI := barChartedSpace H
  OpenGlue.chartedSpace (H := Four) (attachment S H a b)

/-- Smooth manifold regularity for a simultaneous handle-bar attachment (X l.636–656).
Hausdorffness is supplied independently by `BarAttachment.t2Space_of_proper_pants`. -/
theorem isManifold [IsManifold (𝓡 4) ∞ M] (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) (hS : ContMDiff model (𝓡 4) ∞ S.chart)
    (hS' : ContMDiffOn (𝓡 4) model ∞ S.chart.symm S.chart.target) :
    letI := chartedSpace S H a b
    IsManifold (𝓡 4) ∞ (Space S H a b) :=
  letI := barChartedSpace H
  letI := barIsManifold H
  OpenGlue.isManifold (attachment_smooth_four S H a b hS')
    (attachment_symm_smooth_four S H a b hS)

/-- The receiving manifold enters the smooth attachment by a local diffeomorphism. -/
theorem isLocalDiffeomorph_core [IsManifold (𝓡 4) ∞ M] (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) (hS : ContMDiff model (𝓡 4) ∞ S.chart)
    (hS' : ContMDiffOn (𝓡 4) model ∞ S.chart.symm S.chart.target) :
    letI := barChartedSpace H
    letI := OpenGlue.chartedSpace (H := Four) (attachment S H a b)
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (OpenGlue.inl (attachment S H a b)) :=
  letI := barChartedSpace H
  letI := barIsManifold H
  OpenGlue.isLocalDiffeomorph_inl (attachment_smooth_four S H a b hS')
    (attachment_symm_smooth_four S H a b hS)

/-- The bar enters the smooth attachment by a local diffeomorphism. -/
theorem isLocalDiffeomorph_bar [IsManifold (𝓡 4) ∞ M] (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) (hS : ContMDiff model (𝓡 4) ∞ S.chart)
    (hS' : ContMDiffOn (𝓡 4) model ∞ S.chart.symm S.chart.target) :
    letI := barChartedSpace H
    letI := OpenGlue.chartedSpace (H := Four) (attachment S H a b)
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (OpenGlue.inr (attachment S H a b)) :=
  letI := barChartedSpace H
  letI := barIsManifold H
  OpenGlue.isLocalDiffeomorph_inr (attachment_smooth_four S H a b hS')
    (attachment_symm_smooth_four S H a b hS)

end Attachment

/-- Native smooth seam parameters in `OSpace` remain smooth in its standard-model atlas. -/
theorem core_seam_smooth (S : SeamPair OSpace)
    (hS : ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ S.chart) :
    letI := coreChartedSpace
    ContMDiff model (𝓡 4) ∞ S.chart :=
  letI := coreChartedSpace
  by simpa only [coreBridge, Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm,
    Function.id_comp] using coreBridge.symm.contMDiff.comp hS

/-- Native inverse seam coordinates remain smooth after transporting `OSpace`'s atlas. -/
theorem core_seam_symm_smooth (S : SeamPair OSpace)
    (hS : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ S.chart.symm S.chart.target) :
    letI := coreChartedSpace
    ContMDiffOn (𝓡 4) model ∞ S.chart.symm S.chart.target :=
  letI := coreChartedSpace
  by simpa only [coreBridge, Diffeomorph.coe_chartedSpaceCompDiffeomorph,
    Function.comp_id, Set.preimage_id] using hS.comp coreBridge.contMDiff.contMDiffOn (fun _ hp ↦ hp)

/-- The first Route B bar attachment in the standard four-dimensional chart model. -/
@[instance_reducible]
noncomputable def oChartedSpace (S : SeamPair OSpace) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    ChartedSpace Four (AttachToO S H a b) :=
  letI := coreChartedSpace
  chartedSpace S H a b

/-- A certified bar with smooth native seam collars gives a smooth attachment to `OSpace`.
The assumptions are exactly the native seam smoothness certificates, before atlas transport. -/
theorem oIsManifold (S : SeamPair OSpace) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (hS : ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ S.chart)
    (hS' : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ S.chart.symm S.chart.target) :
    letI := oChartedSpace S H a b
    IsManifold (𝓡 4) ∞ (AttachToO S H a b) :=
  letI := coreChartedSpace
  letI := coreIsManifold
  isManifold S H a b (core_seam_smooth S hS) (core_seam_symm_smooth S hS')


end ExoticS4.KnotBar.BarFourModel
