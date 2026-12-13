module

import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import all TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import all TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic

public import TauCeti.Data.Set.Function
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
/-
Local smooth changes of the three pants ends.
-/
public import ExoticS4.Paper.Manifold.GenusTwoPantsEnds
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.Diffeomorph.Extend
public import TauCeti.Geometry.Manifold.SmoothIsotopy.DiscTheorem

/-!
# Normalizing a pants leg

The punctured disk coordinates from X l.649–656 let a change of one end extend
over the pants. The ambient disc theorem makes two given centered disk
parametrizations agree on a compact subset while protecting the other ends.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

set_option autoImplicit false

namespace ExoticS4.KnotBar.StandardMarking

noncomputable section

private instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ _ h := (contDiffAt_inv ℝ h).contMDiffAt

/-- The open punctured disk used to mark an end of planar pants. -/
def endDiskOpens : Opens ℂ :=
  ⟨endDisk, positiveCuffDisk.open_target⟩

/-- A single open end of the planar pants. -/
def planarPantsEnd (r : Fin 3) : Opens planarPants :=
  ⟨(diskToPants r).target, (diskToPants r).open_target⟩

private theorem endCoord_contMDiff (r : Fin 3) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : planarPants ↦ endCoord r z) := by
  fin_cases r
  · exact contMDiff_subtypeVal
  · exact contMDiff_subtypeVal.sub contMDiff_const
  · exact (contMDiff_const.mul contMDiff_subtypeVal).inv₀
      (fun z : planarPants ↦ mul_ne_zero (by norm_num) z.property.1)

private theorem fromEnd_contMDiffOn (r : Fin 3) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fromEnd r) endDisk := by
  fin_cases r
  · exact contMDiff_id.contMDiffOn
  · exact (contMDiff_id.add contMDiff_const).contMDiffOn
  · exact (contMDiff_const.mul contMDiff_id).contMDiffOn.inv₀
      (fun w hw ↦ mul_ne_zero (by norm_num) (norm_pos_iff.mp hw.1))

/-- The standard disk coordinate and its inverse are smooth on their open end. -/
def planarPantsEndDiffeomorph (r : Fin 3) :
    planarPantsEnd r ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ endDiskOpens where
  toEquiv := (diskToPants r).symm.toHomeomorphSourceTarget.toEquiv
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff endDiskOpens _).mp
    ((endCoord_contMDiff r).comp contMDiff_subtypeVal)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (planarPantsEnd r) _).mp
    ((TauCeti.ContMDiff.subtypeVal_comp_iff planarPants _).mp (
      ((fromEnd_contMDiffOn r).comp_contMDiff contMDiff_subtypeVal (fun w ↦ w.property)).congr
        (fun w ↦ by
          classical
          change ((if h : w.val ∈ endDisk then ⟨fromEnd r w.val, fromEnd_mem_pants r h⟩
            else Classical.arbitrary planarPants : planarPants) : ℂ) = fromEnd r w.val
          rw [dite_eq_left (show w.val ∈ endDisk from w.property)])))

private theorem planarPantsEndDiffeomorph_val (r : Fin 3) (z : planarPantsEnd r) :
    (planarPantsEndDiffeomorph r z).val = endCoord r z.val := by rfl

/-- A disk coordinate change fixing its puncture and supported inside its disk extends over
the pants, with the identity on the other two ends (X l.630–632 and l.649–656). -/
theorem exists_pantsEndAdjustment (r : Fin 3)
    (ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hψ₀ : ψ 0 = 0)
    {C : Set ℂ} (hC : IsClosed C) (hCsub : C ⊆ Metric.ball (0 : ℂ) (1 / 3))
    (hψ : ∀ z ∉ C, ψ z = z) :
    ∃ e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants,
      (∀ z : planarPantsEnd r, endCoord r (e z.val) = ψ (endCoord r z.val)) ∧
      ∀ z : planarPants, endCoord r z ∉ C → e z = z := by
  have hball (z : ℂ) : z ∈ Metric.ball (0 : ℂ) (1 / 3) ↔
      ψ z ∈ Metric.ball (0 : ℂ) (1 / 3) :=
    (ψ.injective.apply_mem_iff_of_eq_self hψ hCsub z).symm
  have hpres (z : ℂ) : z ∈ endDiskOpens ↔ ψ z ∈ endDiskOpens := by
    change (0 < ‖z‖ ∧ ‖z‖ < 1 / 3) ↔ 0 < ‖ψ z‖ ∧ ‖ψ z‖ < 1 / 3
    have hn : z ≠ 0 ↔ ψ z ≠ 0 :=
      not_congr ((show z = 0 ↔ ψ z = ψ 0 from ψ.injective.eq_iff.symm).trans (by rw [hψ₀]))
    exact and_congr ((norm_pos_iff.trans hn).trans norm_pos_iff.symm)
      ((mem_ball_zero_iff.symm.trans (hball z)).trans mem_ball_zero_iff)
  let d := planarPantsEndDiffeomorph r
  let Λ := d.trans ((ψ.subtype hpres).trans d.symm)
  let S : Set planarPants := (fun z : planarPants ↦ endCoord r z.val) ⁻¹' C
  have hS : IsClosed S := hC.preimage (endCoord_contMDiff r).continuous
  have hsub : S ⊆ range (Subtype.val : planarPantsEnd r → planarPants) := by
    intro z hz
    have hw : endCoord r z.val ∈ C := hz
    exact ⟨⟨z, ⟨norm_pos_iff.mpr (endCoord_ne_zero r z.property),
      mem_ball_zero_iff.mp (hCsub hw)⟩⟩, rfl⟩
  have heq (z : planarPantsEnd r) (hz : z.val ∉ S) : Λ z = z := by
    have he : (ψ.subtype hpres) (d z) = d z := Subtype.ext
      (hψ (d z).val (fun hm ↦ hz (by rwa [planarPantsEndDiffeomorph_val] at hm)))
    change d.symm ((ψ.subtype hpres) (d z)) = z
    rw [he, Diffeomorph.symm_apply_apply]
  obtain ⟨e, he, heC⟩ :=
    (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞)
      (U := planarPantsEnd r)).exists_diffeomorph_extend
      (planarPantsEnd r).isOpen.isOpenEmbedding_subtypeVal Λ hS hsub heq
  refine ⟨e, fun z ↦ ?_, heC⟩
  rw [he z, ← planarPantsEndDiffeomorph_val r (Λ z), ← planarPantsEndDiffeomorph_val r z]
  exact congrArg Subtype.val (d.apply_symm_apply ((ψ.subtype hpres) (d z)))

/-- Given two parametrized disks centered at zero inside the puncture disk,
with the same orientation, match them on a compact set by a diffeomorphism
supported inside that puncture disk (X l.649–656, 1619–1624). -/
theorem exists_diskAdjustment_matching
    (f g : TauCeti.SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ℂ ℂ)
    (hf : range f ⊆ Metric.ball (0 : ℂ) (1 / 3)) (hg : range g ⊆ Metric.ball (0 : ℂ) (1 / 3))
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hdet : 0 < (fderiv ℝ f 0).det * (fderiv ℝ g 0).det) {A : Set ℂ} (hA : IsCompact A) :
    ∃ (ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (C : Set ℂ),
      IsCompact C ∧ C ⊆ Metric.ball 0 (1 / 3) ∧ (∀ z, z ∉ C → ψ z = z) ∧
      ψ 0 = 0 ∧ ∀ x ∈ A, ψ (f x) = g x := by
  let B : Opens ℂ := ⟨range f ∪ range g,
    (f.isLocalDiffeomorph rfl (by simp)).isOpen_range.union
      (g.isLocalDiffeomorph rfl (by simp)).isOpen_range⟩
  have : SigmaCompactSpace B := isSigmaCompact_iff_sigmaCompactSpace.mp
    ((isSigmaCompact_range f.contMDiff.continuous).union
      (isSigmaCompact_range g.contMDiff.continuous))
  let F := f.codRestrict B (fun x ↦ Or.inl (mem_range_self x))
  let G := g.codRestrict B (fun x ↦ Or.inr (mem_range_self x))
  have hF : Subtype.val ∘ F = (f : ℂ → ℂ) :=
    TauCeti.SmoothEmbedding.val_comp_codRestrict _ _ _
  have hG : Subtype.val ∘ G = (g : ℂ → ℂ) :=
    TauCeti.SmoothEmbedding.val_comp_codRestrict _ _ _
  have hcentre : F 0 = G 0 := Subtype.ext
    (((congrFun hF 0).trans hf₀).trans (hg₀.symm.trans (congrFun hG 0).symm))
  have hchart : (chartAt ℂ (F 0) : B → ℂ) = Subtype.val := by
    exact funext (fun x ↦ rfl)
  obtain ⟨Φ, K, hK, hΦK, hΦ⟩ := F.exists_diffeotopy_eqOn_of_det_chartAt_mul_pos G hcentre
    (by simpa only [hchart, hF, hG] using hdet) (hA.insert 0)
  obtain ⟨ψ, hψ, hψK⟩ := Diffeomorph.exists_extend_of_isCompact Φ.final hK
    (fun z hz ↦ hΦK 1 z hz)
  have hψfg (x : ℂ) (hx : x ∈ insert 0 A) : ψ (f x) = g x :=
    (congrArg ψ (congrFun hF x).symm).trans ((hψ (F x)).trans
      ((congrArg Subtype.val (hΦ hx)).trans (congrFun hG x)))
  have hψ₀ : ψ 0 = 0 := by simpa [hf₀, hg₀] using hψfg 0 (mem_insert 0 A)
  let C : Set ℂ := Subtype.val '' K
  have hC : IsCompact C := hK.image continuous_subtypeVal
  have hCB : C ⊆ Metric.ball 0 (1 / 3) := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property.elim (fun hz ↦ hf hz) (fun hz ↦ hg hz)
  exact ⟨ψ, C, hC, hCB, hψK, hψ₀, fun x hx ↦ hψfg x (mem_insert_of_mem 0 hx)⟩

/-- Matching centered parametrized disks on a compact set can be done within one pants end.
The sign condition uses the actual real derivatives of the two disk parametrizations. -/
theorem exists_pantsEndAdjustment_matching (r : Fin 3)
    (f g : TauCeti.SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ℂ ℂ)
    (hf : range f ⊆ Metric.ball (0 : ℂ) (1 / 3)) (hg : range g ⊆ Metric.ball (0 : ℂ) (1 / 3))
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hdet : 0 < (fderiv ℝ f 0).det * (fderiv ℝ g 0).det) {A : Set ℂ} (hA : IsCompact A) :
    ∃ e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants,
      (∀ x ∈ A, ∀ z : planarPantsEnd r, endCoord r z.val = f x →
        endCoord r (e z.val) = g x) ∧
      ∀ z : planarPants, endCoord r z ∉ endDisk → e z = z := by
  obtain ⟨ψ, C, hC, hCB, hψK, hψ₀, hψfg⟩ :=
    exists_diskAdjustment_matching f g hf hg hf₀ hg₀ hdet hA
  obtain ⟨e, he, heC⟩ := exists_pantsEndAdjustment r ψ hψ₀ hC.isClosed hCB hψK
  refine ⟨e, fun x hx z heq ↦ ?_, fun z hz ↦ heC z ?_⟩
  · rw [he z, heq]
    exact hψfg x hx
  · intro h
    exact hz ⟨norm_pos_iff.mpr (endCoord_ne_zero r z.property),
      mem_ball_zero_iff.mp (hCB h)⟩


end

end ExoticS4.KnotBar.StandardMarking
