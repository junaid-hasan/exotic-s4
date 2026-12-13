module

public import ExoticS4.Paper.Manifold.SeamFiveNodeBasing
public import ExoticS4.Paper.Manifold.BundleGeneration

/-!
# Changing approach paths in the C seam

After the cable relation gives equal meridian squares, the based C seam image is
abelian. The four geometric Table 1 classes on that seam therefore hold with
any approach paths through its pants (X l.793–815).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment

private theorem commute_in_core_of_commute_x5 {G : Type*} [Group G] {p q y b x₅ u v : G}
    (h : Pi1.BundleRel p q y b x₅) (hbp : Commute b (p ^ 2))
    (hu : u ∈ Pi1.imageP p q y b) (hv : v ∈ Pi1.imageP p q y b)
    (hux : Commute u x₅) (hvx : Commute v x₅) : Commute u v := by
  let L := Pi1.subL p q y b
  have hsq := h.sq_eq hbp
  have hy : y ∈ L := Subgroup.subset_closure (by simp)
  have hp : p ^ 2 ∈ L := Subgroup.subset_closure (by simp)
  have hq : q ^ 2 ∈ L := hsq ▸ hp
  have hw : q * p⁻¹ ∈ L := Subgroup.subset_closure (by simp)
  have hpq : p * q ∈ L := by
    have heq : p * q = (q * p⁻¹)⁻¹ * q ^ 2 := by group
    rw [heq]
    exact mul_mem (inv_mem hw) hq
  have hx : x₅ * p⁻¹ ∈ L := by
    rw [h.x₅_eq, show (q ^ 3 * y)⁻¹ * p⁻¹ = y⁻¹ * (q ^ 2)⁻¹ * (p * q)⁻¹ by group]
    exact mul_mem (mul_mem (inv_mem hy) (inv_mem hq)) (inv_mem hpq)
  have hEven {a : G} (ha : a * p⁻¹ ∈ L) : a * x₅⁻¹ ∈ L := by
    rw [show a * x₅⁻¹ = (a * p⁻¹) * (x₅ * p⁻¹)⁻¹ by group]
    exact mul_mem ha (inv_mem hx)
  have hCommEven {l : G} (hl : l ∈ L) (hlx : Commute l x₅) : Commute u l := by
    rcases h.mem_subL_or hsq hu with huL | huP
    · exact h.comm_subL hsq hbp huL hl
    · have hc := (h.comm_subL hsq hbp (hEven huP) hl).mul_left hlx.symm
      rwa [inv_mul_cancel_right] at hc
  rcases h.mem_subL_or hsq hv with hvL | hvP
  · exact hCommEven hvL hvx
  · have hc := (hCommEven (hEven hvP) (hvx.mul_left (Commute.refl x₅).inv_left)).mul_right hux
    rwa [inv_mul_cancel_right] at hc

private theorem commute_cSeam_image {G : Type*} [Group G]
    (φ : PathGroup OSpace oBase →* G)
    (hbp : Commute (φ (pathClass oLoopB)) (φ (pathClass oLoopP) ^ 2))
    (η : Path oBase (seamInCore barFortyFiveSeamPair 1 (legParamBase 2)))
    (hη : PathGroup.conjPath η
      (PathGroup.map (seamInCore barFortyFiveSeamPair 1) (legParamBase 2)
        (pathClass (circleFiberAt (legParamBase 2)))) = pathClass oLoopX5)
    (u v : PathGroup Domain (legParamBase 2)) :
    let i := φ.comp ((PathGroup.conjPath η).toMonoidHom.comp
      (PathGroup.map (seamInCore barFortyFiveSeamPair 1) (legParamBase 2)))
    Commute (i u) (i v) := by
  intro i
  have hf : i (pathClass (circleFiberAt (legParamBase 2))) = φ (pathClass oLoopX5) :=
    congrArg φ hη
  have hc (z : PathGroup Domain (legParamBase 2)) : Commute (i z) (φ (pathClass oLoopX5)) :=
    hf ▸ (circleFiberAt_commute (legParamBase 2) z).symm.map i
  have hm (z : PathGroup Domain (legParamBase 2)) :
      i z ∈ Pi1.imageP (φ (pathClass oLoopP)) (φ (pathClass oLoopQ))
        (φ (pathClass oLoopY)) (φ (pathClass oLoopB)) := by
    rw [ospace_imageP_map_eq_range]
    exact ⟨_, rfl⟩
  exact commute_in_core_of_commute_x5 (bundleRel_map φ ospace_bundleRel)
    hbp (hm u) (hm v) (hc u) (hc v)

private theorem conjPath_apply_eq_of_abelian_image {X G : Type*} [TopologicalSpace X] [Group G]
    {x y : X} (f : PathGroup X x →* G)
    (hf : ∀ u v : PathGroup X x, Commute (f u) (f v))
    (α β : Path x y) (g : PathGroup X y) :
    f (PathGroup.conjPath α g) = f (PathGroup.conjPath β g) := by
  have h : PathGroup.conjPath α g =
      PathGroup.conjPath (α.trans β.symm) (PathGroup.conjPath β g) := by simp
  rw [h, PathGroup.conjPath_loop_apply, map_mul, map_mul, map_inv]
  exact (hf _ _).mul_inv_cancel

/-- Once cable transport yields `[b,p²]=1`, the geometric C-end Table 1 basings
hold for all paths to the two self legs inside the pants (X l.803–815). -/
theorem seamFive_tableOneBasing_of_cable {G : Type*} [Group G]
    (φ : PathGroup OSpace oBase →* G)
    (hbp : Commute (φ (pathClass oLoopB)) (φ (pathClass oLoopP) ^ 2)) :
    let C := seamInCore barFortyFiveSeamPair 1
    ∃ η : Path oBase (C (legParamBase 2)),
      ∀ (ρ : Path (legParamBase 2) (legParamBase 0))
        (δ : Path (legParamBase 0) (legParamBase 1)),
        let i := φ.comp ((PathGroup.conjPath η).toMonoidHom.comp
          (PathGroup.map C (legParamBase 2)))
        let F := i (pathClass (circleFiberAt (legParamBase 2)))
        let L₀ := i (PathGroup.conjPath ρ (pathClass (legSectionLoop 0)))
        let L₁ := i (PathGroup.conjPath (ρ.trans δ) (pathClass (legSectionLoop 1)))
        let Z := i (pathClass (legSectionLoop 2))
        F = φ (pathClass oLoopX5) ∧ F * L₀ = φ (pathClass oLoopX7) ∧ L₁ = φ (pathClass oLoopP) ∧
          Z = φ ((pathClass oLoopP * pathClass oLoopQ * pathClass oLoopY)⁻¹) := by
  intro C
  obtain ⟨η, ρ₀, δ₀, hF, hL₀, hL₁, hZ⟩ := seamFive_tableOneBasing
  refine ⟨η, fun ρ δ ↦ ?_⟩
  intro i F L₀ L₁ Z
  have hcomm := commute_cSeam_image φ hbp η hF
  have h₀ : L₀ = i (PathGroup.conjPath ρ₀ (pathClass (legSectionLoop 0))) :=
    conjPath_apply_eq_of_abelian_image i hcomm ρ ρ₀ _
  have h₁ : L₁ = i (PathGroup.conjPath (ρ₀.trans δ₀) (pathClass (legSectionLoop 1))) :=
    conjPath_apply_eq_of_abelian_image i hcomm (ρ.trans δ) (ρ₀.trans δ₀) _
  refine ⟨congrArg φ hF, ?_, ?_, congrArg φ hZ⟩
  · rw [h₀]
    simpa only [F, i, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, PathGroup.map_conjPath,
      map_mul] using congrArg φ hL₀
  · rw [h₁]
    simpa only [i, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, PathGroup.map_conjPath]
      using congrArg φ hL₁

end ExoticS4.KnotBar
