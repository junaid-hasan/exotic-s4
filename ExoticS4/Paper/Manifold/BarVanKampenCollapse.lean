module

public import ExoticS4.Paper.Manifold.BarSelfTransport

/-!
# Collapse of an attached knot-bar group

Paper X l.840–843, 897–898. In a two-pants attachment whose seams lie in a path-connected
core, every homomorphism that kills the core fundamental group also kills every conjugate
of the attached knot-bar group. The two self cuffs and the product fiber give the normal
generators through the collar maps.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.BarAttachment

open BarPantsCollar

variable {M : Type} [TopologicalSpace M]

/-- If `φ` kills the fundamental group of the path-connected source of `f`, it also kills
all conjugates of loops mapped by `f`, at any basepoint of the source. -/
theorem eq_one_of_conj_map_of_pathConnected {M₀ X G : Type*} [TopologicalSpace M₀]
    [PathConnectedSpace M₀] [TopologicalSpace X] [Group G]
    (f : C(M₀, X)) (m₀ : M₀)
    (φ : PathGroup X (f m₀) →* G)
    (hf : ∀ γ : PathGroup M₀ m₀, φ (PathGroup.map f m₀ γ) = 1)
    {m : M₀} (ρ : Path (f m₀) (f m)) (α : Path m m) :
    φ (PathGroup.conjPath ρ (pathClass (α.map f.continuous))) = 1 := by
  let μ : Path m₀ m := (PathConnectedSpace.joined m₀ m).somePath
  let κ : Path (f m₀) (f m₀) := ρ.trans (μ.map f.continuous).symm
  let γ₀ : Path m₀ m₀ := (μ.trans α).trans μ.symm
  have hconj : PathGroup.conjPath ρ (pathClass (α.map f.continuous)) =
      PathGroup.conjPath κ (PathGroup.map f m₀ (pathClass γ₀)) := by
    have hmap : PathGroup.map f m₀ (pathClass γ₀) =
        PathGroup.conjPath (μ.map f.continuous) (pathClass (α.map f.continuous)) := by
      rw [PathGroup.map_pathClass, PathGroup.conjPath_pathClass]
      simp [γ₀, Path.map_trans, Path.map_symm]
    rw [hmap, PathGroup.conjPath_trans, PathGroup.conjPath_symm, MulEquiv.symm_apply_apply]
  rw [hconj, PathGroup.conjPath_loop_apply, map_mul, map_mul, map_inv, hf, mul_one, mul_inv_cancel]

/-- **Normal-generation collapse of a certified knot bar** (Proposition 2.3 / `hbar` of
Theorem 2.2, paper X l.840–843, 897–898). Suppose `M₀` is path connected, `ι : C(M₀, M)`, and the
seam pair `S` in `M` factors through `ι` (`S.chart p = ι (S₀ p)`). Then any homomorphism `φ` out
of `PathGroup (Space S H a b) (coreMap (ι m₀))` that vanishes on `PathGroup M₀ m₀` vanishes on
the entire attached bar group `PathGroup H.Bar H.barBasepoint` (along any basing path `pB`). -/
theorem bar_hom_eq_one_of_core_eq_one {M₀ G : Type*} [TopologicalSpace M₀]
    [PathConnectedSpace M₀] [Group G]
    (ι : C(M₀, M)) (m₀ : M₀)
    (S : SeamPair M) (S₀ : C(Parameters, M₀)) (hS : ∀ p, S.chart p = ι (S₀ p))
    (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (pB : Path (coreMap S H a b (ι m₀)) (barMap S H a b H.barBasepoint))
    (φ : PathGroup (Space S H a b) (coreMap S H a b (ι m₀)) →* G)
    (hM₀ : ∀ γ : PathGroup M₀ m₀, φ (PathGroup.map ((coreMap S H a b).comp ι) m₀ γ) = 1)
    (g : PathGroup H.Bar H.barBasepoint) :
    φ (PathGroup.conjPath pB (PathGroup.map (barMap S H a b) H.barBasepoint g)) = 1 := by
  let f₀ : C(M₀, Space S H a b) := (coreMap S H a b).comp ι
  let ψ : PathGroup H.Bar H.barBasepoint →* G :=
    φ.comp ((PathGroup.conjPath pB).toMonoidHom.comp
      (PathGroup.map (barMap S H a b) H.barBasepoint))
  change ψ g = 1
  have hseam_eq_one : ∀ (i : Fin 2) (p : Domain)
      (ρ : Path (f₀ m₀) (seamMap S H a b i p)) (α : Path p p),
      φ (PathGroup.conjPath ρ (pathClass (α.map (seamMap S H a b i).continuous))) = 1 := by
    intro i p ρ α
    let seam₀ : C(Domain, M₀) := S₀.comp (seamSum i)
    have hcomp : seamMap S H a b i = f₀.comp seam₀ := by
      ext q
      exact congrArg (OpenGlue.inl (attachment S H a b)) (hS (seamSum i q))
    have hpt : seamMap S H a b i p = f₀ (seam₀ p) := DFunLike.congr_fun hcomp p
    let ρ' : Path (f₀ m₀) (f₀ (seam₀ p)) := ρ.cast rfl hpt.symm
    have hα : PathGroup.conjPath ρ (pathClass (α.map (seamMap S H a b i).continuous)) =
        PathGroup.conjPath ρ' (pathClass ((α.map seam₀.continuous).map f₀.continuous)) := by
      rw [PathGroup.conjPath_pathClass, PathGroup.conjPath_pathClass]
      refine congrArg pathClass <| Path.ext <| funext fun t ↦ ?_
      simp only [ρ', Path.trans_apply, Path.cast_coe, Path.map_coe, Path.symm_apply]
      split_ifs
      · rfl
      · exact DFunLike.congr_fun hcomp (α _)
      · rfl
    rw [hα]
    exact eq_one_of_conj_map_of_pathConnected f₀ m₀ φ hM₀ ρ' (α.map seam₀.continuous)
  have hψ_conj : ∀ {q : H.Bar} (η : Path H.barBasepoint q) (x : PathGroup H.Bar q),
      ψ (PathGroup.conjPath η x) =
        φ (PathGroup.conjPath (pB.trans (η.map (barMap S H a b).continuous))
          (PathGroup.map (barMap S H a b) q x)) := by
    intro q η x
    simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      PathGroup.map_conjPath, PathGroup.conjPath_trans]
  have hcuff_dies : ∀ i : Fin 2, ψ (H.barCuffClass i.castSucc) = 1 := by
    intro i
    obtain ⟨η, hη⟩ := barCuffClass_castSucc_eq_conj H a b i
    let ψ_η : PathGroup H.Bar (collar H i (a i) (b i) (legParamBase 0)) →* G :=
      ψ.comp (PathGroup.conjPath η).toMonoidHom
    have hη' : ψ (H.barCuffClass i.castSucc) =
        ψ_η ((pathClass (circleFiberAt (collar H i (a i) (b i) (legParamBase 0)))) ^ (-a i) *
          pathClass ((legSectionLoop 0).map (collar_smooth H i (a i) (b i)).continuous)) := by
      rw [hη]
      rfl
    rw [hη', map_mul, map_zpow]
    let p₀ := legParamBase 0
    let q₀ := collar H i (a i) (b i) p₀
    have hpt := barMap_collar_eq_seamMap S H a b i p₀
    let ρ : Path (f₀ m₀) (seamMap S H a b i p₀) :=
      (pB.trans (η.map (barMap S H a b).continuous)).cast rfl hpt.symm
    have hfib_one : ψ_η (pathClass (circleFiberAt q₀)) = 1 := by
      change ψ (PathGroup.conjPath η (pathClass (circleFiberAt q₀))) = 1
      rw [hψ_conj η]
      have hcast : PathGroup.conjPath (pB.trans (η.map (barMap S H a b).continuous))
            (PathGroup.map (barMap S H a b) q₀ (pathClass (circleFiberAt q₀))) =
          PathGroup.conjPath ρ (seamFiberClass S H a b i p₀) := by
        rw [← barMap_circleFiberAt_eq_seamFiberClass S H a b i p₀,
          PathGroup.map_pathClass, PathGroup.mapOfEq_pathClass,
          PathGroup.conjPath_pathClass, PathGroup.conjPath_pathClass]
        refine congrArg pathClass <| Path.ext <| funext fun t ↦ ?_
        simp only [ρ, Path.trans_apply, Path.cast_coe, Path.map_coe, Path.symm_apply]
        split_ifs <;> rfl
      rw [hcast]
      exact hseam_eq_one i p₀ ρ (circleFiberAt p₀)
    have hleg_one : ψ_η (pathClass
        ((legSectionLoop 0).map (collar_smooth H i (a i) (b i)).continuous)) = 1 := by
      change ψ (PathGroup.conjPath η
        (pathClass ((legSectionLoop 0).map (collar_smooth H i (a i) (b i)).continuous))) = 1
      rw [hψ_conj η]
      have hcast : PathGroup.conjPath (pB.trans (η.map (barMap S H a b).continuous))
            (PathGroup.map (barMap S H a b) q₀
              (pathClass ((legSectionLoop 0).map (collar_smooth H i (a i) (b i)).continuous))) =
          PathGroup.conjPath ρ (seamLegClass S H a b i 0) := by
        rw [PathGroup.map_pathClass, PathGroup.conjPath_pathClass,
          seamLegClass, PathGroup.conjPath_pathClass]
        refine congrArg pathClass <| Path.ext <| funext fun t ↦ ?_
        simp only [ρ, seamLegLoop, Path.trans_apply, Path.cast_coe, Path.map_coe, Path.symm_apply,
          Function.comp_apply]
        split_ifs <;> simp only [barMap_collar_eq_seamMap]
      rw [hcast]
      exact hseam_eq_one i p₀ ρ (legSectionLoop 0)
    rw [hfib_one, hleg_one, one_zpow, mul_one]
  refine H.bar_hom_eq_one ψ ?_ (hcuff_dies 0) (hcuff_dies 1) g
  let : PathConnectedSpace H.Bar := barPathConnected H
  let p₀ : Domain := markingParameter
  let q₀ : H.Bar := collar H 0 (a 0) (b 0) p₀
  let η : Path H.barBasepoint q₀ := (PathConnectedSpace.joined H.barBasepoint q₀).somePath
  have hfib : H.barFiberClass = PathGroup.conjPath η (pathClass (circleFiberAt q₀)) := by
    rw [conjPath_circleFiberAt η, ← H.barFiberLoop_eq_circleFiberAt]
    rfl
  rw [hfib, hψ_conj η]
  have hpt := barMap_collar_eq_seamMap S H a b 0 p₀
  let ρ : Path (f₀ m₀) (seamMap S H a b 0 p₀) :=
    (pB.trans (η.map (barMap S H a b).continuous)).cast rfl hpt.symm
  have hcast : PathGroup.conjPath (pB.trans (η.map (barMap S H a b).continuous))
        (PathGroup.map (barMap S H a b) q₀ (pathClass (circleFiberAt q₀))) =
      PathGroup.conjPath ρ (seamFiberClass S H a b 0 p₀) := by
    rw [← barMap_circleFiberAt_eq_seamFiberClass S H a b 0 p₀,
      PathGroup.map_pathClass, PathGroup.mapOfEq_pathClass,
      PathGroup.conjPath_pathClass, PathGroup.conjPath_pathClass]
    refine congrArg pathClass <| Path.ext <| funext fun t ↦ ?_
    simp only [ρ, Path.trans_apply, Path.cast_coe, Path.map_coe, Path.symm_apply]
    split_ifs <;> rfl
  rw [hcast]
  exact hseam_eq_one 0 p₀ ρ (circleFiberAt p₀)

/-- Every `Space`-conjugate of every loop mapped from `H.Bar` (at *any* basepoint `y : H.Bar`)
dies under any homomorphism `φ` that vanishes on `PathGroup M₀ m₀`. -/
theorem bar_loop_eq_one_of_core_eq_one {M₀ G : Type*} [TopologicalSpace M₀]
    [PathConnectedSpace M₀] [Group G]
    (ι : C(M₀, M)) (m₀ : M₀)
    (S : SeamPair M) (S₀ : C(Parameters, M₀)) (hS : ∀ p, S.chart p = ι (S₀ p))
    (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (φ : PathGroup (Space S H a b) (coreMap S H a b (ι m₀)) →* G)
    (hM₀ : ∀ γ : PathGroup M₀ m₀, φ (PathGroup.map ((coreMap S H a b).comp ι) m₀ γ) = 1)
    {y : H.Bar} (ρ : Path (coreMap S H a b (ι m₀)) (barMap S H a b y)) (β : Path y y) :
    φ (PathGroup.conjPath ρ (pathClass (β.map (barMap S H a b).continuous))) = 1 := by
  let : PathConnectedSpace H.Bar := barPathConnected H
  let μ : Path H.barBasepoint y := (PathConnectedSpace.joined H.barBasepoint y).somePath
  let pB : Path (coreMap S H a b (ι m₀)) (barMap S H a b H.barBasepoint) :=
    ρ.trans (μ.map (barMap S H a b).continuous).symm
  let γ_bar : Path H.barBasepoint H.barBasepoint := (μ.trans β).trans μ.symm
  have hconj : PathGroup.conjPath ρ (pathClass (β.map (barMap S H a b).continuous)) =
      PathGroup.conjPath pB (PathGroup.map (barMap S H a b) H.barBasepoint (pathClass γ_bar)) := by
    have hmap : PathGroup.map (barMap S H a b) H.barBasepoint (pathClass γ_bar) =
        PathGroup.conjPath (μ.map (barMap S H a b).continuous)
          (pathClass (β.map (barMap S H a b).continuous)) := by
      rw [PathGroup.map_pathClass, PathGroup.conjPath_pathClass]
      simp [γ_bar, Path.map_trans, Path.map_symm]
    rw [hmap, PathGroup.conjPath_trans, PathGroup.conjPath_symm, MulEquiv.symm_apply_apply]
  rw [hconj]
  exact bar_hom_eq_one_of_core_eq_one ι m₀ S S₀ hS H a b pB φ hM₀ (pathClass γ_bar)

/-- Specialization of `bar_hom_eq_one_of_core_eq_one` when `M₀ = M` and `ι = id`: any homomorphism
out of `PathGroup (Space S H a b)` vanishing on `PathGroup M m₀` vanishes on `PathGroup H.Bar`. -/
theorem bar_hom_eq_one_of_inl_eq_one [PathConnectedSpace M] {G : Type*} [Group G]
    (m₀ : M) (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (pB : Path (coreMap S H a b m₀) (barMap S H a b H.barBasepoint))
    (φ : PathGroup (Space S H a b) (coreMap S H a b m₀) →* G)
    (hM : ∀ γ : PathGroup M m₀, φ (PathGroup.map (coreMap S H a b) m₀ γ) = 1)
    (g : PathGroup H.Bar H.barBasepoint) :
    φ (PathGroup.conjPath pB (PathGroup.map (barMap S H a b) H.barBasepoint g)) = 1 :=
  bar_hom_eq_one_of_core_eq_one (ContinuousMap.id M) m₀ S
    ⟨S.chart, S.isOpenEmbedding.continuous⟩ (fun _ ↦ rfl) H a b pB φ hM g

end ExoticS4.KnotBar.BarAttachment
