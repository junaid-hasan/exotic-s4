module

public import ExoticS4.Paper.Manifold.BarSelfTransport

/-!
# Comparison with the opposite seam of a handle bar

X l.746–760 compares the chosen self-transport loop with a loop on the opposite pants
after projection from `S¹ × H` to `H`. Since the bar fiber already belongs to the
opposite seam, membership in its image after projection suffices for membership before
projection. This file proves that lifting step and the commutation consequence.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set
namespace ExoticS4.KnotBar.BarAttachment

open BarPantsCollar

variable {M : Type} [TopologicalSpace M]

/-- Inclusion of the sheared pants collar into the bar. -/
noncomputable abbrev barPantsMap (H : KnotBarPiece) (i : Fin 2) (a b : ℤ) : C(Domain, H.Bar) :=
  ⟨collar H i a b, (collar_smooth H i a b).continuous⟩

/-- Projection of the bar onto the three-dimensional factor. -/
abbrev barProjection (H : KnotBarPiece) : C(H.Bar, H.space.carrier) :=
  ⟨Prod.snd, continuous_snd⟩

private theorem barLoop_decompose (H : KnotBarPiece) {x : H.Bar} (γ : Path x x) :
    pathClass γ =
      pathClass (circleFiberAt x) ^ Circle.degree (γ.map continuous_fst) *
        pathClass ((Path.refl x.1).prod (γ.map (barProjection H).continuous)) :=
  (congrArg pathClass (Path.ext (funext fun t ↦ (Prod.eta (γ t)).symm))).trans
    (pathClass_prod_eq_circleFiberAt_zpow_mul (γ.map continuous_fst)
      (γ.map (barProjection H).continuous))

/-- A bar loop whose projection lies in the projected pants image already lies in the
pants image in the bar. Any difference between the lifts lies in the circle factor
(X l.753–756). -/
theorem mem_range_barPantsMap_of_projection (H : KnotBarPiece) (i : Fin 2) (a b : ℤ)
    (p : Domain) (g : PathGroup H.Bar (barPantsMap H i a b p))
    (hg : PathGroup.map (barProjection H) (barPantsMap H i a b p) g ∈
      (PathGroup.map ((barProjection H).comp (barPantsMap H i a b)) p).range) :
    g ∈ (PathGroup.map (barPantsMap H i a b) p).range := by
  obtain ⟨d, hd⟩ := hg
  rw [PathGroup.map_comp, MonoidHom.comp_apply] at hd
  obtain ⟨γ, rfl⟩ := pathClass_surjective _ g
  obtain ⟨δ, rfl⟩ := pathClass_surjective _ d
  simp only [PathGroup.map_pathClass] at hd
  let F := pathClass (circleFiberAt (barPantsMap H i a b p))
  have hF : F ∈ (PathGroup.map (barPantsMap H i a b) p).range := by
    refine ⟨pathClass (circleFiberAt p), ?_⟩
    rw [PathGroup.map_pathClass]
    exact congrArg pathClass (collar_map_circleFiberAt H i a b p)
  let δ' := δ.map (barPantsMap H i a b).continuous
  have hδ : pathClass δ' ∈ (PathGroup.map (barPantsMap H i a b) p).range :=
    ⟨pathClass δ, PathGroup.map_pathClass (barPantsMap H i a b) δ⟩
  let liftSlice : C(H.space.carrier, H.Bar) :=
    ⟨fun y ↦ ((barPantsMap H i a b p).1, y), continuous_const.prodMk continuous_id⟩
  have hs := congrArg (PathGroup.map liftSlice (barPantsMap H i a b p).2) hd
  rw [PathGroup.map_pathClass, PathGroup.map_pathClass] at hs
  change pathClass ((Path.refl _).prod (δ'.map (barProjection H).continuous)) =
    pathClass ((Path.refl _).prod (γ.map (barProjection H).continuous)) at hs
  rw [barLoop_decompose]
  apply mul_mem (zpow_mem hF _)
  have hslice := mul_mem (inv_mem (zpow_mem hF (Circle.degree (δ'.map continuous_fst)))) hδ
  have heq := inv_mul_eq_iff_eq_mul.mpr (barLoop_decompose H δ')
  exact hs ▸ heq ▸ hslice

/-- In the open attachment, a bar-side collar loop based at a seam point is the
same as the corresponding seam-side loop (X l.754–756). -/
theorem barPantsMap_range_to_seamMap_range (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Fin 2) (p : Domain) (g : PathGroup H.Bar (barPantsMap H i (a i) (b i) p))
    (hg : g ∈ (PathGroup.map (barPantsMap H i (a i) (b i)) p).range) :
    PathGroup.mapOfEq (barMap S H a b) (barMap_collar_eq_seamMap S H a b i p) g ∈
      (PathGroup.map (seamMap S H a b i) p).range := by
  obtain ⟨d, rfl⟩ := hg
  obtain ⟨δ, rfl⟩ := pathClass_surjective p d
  refine ⟨pathClass δ, ?_⟩
  rw [PathGroup.map_pathClass, PathGroup.map_pathClass, PathGroup.mapOfEq_pathClass]
  exact congrArg pathClass (Path.ext (funext fun t ↦
    (barMap_collar_eq_seamMap S H a b i (δ t)).symm))

/-- A loop on the opposite pants, based there via a bar path, commutes with a second
loop from that pants whenever its image in the target group is abelian (X l.750–758).
The first loop can be recognized after projection to the three-dimensional factor. -/
theorem commute_of_oppositeSeam_projection {G : Type*} [Group G]
    (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) (i j : Fin 2) (p q : Domain)
    (η : Path (collar H i (a i) (b i) p) (collar H j (a j) (b j) q))
    (τ : Path (collar H j (a j) (b j) q) (collar H j (a j) (b j) q))
    (z : PathGroup (Space S H a b) (seamMap S H a b j q))
    (φ : PathGroup (Space S H a b) (seamMap S H a b i p) →* G)
    (hτ : PathGroup.map (barProjection H) (collar H i (a i) (b i) p)
        (PathGroup.conjPath η (pathClass τ)) ∈
      (PathGroup.map ((barProjection H).comp (barPantsMap H i (a i) (b i))) p).range)
    (hz : PathGroup.conjPath (barCollarPath S H a b i j η) z ∈
      (PathGroup.map (seamMap S H a b i) p).range)
    (hcomm : ∀ u v : PathGroup Domain p,
      Commute (φ (PathGroup.map (seamMap S H a b i) p u))
        (φ (PathGroup.map (seamMap S H a b i) p v))) :
    Commute (φ (PathGroup.conjPath (barCollarPath S H a b i j η)
        (pathClass (barCollarPath S H a b j j τ))))
      (φ (PathGroup.conjPath (barCollarPath S H a b i j η) z)) := by
  have hm := barPantsMap_range_to_seamMap_range S H a b i p _
    (mem_range_barPantsMap_of_projection H i (a i) (b i) p _ hτ)
  have heq :
      PathGroup.mapOfEq (barMap S H a b) (barMap_collar_eq_seamMap S H a b i p)
          (PathGroup.conjPath η (pathClass τ)) =
        PathGroup.conjPath (barCollarPath S H a b i j η)
          (pathClass (barCollarPath S H a b j j τ)) := by
    rw [PathGroup.conjPath_pathClass, PathGroup.conjPath_pathClass, PathGroup.mapOfEq_pathClass]
    apply congrArg pathClass
    apply Path.ext
    funext t
    simp only [barCollarPath, Path.cast_coe, Path.map_coe, Function.comp_apply,
      Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  rw [heq] at hm
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := hz
  rw [← hu, ← hv]
  exact hcomm u v

end ExoticS4.KnotBar.BarAttachment
