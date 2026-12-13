module

public import ExoticS4.Paper.Manifold.BarFortyFiveTransport
public import ExoticS4.Paper.Manifold.ProductBarCollaredEnd
public import ExoticS4.Paper.Manifold.ProductBarOppositeBoundary

/-!
# The opposite-pants return in the marked product-bar attachment

The normalized charts turn paths in the two rounded pants into paths in the attaching
parameters. At collar height zero they read the inward half-depth return of X l.750–756.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.ProductBar

open BarAttachment BarPantsCollar

noncomputable section

private abbrev E := roundedCollaredGenusTwoEnd
private abbrev M := roundedGenusTwoMarking

private theorem upper_source (p : horizontalPantsFeet) :
    upperBoundary p ∈ (M.pantsChart 0).source := by
  rw [roundedGenusTwoMarking_coordinates.1]
  change upperBoundary p ∈ (roundedPantsChart true).source
  rw [roundedPantsChart_mem_source]
  let q := horizontalPantsFeetHomeomorph.symm p
  exact ⟨q.val.property, (mem_roundedPants true q.val).mp q.property⟩

private theorem lower_source (p : verticalPantsFeet) :
    lowerBoundary p ∈ (M.pantsChart 1).source := by
  rw [roundedGenusTwoMarking_coordinates.1]
  change lowerBoundary p ∈ (roundedPantsChart false).source
  rw [roundedPantsChart_mem_source]
  let q := verticalPantsFeetHomeomorph.symm p
  exact ⟨q.val.property, (mem_roundedPants false q.val).mp q.property⟩

private def parameterize {A : Type*} [TopologicalSpace A] (i : Fin 2) (f : C(A, M.carrier))
    (hf : ∀ a, f a ∈ (M.pantsChart i).source) : C(A, Domain) :=
  ⟨fun a ↦ (1, (⟨M.pantsChart i (f a), by
    change M.pantsChart i (f a) ∈ PantsShear.pants
    rw [← M.pants_target i]
    exact (M.pantsChart i).map_source (hf a)⟩, 0)),
    continuous_const.prodMk
      (((M.pantsChart i).continuousOn.comp_continuous f.continuous hf).subtype_mk _
        |>.prodMk continuous_const)⟩

private theorem parameterize_leg {A : Type*} [TopologicalSpace A] (i : Fin 2) (r : Fin 3)
    (f : C(A, M.carrier))
    (hf : ∀ a, f a ∈ (M.pantsChart i).source) (x : A)
    (hx : f x = M.cuffCollar (pantsLegCuff i r) (1, pantsLegHeight i r)) :
    parameterize i f hf x = legParamBase r := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  apply Subtype.ext
  have hl := M.pants_leg_collar i r 0
  simp only [Path.source, ite_self] at hl
  change (M.pantsChart i) (f x) = PantsShear.legBase r
  rw [hx, ← hl, (M.pantsChart i).right_inv]
  rw [M.pants_target]
  exact (legBase r).property

private theorem parameterize_read {A : Type*} [TopologicalSpace A] (i : Fin 2)
    (f : C(A, M.carrier)) (hf : ∀ a, f a ∈ (M.pantsChart i).source) (x : A) :
    E.pantsCollar i (((parameterize i f hf x).2.1 : ℂ), (parameterize i f hf x).2.2) =
      E.collar (f x, 0) := by
  change E.collar ((M.pantsChart i).symm ((M.pantsChart i) (f x)), 0) = _
  rw [(M.pantsChart i).left_inv (hf x)]

private theorem map_comparison {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (F : C(A, X)) {u : A} {v : X} (hv : v = F u)
    (a b : Path u u) (c d : Path v v) (hc : ∀ t, c t = F (a t)) (hd : ∀ t, d t = F (b t))
    (h : pathClass a = pathClass b) : pathClass c = pathClass d := by
  subst v
  rw [show c = a.map F.continuous from Path.ext (funext hc),
    show d = b.map F.continuous from Path.ext (funext hd),
    ← PathGroup.map_pathClass, ← PathGroup.map_pathClass, h]

/-- For the rounded product end, the self-return projected from the actual sheared
attachment belongs to the opposite pants image. The two chosen pants paths work for
all lifts of the marked transverse strips to the circle product (X l.750–756). -/
theorem roundedBar_projectionReturn (H : KnotBarPiece) (hH : H.space = roundedCollaredGenusTwoEnd)
    (a b : Fin 2 → ℤ) :
    ∃ (ρ : Path (legParamBase 2) (legParamBase 0)) (δ : Path (legParamBase 0) (legParamBase 1)),
      ∀ (β : Path (collar H 0 (a 0) (b 0) (legParamBase 2))
          (collar H 1 (a 1) (b 1) (legParamBase 2)))
        (γ : Path (collar H 1 (a 1) (b 1) (legParamBase 0))
          (collar H 1 (a 1) (b 1) (legParamBase 1))),
        (∀ t, (β t).2 = cuffAcrossPath H 2 (-1) 1 t) →
        (∀ t, (γ t).2 = cuffAcrossPath H 1 (-1) 1 t) →
        let c := barPantsMap H 1 (a 1) (b 1)
        PathGroup.map (barProjection H) _
            (PathGroup.conjPath (β.trans (ρ.map c.continuous))
              (pathClass ((δ.map c.continuous).trans γ.symm))) ∈
          (PathGroup.map ((barProjection H).comp (barPantsMap H 0 (a 0) (b 0)))
            (legParamBase 2)).range := by
  cases H
  rename_i space K inst m hm equiv selfA selfB
  change space = E at hH
  subst space
  let H : KnotBarPiece := @KnotBarPiece.mk E K inst m hm equiv selfA selfB
  obtain ⟨s, hs, hExt, hSelf⟩ := roundedGenusTwoMarking_coordinates.2
  let B := parameterize 0 upperBoundary upper_source
  let C := parameterize 1 lowerBoundary lower_source
  let bₑ := upperExternalAt s hs
  let cₑ := lowerExternalAt s hs
  let c₀ := lowerSelf (-1) (by norm_num)
  let c₁ := lowerSelf 1 one_ne_zero
  have hB : B bₑ = legParamBase 2 := by
    apply parameterize_leg
    change upperBoundary bₑ = M.cuffCollar 2 (1, -1)
    rw [upperExternalAt_boundary, hExt, mul_neg_one, neg_neg]
  have hC : C cₑ = legParamBase 2 := by
    apply parameterize_leg
    change lowerBoundary cₑ = M.cuffCollar 2 (1, 1)
    rw [lowerExternalAt_boundary, hExt, mul_one]
  have h₀ : C c₀ = legParamBase 0 :=
    parameterize_leg 1 0 _ _ _ ((lowerSelf_boundary _ _).trans (hSelf _).symm)
  have h₁ : C c₁ = legParamBase 1 :=
    parameterize_leg 1 1 _ _ _ ((lowerSelf_boundary _ _).trans (hSelf _).symm)
  obtain ⟨ρ, δ, hReturn⟩ := oppositePants_inwardReturn s hs
  let ρ' := (ρ.map C.continuous).cast hC.symm h₀.symm
  let δ' := (δ.map C.continuous).cast h₀.symm h₁.symm
  refine ⟨ρ', δ', ?_⟩
  intro β γ hβ hγ c
  have hd : roundedCoreHalfDepth.val.val 0 ≠ 0 := by rw [roundedCoreHalfDepth_coordinate]; norm_num
  let push := roundedCollarPush roundedCoreHalfDepth hd
  obtain ⟨w, hw⟩ := hReturn roundedCoreHalfDepth hd
  obtain ⟨v, rfl⟩ := pathClass_surjective _ w
  let v' := (v.map B.continuous).cast hB.symm hB.symm
  refine ⟨pathClass v', ?_⟩
  let incl := roundedInteriorToEnd
  have hpush (p : RoundedBoundary) : incl (push p) = E.collar (p, 0) :=
    roundedInteriorToEnd_halfDepth _ _ rfl
  have hBmap (x : horizontalPantsFeet) :
      (barPantsMap H 0 (a 0) (b 0) (B x)).2 = incl (push (upperBoundary x)) :=
    (parameterize_read 0 upperBoundary upper_source x).trans (hpush _).symm
  have hCmap (x : verticalPantsFeet) :
      (barPantsMap H 1 (a 1) (b 1) (C x)).2 = incl (push (lowerBoundary x)) :=
    (parameterize_read 1 lowerBoundary lower_source x).trans (hpush _).symm
  have hext (t : unitInterval) : (β t).2 = incl (push (externalPantsArc s hs t)) := by
    rw [hβ, hpush]
    apply congrArg (fun p ↦ E.collar (p, 0))
    change M.cuffCollar 2 (1, _) = externalCuffCollar (1, _)
    rw [hExt]
    congr 2
    change -(s * ((1 - (t : ℝ)) * (-1) + t * 1)) = (1 - (t : ℝ)) * s + t * (-s)
    ring
  have hself (t : unitInterval) : (γ t).2 = incl (push (selfPantsArc t)) := by
    rw [hγ, hpush]
    apply congrArg (fun p ↦ E.collar (p, 0))
    exact hSelf _
  rw [PathGroup.conjPath_trans]
  simp only [PathGroup.conjPath_pathClass, PathGroup.map_pathClass] at hw ⊢
  apply map_comparison incl _ _ _ _ _ _ _ hw
  · exact hB.symm ▸ hBmap bₑ
  · intro t
    exact hBmap (v t)
  · intro t
    simp only [Path.map_coe, Path.trans_apply, Path.symm_apply, Path.cast_coe, ρ', δ',
      Function.comp_apply]
    split_ifs <;> first | exact hCmap _ | exact hext _ | exact hself _

end

end ExoticS4.KnotBar.ProductBar
