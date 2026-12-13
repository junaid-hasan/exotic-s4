module

public import ExoticS4.Paper.Manifold.StationaryMidpointHomology

/-!
# The bar-12 transport after the core image becomes abelian

The seam-2 fiber and the two core-side legs have the classes of rows 2, 4 and 5
of Table 1. Once the core image is abelian, their homology classes determine
their images at the global basepoint (X l.800–839).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ExoticS4.KnotBar

open BarAttachment BarPantsCollar TauCeti.HurewiczOne
open scoped IsMulCommutative

/-- Every map with abelian core image identifies elements with the same integral
Hurewicz class (X l.800–815). -/
theorem map_eq_of_ospaceHurewicz_eq {G : Type*} [Group G] (φ : PathGroup OSpace oBase →* G)
    [IsMulCommutative φ.range] {u v : PathGroup OSpace oBase}
    (h : ospaceHurewicz u = ospaceHurewicz v) : φ u = φ v := by
  let e := hurewiczHomologyAddEquiv (X := TopCat.of OSpace) oBase (RingEquiv.refl ℤ)
  let d : FundamentalGroup OSpace oBase →* φ.range :=
    { toFun := fun g ↦ φ.rangeRestrict (MulOpposite.op g)
      map_one' := φ.rangeRestrict.map_one
      map_mul' := fun g k ↦ (φ.rangeRestrict.map_mul (MulOpposite.op k) (MulOpposite.op g)).trans (mul_comm _ _) }
  have he : e (Additive.ofMul (Group.Abelianization.of u.unop)) =
      e (Additive.ofMul (Group.Abelianization.of v.unop)) := congrArg Multiplicative.toAdd h
  have hab : Group.Abelianization.of u.unop = Group.Abelianization.of v.unop := e.injective he
  have heval := congrArg (Group.Abelianization.lift d) hab
  simpa [d] using congrArg Subtype.val heval

/-- A Table 1 reading in the core determines the corresponding slope in every
abelian image of the core (X l.580–595, 800–815). -/
theorem map_eq_slope_of_tableOneImage {G : Type*} [Group G] (φ : PathGroup OSpace oBase →* G)
    [IsMulCommutative φ.range] (γ : Path oBase oBase) (r : Fin 12)
    (h : oLoopClass γ = tableOneImage r) :
    φ (pathClass γ) = Pi1.slope (φ (pathClass oLoopP)) (φ (pathClass oLoopY)) (φ (pathClass oLoopB)) r := by
  let w := Pi1.slope (pathClass oLoopP) (pathClass oLoopY) (pathClass oLoopB) r
  calc
    _ = φ w := by
      apply map_eq_of_ospaceHurewicz_eq
      suffices he : oLoopClass γ = (ospaceHurewicz w).toAdd from congrArg Multiplicative.ofAdd he
      simp only [w, Pi1.slope, map_mul, map_zpow]
      rw [h]
      fin_cases r <;> rfl
    _ = _ := by simp [w, Pi1.slope]

/-- Equality of the exchanged meridians and pairwise commutation of the three
remaining marks make the whole marked subgroup abelian (X l.761–815). -/
theorem imageP_commutative {G : Type*} [Group G] {p q y b : G}
    (hpq : p = q) (hpy : Commute p y) (hpb : Commute p b) (hyb : Commute y b) :
    IsMulCommutative (Pi1.imageP p q y b) := by
  rw [← hpq, Pi1.imageP, Set.insert_idem]
  apply Subgroup.isMulCommutative_closure
  intro u hu v hv _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact Commute.refl _ | assumption | exact hpy.symm | exact hpb.symm | exact hyb.symm

/-- The four late-stage relations give a commutative image of the whole core,
so Table 1 readings apply to any based loop of the core (X l.800–839). -/
theorem ospace_range_commutative_of_generators {G : Type*} [Group G] (i : PathGroup OSpace oBase →* G)
    (hpq : i (pathClass oLoopP) = i (pathClass oLoopQ))
    (hpy : Commute (i (pathClass oLoopP)) (i (pathClass oLoopY)))
    (hpb : Commute (i (pathClass oLoopP)) (i (pathClass oLoopB)))
    (hyb : Commute (i (pathClass oLoopY)) (i (pathClass oLoopB))) :
    IsMulCommutative i.range :=
  (ospace_imageP_map_eq_range i) ▸ imageP_commutative hpq hpy hpb hyb

/-- Read the image of a based seam loop from its integral Table 1 class whenever
the image of the whole core is abelian. -/
theorem seamRead_of_tableOneImage {G : Type*} [Group G] {X : Type} [TopologicalSpace X]
    (f : C(OSpace, X)) (φ : PathGroup X (f oBase) →* G)
    [IsMulCommutative (φ.comp (PathGroup.map f oBase)).range]
    (s : C(Domain, OSpace)) {u : Domain} (η : Path oBase (s u)) (γ : Path u u)
    (r : Fin 12) (h : oLoopClass (basedLoop η (γ.map s.continuous)) = tableOneImage r) :
    let i := φ.comp (PathGroup.map f oBase)
    φ (PathGroup.conjPath (η.map f.continuous) (PathGroup.map (f.comp s) u (pathClass γ))) =
      Pi1.slope (i (pathClass oLoopP)) (i (pathClass oLoopY)) (i (pathClass oLoopB)) r := by
  have hr := map_eq_slope_of_tableOneImage (φ.comp (PathGroup.map f oBase)) _ r h
  simpa only [MonoidHom.comp_apply, PathGroup.map_pathClass, path_map_basedLoop, PathGroup.conjPath_pathClass,
    basedLoop, Path.map_trans, Path.map_symm, Path.map_map] using hr

/-- The actual bar-12 attachment supplies the first late transport of
`Pi1.BarTransport.of_stages` once the marked core images commute. The two
seam-2 self legs have total framing zero (X l.746–760, 800–839). -/
theorem barTwelve_globalTransport {G : Type*} [Group G] (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (hframing : a 1 + b 1 = 0)
    (φ : PathGroup (Space barTwelveSeamPair H a b) (coreMap barTwelveSeamPair H a b oBase) →* G) :
    let i := φ.comp (PathGroup.map (coreMap barTwelveSeamPair H a b) oBase)
    let p := i (pathClass oLoopP)
    let q := i (pathClass oLoopQ)
    let y := i (pathClass oLoopY)
    let B := i (pathClass oLoopB)
    p = q → Commute p y → Commute p B → Commute y B →
      ∃ τ : G, Commute τ (Pi1.slope p y B 2) ∧ τ * Pi1.slope p y B 4 * τ⁻¹ = (Pi1.slope p y B 5)⁻¹ := by
  intro i p q y B hpq hpy hpB hyB
  let S := barTwelveSeamPair
  let f := coreMap S H a b
  let s := seamInCore S 1
  let C := seamMap S H a b 1
  let : IsMulCommutative i.range := ospace_range_commutative_of_generators i hpq hpy hpB hyB
  let η : Path oBase (s (legParamBase 0)) := PathConnectedSpace.somePath _ _
  let δ : Path (legParamBase 0) (legParamBase 1) := PathConnectedSpace.somePath _ _
  let η₀ : Path (f oBase) (C (legParamBase 0)) := η.map f.continuous
  let ψ := φ.comp (PathGroup.conjPath η₀).toMonoidHom
  have hF : ψ (seamFiberClass S H a b 1 (legParamBase 0)) = Pi1.slope p y B 2 :=
    seamRead_of_tableOneImage f φ s η _ 2 (seamTwo_regularFiber_tableOne _ η)
  have hB : ψ (seamLegClass S H a b 1 0) = Pi1.slope p y B 4 :=
    seamRead_of_tableOneImage f φ s η _ 4 (seamTwo_legB_tableOne η)
  let η' := η.trans (δ.map s.continuous)
  have hC : ψ (PathGroup.conjPath (δ.map C.continuous) (seamLegClass S H a b 1 1)) = Pi1.slope p y B 5 := by
    have h := seamRead_of_tableOneImage f φ s η' _ 5 (seamTwo_legC_tableOne η')
    change φ (PathGroup.conjPath η₀
      (PathGroup.conjPath (δ.map C.continuous) (seamLegClass S H a b 1 1))) = _
    rw [← PathGroup.conjPath_trans η₀ (δ.map C.continuous)]
    have he : η₀.trans (δ.map C.continuous) = η'.map f.continuous :=
      (Path.map_trans η (δ.map s.continuous) f.continuous).symm
    rw [he]
    exact h
  obtain ⟨τ, hτF, hτL⟩ := selfTransport_legSection_eq S H a b 1 δ
  refine ⟨ψ (pathClass τ), hF ▸ hτF.map ψ, ?_⟩
  rw [hframing, zpow_zero, one_mul] at hτL
  calc
    _ = ψ (pathClass τ * seamLegClass S H a b 1 0 * (pathClass τ)⁻¹) := by
      rw [map_mul ψ, map_mul ψ, map_inv ψ, hB]
    _ = _ := by rw [hτL, map_inv ψ, hC]

end ExoticS4.KnotBar
