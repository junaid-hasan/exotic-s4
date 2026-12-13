module

/-
Geometric fiber transport, self-match equations, and normal-generation collapse for knot bars.
-/
public import ExoticS4.Paper.Manifold.OSpaceVanKampen
public import ExoticS4.Paper.Manifold.BarFundamentalGroup
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange

/-!
# Geometric self-transport and bar collapse in `BarAttachment.Space`

Paper X l.615, 636–656, 746–760, 840–843, 897–898. For any certified `KnotBarPiece` attached
along a `SeamPair` with shear exponents `(a, b)`:
* `seamFiber_transport_across_bar`, `selfTransport_commute_seamFiber`: transporting along any path
  in `H.Bar` between attached collar points carries the seam circle fiber to the seam circle fiber;
  in particular every self-transport loop fixes the seam circle fiber (`Commute τ xᵢ`).
* `selfTransport_legSection_eq`: across the self-match cuff collar `cuffCollar (i.castSucc)` of
  `H`, the explicit self-transport loop `τ` (closed by any chosen leg-basing path `δ` inside seam
  `i`) satisfies `Commute (pathClass τ) seamFiber` and equation (2.2) in path order,
  `pathClass τ * seamLeg₀ * (pathClass τ)⁻¹ = seamFiber ^ (a i + b i) * seamLeg₁(δ)⁻¹`.
* `externalTransport_legSection_eq`: across the external cuff collar `cuffCollar 2`, transport
  between seam `0` leg `2` and seam `1` leg `2` relates the two external leg sections with circle
  winding `-(a 0 + b 0 + a 1 + b 1)`.
* `barCuffClass_castSucc_eq_conj`: each self cuff class `H.barCuffClass i.castSucc` (`i = 0, 1`)
  is conjugate in `H.Bar` to `(circleFiberAt) ^ (-a i) * legSection₀`, preparing normal-generation
  collapse (`BarVanKampenCollapse.lean`).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology CategoryTheory
open scoped unitInterval

namespace ExoticS4.KnotBar

/-! ### Functorial maps and path conjugation on `PathGroup` -/

theorem pathClass_eq_iff {X : Type*} [TopologicalSpace X] {x : X} {a b : Path x x} :
    pathClass a = pathClass b ↔ a.Homotopic b := by
  unfold pathClass
  rw [MulOpposite.op_inj, CategoryTheory.End.ext_iff]
  exact Path.Homotopic.Quotient.eq

theorem pathClass_surjective {X : Type*} [TopologicalSpace X] (x : X) :
    Function.Surjective (pathClass (X := X) (x := x)) := fun g ↦
  ⟨Quotient.out (FundamentalGroup.toPath (MulOpposite.unop g)),
    congrArg MulOpposite.op (FundamentalGroup.fromPath_mk_out (MulOpposite.unop g))⟩

/-- Functorial action of a continuous map on `PathGroup` (preserving path order). -/
noncomputable def PathGroup.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : PathGroup X x →* PathGroup Y (f x) where
  toFun g := MulOpposite.op (FundamentalGroup.map f x (MulOpposite.unop g))
  map_one' := by simp
  map_mul' a b := by
    change MulOpposite.op (FundamentalGroup.map f x (MulOpposite.unop b * MulOpposite.unop a)) = _
    rw [map_mul, MulOpposite.op_mul]

@[simp]
theorem PathGroup.map_pathClass {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (γ : Path x x) :
    PathGroup.map f x (pathClass γ) = pathClass (γ.map f.continuous) := by
  simp [PathGroup.map, pathClass, TauCeti.FundamentalGroup.map_fromPath]

@[simp]
theorem PathGroup.map_id {X : Type*} [TopologicalSpace X] (x : X) :
    PathGroup.map (ContinuousMap.id X) x = MonoidHom.id _ := by
  ext g
  obtain ⟨γ, rfl⟩ := pathClass_surjective x g
  change pathClass (γ.map (ContinuousMap.id X).continuous) = pathClass γ
  exact congrArg pathClass (Path.map_id γ)

theorem PathGroup.map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (x : X) :
    PathGroup.map (g.comp f) x = (PathGroup.map g (f x)).comp (PathGroup.map f x) := by
  ext γ₀
  obtain ⟨γ, rfl⟩ := pathClass_surjective x γ₀
  simp [Path.map_map]

/-- Basepoint-adjusted functorial map on `PathGroup` along `h : f x = y`. -/
noncomputable def PathGroup.mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) : PathGroup X x →* PathGroup Y y where
  toFun g := MulOpposite.op (FundamentalGroup.mapOfEq f h (MulOpposite.unop g))
  map_one' := by simp
  map_mul' a b := by
    change MulOpposite.op
      (FundamentalGroup.mapOfEq f h (MulOpposite.unop b * MulOpposite.unop a)) = _
    rw [map_mul, MulOpposite.op_mul]

@[simp]
theorem PathGroup.mapOfEq_pathClass {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (γ : Path x x) :
    PathGroup.mapOfEq f h (pathClass γ) = pathClass ((γ.map f.continuous).cast h.symm h.symm) := by
  subst h
  simp [PathGroup.mapOfEq, pathClass, FundamentalGroup.mapOfEq_rfl,
    TauCeti.FundamentalGroup.map_fromPath]

/-- Conjugation along a path `p : Path x₀ x₁` in path order (`δ ↦ p · δ · p⁻¹`). -/
noncomputable def PathGroup.conjPath {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (p : Path x₀ x₁) : PathGroup X x₁ ≃* PathGroup X x₀ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.op

@[simp]
theorem PathGroup.conjPath_pathClass {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (p : Path x₀ x₁) (δ : Path x₁ x₁) :
    PathGroup.conjPath p (pathClass δ) = pathClass ((p.trans δ).trans p.symm) := by
  change MulOpposite.op ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
    (FundamentalGroup.fromPath (.mk δ))) = _
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  change MulOpposite.op (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.trans (.mk p)
      (Path.Homotopic.Quotient.trans (.mk δ) (.mk p.symm)))) = _
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  exact pathClass_eq (Path.Homotopic.trans_assoc p δ p.symm).symm

@[simp]
theorem PathGroup.conjPath_symm_pathClass {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (p : Path x₀ x₁) (γ : Path x₀ x₀) :
    (PathGroup.conjPath p).symm (pathClass γ) = pathClass ((p.symm.trans γ).trans p) := by
  change MulOpposite.op ((FundamentalGroup.fundamentalGroupMulEquivOfPath p)
    (FundamentalGroup.fromPath (.mk γ))) = _
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  change MulOpposite.op (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.trans (.mk p.symm)
      (Path.Homotopic.Quotient.trans (.mk γ) (.mk p)))) = _
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  exact pathClass_eq (Path.Homotopic.trans_assoc p.symm γ p).symm

@[simp]
theorem PathGroup.conjPath_trans {X : Type*} [TopologicalSpace X] {x₀ x₁ x₂ : X}
    (p : Path x₀ x₁) (q : Path x₁ x₂) (g : PathGroup X x₂) :
    PathGroup.conjPath (p.trans q) g = PathGroup.conjPath p (PathGroup.conjPath q g) := by
  simp [PathGroup.conjPath]

@[simp]
theorem PathGroup.conjPath_symm {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (p : Path x₀ x₁) :
    PathGroup.conjPath p.symm = (PathGroup.conjPath p).symm := by
  ext g
  simp [PathGroup.conjPath]

@[simp]
theorem PathGroup.conjPath_refl {X : Type*} [TopologicalSpace X] (x : X) (g : PathGroup X x) :
    PathGroup.conjPath (Path.refl x) g = g := by
  simp [PathGroup.conjPath]

theorem PathGroup.map_conjPath {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x₀ x₁ : X} (p : Path x₀ x₁) (g : PathGroup X x₁) :
    PathGroup.map f x₀ (PathGroup.conjPath p g) =
      PathGroup.conjPath (p.map f.continuous) (PathGroup.map f x₁ g) := by
  obtain ⟨δ, rfl⟩ := pathClass_surjective x₁ g
  simp [Path.map_trans, Path.map_symm]

theorem PathGroup.conjPath_loop_apply {X : Type*} [TopologicalSpace X] {x : X}
    (τ : Path x x) (g : PathGroup X x) :
    PathGroup.conjPath τ g = pathClass τ * g * (pathClass τ)⁻¹ := by
  obtain ⟨δ, rfl⟩ := pathClass_surjective x g
  simp

/-- A square homotopy `α · γ ≃ γ · β` implies `conjPath γ (pathClass β) = pathClass α`. -/
theorem conjPath_eq_of_homotopic {X : Type*} [TopologicalSpace X] {x y : X}
    {α : Path x x} {β : Path y y} {γ : Path x y}
    (h : (α.trans γ).Homotopic (γ.trans β)) :
    PathGroup.conjPath γ (pathClass β) = pathClass α := by
  rw [PathGroup.conjPath_pathClass]
  apply pathClass_eq
  exact (((h.symm.hcomp (Path.Homotopic.refl γ.symm)).trans
    (Path.Homotopic.trans_assoc α γ γ.symm)).trans
    ((Path.Homotopic.refl α).hcomp (Path.Homotopic.trans_symm γ))).trans
    (Path.Homotopic.trans_refl α)

/-! ### Central circle fiber and product loop decomposition at arbitrary basepoints -/

instance circlePathConnected : PathConnectedSpace Circle := by
  let : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- At every basepoint `p : Circle × X`, the positive circle fiber `circleFiberAt p` is central
in `PathGroup (Circle × X) p`. -/
theorem circleFiberAt_commute {X : Type*} [TopologicalSpace X] (p : Circle × X)
    (g : PathGroup (Circle × X) p) :
    Commute (pathClass (circleFiberAt p)) g := by
  obtain ⟨γ, rfl⟩ := pathClass_surjective p g
  exact pathClass_eq (circleFiberAt_transport γ)

/-- Transporting `circleFiberAt` by `PathGroup.conjPath` along any path in `Circle × X` gives
`circleFiberAt` at the starting point. -/
theorem conjPath_circleFiberAt {X : Type*} [TopologicalSpace X] {p q : Circle × X}
    (γ : Path p q) :
    PathGroup.conjPath γ (pathClass (circleFiberAt q)) = pathClass (circleFiberAt p) :=
  conjPath_eq_of_homotopic (circleFiberAt_transport γ)

/-- Product-loop decomposition at basepoint `(1, x₀)` in `Circle × X`. -/
private theorem pathClass_prod_one_eq {X : Type*} [TopologicalSpace X] {x₀ : X}
    (α : Path (1 : Circle) 1) (β : Path x₀ x₀) :
    pathClass (α.prod β) =
      (pathClass (circleFiberAt (1, x₀))) ^ (Circle.degree α) *
        pathClass ((Path.refl (1 : Circle)).prod β) := by
  apply (circleProductPathGroupEquiv x₀).injective
  have hfib : circleFiberAt (1, x₀) = Circle.expLoop.prod (Path.refl x₀) :=
    Path.ext (funext fun _ ↦ Prod.ext (mul_one _) rfl)
  rw [circleProductPathGroupEquiv_prod, map_mul, map_zpow, hfib,
    circleProductPathGroupEquiv_prod, circleProductPathGroupEquiv_prod]
  simp only [Circle.degree_expLoop, Circle.degree_refl, ofAdd_zero, pathClass_refl]
  ext
  · change Multiplicative.ofAdd (Circle.degree α) =
      (Multiplicative.ofAdd (1 : ℤ)) ^ (Circle.degree α) * 1
    rw [mul_one, ← ofAdd_zsmul, zsmul_one]
    rfl
  · simp

/-- **Product-loop decomposition at any basepoint `(v₀, x₀)` of `Circle × X`**: a product loop
`α.prod β` factors into `(circleFiberAt (v₀, x₀)) ^ (Circle.degree α)` times the slice loop
`(Path.refl v₀).prod β`. -/
theorem pathClass_prod_eq_circleFiberAt_zpow_mul {X : Type*} [TopologicalSpace X]
    {v₀ : Circle} {x₀ : X} (α : Path v₀ v₀) (β : Path x₀ x₀) :
    pathClass (α.prod β) =
      (pathClass (circleFiberAt (v₀, x₀))) ^ (Circle.degree α) *
        pathClass ((Path.refl v₀).prod β) := by
  let α₀ : Path (1 : Circle) 1 :=
    { toFun := fun t ↦ α t * v₀⁻¹
      continuous_toFun := α.continuous.mul continuous_const
      source' := by simp
      target' := by simp }
  have hdeg : Circle.degree α = Circle.degree α₀ := by
    have hcongr : Circle.degree α = Circle.degree (α₀.mul (Path.refl v₀)) :=
      Circle.degree_congr α (α₀.mul (Path.refl v₀)) fun t ↦ by simp [α₀, Path.mul_apply]
    rw [hcongr, Circle.degree_mul, Circle.degree_refl, add_zero]
  let tr : C(Circle × X, Circle × X) :=
    ⟨fun q ↦ (q.1 * v₀, q.2), (continuous_fst.mul continuous_const).prodMk continuous_snd⟩
  have htr : tr (1, x₀) = (v₀, x₀) := Prod.ext (one_mul v₀) rfl
  have h1 := congrArg (PathGroup.mapOfEq tr htr) (pathClass_prod_one_eq α₀ β)
  rw [map_mul, map_zpow, PathGroup.mapOfEq_pathClass, PathGroup.mapOfEq_pathClass,
    PathGroup.mapOfEq_pathClass, ← hdeg] at h1
  have hlhs : ((α₀.prod β).map tr.continuous).cast htr.symm htr.symm = α.prod β :=
    Path.ext <| funext fun t ↦ Prod.ext (inv_mul_cancel_right (α t) v₀) rfl
  have hfib : ((circleFiberAt (1, x₀)).map tr.continuous).cast htr.symm htr.symm =
      circleFiberAt (v₀, x₀) :=
    Path.ext <| funext fun _ ↦
      Prod.ext (by simp [tr, circleFiberAt, Path.prod_coe, Path.mul_apply]) rfl
  have hrhs : (((Path.refl (1 : Circle)).prod β).map tr.continuous).cast htr.symm htr.symm =
      (Path.refl v₀).prod β :=
    Path.ext <| funext fun _ ↦ Prod.ext (one_mul v₀) rfl
  rw [hlhs, hfib, hrhs] at h1
  exact h1

/-! ### Seam inclusions, fiber compatibility, and cuff-collar homotopies -/

namespace BarAttachment

open BarPantsCollar

variable {M : Type} [TopologicalSpace M]

/-- Inclusion of component `i : Fin 2` of `Domain` into `Parameters = Domain ⊕ Domain`. -/
def seamSum (i : Fin 2) : C(Domain, Parameters) :=
  Fin.cases ⟨Sum.inl, continuous_inl⟩ (fun _ ↦ ⟨Sum.inr, continuous_inr⟩) i

/-- Inclusion of seam `i : Fin 2` into the receiving manifold `M`. -/
noncomputable def seamInCore (S : SeamPair M) (i : Fin 2) : C(Domain, M) :=
  ⟨fun p ↦ S.chart (seamSum i p), S.isOpenEmbedding.continuous.comp (seamSum i).continuous⟩

/-- Inclusion of the receiving manifold `M` into `Space S H a b`. -/
noncomputable def coreMap (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    C(M, Space S H a b) :=
  ⟨OpenGlue.inl (attachment S H a b), OpenGlue.continuous_inl⟩

/-- Inclusion of the knot bar `H.Bar` into `Space S H a b`. -/
noncomputable def barMap (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    C(H.Bar, Space S H a b) :=
  ⟨OpenGlue.inr (attachment S H a b), OpenGlue.continuous_inr⟩

/-- Inclusion of seam `i : Fin 2` into `Space S H a b`. -/
noncomputable def seamMap (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) (i : Fin 2) :
    C(Domain, Space S H a b) :=
  (coreMap S H a b).comp (seamInCore S i)

theorem paired_seamSum (H : KnotBarPiece) (a b : Fin 2 → ℤ) (i : Fin 2) (p : Domain) :
    paired H a b (seamSum i p) = collar H i (a i) (b i) p := by
  fin_cases i <;> rfl

/-- Pointwise identification of seam `i` with the `i`-th sheared collar of `H.Bar` inside
`Space S H a b`. -/
theorem barMap_collar_eq_seamMap (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Fin 2) (p : Domain) :
    barMap S H a b (collar H i (a i) (b i) p) = seamMap S H a b i p := by
  symm
  exact (core_eq_bar_iff S H a b _ _).2 ⟨seamSum i p, rfl, paired_seamSum H a b i p⟩

/-- Positive circle fiber loop at parameter `p : Domain` in seam `i` inside `Space S H a b`. -/
noncomputable def seamFiberLoop (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Fin 2) (p : Domain) : Path (seamMap S H a b i p) (seamMap S H a b i p) :=
  (circleFiberAt p).map (seamMap S H a b i).continuous

/-- Positive circle fiber class at parameter `p : Domain` in seam `i`. -/
noncomputable def seamFiberClass (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Fin 2) (p : Domain) : PathGroup (Space S H a b) (seamMap S H a b i p) :=
  pathClass (seamFiberLoop S H a b i p)

/-- Shearing and embedding `circleFiberAt p` into `H.Bar` gives `circleFiberAt` at the image
point `collar H i (a i) (b i) p` pointwise (`mul_assoc` on `Circle`). -/
theorem collar_map_circleFiberAt (H : KnotBarPiece) (i : Fin 2) (a₀ b₀ : ℤ) (p : Domain) :
    (circleFiberAt p).map (collar_smooth H i a₀ b₀).continuous =
      circleFiberAt (collar H i a₀ b₀ p) :=
  Path.ext <| funext fun t ↦ Prod.ext (mul_assoc (Circle.expLoop t) p.1 _) rfl

/-- In `Space S H a b`, the circle fiber of `H.Bar` at `collar H i (a i) (b i) p` agrees
pointwise with `seamFiberLoop S H a b i p`. -/
theorem barMap_circleFiberAt_eq_seamFiberClass (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) (i : Fin 2) (p : Domain) :
    PathGroup.mapOfEq (barMap S H a b) (barMap_collar_eq_seamMap S H a b i p)
        (pathClass (circleFiberAt (collar H i (a i) (b i) p))) =
      seamFiberClass S H a b i p := by
  rw [PathGroup.mapOfEq_pathClass, ← collar_map_circleFiberAt]
  exact congrArg pathClass <| Path.ext <| funext fun t ↦
    barMap_collar_eq_seamMap S H a b i (circleFiberAt p t)

/-- Any path `γ` in `Domain` transports `seamFiberClass` within seam `i`. -/
theorem seamFiber_transport_in_seam (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Fin 2) {p q : Domain} (γ : Path p q) :
    PathGroup.conjPath (γ.map (seamMap S H a b i).continuous) (seamFiberClass S H a b i q) =
      seamFiberClass S H a b i p := by
  have h := congrArg (PathGroup.map (seamMap S H a b i) p) (conjPath_circleFiberAt γ)
  rwa [PathGroup.map_conjPath, PathGroup.map_pathClass, PathGroup.map_pathClass] at h

/-- Any path `γ_bar` in `H.Bar` between collar points `collar H i (a i) (b i) p` and
`collar H j (a j) (b j) q` transports `seamFiberClass` from seam `j` to seam `i`. -/
theorem seamFiber_transport_across_bar (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i j : Fin 2) {p q : Domain}
    (γ_bar : Path (collar H i (a i) (b i) p) (collar H j (a j) (b j) q)) :
    PathGroup.conjPath
        ((γ_bar.map (barMap S H a b).continuous).cast
          (barMap_collar_eq_seamMap S H a b i p).symm
          (barMap_collar_eq_seamMap S H a b j q).symm)
        (seamFiberClass S H a b j q) =
      seamFiberClass S H a b i p := by
  have hpush := congrArg
    (PathGroup.mapOfEq (barMap S H a b) (barMap_collar_eq_seamMap S H a b i p))
    (conjPath_circleFiberAt γ_bar)
  rw [barMap_circleFiberAt_eq_seamFiberClass] at hpush
  rw [← hpush, ← barMap_circleFiberAt_eq_seamFiberClass S H a b j q,
    PathGroup.conjPath_pathClass, PathGroup.mapOfEq_pathClass, PathGroup.mapOfEq_pathClass,
    PathGroup.conjPath_pathClass]
  refine congrArg pathClass <| Path.ext <| funext fun t ↦ ?_
  simp only [Path.cast_coe, Path.trans_apply, Path.map_coe, Path.symm_apply, Function.comp_apply]
  split_ifs <;> rfl

/-- **Every self-transport loop across `H.Bar` and back inside seam `i` fixes the seam circle
fiber** (paper X l.757, 826). -/
theorem selfTransport_commute_seamFiber (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Fin 2) {p q : Domain}
    (δ : Path p q)
    (γ_bar : Path (collar H i (a i) (b i) p) (collar H i (a i) (b i) q)) :
    Commute
      (pathClass ((δ.map (seamMap S H a b i).continuous).trans
        ((γ_bar.symm.map (barMap S H a b).continuous).cast
          (barMap_collar_eq_seamMap S H a b i q).symm
          (barMap_collar_eq_seamMap S H a b i p).symm)))
      (seamFiberClass S H a b i p) := by
  let δS := δ.map (seamMap S H a b i).continuous
  let γS : Path (seamMap S H a b i p) (seamMap S H a b i q) :=
    (γ_bar.map (barMap S H a b).continuous).cast
      (barMap_collar_eq_seamMap S H a b i p).symm
      (barMap_collar_eq_seamMap S H a b i q).symm
  have hsymm : ((γ_bar.symm.map (barMap S H a b).continuous).cast
      (barMap_collar_eq_seamMap S H a b i q).symm
      (barMap_collar_eq_seamMap S H a b i p).symm) = γS.symm :=
    Path.ext <| funext fun _ ↦ rfl
  rw [hsymm, Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, ← PathGroup.conjPath_loop_apply,
    PathGroup.conjPath_trans, PathGroup.conjPath_symm]
  rw [(PathGroup.conjPath γS).symm_apply_eq.mpr
    (seamFiber_transport_across_bar S H a b i i γ_bar).symm]
  exact seamFiber_transport_in_seam S H a b i δ

/-! ### Cuff-collar slices and equation (2.2) for self-transport and external strips -/

/-- Basepoint `(1, (legBase r, 0))` in `Domain` for positive boundary leg `r : Fin 3`. -/
noncomputable def legParamBase (r : Fin 3) : Domain :=
  (1, (legBase r, 0))

/-- Local product section loop `(Path.refl 1).prod ((legLoop r).prod (Path.refl 0))` in `Domain`
over positive boundary leg `r : Fin 3`. -/
noncomputable def legSectionLoop (r : Fin 3) : Path (legParamBase r) (legParamBase r) :=
  sectionLoop (Path.refl (1 : Circle)) r 0

/-- Image of the local product section over leg `r` of seam `i` in `Space S H a b`. -/
noncomputable def seamLegLoop (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Fin 2) (r : Fin 3) :
    Path (seamMap S H a b i (legParamBase r)) (seamMap S H a b i (legParamBase r)) :=
  (legSectionLoop r).map (seamMap S H a b i).continuous

/-- Class of the local product section over leg `r` of seam `i`. -/
noncomputable def seamLegClass (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Fin 2) (r : Fin 3) :
    PathGroup (Space S H a b) (seamMap S H a b i (legParamBase r)) :=
  pathClass (seamLegLoop S H a b i r)

/-- Positive circle slice at height `h : ℝ` in the `c`-th annular cuff collar of `H`. -/
noncomputable def cuffSlicePoint (H : KnotBarPiece) (c : Fin 3) (h : ℝ) : H.space.carrier :=
  H.space.collar (H.space.boundary.cuffCollar c (1, h), 0)

/-- Exact image of `legParamBase r` under the `i`-th sheared collar of `H`. -/
theorem collar_legParamBase (H : KnotBarPiece) (i : Fin 2) (a₀ b₀ : ℤ) (r : Fin 3) :
    collar H i a₀ b₀ (legParamBase r) =
      (1 * multiplier a₀ b₀ (legBase r),
        cuffSlicePoint H (pantsLegCuff i r) (pantsLegHeight i r)) := by
  have h0 : (1, (legLoop r 0, (0 : ℝ))) = legParamBase r := by
    simp [legParamBase]
  have hm : (1 : Circle) * PantsShear.boundaryLoop a₀ b₀ r 0 =
      1 * multiplier a₀ b₀ (legBase r) :=
    congrArg (1 * ·)
      (Circle.ext (congrArg (PantsShear.multiplier a₀ b₀) (PantsShear.legLoop r).source))
  rw [← h0, collar_leg, hm]
  cases pantsLegReversed i r <;> simp [cuffSlicePoint]

/-- Positive circle loop at height `h : ℝ` in the `c`-th annular cuff collar of `H`. -/
noncomputable def cuffSliceLoop (H : KnotBarPiece) (c : Fin 3) (h : ℝ) :
    Path (cuffSlicePoint H c h) (cuffSlicePoint H c h) where
  toFun t := H.space.collar (H.space.boundary.cuffCollar c (Circle.expLoop t, h), 0)
  continuous_toFun := by
    have hc : Continuous (H.space.boundary.cuffCollar c) := by
      simpa only [H.space.boundary.cuffCollar_source c, continuousOn_univ] using
        (H.space.boundary.cuffCollar c).continuousOn
    exact H.space.continuous_collar.comp
      ((hc.comp (Circle.expLoop.continuous.prodMk continuous_const)).prodMk continuous_const)
  source' := by simp [cuffSlicePoint]
  target' := by simp [cuffSlicePoint]

/-- Straight transverse arc across `cuffCollar c` from height `h₀` to height `h₁`. -/
noncomputable def cuffAcrossPath (H : KnotBarPiece) (c : Fin 3) (h₀ h₁ : ℝ) :
    Path (cuffSlicePoint H c h₀) (cuffSlicePoint H c h₁) where
  toFun s := H.space.collar
    (H.space.boundary.cuffCollar c (1, (1 - (s : ℝ)) * h₀ + (s : ℝ) * h₁), 0)
  continuous_toFun := by
    have hc : Continuous (H.space.boundary.cuffCollar c) := by
      simpa only [H.space.boundary.cuffCollar_source c, continuousOn_univ] using
        (H.space.boundary.cuffCollar c).continuousOn
    have hlin : Continuous (fun s : I ↦ (1 - (s : ℝ)) * h₀ + (s : ℝ) * h₁) := by fun_prop
    exact H.space.continuous_collar.comp
      ((hc.comp (continuous_const.prodMk hlin)).prodMk continuous_const)
  source' := by simp [cuffSlicePoint]
  target' := by simp [cuffSlicePoint]

/-- Square homotopy transporting `cuffSliceLoop H c` across `cuffCollar c` from `h₀` to `h₁`. -/
theorem cuffSliceLoop_transport (H : KnotBarPiece) (c : Fin 3) (h₀ h₁ : ℝ) :
    ((cuffSliceLoop H c h₀).trans (cuffAcrossPath H c h₀ h₁)).Homotopic
      ((cuffAcrossPath H c h₀ h₁).trans (cuffSliceLoop H c h₁)) := by
  have hc : Continuous (H.space.boundary.cuffCollar c) := by
    simpa only [H.space.boundary.cuffCollar_source c, continuousOn_univ] using
      (H.space.boundary.cuffCollar c).continuousOn
  have hlin : Continuous (fun st : I × I ↦ (1 - (st.2 : ℝ)) * h₀ + (st.2 : ℝ) * h₁) := by
    fun_prop
  refine homotopic_of_square
    ⟨fun st ↦ H.space.collar
      (H.space.boundary.cuffCollar c
        (Circle.expLoop st.1, (1 - (st.2 : ℝ)) * h₀ + (st.2 : ℝ) * h₁), 0),
      H.space.continuous_collar.comp
        ((hc.comp ((Circle.expLoop.continuous.comp continuous_fst).prodMk hlin)).prodMk
          continuous_const)⟩
    (cuffSliceLoop H c h₀) (cuffAcrossPath H c h₀ h₁)
    (cuffAcrossPath H c h₀ h₁) (cuffSliceLoop H c h₁) ?_ ?_ ?_ ?_
  · intro t
    change H.space.collar (H.space.boundary.cuffCollar c (Circle.expLoop t, h₀), 0) =
      H.space.collar
        (H.space.boundary.cuffCollar c (Circle.expLoop t, (1 - (0 : ℝ)) * h₀ + (0 : ℝ) * h₁), 0)
    simp
  · intro t
    change H.space.collar
        (H.space.boundary.cuffCollar c (1, (1 - (t : ℝ)) * h₀ + (t : ℝ) * h₁), 0) =
      H.space.collar
        (H.space.boundary.cuffCollar c (Circle.expLoop 1, (1 - (t : ℝ)) * h₀ + (t : ℝ) * h₁), 0)
    simp
  · intro t
    change H.space.collar
        (H.space.boundary.cuffCollar c (1, (1 - (t : ℝ)) * h₀ + (t : ℝ) * h₁), 0) =
      H.space.collar
        (H.space.boundary.cuffCollar c (Circle.expLoop 0, (1 - (t : ℝ)) * h₀ + (t : ℝ) * h₁), 0)
    simp
  · intro t
    change H.space.collar (H.space.boundary.cuffCollar c (Circle.expLoop t, h₁), 0) =
      H.space.collar
        (H.space.boundary.cuffCollar c (Circle.expLoop t, (1 - (1 : ℝ)) * h₀ + (1 : ℝ) * h₁), 0)
    simp

theorem cuffSliceLoop_zero_eq_cuffLoop (H : KnotBarPiece) (c : Fin 3) :
    cuffSliceLoop H c 0 =
      (H.space.cuffLoop c).cast
        (show cuffSlicePoint H c 0 = H.space.collar (H.space.boundary.cuff c 1, 0) from
          congrArg (fun b ↦ H.space.collar (b, 0)) (H.space.boundary.cuffCollar_zero c 1))
        (show cuffSlicePoint H c 0 = H.space.collar (H.space.boundary.cuff c 1, 0) from
          congrArg (fun b ↦ H.space.collar (b, 0)) (H.space.boundary.cuffCollar_zero c 1)) :=
  Path.ext <| funext fun t ↦ by
    change H.space.collar (H.space.boundary.cuffCollar c (Circle.expLoop t, 0), 0) =
      H.space.collar (H.space.boundary.cuff c (Circle.expLoop t), 0)
    rw [H.space.boundary.cuffCollar_zero]

private theorem pathClass_cast_eq {X : Type*} [TopologicalSpace X] {x y : X} (h : y = x)
    {α β : Path x x} (heq : pathClass α = pathClass β) :
    pathClass (α.cast h h) = pathClass (β.cast h h) := by
  subst h
  exact heq

/-- Product transport across `cuffCollar c` in `H.Bar = Circle × H.space.carrier`. -/
theorem barCuffSlice_conjPath (H : KnotBarPiece) (c : Fin 3) (h₀ h₁ : ℝ)
    {u₀ u₁ : Circle} (uPath : Path u₀ u₁) :
    PathGroup.conjPath (uPath.prod (cuffAcrossPath H c h₀ h₁))
        (pathClass ((Path.refl u₁).prod (cuffSliceLoop H c h₁))) =
      pathClass ((Path.refl u₀).prod (cuffSliceLoop H c h₀)) := by
  apply conjPath_eq_of_homotopic
  have hprodL : ((Path.refl u₀).prod (cuffSliceLoop H c h₀)).trans
      (uPath.prod (cuffAcrossPath H c h₀ h₁)) =
      ((Path.refl u₀).trans uPath).prod
        ((cuffSliceLoop H c h₀).trans (cuffAcrossPath H c h₀ h₁)) :=
    Path.ext <| funext fun t ↦ by
      simp only [Path.trans_apply, Path.prod_coe]
      split_ifs <;> rfl
  have hprodR : (uPath.prod (cuffAcrossPath H c h₀ h₁)).trans
      ((Path.refl u₁).prod (cuffSliceLoop H c h₁)) =
      (uPath.trans (Path.refl u₁)).prod
        ((cuffAcrossPath H c h₀ h₁).trans (cuffSliceLoop H c h₁)) :=
    Path.ext <| funext fun t ↦ by
      simp only [Path.trans_apply, Path.prod_coe]
      split_ifs <;> rfl
  rw [hprodL, hprodR]
  exact homotopic_prod
    ((Path.Homotopic.refl_trans uPath).trans (Path.Homotopic.trans_refl uPath).symm)
    (cuffSliceLoop_transport H c h₀ h₁)

/-- Decomposition of the `i`-th sheared collar image of `legSectionLoop r` in `H.Bar` when leg `r`
is positively oriented (`pantsLegReversed i r = false`). -/
private theorem collar_legSection_pos (H : KnotBarPiece) (i : Fin 2) (a₀ b₀ : ℤ) (r : Fin 3)
    (hrev : pantsLegReversed i r = false) :
    pathClass ((legSectionLoop r).map (collar_smooth H i a₀ b₀).continuous) =
      (pathClass (circleFiberAt (collar H i a₀ b₀ (legParamBase r)))) ^
        (PantsShear.boundaryExponent a₀ b₀ r) *
      pathClass (((Path.refl (1 * multiplier a₀ b₀ (legBase r))).prod
        (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r))).cast
          (collar_legParamBase H i a₀ b₀ r) (collar_legParamBase H i a₀ b₀ r)) := by
  let hp := collar_legParamBase H i a₀ b₀ r
  let α : Path (1 * multiplier a₀ b₀ (legBase r)) (1 * multiplier a₀ b₀ (legBase r)) :=
    (Path.refl (1 : Circle)).mul (legMultiplierLoop a₀ b₀ r)
  have hdeg : Circle.degree α = PantsShear.boundaryExponent a₀ b₀ r := by
    rw [Circle.degree_mul, Circle.degree_refl, zero_add, degree_legMultiplierLoop]
  have hloop : (legSectionLoop r).map (collar_smooth H i a₀ b₀).continuous =
      (α.prod (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r))).cast hp hp :=
    Path.ext <| funext fun t ↦ by
      change collar H i a₀ b₀ (1, (legLoop r t, 0)) =
        (1 * multiplier a₀ b₀ (legLoop r t),
          H.space.collar
            (H.space.boundary.cuffCollar (pantsLegCuff i r)
              (Circle.expLoop t, pantsLegHeight i r), 0))
      have hleg := collar_leg H i a₀ b₀ r t 1 0
      simp only [hrev, Bool.false_eq_true, ↓reduceIte] at hleg
      exact hleg.trans (Prod.ext (congrArg (1 * ·) (Circle.ext rfl)) rfl)
  have hid := congrArg (PathGroup.mapOfEq (ContinuousMap.id H.Bar)
    (show (ContinuousMap.id H.Bar)
      (1 * multiplier a₀ b₀ (legBase r), cuffSlicePoint H (pantsLegCuff i r) (pantsLegHeight i r)) =
      collar H i a₀ b₀ (legParamBase r) from hp.symm))
    (pathClass_prod_eq_circleFiberAt_zpow_mul α
      (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r)))
  rw [map_mul, map_zpow, hdeg, PathGroup.mapOfEq_pathClass, PathGroup.mapOfEq_pathClass,
    PathGroup.mapOfEq_pathClass] at hid
  have hfib : ((circleFiberAt _).map (ContinuousMap.id H.Bar).continuous).cast
      hp.symm.symm hp.symm.symm = circleFiberAt (collar H i a₀ b₀ (legParamBase r)) :=
    Path.ext <| funext fun t ↦ by
      change (Circle.expLoop t * (1 * multiplier a₀ b₀ (legBase r)),
        cuffSlicePoint H (pantsLegCuff i r) (pantsLegHeight i r)) =
        (Circle.expLoop t * (collar H i a₀ b₀ (legParamBase r)).1,
          (collar H i a₀ b₀ (legParamBase r)).2)
      rw [hp]
  have hrhs : (((Path.refl (1 * multiplier a₀ b₀ (legBase r))).prod
      (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r))).map
        (ContinuousMap.id H.Bar).continuous).cast hp.symm.symm hp.symm.symm =
      ((Path.refl (1 * multiplier a₀ b₀ (legBase r))).prod
        (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r))).cast hp hp :=
    Path.ext <| funext fun _ ↦ rfl
  have hlhs : ((α.prod (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r))).map
      (ContinuousMap.id H.Bar).continuous).cast hp.symm.symm hp.symm.symm =
      (α.prod (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r))).cast hp hp :=
    Path.ext <| funext fun _ ↦ rfl
  rw [hlhs, hfib, hrhs] at hid
  rw [hloop]
  exact hid

/-- Decomposition of the `i`-th sheared collar image of `legSectionLoop r` in `H.Bar` when leg `r`
is reversed (`pantsLegReversed i r = true`). -/
private theorem collar_legSection_rev (H : KnotBarPiece) (i : Fin 2) (a₀ b₀ : ℤ) (r : Fin 3)
    (hrev : pantsLegReversed i r = true) :
    pathClass ((legSectionLoop r).map (collar_smooth H i a₀ b₀).continuous) =
      (pathClass (circleFiberAt (collar H i a₀ b₀ (legParamBase r)))) ^
        (PantsShear.boundaryExponent a₀ b₀ r) *
      (pathClass (((Path.refl (1 * multiplier a₀ b₀ (legBase r))).prod
        (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r))).cast
          (collar_legParamBase H i a₀ b₀ r) (collar_legParamBase H i a₀ b₀ r)))⁻¹ := by
  let hp := collar_legParamBase H i a₀ b₀ r
  let α : Path (1 * multiplier a₀ b₀ (legBase r)) (1 * multiplier a₀ b₀ (legBase r)) :=
    (Path.refl (1 : Circle)).mul (legMultiplierLoop a₀ b₀ r)
  have hdeg : Circle.degree α = PantsShear.boundaryExponent a₀ b₀ r := by
    rw [Circle.degree_mul, Circle.degree_refl, zero_add, degree_legMultiplierLoop]
  have hloop : (legSectionLoop r).map (collar_smooth H i a₀ b₀).continuous =
      (α.prod (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r)).symm).cast hp hp :=
    Path.ext <| funext fun t ↦ by
      change collar H i a₀ b₀ (1, (legLoop r t, 0)) =
        (1 * multiplier a₀ b₀ (legLoop r t),
          H.space.collar
            (H.space.boundary.cuffCollar (pantsLegCuff i r)
              (Circle.expLoop.symm t, pantsLegHeight i r), 0))
      have hleg := collar_leg H i a₀ b₀ r t 1 0
      simp only [hrev, ↓reduceIte] at hleg
      exact hleg.trans (Prod.ext (congrArg (1 * ·) (Circle.ext rfl)) rfl)
  have hid := congrArg (PathGroup.mapOfEq (ContinuousMap.id H.Bar)
    (show (ContinuousMap.id H.Bar)
      (1 * multiplier a₀ b₀ (legBase r), cuffSlicePoint H (pantsLegCuff i r) (pantsLegHeight i r)) =
      collar H i a₀ b₀ (legParamBase r) from hp.symm))
    (pathClass_prod_eq_circleFiberAt_zpow_mul α
      (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r)).symm)
  rw [map_mul, map_zpow, hdeg, PathGroup.mapOfEq_pathClass, PathGroup.mapOfEq_pathClass,
    PathGroup.mapOfEq_pathClass] at hid
  have hfib : ((circleFiberAt _).map (ContinuousMap.id H.Bar).continuous).cast
      hp.symm.symm hp.symm.symm = circleFiberAt (collar H i a₀ b₀ (legParamBase r)) :=
    Path.ext <| funext fun t ↦ by
      change (Circle.expLoop t * (1 * multiplier a₀ b₀ (legBase r)),
        cuffSlicePoint H (pantsLegCuff i r) (pantsLegHeight i r)) =
        (Circle.expLoop t * (collar H i a₀ b₀ (legParamBase r)).1,
          (collar H i a₀ b₀ (legParamBase r)).2)
      rw [hp]
  have hsymm : (((Path.refl (1 * multiplier a₀ b₀ (legBase r))).prod
      (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r)).symm).map
        (ContinuousMap.id H.Bar).continuous).cast hp.symm.symm hp.symm.symm =
      (((Path.refl (1 * multiplier a₀ b₀ (legBase r))).prod
        (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r))).cast hp hp).symm :=
    Path.ext <| funext fun _ ↦ rfl
  have hlhs : ((α.prod (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r)).symm).map
      (ContinuousMap.id H.Bar).continuous).cast hp.symm.symm hp.symm.symm =
      (α.prod (cuffSliceLoop H (pantsLegCuff i r) (pantsLegHeight i r)).symm).cast hp hp :=
    Path.ext <| funext fun _ ↦ rfl
  rw [hlhs, hfib, hsymm, pathClass_symm] at hid
  rw [hloop]
  exact hid

/-- The image in the attachment of a path inside the bar between two seam points. -/
noncomputable def barCollarPath (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i j : Fin 2) {p q : Domain}
    (γ : Path (collar H i (a i) (b i) p) (collar H j (a j) (b j) q)) :
    Path (seamMap S H a b i p) (seamMap S H a b j q) :=
  (γ.map (barMap S H a b).continuous).cast
    (barMap_collar_eq_seamMap S H a b i p).symm
    (barMap_collar_eq_seamMap S H a b j q).symm

/-- Follow the seam from the first self leg to the second and return across the bar. -/
noncomputable def seamSelfLoop (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Fin 2) (δ : Path (legParamBase 0) (legParamBase 1))
    (γ : Path (collar H i (a i) (b i) (legParamBase 0))
      (collar H i (a i) (b i) (legParamBase 1))) :
    Path (seamMap S H a b i (legParamBase 0)) (seamMap S H a b i (legParamBase 0)) :=
  (δ.map (seamMap S H a b i).continuous).trans (barCollarPath S H a b i i γ).symm

/-- **Geometric self-transport match equation (2.2) in `Space S H a b`**
(paper X l.615, 636–648, 746–760). For either seam `i : Fin 2` of `H` and any chosen path
`δ : Path (legParamBase 0) (legParamBase 1)` inside seam `i`'s parameter space `Domain`, there is
an explicit self-transport loop `τ` based at `seamMap S H a b i (legParamBase 0)` (travelling
along `δ` in seam `i` and returning across the self-match cuff collar `cuffCollar (i.castSucc)` in
`H.Bar`) such that:
1. `τ` commutes with the seam circle fiber `seamFiberClass S H a b i (legParamBase 0)`; and
2. `pathClass τ * seamLeg₀ * (pathClass τ)⁻¹ = seamFiber ^ (a i + b i) * seamLeg₁(δ)⁻¹`. -/
theorem selfTransport_legSection_eq_of_strip (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Fin 2) (δ : Path (legParamBase 0) (legParamBase 1)) :
    ∃ γ : Path (collar H i (a i) (b i) (legParamBase 0))
        (collar H i (a i) (b i) (legParamBase 1)),
      (∀ t, (γ t).2 = cuffAcrossPath H i.castSucc (-1) 1 t) ∧
      let τ := seamSelfLoop S H a b i δ γ
      Commute (pathClass τ) (seamFiberClass S H a b i (legParamBase 0)) ∧
      pathClass τ * seamLegClass S H a b i 0 * (pathClass τ)⁻¹ =
        (seamFiberClass S H a b i (legParamBase 0)) ^ (a i + b i) *
          (PathGroup.conjPath (δ.map (seamMap S H a b i).continuous)
            (seamLegClass S H a b i 1))⁻¹ := by
  let u₀ : Circle := 1 * multiplier (a i) (b i) (legBase 0)
  let u₁ : Circle := 1 * multiplier (a i) (b i) (legBase 1)
  let uPath : Path u₀ u₁ := (PathConnectedSpace.joined u₀ u₁).somePath
  have hp₀ : collar H i (a i) (b i) (legParamBase 0) =
      (u₀, cuffSlicePoint H i.castSucc (-1)) := collar_legParamBase H i (a i) (b i) 0
  have hp₁ : collar H i (a i) (b i) (legParamBase 1) =
      (u₁, cuffSlicePoint H i.castSucc 1) := collar_legParamBase H i (a i) (b i) 1
  let stripRaw : Path (u₀, cuffSlicePoint H i.castSucc (-1))
      (u₁, cuffSlicePoint H i.castSucc 1) :=
    uPath.prod (cuffAcrossPath H i.castSucc (-1) 1)
  let γ_bar : Path (collar H i (a i) (b i) (legParamBase 0))
      (collar H i (a i) (b i) (legParamBase 1)) :=
    stripRaw.cast hp₀ hp₁
  let τ := seamSelfLoop S H a b i δ γ_bar
  refine ⟨γ_bar, fun _ ↦ rfl, selfTransport_commute_seamFiber S H a b i δ γ_bar, ?_⟩
  have hleg0 := collar_legSection_pos H i (a i) (b i) 0 (by fin_cases i <;> rfl)
  have hleg1 := collar_legSection_rev H i (a i) (b i) 1 (by fin_cases i <;> rfl)
  have hexp0 : PantsShear.boundaryExponent (a i) (b i) 0 = a i := rfl
  have hexp1 : PantsShear.boundaryExponent (a i) (b i) 1 = b i := rfl
  rw [hexp0] at hleg0
  rw [hexp1] at hleg1
  let C₀ := pathClass (((Path.refl u₀).prod (cuffSliceLoop H i.castSucc (-1))).cast hp₀ hp₀)
  let C₁ := pathClass (((Path.refl u₁).prod (cuffSliceLoop H i.castSucc 1)).cast hp₁ hp₁)
  have hC_tr : PathGroup.conjPath γ_bar C₁ = C₀ := by
    have hraw := barCuffSlice_conjPath H i.castSucc (-1) 1 uPath
    rw [PathGroup.conjPath_pathClass] at hraw ⊢
    refine Eq.trans ?_ (pathClass_cast_eq hp₀ hraw)
    refine congrArg pathClass <| Path.ext <| funext fun t ↦ ?_
    simp only [Path.cast_coe, Path.trans_apply, Path.symm_apply, γ_bar, stripRaw]
  let F₀ := pathClass (circleFiberAt (collar H i (a i) (b i) (legParamBase 0)))
  let F₁ := pathClass (circleFiberAt (collar H i (a i) (b i) (legParamBase 1)))
  let L₀ := pathClass ((legSectionLoop 0).map (collar_smooth H i (a i) (b i)).continuous)
  let L₁ := pathClass ((legSectionLoop 1).map (collar_smooth H i (a i) (b i)).continuous)
  have hC₁_eq : C₁⁻¹ = F₁ ^ (-b i) * L₁ := by
    have h1 : L₁ = F₁ ^ (b i) * C₁⁻¹ := hleg1
    rw [h1, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have hL₀_bar : L₀ = F₀ ^ (a i + b i) * PathGroup.conjPath γ_bar (L₁⁻¹) := by
    have h1 : L₀ = F₀ ^ (a i) * C₀ := hleg0
    rw [h1, ← hC_tr, ← inv_inv C₁, map_inv, hC₁_eq, map_mul, map_zpow,
      conjPath_circleFiberAt γ_bar, mul_inv_rev, ← zpow_neg, neg_neg, ← map_inv]
    have hcomm : Commute (PathGroup.conjPath γ_bar L₁⁻¹) (F₀ ^ (b i)) :=
      ((circleFiberAt_commute _ _).zpow_left (b i)).symm
    rw [← mul_assoc, mul_assoc (F₀ ^ (a i)), hcomm.eq, ← mul_assoc, ← zpow_add]
  let φ₀ := PathGroup.mapOfEq (barMap S H a b)
    (barMap_collar_eq_seamMap S H a b i (legParamBase 0))
  have hpush := congrArg φ₀ hL₀_bar
  rw [map_mul, map_zpow, map_inv, map_inv, barMap_circleFiberAt_eq_seamFiberClass] at hpush
  have hφL₀ : φ₀ L₀ = seamLegClass S H a b i 0 := by
    rw [PathGroup.mapOfEq_pathClass]
    exact congrArg pathClass <| Path.ext <| funext fun t ↦
      barMap_collar_eq_seamMap S H a b i (legSectionLoop 0 t)
  let γS : Path (seamMap S H a b i (legParamBase 0)) (seamMap S H a b i (legParamBase 1)) :=
    (γ_bar.map (barMap S H a b).continuous).cast
      (barMap_collar_eq_seamMap S H a b i (legParamBase 0)).symm
      (barMap_collar_eq_seamMap S H a b i (legParamBase 1)).symm
  have hφL₁ : φ₀ (PathGroup.conjPath γ_bar L₁) =
      PathGroup.conjPath γS (seamLegClass S H a b i 1) := by
    rw [PathGroup.conjPath_pathClass, PathGroup.mapOfEq_pathClass, seamLegClass,
      PathGroup.conjPath_pathClass]
    refine congrArg pathClass <| Path.ext <| funext fun t ↦ ?_
    simp only [Path.cast_coe, Path.trans_apply, Path.map_coe, Path.symm_apply, γS, seamLegLoop,
      Function.comp_apply]
    split_ifs
    · rfl
    · exact barMap_collar_eq_seamMap S H a b i (legSectionLoop 1 _)
    · rfl
  rw [hφL₀, hφL₁] at hpush
  let δS := δ.map (seamMap S H a b i).continuous
  have hτ_eq : τ = δS.trans γS.symm := Path.ext <| funext fun _ ↦ rfl
  have hcommτ := selfTransport_commute_seamFiber S H a b i δ γ_bar
  have hcomm_pow : Commute (pathClass τ)
      ((seamFiberClass S H a b i (legParamBase 0)) ^ (a i + b i)) :=
    hcommτ.zpow_right (a i + b i)
  have hconj_leg1 : pathClass τ * (PathGroup.conjPath γS (seamLegClass S H a b i 1))⁻¹ *
      (pathClass τ)⁻¹ = (PathGroup.conjPath δS (seamLegClass S H a b i 1))⁻¹ := by
    rw [← PathGroup.conjPath_loop_apply, hτ_eq, map_inv, PathGroup.conjPath_trans,
      PathGroup.conjPath_symm, MulEquiv.symm_apply_apply]
  rw [hpush]
  calc pathClass τ *
        ((seamFiberClass S H a b i (legParamBase 0)) ^ (a i + b i) *
          (PathGroup.conjPath γS (seamLegClass S H a b i 1))⁻¹) * (pathClass τ)⁻¹
      = (pathClass τ * (seamFiberClass S H a b i (legParamBase 0)) ^ (a i + b i) *
          (pathClass τ)⁻¹) *
        (pathClass τ * (PathGroup.conjPath γS (seamLegClass S H a b i 1))⁻¹ *
          (pathClass τ)⁻¹) := by group
    _ = (seamFiberClass S H a b i (legParamBase 0)) ^ (a i + b i) *
          (PathGroup.conjPath δS (seamLegClass S H a b i 1))⁻¹ := by
        rw [hcomm_pow.eq, mul_inv_cancel_right, hconj_leg1]

/-- Self-transport compares the two based product sections, with the sum of the two
framing exponents (X l.615, 746–760). -/
theorem selfTransport_legSection_eq (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Fin 2) (δ : Path (legParamBase 0) (legParamBase 1)) :
    ∃ τ : Path (seamMap S H a b i (legParamBase 0)) (seamMap S H a b i (legParamBase 0)),
      Commute (pathClass τ) (seamFiberClass S H a b i (legParamBase 0)) ∧
      pathClass τ * seamLegClass S H a b i 0 * (pathClass τ)⁻¹ =
        (seamFiberClass S H a b i (legParamBase 0)) ^ (a i + b i) *
          (PathGroup.conjPath (δ.map (seamMap S H a b i).continuous)
            (seamLegClass S H a b i 1))⁻¹ := by
  obtain ⟨γ, -, hγ⟩ := selfTransport_legSection_eq_of_strip S H a b i δ
  exact ⟨seamSelfLoop S H a b i δ γ, hγ⟩

/-- **External cuff strip transport across `cuffCollar 2`** (paper X l.615): there is an explicit
path `γ_ext` in `Space S H a b` across `H.Bar` from seam `0` leg `2` to seam `1` leg `2` that
transports seam `1`'s circle fiber to seam `0`'s circle fiber and relates the two external leg
sections with circle winding `-(a 0 + b 0 + a 1 + b 1)`. -/
theorem externalTransport_legSection_eq_of_strip (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) :
    ∃ γ : Path (collar H 0 (a 0) (b 0) (legParamBase 2)) (collar H 1 (a 1) (b 1) (legParamBase 2)),
      (∀ t, (γ t).2 = cuffAcrossPath H 2 (-1) 1 t) ∧
      let γ_ext := barCollarPath S H a b 0 1 γ
      PathGroup.conjPath γ_ext (seamFiberClass S H a b 1 (legParamBase 2)) =
        seamFiberClass S H a b 0 (legParamBase 2) ∧
      seamLegClass S H a b 0 2 =
        (seamFiberClass S H a b 0 (legParamBase 2)) ^ (-(a 0 + b 0 + a 1 + b 1)) *
          (PathGroup.conjPath γ_ext (seamLegClass S H a b 1 2))⁻¹ := by
  let u₀ : Circle := 1 * multiplier (a 0) (b 0) (legBase 2)
  let u₁ : Circle := 1 * multiplier (a 1) (b 1) (legBase 2)
  let uPath : Path u₀ u₁ := (PathConnectedSpace.joined u₀ u₁).somePath
  have hp₀ : collar H 0 (a 0) (b 0) (legParamBase 2) =
      (u₀, cuffSlicePoint H 2 (-1)) := collar_legParamBase H 0 (a 0) (b 0) 2
  have hp₁ : collar H 1 (a 1) (b 1) (legParamBase 2) =
      (u₁, cuffSlicePoint H 2 1) := collar_legParamBase H 1 (a 1) (b 1) 2
  let stripRaw : Path (u₀, cuffSlicePoint H 2 (-1)) (u₁, cuffSlicePoint H 2 1) :=
    uPath.prod (cuffAcrossPath H 2 (-1) 1)
  let γ_bar : Path (collar H 0 (a 0) (b 0) (legParamBase 2))
      (collar H 1 (a 1) (b 1) (legParamBase 2)) :=
    stripRaw.cast hp₀ hp₁
  let γ_ext : Path (seamMap S H a b 0 (legParamBase 2)) (seamMap S H a b 1 (legParamBase 2)) :=
    (γ_bar.map (barMap S H a b).continuous).cast
      (barMap_collar_eq_seamMap S H a b 0 (legParamBase 2)).symm
      (barMap_collar_eq_seamMap S H a b 1 (legParamBase 2)).symm
  refine ⟨γ_bar, fun _ ↦ rfl, seamFiber_transport_across_bar S H a b 0 1 γ_bar, ?_⟩
  have hleg0 := collar_legSection_pos H 0 (a 0) (b 0) 2 rfl
  have hleg1 := collar_legSection_rev H 1 (a 1) (b 1) 2 rfl
  have hexp0 : PantsShear.boundaryExponent (a 0) (b 0) 2 = -(a 0 + b 0) := by
    simp [PantsShear.boundaryExponent]
    ring
  have hexp1 : PantsShear.boundaryExponent (a 1) (b 1) 2 = -(a 1 + b 1) := by
    simp [PantsShear.boundaryExponent]
    ring
  rw [hexp0] at hleg0
  rw [hexp1] at hleg1
  let C₀ := pathClass (((Path.refl u₀).prod (cuffSliceLoop H 2 (-1))).cast hp₀ hp₀)
  let C₁ := pathClass (((Path.refl u₁).prod (cuffSliceLoop H 2 1)).cast hp₁ hp₁)
  have hC_tr : PathGroup.conjPath γ_bar C₁ = C₀ := by
    have hraw := barCuffSlice_conjPath H 2 (-1) 1 uPath
    rw [PathGroup.conjPath_pathClass] at hraw ⊢
    refine Eq.trans ?_ (pathClass_cast_eq hp₀ hraw)
    refine congrArg pathClass <| Path.ext <| funext fun t ↦ ?_
    simp only [Path.cast_coe, Path.trans_apply, Path.symm_apply, γ_bar, stripRaw]
  let F₀ := pathClass (circleFiberAt (collar H 0 (a 0) (b 0) (legParamBase 2)))
  let F₁ := pathClass (circleFiberAt (collar H 1 (a 1) (b 1) (legParamBase 2)))
  let L₀ := pathClass ((legSectionLoop 2).map (collar_smooth H 0 (a 0) (b 0)).continuous)
  let L₁ := pathClass ((legSectionLoop 2).map (collar_smooth H 1 (a 1) (b 1)).continuous)
  have hC₁_eq : C₁⁻¹ = F₁ ^ (a 1 + b 1) * L₁ := by
    have h1 : L₁ = F₁ ^ (-(a 1 + b 1)) * C₁⁻¹ := hleg1
    rw [h1, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  have hL₀_bar : L₀ = F₀ ^ (-(a 0 + b 0 + a 1 + b 1)) * PathGroup.conjPath γ_bar (L₁⁻¹) := by
    have h1 : L₀ = F₀ ^ (-(a 0 + b 0)) * C₀ := hleg0
    rw [h1, ← hC_tr, ← inv_inv C₁, map_inv, hC₁_eq, map_mul, map_zpow,
      conjPath_circleFiberAt γ_bar, mul_inv_rev, ← zpow_neg, ← map_inv]
    have hcomm : Commute (PathGroup.conjPath γ_bar L₁⁻¹) (F₀ ^ (-(a 1 + b 1))) :=
      ((circleFiberAt_commute _ _).zpow_left (-(a 1 + b 1))).symm
    rw [← mul_assoc, mul_assoc (F₀ ^ (-(a 0 + b 0))), hcomm.eq, ← mul_assoc, ← zpow_add]
    congr 2
    ring
  let φ₀ := PathGroup.mapOfEq (barMap S H a b)
    (barMap_collar_eq_seamMap S H a b 0 (legParamBase 2))
  have hpush := congrArg φ₀ hL₀_bar
  rw [map_mul, map_zpow, map_inv, map_inv, barMap_circleFiberAt_eq_seamFiberClass] at hpush
  have hφL₀ : φ₀ L₀ = seamLegClass S H a b 0 2 := by
    rw [PathGroup.mapOfEq_pathClass]
    exact congrArg pathClass <| Path.ext <| funext fun t ↦
      barMap_collar_eq_seamMap S H a b 0 (legSectionLoop 2 t)
  have hφL₁ : φ₀ (PathGroup.conjPath γ_bar L₁) =
      PathGroup.conjPath γ_ext (seamLegClass S H a b 1 2) := by
    rw [PathGroup.conjPath_pathClass, PathGroup.mapOfEq_pathClass, seamLegClass,
      PathGroup.conjPath_pathClass]
    refine congrArg pathClass <| Path.ext <| funext fun t ↦ ?_
    simp only [Path.cast_coe, Path.trans_apply, Path.map_coe, Path.symm_apply, γ_ext, seamLegLoop,
      Function.comp_apply]
    split_ifs
    · rfl
    · exact barMap_collar_eq_seamMap S H a b 1 (legSectionLoop 2 _)
    · rfl
  rw [hφL₀, hφL₁] at hpush
  exact hpush

/-- The transported product fiber and external section satisfy the external strip equation
(X l.615, 750–756). -/
theorem externalTransport_legSection_eq (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    ∃ γ_ext : Path (seamMap S H a b 0 (legParamBase 2)) (seamMap S H a b 1 (legParamBase 2)),
      PathGroup.conjPath γ_ext (seamFiberClass S H a b 1 (legParamBase 2)) =
        seamFiberClass S H a b 0 (legParamBase 2) ∧
      seamLegClass S H a b 0 2 =
        (seamFiberClass S H a b 0 (legParamBase 2)) ^ (-(a 0 + b 0 + a 1 + b 1)) *
          (PathGroup.conjPath γ_ext (seamLegClass S H a b 1 2))⁻¹ := by
  obtain ⟨γ, -, hγ⟩ := externalTransport_legSection_eq_of_strip S H a b
  exact ⟨barCollarPath S H a b 0 1 γ, hγ⟩

/-! ### Self-cuff decomposition for normal-generation collapse -/

/-- Each self cuff class `H.barCuffClass i.castSucc` (`i : Fin 2`) is conjugate in `H.Bar` to a
combination of the circle fiber and the positive leg-`0` collar loop on seam `i`. -/
theorem barCuffClass_castSucc_eq_conj (H : KnotBarPiece) (a b : Fin 2 → ℤ) (i : Fin 2) :
    ∃ η : Path H.barBasepoint (collar H i (a i) (b i) (legParamBase 0)),
      H.barCuffClass i.castSucc =
        PathGroup.conjPath η
          ((pathClass (circleFiberAt (collar H i (a i) (b i) (legParamBase 0)))) ^ (-a i) *
            pathClass ((legSectionLoop 0).map (collar_smooth H i (a i) (b i)).continuous)) := by
  let u₀ : Circle := 1 * multiplier (a i) (b i) (legBase 0)
  let uPath : Path (1 : Circle) u₀ := (PathConnectedSpace.joined 1 u₀).somePath
  have h0eq : H.space.collar (H.space.boundary.cuff i.castSucc 1, 0) =
      cuffSlicePoint H i.castSucc 0 :=
    congrArg (fun b ↦ H.space.collar (b, 0)) (H.space.boundary.cuffCollar_zero i.castSucc 1).symm
  let tail₀ : Path H.space.basepoint (cuffSlicePoint H i.castSucc 0) :=
    (H.space.tail i.castSucc).cast rfl h0eq.symm
  let tailPath : Path H.space.basepoint (cuffSlicePoint H i.castSucc (-1)) :=
    tail₀.trans (cuffAcrossPath H i.castSucc 0 (-1))
  have hp₀ : collar H i (a i) (b i) (legParamBase 0) =
      (u₀, cuffSlicePoint H i.castSucc (-1)) := collar_legParamBase H i (a i) (b i) 0
  let η : Path H.barBasepoint (collar H i (a i) (b i) (legParamBase 0)) :=
    (uPath.prod tailPath).cast rfl hp₀
  refine ⟨η, ?_⟩
  have hleg0 := collar_legSection_pos H i (a i) (b i) 0 (by fin_cases i <;> rfl)
  have hexp0 : PantsShear.boundaryExponent (a i) (b i) 0 = a i := rfl
  rw [hexp0] at hleg0
  let C₀ := pathClass (((Path.refl u₀).prod (cuffSliceLoop H i.castSucc (-1))).cast hp₀ hp₀)
  have hC₀_eq : (pathClass (circleFiberAt (collar H i (a i) (b i) (legParamBase 0)))) ^ (-a i) *
      pathClass ((legSectionLoop 0).map (collar_smooth H i (a i) (b i)).continuous) = C₀ := by
    rw [hleg0, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
    exact rfl
  rw [hC₀_eq, PathGroup.conjPath_pathClass]
  have hpt_prod : ((η.trans (((Path.refl u₀).prod (cuffSliceLoop H i.castSucc (-1))).cast
        hp₀ hp₀)).trans η.symm) =
      ((uPath.trans (Path.refl u₀)).trans uPath.symm).prod
        ((tailPath.trans (cuffSliceLoop H i.castSucc (-1))).trans tailPath.symm) :=
    Path.ext <| funext fun t ↦ by
      simp only [η, Path.trans_apply, Path.cast_coe, Path.symm_apply, Path.prod_coe]
      split_ifs <;> rfl
  rw [hpt_prod]
  have hu_hom : ((uPath.trans (Path.refl u₀)).trans uPath.symm).Homotopic (Path.refl 1) :=
    ((Path.Homotopic.trans_refl uPath).hcomp (Path.Homotopic.refl uPath.symm)).trans
      (Path.Homotopic.trans_symm uPath)
  have htail_eq : pathClass ((tailPath.trans (cuffSliceLoop H i.castSucc (-1))).trans
        tailPath.symm) = H.space.cuffClass i.castSucc := by
    have htr : PathGroup.conjPath (cuffAcrossPath H i.castSucc 0 (-1))
        (pathClass (cuffSliceLoop H i.castSucc (-1))) =
        pathClass (cuffSliceLoop H i.castSucc 0) :=
      conjPath_eq_of_homotopic (cuffSliceLoop_transport H i.castSucc 0 (-1))
    have hconj0 := congrArg (PathGroup.conjPath tail₀) htr
    rw [← PathGroup.conjPath_trans, PathGroup.conjPath_pathClass,
      PathGroup.conjPath_pathClass] at hconj0
    change pathClass ((tailPath.trans (cuffSliceLoop H i.castSucc (-1))).trans tailPath.symm) = _
      at hconj0
    rw [hconj0]
    refine congrArg pathClass <| Path.ext <| funext fun t ↦ ?_
    simp only [tail₀, CollaredGenusTwoEnd.basedCuff, cuffSliceLoop_zero_eq_cuffLoop,
      Path.trans_apply, Path.cast_coe, Path.symm_apply]
  have htail_hom : ((tailPath.trans (cuffSliceLoop H i.castSucc (-1))).trans
      tailPath.symm).Homotopic (H.space.basedCuff i.castSucc) :=
    pathClass_eq_iff.mp htail_eq
  exact (pathClass_eq (homotopic_prod hu_hom htail_hom)).symm

end BarAttachment

end ExoticS4.KnotBar
