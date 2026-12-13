module

public import ExoticS4.Paper.Manifold.KnotBarPiece
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# The actual fundamental group of a knot bar

The bar in X l.652–656 and l.857–898 is the product `S¹ × H`. We compute its actual
path-order fundamental group, preserving the positive circle orientation and the
based geometric cuff loops. The geometric `H` and its marked comparison with (2.6)
are still supplied by `KnotBarPiece`; this file does not construct an unknot or satellite.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

namespace ExoticS4.KnotBar

variable {X : Type*} [TopologicalSpace X]

/-- The fundamental group of a circle times a space, in path order. Two inversions on the circle
cancel, so a positive circle loop gives `+1`, rather than the convention from
`pathGroupEquiv`, which reverses marked paths (X l.736). -/
noncomputable def circleProductPathGroupEquiv (x : X) :
    PathGroup (Circle × X) (1, x) ≃* Multiplicative ℤ × PathGroup X x :=
  pathGroupEquiv.trans ((FundamentalGroup.prodMulEquiv 1 x).trans
    (((Circle.fundamentalGroupMulEquiv 1).trans (MulEquiv.inv (Multiplicative ℤ))).prodCongr
      pathGroupEquiv.symm))

/-- The first coordinate is the actual positive winding number, and the second is
exactly the projected path class in `H` (X l.652–656). -/
theorem circleProductPathGroupEquiv_pathClass (x : X)
    (γ : Path (1, x) (1, x)) :
    circleProductPathGroupEquiv x (pathClass γ) =
      (Multiplicative.ofAdd (Circle.degree (γ.map continuous_fst)),
        pathClass (γ.map continuous_snd)) := by
  simp only [circleProductPathGroupEquiv, MulEquiv.trans_apply,
    pathGroupEquiv_pathClass, FundamentalGroup.prodMulEquiv_apply,
    TauCeti.FundamentalGroup.map_fromPath]
  change (((Circle.fundamentalGroupMulEquiv 1)
    (FundamentalGroup.fromPath (.mk (γ.symm.map continuous_fst))))⁻¹,
    pathClass (γ.symm.map continuous_snd).symm) = _
  simp only [← Path.map_symm, Circle.fundamentalGroupMulEquiv_fromPath,
    Circle.degree_symm, ofAdd_neg, inv_inv, Path.symm_symm]

/-- Product loops retain their two marked classes (X l.652–656). -/
theorem circleProductPathGroupEquiv_prod (x : X) (α : Path (1 : Circle) 1)
    (β : Path x x) :
    circleProductPathGroupEquiv x (pathClass (α.prod β)) =
      (Multiplicative.ofAdd (Circle.degree α), pathClass β) :=
  circleProductPathGroupEquiv_pathClass x (α.prod β)

/-- The positive fiber loop based at any point of a circle times a space (X l.652–656). -/
noncomputable def circleFiberAt (p : Circle × X) : Path p p :=
  ((Circle.expLoop.mul (Path.refl p.1)).prod (Path.refl p.2)).cast
    (Prod.ext (one_mul p.1).symm rfl) (Prod.ext (one_mul p.1).symm rfl)

/-- A circle times a space transports its positively oriented fiber along every path,
including paths with a varying circle coordinate (X l.746–760). This is an actual
path homotopy and does not assume a seam-side identification. -/
theorem circleFiberAt_transport {p q : Circle × X} (γ : Path p q) :
    ((circleFiberAt p).trans γ).Homotopic (γ.trans (circleFiberAt q)) := by
  refine homotopic_of_square
    ⟨fun st ↦ (Circle.expLoop st.1 * (γ st.2).1, (γ st.2).2),
      ((Circle.expLoop.continuous.comp continuous_fst).mul
        ((continuous_fst.comp γ.continuous).comp continuous_snd)).prodMk
        ((continuous_snd.comp γ.continuous).comp continuous_snd)⟩
    (circleFiberAt p) γ γ (circleFiberAt q) ?_ ?_ ?_ ?_
  all_goals simp [circleFiberAt, Path.prod_coe, Path.mul_apply]

/-- The actual fiber transport relation survives every continuous attachment map
(X l.718–732, 746–760). -/
theorem circleFiberAt_transport_map {Y : Type*} [TopologicalSpace Y]
    (f : C(Circle × X, Y)) {p q : Circle × X} (γ : Path p q) :
    (((circleFiberAt p).map f.continuous).trans (γ.map f.continuous)).Homotopic
      ((γ.map f.continuous).trans ((circleFiberAt q).map f.continuous)) := by
  simpa only [Path.map_trans] using (circleFiberAt_transport γ).map f

namespace KnotBarPiece

/-- The product basepoint for the bar's actual fundamental group (X l.857–888). -/
noncomputable abbrev barBasepoint (H : KnotBarPiece) : H.Bar := (1, H.space.basepoint)

/-- The positive circle-fiber loop in the actual four-dimensional bar. -/
noncomputable def barFiberLoop (H : KnotBarPiece) :
    Path H.barBasepoint H.barBasepoint :=
  Circle.expLoop.prod (Path.refl H.space.basepoint)

/-- A marked cuff loop in the actual bar, based by the specified geometric tail. -/
noncomputable def barCuffLoop (H : KnotBarPiece) (r : Fin 3) :
    Path H.barBasepoint H.barBasepoint :=
  (Path.refl 1).prod (H.space.basedCuff r)

/-- The actual positive circle class. -/
noncomputable def barFiberClass (H : KnotBarPiece) : PathGroup H.Bar H.barBasepoint :=
  pathClass H.barFiberLoop

/-- The actual based cuff class. The self circles are `0,1`, and the external cuff is `2`. -/
noncomputable def barCuffClass (H : KnotBarPiece) (r : Fin 3) :
    PathGroup H.Bar H.barBasepoint := pathClass (H.barCuffLoop r)

/-- The actual bar group is `ℤ × π₁ H`, with the circle positively oriented. -/
noncomputable def barGroupEquiv (H : KnotBarPiece) :
    PathGroup H.Bar H.barBasepoint ≃*
      Multiplicative ℤ × PathGroup H.space.carrier H.space.basepoint :=
  circleProductPathGroupEquiv H.space.basepoint

/-- The marked handle bar has the group `ℤ × (F(a,b) *_{ab=μ} π₁ E(K))`
of X l.857–888. The three-dimensional comparison is the explicit input in `H`. -/
noncomputable def barPresentationEquiv (H : KnotBarPiece) :
    PathGroup H.Bar H.barBasepoint ≃*
      Multiplicative ℤ × Pi1.KnotBarGroup H.knotGroup H.meridian :=
  H.barGroupEquiv.trans ((MulEquiv.refl _).prodCongr H.groupEquiv)

/-- The actual positive circle loop represents the positive generator of `ℤ`. -/
@[simp] theorem barGroupEquiv_fiber (H : KnotBarPiece) :
    H.barGroupEquiv H.barFiberClass = (Multiplicative.ofAdd (1 : ℤ), 1) := by
  simpa only [barGroupEquiv, barFiberClass, barFiberLoop, barBasepoint, Circle.degree_expLoop,
    pathClass_refl] using circleProductPathGroupEquiv_prod H.space.basepoint
      Circle.expLoop (Path.refl H.space.basepoint)

/-- Each actual cuff lies in the `H` factor, with exactly its geometric basing. -/
@[simp] theorem barGroupEquiv_cuff (H : KnotBarPiece) (r : Fin 3) :
    H.barGroupEquiv (H.barCuffClass r) = (1, H.space.cuffClass r) := by
  simpa only [barGroupEquiv, barCuffClass, barCuffLoop, Circle.degree_refl,
    ofAdd_zero, CollaredGenusTwoEnd.cuffClass] using
      circleProductPathGroupEquiv_prod H.space.basepoint (Path.refl 1) (H.space.basedCuff r)

/-- The actual positive fiber and the two actual self cuffs normally generate the
four-dimensional bar group, as required in Proposition 2.3 (X l.897–898). -/
theorem bar_normallyGenerated (H : KnotBarPiece) :
    Subgroup.normalClosure {H.barFiberClass, H.barCuffClass 0, H.barCuffClass 1} = ⊤ := by
  apply Subgroup.map_injective (f := H.barGroupEquiv.toMonoidHom) H.barGroupEquiv.injective
  simp only [Subgroup.map_normalClosure _ H.barGroupEquiv.toMonoidHom
    H.barGroupEquiv.surjective, Subgroup.map_top_of_surjective
    H.barGroupEquiv.toMonoidHom H.barGroupEquiv.surjective, Set.image_insert_eq,
    Set.image_singleton, MulEquiv.coe_toMonoidHom, barGroupEquiv_fiber, barGroupEquiv_cuff]
  simpa only [Set.image_insert_eq, Set.image_singleton] using
    Pi1.normalClosure_circle_prod H.normallyGenerated

/-- The actual circle fiber commutes with every element of the actual bar group
(X l.746–760), independently of any seam-side coordinate identification. -/
theorem barFiberClass_commute (H : KnotBarPiece)
    (g : PathGroup H.Bar H.barBasepoint) : Commute H.barFiberClass g := by
  apply (commute_map_iff H.barGroupEquiv.injective).mp
  simpa only [barGroupEquiv_fiber] using
    (Commute.all (Multiplicative.ofAdd (1 : ℤ)) (H.barGroupEquiv g).1).prod
      (Commute.one_left (H.barGroupEquiv g).2)

/-- This is the same positive fiber loop used in the geometric transport square. -/
theorem barFiberLoop_eq_circleFiberAt (H : KnotBarPiece) :
    H.barFiberLoop = circleFiberAt H.barBasepoint :=
  Path.ext (funext fun _ ↦ Prod.ext (mul_one _).symm rfl)

/-- Once the actual fiber and both actual self cuffs die in an exterior group,
the entire bar image dies (Proposition 2.3, X l.897–898). -/
theorem bar_hom_eq_one {G : Type*} [Group G] (H : KnotBarPiece)
    (φ : PathGroup H.Bar H.barBasepoint →* G)
    (hf : φ H.barFiberClass = 1) (ha : φ (H.barCuffClass 0) = 1)
    (hb : φ (H.barCuffClass 1) = 1) (g : PathGroup H.Bar H.barBasepoint) : φ g = 1 :=
  Pi1.hom_eq_one_of_normalClosure φ H.bar_normallyGenerated
    (by simpa only [Set.forall_mem_insert, Set.forall_mem_singleton] using ⟨hf, ha, hb⟩) g

end KnotBarPiece

end ExoticS4.KnotBar
