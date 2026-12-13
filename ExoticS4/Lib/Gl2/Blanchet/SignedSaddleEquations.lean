module

public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleClosureModel
/-!
# The signed red saddle equations

Compute the full ordered binding contraction of the elementary closures
in BHPW (2.10), l.514–523, and apply the arbitrary-closure expansion.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

open TauCeti.CircleAlgebra
open scoped BigOperators QuadraticAlgebra


private theorem prod_fiber {A : Type*} {M : Type*} [Fintype A] [CommMonoid M]
    (p : A → Prop) (g : A → M) [DecidablePred p] [Fintype {b // p b}] :
    (∏ b : {b // p b}, g b.val) = ∏ b, if p b then g b else 1 := by
  classical
  exact (Finset.prod_subtype (Finset.univ.filter p)
    (by simp) g).symm.trans (Finset.prod_filter _ _)

private theorem sum_arrow_two {A : Type*} {M : Type*} [Fintype A]
    [AddCommMonoid M] [Fintype (Fin 2 → A)]
    (f : (Fin 2 → A) → M) : ∑ i, f i = ∑ a, ∑ b, f ![a, b] := by
  exact ((finTwoArrowEquiv A).symm.sum_comp f).symm.trans (Fintype.sum_prod_type _)

open Classical in
private theorem sum_curry {A : Type*} {B : Type*} {C : Type*} {M : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid M] [source : Fintype (A × B → C)] (f : (A × B → C) → M) :
    ∑ i, f i = ∑ i : A → B → C, f (Function.uncurry i) :=
  ((Equiv.curry A B C).symm.sum_comp f).symm

private theorem sum_arrow_one {A : Type*} {M : Type*} [Fintype A]
    [AddCommMonoid M] [Fintype (Fin 1 → A)]
    (f : (Fin 1 → A) → M) : ∑ i, f i = ∑ a, f (fun _ => a) :=
  ((Equiv.funUnique (Fin 1) A).symm.sum_comp f).symm

open Classical in
private theorem blueState_full (R : Type*) [CommRing R] {B : Type} [Fintype B]
    (S : FacetSurface B) (d : S.Component → ℕ) (i : B → Fin 2) :
    S.blueState R d i = ∏ K, blueTrace R
      (blueHandle R ^ S.genus K * RankTwo.x R ^ d K *
        ∏ b : B, if S.boundary b = K then blueDual R (i b) else 1) := by
  classical
  unfold FacetSurface.blueState blueStateCoefficient
  refine Finset.prod_congr rfl (fun K _ => ?_)
  exact congrArg (fun p => blueTrace R (blueHandle R ^ S.genus K * RankTwo.x R ^ d K * p))
    (prod_fiber (fun b => S.boundary b = K) (fun b => blueDual R (i b)))
/-- Both finite signed saddle equations, including every independent blue
basis decoration over the full equivariant ring (BHPW (2.10), l.514–523). -/
theorem closureModel_eval_signed (R : Type*) [CommRing R] (t c : Bool)
    (d : Fin 3 → Fin 2) :
    (closureModel false t c d).eval R =
      (if c then 1 else -1) * (closureModel true t c d).eval R := by
  cases t <;> cases c
  all_goals
    classical
    unfold closureModel
    simp only [ClosedPrefoam.eval, FacetSurface.redState, blueState_full,
      redStateCoefficient, FacetSurface.boundaryCount]
    simp only [SewnIndex, ↓dreduceIte, Bool.or_self, Bool.false_eq_true, BindingIndex,
      modelAttachment, sewnLabel, ↓reduceIte, Fin.eta, sideDisk, redLabel, Fin.isValue,
      Sum.elim_inl, decide_eq_true_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, zero_add,
      Fin.prod_univ_two, Fin.mk_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, Fin.mk_eq_one,
      ite_eq_left_iff, zero_ne_one, Decidable.not_not, pow_zero, sewnDotCount_eq, ↓reduceDIte,
      one_mul, blueLabel, Bool.bne_false, Bool.not_false, Fintype.prod_prod_type, mul_ite,
      ite_mul, mul_one, Finset.prod_ite_irrel, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ,
      Fin.prod_univ_three, Fin.reduceEq, Bool.or_false, Finset.univ_unique, Fin.default_eq_zero,
      Bool.true_eq_false, Fin.zero_eta, Fin.val_eq_zero, decide_false, Finset.filter_const,
      Finset.prod_singleton, Finset.card_singleton, Nat.reduceAdd, even_two, Even.neg_pow,
      one_pow, Fin.val_eq_zero_iff, pow_ite, Bool.not_true, decide_eq_false_iff_not, ite_not,
      Fin.mk_one, Finset.prod_const_one, neg_mul, Bool.bne_true, Bool.not_eq_eq_eq_not,
      Bool.or_true, Finset.card_univ, Fintype.card_fin]
    rw [sum_curry (A := Fin 2) (B := Fin 2) (C := Fin 2) (source := _)]
    rw [sum_curry (A := Fin 1) (B := Fin 2) (C := Fin 2) (source := _)]
    simp [Finset.univ_fin2, sum_arrow_one, sum_arrow_two,
      Function.uncurry, blueDual_zero, blueDual_one]
    norm_num [Finset.filter_insert, seam_coordinates]
    simp [blueTrace, RankTwo.sphereTrace_apply, e_def, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_mul, pow_add]
    norm_num [Finset.filter_singleton, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    ring

/-- The signed saddle equation holds against every compatible closing
prefoam, retaining its arbitrary genera, dots and internal bindings
(BHPW (2.10), l.514–523; Theorem 2.13, l.774). -/
theorem foam_eval_signed (R : Type*) [CommRing R] (c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G) :
    ((foam false c).closedWebComposite G h).eval R =
      (if c then 1 else -1) *
        ((foam true c).closedWebComposite G
          (fun v j => (foam_blueCornersCompatible true false c v j).trans (h v j))).eval R := by
  rw [foam_eval_sum_model R false c G h, foam_eval_sum_model R true c G h]
  simp_rw [closureModel_eval_signed]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

/-- Positive red saddle equation in every arbitrary compatible closure
(BHPW (2.10), l.514–523; Theorem 2.13, l.774). -/
theorem foam_eval_positive (R : Type*) [CommRing R] (G : WebPrefoam web)
    (h : (foam false true).BlueCornersCompatible G) :
    ((foam false true).closedWebComposite G h).eval R =
      ((foam true true).closedWebComposite G
        (fun v j => (foam_blueCornersCompatible true false true v j).trans (h v j))).eval R := by
  simpa using foam_eval_signed R true G h

/-- Negative red saddle equation in every arbitrary compatible closure
(BHPW (2.10), l.514–523; Theorem 2.13, l.774). -/
theorem foam_eval_negative (R : Type*) [CommRing R] (G : WebPrefoam web)
    (h : (foam false false).BlueCornersCompatible G) :
    ((foam false false).closedWebComposite G h).eval R =
      -((foam true false).closedWebComposite G
        (fun v j => (foam_blueCornersCompatible true false false v j).trans (h v j))).eval R := by
  simpa using foam_eval_signed R false G h

end ExoticS4.Gl2.Blanchet.SignedSaddle
