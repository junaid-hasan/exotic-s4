/- Boundary constraints on oriented comparison foams (F l.1213–1219, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.DotTransport

/-!
# A boundary constraint on comparison foams

The shaded category has fixed boundary pigments. Its comparison with oriented
red/blue foams (F l.1213–1219, 1272–1283; BHPW §4.2, l.1136–1171) must retain
the boundary convention. In particular, reversing an oriented blue facet cannot
be implemented by a nonzero shaded foam that fixes the boundary pigments and
intertwines a boundary dot with its negative.

This is an obstruction in the existing shaded category, not an obstruction to
the signed tangle movie functor. The red/blue comparison category and its
evaluation have not been constructed. Closed-circle comparisons have no marked
boundary and are outside the statement below.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Web

variable {C E E' : Type} {R : Type*} [CommRing R]
  [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
  [Invertible (2 : R)] (P : Pigments R)

omit [Fintype E] [DecidableEq E] in
/-- A dot has a unit eigenvalue in the pigment ring, including rings with zero
divisors (F l.1220–1226). No injectivity of ground coefficients is needed. -/
theorem dot_isUnit (a : E) (σ : E → Bool) : IsUnit (P.dot a σ) :=
  (isUnit_of_invertible (⅟(2 : R))).mul ((P.r (σ a)).isUnit.pow 2)

omit [Fintype E'] [DecidableEq E'] in
/-- Left multiplication by a marked dot is injective on matrices supported on
the source states (F l.1220–1226). -/
theorem Supported.dotMat_mul_eq_zero_iff {W : Web C E} {W' : Web C E'}
    {M : Matrix (E → Bool) (E' → Bool) R} (hM : Supported W W' M) (a : E) :
    W.dotMat P a ⬝ M = 0 ↔ M = 0 := by
  refine ⟨fun h => ?_, fun h => by simp only [h, Matrix.mul_zero]⟩
  ext σ τ
  by_contra hn
  have he := congrArg (fun N => N σ τ) h
  simp only [dotMat, Matrix.diagonal_mul, chi_pos (hM σ τ hn).1, one_mul,
    Matrix.zero_apply] at he
  exact hn ((dot_isUnit P a σ).mul_right_eq_zero.mp he)

/-- If the marked pigment is preserved, a comparison with the negative target
dot is zero. This is the boundary constraint for BHPW (2.12), l.532–536,
in the fixed shading of F l.1213–1219. -/
theorem Supported.eq_zero_of_neg_dotMat {W : Web C E} {W' : Web C E'}
    {M : Matrix (E → Bool) (E' → Bool) R} (hM : Supported W W' M) (a : E) (b : E')
    (hcolour : ∀ σ τ, M σ τ ≠ 0 → σ a = τ b)
    (hanti : W.dotMat P a ⬝ M = -(M ⬝ W'.dotMat P b)) : M = 0 := by
  have he : W.dotMat P a ⬝ M = -(W.dotMat P a ⬝ M) :=
    hanti.trans (congrArg Neg.neg (hM.dotMat_of_eq P a b hcolour).symm)
  apply (hM.dotMat_mul_eq_zero_iff P a).mp
  ext σ τ
  apply (isUnit_of_invertible (2 : R)).mul_right_eq_zero.mp
  simpa only [Matrix.add_apply, Matrix.zero_apply, ← two_mul] using
    congrArg (fun N => N σ τ) (eq_neg_iff_add_eq_zero.mp he)

/-- A shaded comparison negating the dot at a fixed outgoing boundary end is
zero (F l.1213–1219; BHPW (2.12), l.532–536). -/
theorem Supported.eq_zero_of_neg_dotMat_bdOut {W : Web C E} {W' : Web C E'}
    {M : Matrix (E → Bool) (E' → Bool) R} (hM : Supported W W' M) (c : C)
    (hanti : W.dotMat P (W.out c) ⬝ M = -(M ⬝ W'.dotMat P (W'.out c))) : M = 0 :=
  hM.eq_zero_of_neg_dotMat P _ _ (fun σ τ h => congrFun (hM σ τ h).2.2.1 c) hanti

/-- The same boundary constraint at an incoming end (F l.1213–1219;
BHPW (2.12), l.532–536). -/
theorem Supported.eq_zero_of_neg_dotMat_bdIn {W : Web C E} {W' : Web C E'}
    {M : Matrix (E → Bool) (E' → Bool) R} (hM : Supported W W' M) (c : C)
    (hanti : W.dotMat P (W.next (W.out c)) ⬝ M =
      -(M ⬝ W'.dotMat P (W'.next (W'.out c)))) : M = 0 :=
  hM.eq_zero_of_neg_dotMat P _ _ (fun σ τ h => congrFun (hM σ τ h).2.2.2 c) hanti

end ExoticS4.Gl2.Tangle.Web

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory Web

variable {C : Type} {R : Type*} [CommRing R] {P : Pigments R}
  {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- A generated foam cannot reverse a fixed outgoing boundary dot unless it
vanishes, in any quantum degree (F l.1213–1219, 1272–1283). -/
theorem eq_zero_of_neg_dotMat_bdOut {X Y : FoamCat P k C} (f : X ⟶ Y) (c : C)
    (hanti : X.web.dotMat P (X.web.out c) ⬝ f.val =
      -(f.val ⬝ Y.web.dotMat P (Y.web.out c))) : f = 0 :=
  hom_ext (f.property.supported.eq_zero_of_neg_dotMat_bdOut P c hanti)

/-- The corresponding statement at a fixed incoming boundary end
(F l.1213–1219, 1272–1283). -/
theorem eq_zero_of_neg_dotMat_bdIn {X Y : FoamCat P k C} (f : X ⟶ Y) (c : C)
    (hanti : X.web.dotMat P (X.web.next (X.web.out c)) ⬝ f.val =
      -(f.val ⬝ Y.web.dotMat P (Y.web.next (Y.web.out c)))) : f = 0 :=
  hom_ext (f.property.supported.eq_zero_of_neg_dotMat_bdIn P c hanti)

/-- There is no shaded isomorphism that negates a dot at a fixed outgoing
boundary end over a nonzero pigment ring. The red/blue comparison of
BHPW §4.2 (l.1136–1171) must account for its boundary convention when used
in F l.1272–1283. -/
theorem iso_not_neg_dotMat_bdOut [Nontrivial R] {X Y : FoamCat P k C}
    (e : X ≅ Y) (c : C) :
    X.web.dotMat P (X.web.out c) ⬝ e.hom.val ≠
      -(e.hom.val ⬝ Y.web.dotMat P (Y.web.out c)) := by
  intro hanti
  have hf := eq_zero_of_neg_dotMat_bdOut e.hom c hanti
  have hid : (𝟙 X : X ⟶ X) = 0 :=
    e.hom_inv_id.symm.trans (by simp only [hf, Limits.zero_comp])
  have he := congrArg
    (fun f : X ⟶ X => f.val (fun _ => false) (fun _ => false)) hid
  have hadm : X.web.Adm (fun _ => false) := fun _ _ => rfl
  simp only [id_val, zero_val, proj_apply_self, chi_pos hadm, Matrix.zero_apply] at he
  exact one_ne_zero he

end ExoticS4.Gl2.Tangle.FoamCat
