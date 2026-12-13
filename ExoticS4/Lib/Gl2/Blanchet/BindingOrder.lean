module

public import ExoticS4.Lib.Gl2.Blanchet.ClosedPrefoam
import Mathlib.Tactic.FinCases

/-!
# Binding order in the closed Blanchet evaluation

BHPW Figure 1, l.465–487, orders the two blue sides of each binding.
We compute the effect of reversing any set of these orders on the full
contraction (2.23), l.730–747. If both sides belong to one connected blue
facet, the state sum vanishes by cancellation, including in characteristic
two. These are identities for the abstract cut surfaces used in F
l.1213–1219, before imposing embedded foam relations.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra

variable (R : Type*) [CommRing R]

/-- Relabeling the blue boundary circles and their basis indices together
preserves every connected factor of the blue state (BHPW (2.23), l.730–747). -/
theorem FacetSurface.blueState_reindex {B : Type} [Fintype B] (S : FacetSurface B)
    (dots : S.Component → ℕ) (σ : Equiv.Perm B) (i : B → Fin 2) :
    ({ S with boundary := S.boundary ∘ σ } : FacetSurface B).blueState R dots (i ∘ σ) =
      S.blueState R dots i := by
  classical
  apply Finset.prod_congr rfl
  intro K _
  let e : {b // S.boundary (σ b) = K} ≃ {b // S.boundary b = K} :=
    σ.subtypeEquiv (fun _ => Iff.rfl)
  exact blueStateCoefficient_reindex R (S.genus K) (dots K) e (fun b => i b.val)

namespace ClosedPrefoam

variable (F : ClosedPrefoam)

open Classical in
/-- Interchange the positive and negative circles precisely at the bindings
in `S` (BHPW Figure 1, l.465–487). -/
def swapSides (S : Finset F.Binding) : Equiv.Perm (F.Binding × Fin 2) :=
  Equiv.prodCongrRight fun s => if s ∈ S then Equiv.swap 0 1 else Equiv.refl _

/-- Reverse the indicated binding orders, keeping all genera, dots and red
attachments fixed (BHPW Figure 1, l.465–487, and (2.23), l.730–747). -/
def reverseBindings (S : Finset F.Binding) : ClosedPrefoam :=
  { F with blue := { F.blue with boundary := F.blue.boundary ∘ F.swapSides S } }

private def bindingProduct (i : F.Binding × Fin 2 → Fin 2) : Coeff R :=
  ∏ s : F.Binding, seam R (RankTwo.basis R (i (s, 0))) (RankTwo.basis R (i (s, 1))) 1

private theorem bindingProduct_swapSides (S : Finset F.Binding) (i : F.Binding × Fin 2 → Fin 2) :
    F.bindingProduct R (i ∘ F.swapSides S) = (-1) ^ S.card * F.bindingProduct R i := by
  classical
  have h : (-1 : Coeff R) ^ S.card = ∏ s : F.Binding, if s ∈ S then -1 else 1 := by
    rw [Finset.prod_ite_mem_eq S (fun _ => (-1 : Coeff R)), Finset.prod_const]
  unfold bindingProduct
  rw [h, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  by_cases hs : s ∈ S
  · simp only [Function.comp_apply, swapSides, Equiv.prodCongrRight_apply, hs, ite_true,
      Equiv.swap_apply_left, Equiv.swap_apply_right, neg_one_mul]
    exact seam_swap R _ _ _
  · simp [swapSides, hs]

/-- Reversing the order at each of `n` binding circles multiplies the closed
evaluation by `(-1)^n` over the full equivariant coefficient ring
(BHPW Figure 1, l.465–487, and (2.23), l.730–747; F l.1213–1219). -/
theorem eval_reverseBindings (S : Finset F.Binding) :
    (F.reverseBindings S).eval R = (-1) ^ S.card * F.eval R := by
  classical
  unfold eval
  rw [mul_left_comm]
  apply congrArg (F.red.redState R * ·)
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv ((F.swapSides S).symm.arrowCongr (Equiv.refl (Fin 2))) _ _ ?_
  intro i
  change (-1) ^ S.card * (F.blue.blueState R F.dots i * F.bindingProduct R i) =
    ({ F.blue with boundary := F.blue.boundary ∘ F.swapSides S } : FacetSurface _).blueState
      R F.dots (i ∘ F.swapSides S) * F.bindingProduct R (i ∘ F.swapSides S)
  rw [FacetSurface.blueState_reindex, bindingProduct_swapSides, mul_left_comm]

/-- One exchange of the two blue sides negates the entire contraction
(BHPW Figure 1, l.465–487, and (2.23), l.730–747). -/
@[simp] theorem eval_reverseBindings_singleton (s : F.Binding) :
    (F.reverseBindings {s}).eval R = -F.eval R := by
  rw [eval_reverseBindings, Finset.card_singleton, pow_one, neg_one_mul]

/-- A binding incident twice to the same blue component forces the full
evaluation to vanish. Fixed basis assignments have zero determinant, so
no division by two is needed (BHPW (2.23), l.730–747; F l.1213–1219). -/
theorem eval_eq_zero_of_same_blue_component (s : F.Binding)
    (h : F.blue.boundary (s, 0) = F.blue.boundary (s, 1)) : F.eval R = 0 := by
  classical
  have hb : F.blue.boundary ∘ F.swapSides {s} = F.blue.boundary := by
    funext ⟨t, j⟩
    by_cases ht : t = s
    · subst t
      fin_cases j <;> simp [swapSides, h]
    · simp [swapSides, ht]
  change F.red.redState R * (∑ i, F.blue.blueState R F.dots i * F.bindingProduct R i) = 0
  apply mul_eq_zero_of_right
  refine Finset.sum_ninvolution (fun i => i ∘ F.swapSides {s}) ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · intro i
    have hi := F.blue.blueState_reindex R F.dots (F.swapSides {s}) i
    rw [hb] at hi
    rw [hi, bindingProduct_swapSides]
    simp
  · intro i hi hfix
    have he : i (s, 1) = i (s, 0) := by
      simpa [swapSides] using congrFun hfix (s, 0)
    apply hi
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    rw [he, seam_coordinates, one_mul, mul_comm, sub_self]
  · intro i
    funext ⟨t, j⟩
    by_cases ht : t = s <;> simp [swapSides, ht]

end ClosedPrefoam

end ExoticS4.Gl2.Blanchet
