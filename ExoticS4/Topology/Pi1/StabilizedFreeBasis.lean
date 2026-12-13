module

public import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Prescribed images of a stabilized free basis

The two changes of basis in X l.1513–1522 are algebraic. The generators
introduced by stabilization initially have trivial images. Multiplying them
by words in the old generators prescribes their images. If those prescribed
images generate the target group, words in the reserved generators then
prescribe all the old images. This module constructs the automorphisms and
their inverses; their realization by handlebody diffeomorphisms is separate.
-/

@[expose] public section

namespace ExoticS4.Pi1.StabilizedFreeBasis

variable {α β G : Type*} [Group G]

/-- Fix the old generators and right-multiply each reserved generator by an
old word (X l.1516–1519). -/
def multiplyReserved (u : β → FreeGroup α) : FreeGroup (α ⊕ β) →* FreeGroup (α ⊕ β) :=
  FreeGroup.lift (Sum.elim (fun a => FreeGroup.of (.inl a))
    (fun b => FreeGroup.of (.inr b) * FreeGroup.map Sum.inl (u b)))

@[simp] theorem multiplyReserved_of_inl (u : β → FreeGroup α) (a : α) :
    multiplyReserved u (FreeGroup.of (.inl a)) = FreeGroup.of (.inl a) := rfl

@[simp] theorem multiplyReserved_of_inr (u : β → FreeGroup α) (b : β) :
    multiplyReserved u (FreeGroup.of (.inr b)) =
      FreeGroup.of (.inr b) * FreeGroup.map Sum.inl (u b) :=
  FreeGroup.lift_apply_of

/-- The first change of generators fixes every old word (X l.1516–1519). -/
theorem multiplyReserved_old (u : β → FreeGroup α) (x : FreeGroup α) :
    multiplyReserved u (FreeGroup.map Sum.inl x) = FreeGroup.map Sum.inl x := by
  exact DFunLike.congr_fun
    (FreeGroup.ext_hom ((multiplyReserved u).comp (FreeGroup.map Sum.inl))
      (FreeGroup.map Sum.inl) (fun _ => by simp [multiplyReserved])) x

/-- Inverting every multiplying word reverses the first basis change
(X l.1516–1519). -/
theorem multiplyReserved_comp_inv (u : β → FreeGroup α) :
    (multiplyReserved u).comp (multiplyReserved (fun b => (u b)⁻¹)) =
      MonoidHom.id (FreeGroup (α ⊕ β)) := by
  apply FreeGroup.ext_hom
  exact fun a => by cases a <;> simp [multiplyReserved_old]

/-- The explicit automorphism assigning reserved generators using old words
(X l.1516–1519). -/
def reservedEquiv (u : β → FreeGroup α) : FreeGroup (α ⊕ β) ≃* FreeGroup (α ⊕ β) :=
  MonoidHom.toMulEquiv (multiplyReserved u) (multiplyReserved (fun b => (u b)⁻¹))
    (by simpa using multiplyReserved_comp_inv (fun b => (u b)⁻¹))
    (multiplyReserved_comp_inv u)

@[simp] theorem reservedEquiv_of_inl (u : β → FreeGroup α) (a : α) :
    reservedEquiv u (FreeGroup.of (.inl a)) = FreeGroup.of (.inl a) := rfl

@[simp] theorem reservedEquiv_of_inr (u : β → FreeGroup α) (b : β) :
    reservedEquiv u (FreeGroup.of (.inr b)) =
      FreeGroup.of (.inr b) * FreeGroup.map Sum.inl (u b) :=
  multiplyReserved_of_inr u b

/-- Interchange the old and reserved generators, apply the first construction,
and interchange them back (X l.1519–1522). -/
def oldEquiv (v : α → FreeGroup β) : FreeGroup (α ⊕ β) ≃* FreeGroup (α ⊕ β) :=
  (FreeGroup.freeGroupCongr (Equiv.sumComm α β)).trans
    ((reservedEquiv v).trans (FreeGroup.freeGroupCongr (Equiv.sumComm β α)))

@[simp] theorem oldEquiv_of_inr (v : α → FreeGroup β) (b : β) :
    oldEquiv v (FreeGroup.of (.inr b)) = FreeGroup.of (.inr b) := by
  simp [oldEquiv, FreeGroup.freeGroupCongr]

@[simp] theorem oldEquiv_of_inl (v : α → FreeGroup β) (a : α) :
    oldEquiv v (FreeGroup.of (.inl a)) =
      FreeGroup.of (.inl a) * FreeGroup.map Sum.inr (v a) := by
  simp [oldEquiv, FreeGroup.freeGroupCongr, FreeGroup.map.comp, Function.comp_def]

/-- Evaluation of an old word is the lift of the old generator values
(X l.1516–1519). -/
theorem evaluate_old (φ : FreeGroup (α ⊕ β) →* G) (x : FreeGroup α) :
    φ (FreeGroup.map Sum.inl x) =
      FreeGroup.lift (fun a => φ (FreeGroup.of (.inl a))) x :=
  FreeGroup.lift_unique (φ.comp (FreeGroup.map Sum.inl)) (fun _ => rfl)

/-- Evaluation of a reserved word is the lift of its generator values
(X l.1519–1522). -/
theorem evaluate_reserved (φ : FreeGroup (α ⊕ β) →* G) (x : FreeGroup β) :
    φ (FreeGroup.map Sum.inr x) =
      FreeGroup.lift (fun b => φ (FreeGroup.of (.inr b))) x :=
  FreeGroup.lift_unique (φ.comp (FreeGroup.map Sum.inr)) (fun _ => rfl)

/-- The two successive basis changes realize arbitrary target images, provided
the old images initially generate, the reserved images are initially trivial,
and the target reserved images generate (X l.1513–1522). No topological
realization or genus bound is asserted by this group-theoretic statement. -/
theorem exists_prescribed_images (φ : FreeGroup (α ⊕ β) →* G)
    (old_surjective : Function.Surjective
      (FreeGroup.lift (fun a => φ (FreeGroup.of (.inl a)))))
    (reserved_trivial : ∀ b, φ (FreeGroup.of (.inr b)) = 1)
    (target : α ⊕ β → G)
    (reserved_generates : Subgroup.closure (Set.range (fun b => target (.inr b))) = ⊤) :
    ∃ A : FreeGroup (α ⊕ β) ≃* FreeGroup (α ⊕ β),
      ∀ j, φ (A (FreeGroup.of j)) = target j := by
  classical
  choose u hu using fun b => old_surjective (target (.inr b))
  let φ₁ := φ.comp (reservedEquiv u).toMonoidHom
  have hreserved (b : β) : φ₁ (FreeGroup.of (.inr b)) = target (.inr b) := by
    simpa [φ₁, map_mul, reserved_trivial, evaluate_old] using hu b
  have hsurj : Function.Surjective (FreeGroup.lift (fun b => φ₁ (FreeGroup.of (.inr b)))) :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
      (by simpa [hreserved] using reserved_generates)
  choose v hv using fun a => hsurj ((φ₁ (FreeGroup.of (.inl a)))⁻¹ * target (.inl a))
  refine ⟨(oldEquiv v).trans (reservedEquiv u), ?_⟩
  exact fun j => by
    change φ₁ (oldEquiv v (FreeGroup.of j)) = target j
    cases j with
    | inl a => simp only [oldEquiv_of_inl, map_mul, evaluate_reserved, hv, mul_inv_cancel_left]
    | inr b => simpa only [oldEquiv_of_inr] using hreserved b

end ExoticS4.Pi1.StabilizedFreeBasis
