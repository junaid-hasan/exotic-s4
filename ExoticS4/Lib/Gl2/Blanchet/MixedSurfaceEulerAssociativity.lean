module

public import ExoticS4.Lib.Gl2.Blanchet.MixedSurfaceAssociator

/-!
# Euler characteristics and genera for mixed sewing

Whole-circle identifications join facets with zero Euler correction.
Each of the two interval families contributes once on its final facet.
This proves equality of the independently computed genera in both
bracketings (BHPW l.597–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace FiberSum

open Classical in
/-- Fiber sums subtract first-input contributions on the same actual
component (BHPW l.597–620). -/
theorem sum_sub_left {A B C : Type} [Fintype A] [Fintype B]
    (p : A ⊕ B → C) (f g : A → ℤ) (h : B → ℤ) (c : C) :
    value p (Sum.elim (fun a => f a - g a) h) c =
      value p (Sum.elim f h) c - value p (Sum.elim g (fun _ => 0)) c := by
  simp only [sum, value_sub, value_zero, add_zero, sub_add_eq_add_sub]

open Classical in
/-- The corresponding fiber sum identity for second-input contributions
(BHPW l.597–620). -/
theorem sum_sub_right {A B C : Type} [Fintype A] [Fintype B]
    (p : A ⊕ B → C) (f : A → ℤ) (g h : B → ℤ) (c : C) :
    value p (Sum.elim f (fun b => g b - h b)) c =
      value p (Sum.elim f g) c - value p (Sum.elim (fun _ => 0) h) c := by
  simp only [sum, value_sub, value_zero, zero_add, add_sub_assoc]

end FiberSum

namespace MixedSewing

section Binary

variable {X Y E B D C : Type} [Fintype X] [Fintype Y] [Fintype E]
  [Fintype B] [Fintype D] [Fintype C]
  {p : Equiv.Perm X} {q : Equiv.Perm Y}
  (i : E ↪ X) (j : E ↪ Y)
  (S : FacetSurface ((B ⊕ C) ⊕ BoundaryCycles p))
  (T : FacetSurface ((D ⊕ C) ⊕ BoundaryCycles q))

omit [Fintype E] in
open Classical in
/-- Subtracting an original first-input contribution subtracts its
actual component sum (BHPW l.597–620). -/
theorem sum_sub_left (f g : S.Component → ℤ) (h : T.Component → ℤ)
    (K : Component i j S T) :
    sum i j S T (fun a => f a - g a) h K =
      sum i j S T f h K - sum i j S T g (fun _ => 0) K :=
  FiberSum.sum_sub_left (component i j S T) f g h K

omit [Fintype E] in
open Classical in
/-- The corresponding formula for a second-input contribution
(BHPW l.597–620). -/
theorem sum_sub_right (f : S.Component → ℤ) (g h : T.Component → ℤ)
    (K : Component i j S T) :
    sum i j S T f (fun a => g a - h a) K =
      sum i j S T f g K - sum i j S T (fun _ => 0) h K :=
  FiberSum.sum_sub_right (component i j S T) f g h K

open Classical in
/-- Only the prescribed interval labels are counted, even when whole
circles join the same facets (BHPW (2.18), l.597–613). -/
theorem count_eq_value (K : Component i j S T) :
    (count i j S T K : ℤ) =
      FiberSum.value (fun e => component i j S T (.inl (attachment S (i e))))
        (fun _ => (1 : ℤ)) K := by
  simp only [count, PartialSewing.intervalCount, FiberSum.value, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ, Nat.card_eq_fintype_card]
  rfl

end Binary

/-- Regrouping external boundary circles preserves each facet's Euler
characteristic (BHPW l.597–620). -/
theorem associateExternal_eulerChar {A B C X : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype X] {p : Equiv.Perm X}
    (S : FacetSurface ((A ⊕ (B ⊕ C)) ⊕ BoundaryCycles p)) (K : S.Component) :
    (associateExternal S).toNilPreFoam.eulerChar K = S.toNilPreFoam.eulerChar K :=
  S.reindexBoundary_eulerChar _ K

/-- Reordering whole-circle families preserves each original Euler
characteristic (BHPW l.597–620). -/
theorem swapExternal_eulerChar {A B C X : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype X] {p : Equiv.Perm X}
    (S : FacetSurface (((A ⊕ B) ⊕ C) ⊕ BoundaryCycles p)) (K : S.Component) :
    (swapExternal S).toNilPreFoam.eulerChar K = S.toNilPreFoam.eulerChar K :=
  S.reindexBoundary_eulerChar _ K

section Triple

variable {X Y Z E D B M A C N : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype E] [Fintype D]
  [Fintype B] [Fintype M] [Fintype A] [Fintype C] [Fintype N]
  {p : Equiv.Perm X} {q : Equiv.Perm Y} {r : Equiv.Perm Z}
  (i : E ↪ X) (j : E ↪ Y) (k : D ↪ Y) (l : D ↪ Z)
  (S : FacetSurface ((B ⊕ C) ⊕ BoundaryCycles p))
  (T : FacetSurface (((M ⊕ C) ⊕ N) ⊕ BoundaryCycles q))
  (U : FacetSurface ((A ⊕ N) ⊕ BoundaryCycles r))

/-- The first interval family is counted once on the same final facet
whether sewn before or after the other interval and circle families
(BHPW (2.18), l.597–613). -/
theorem assoc_first_count (K : (leftSurface i j k l S T U).Component) :
    sum (k.trans Function.Embedding.inr) l (associateExternal (leftFirst i j S T)) U
      (fun a => (count i j S (swapExternal T) a : ℤ)) (fun _ => 0) K =
      (count i (j.trans Function.Embedding.inl) S (swapExternal (rightFirst k l T U))
        (assocFacetEquiv i j k l S T U K) : ℤ) := by
  simp only [sum]
  erw [FiberSum.sum, FiberSum.value_zero, add_zero]
  simp_rw [count_eq_value]
  rw [FiberSum.comp, FiberSum.equiv _ _ (assocFacetEquiv i j k l S T U) K]
  rfl

/-- The second interval family's correction is likewise counted once
on its actual final facet, independently of whole-circle identifications
(BHPW (2.18), l.597–613). -/
theorem assoc_second_count (K : (leftSurface i j k l S T U).Component) :
    (count (k.trans Function.Embedding.inr) l (associateExternal (leftFirst i j S T)) U K : ℤ) =
      sum i (j.trans Function.Embedding.inl) S (swapExternal (rightFirst k l T U))
        (fun _ => (0 : ℤ)) (fun a => (count k l T U a : ℤ))
        (assocFacetEquiv i j k l S T U K) := by
  simp only [sum, FiberSum.sum, FiberSum.value_zero, zero_add]
  simp_rw [count_eq_value]
  rw [FiberSum.comp, FiberSum.equiv _ _ (assocFacetEquiv i j k l S T U) K]
  rfl

/-- The actual componentwise Euler characteristics agree after both
prescribed interval and whole-circle families are sewn
(BHPW (2.18), l.597–613; F l.1213–1219). -/
theorem assoc_eulerChar (K : (leftSurface i j k l S T U).Component) :
    (leftSurface i j k l S T U).toNilPreFoam.eulerChar K =
      (rightSurface i j k l S T U).toNilPreFoam.eulerChar
        (assocFacetEquiv i j k l S T U K) := by
  change (surface (k.trans Function.Embedding.inr) l
    (associateExternal (leftFirst i j S T)) U).toNilPreFoam.eulerChar K =
    (surface i (j.trans Function.Embedding.inl) S
      (swapExternal (rightFirst k l T U))).toNilPreFoam.eulerChar _
  rw [surface_eulerChar, surface_eulerChar]
  rw [show (associateExternal (leftFirst i j S T)).toNilPreFoam.eulerChar =
      (leftFirst i j S T).toNilPreFoam.eulerChar from
      funext (associateExternal_eulerChar (leftFirst i j S T)),
    show (swapExternal (rightFirst k l T U)).toNilPreFoam.eulerChar =
      (rightFirst k l T U).toNilPreFoam.eulerChar from
      funext (swapExternal_eulerChar (rightFirst k l T U))]
  rw [show (leftFirst i j S T).toNilPreFoam.eulerChar = fun a =>
      sum i j S (swapExternal T) S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar a -
        count i j S (swapExternal T) a from
      funext (fun a => (surface_eulerChar i j S (swapExternal T) a).trans
        (congrArg (fun g => sum i j S (swapExternal T) S.toNilPreFoam.eulerChar g a -
          count i j S (swapExternal T) a) (funext (swapExternal_eulerChar T)))),
    show (rightFirst k l T U).toNilPreFoam.eulerChar = fun a =>
      sum k l T U T.toNilPreFoam.eulerChar U.toNilPreFoam.eulerChar a - count k l T U a from
      funext (surface_eulerChar k l T U)]
  erw [sum_sub_left, sum_sub_right]
  erw [assoc_sum i j k l S T U S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar
    U.toNilPreFoam.eulerChar K, assoc_first_count i j k l S T U K,
    ← assoc_second_count i j k l S T U K]
  omega

/-- The independent nonnegative genus constructions agree, using the
proved remaining-boundary counts and exact Euler characteristics
(BHPW l.597–620). -/
theorem assoc_genus (hd : Disjoint (Set.range j) (Set.range k))
    (K : (leftSurface i j k l S T U).Component) :
    (leftSurface i j k l S T U).genus K =
      (rightSurface i j k l S T U).genus (assocFacetEquiv i j k l S T U K) := by
  have he := assoc_eulerChar i j k l S T U K
  have hb := assoc_boundaryCount i j k l S T U hd K
  have h1 := (leftSurface i j k l S T U).toNilPreFoam_eulerChar K
  have h2 := (rightSurface i j k l S T U).toNilPreFoam_eulerChar
    (assocFacetEquiv i j k l S T U K)
  omega

/-- The actual cut-surface associator for prescribed interval and
whole-circle sewings. Every remaining boundary attachment, original
facet class and independently constructed genus is preserved
(BHPW l.597–620; F l.1213–1219, 1272–1283). -/
def surfaceAssociator (hd : Disjoint (Set.range j) (Set.range k)) :
    (leftSurface i j k l S T U).toNilPreFoam.Iso
      (((rightSurface i j k l S T U).reindexBoundary
        (assocBoundaryEquiv i j k l hd)).toNilPreFoam) where
  component := assocFacetEquiv i j k l S T U
  surface_component K := congrArg TauCeti.SurfaceType.orientable
    (assoc_genus i j k l S T U hd K).symm
  component_eq b := (assoc_boundary i j k l S T U hd b).symm
  twist_eq _ _ := rfl

end Triple

end MixedSewing

end ExoticS4.Gl2.Blanchet
