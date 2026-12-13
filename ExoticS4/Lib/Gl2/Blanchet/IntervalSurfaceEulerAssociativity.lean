module

public import ExoticS4.Lib.Gl2.Blanchet.IntervalSurfaceAssociator

/-!
# Euler characteristics and genera under interval reassociation

The two interval families each contribute exactly once to their final
connected facet. Together with the original Euler characteristics and
the constructed boundary bijection this determines the same nonnegative
genus in both bracketings (BHPW l.597–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace FiberSum

open Classical in
/-- Fiber sums of differences are differences of fiber sums
(BHPW l.597–620). -/
theorem value_sub {A B M : Type} [Fintype A] [AddCommGroup M]
    (p : A → B) (f g : A → M) (b : B) :
    value p (fun a => f a - g a) b = value p f b - value p g b := by
  simp only [value, Finset.sum_sub_distrib]

open Classical in
/-- A zero decoration contributes zero on every sewn component
(BHPW l.597–620). -/
@[simp] theorem value_zero {A B M : Type} [Fintype A] [AddCommMonoid M]
    (p : A → B) (b : B) : value p (fun _ => (0 : M)) b = 0 := by
  simp only [value, Finset.sum_const_zero]

end FiberSum

namespace IntervalSewing

variable {X Y Z E D B C A : Type} [Finite X] [Finite Y] [Finite Z]
  [Fintype E] [Fintype D] [Fintype B] [Fintype C] [Fintype A]
  {p : Equiv.Perm X} {q : Equiv.Perm Y} {r : Equiv.Perm Z}
  (i : E ↪ X) (j : E ↪ Y) (k : D ↪ Y) (l : D ↪ Z)
  (S : FacetSurface (B ⊕ BoundaryCycles p))
  (T : FacetSurface (C ⊕ BoundaryCycles q))
  (U : FacetSurface (A ⊕ BoundaryCycles r))

omit [Fintype E] in
open Classical in
/-- A correction on the first input subtracts its actual fiber sum
(BHPW l.597–620). -/
theorem sum_sub_left (f g : S.Component → ℤ) (h : T.Component → ℤ)
    (K : Component i j S T) :
    sum i j S T (fun a => f a - g a) h K =
      sum i j S T f h K - sum i j S T g (fun _ => 0) K := by
  unfold sum FiberSum.value
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  cases a.val <;> simp only [Sum.elim_inl, Sum.elim_inr, sub_zero]

omit [Fintype E] in
open Classical in
/-- The same formula holds for a correction on the second input
(BHPW l.597–620). -/
theorem sum_sub_right (f : S.Component → ℤ) (g h : T.Component → ℤ)
    (K : Component i j S T) :
    sum i j S T f (fun a => g a - h a) K =
      sum i j S T f g K - sum i j S T (fun _ => 0) h K := by
  unfold sum FiberSum.value
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  cases a.val <;> simp only [Sum.elim_inl, Sum.elim_inr, sub_zero]

open Classical in
/-- An interval count is the sum of one over its actual facet fiber
(BHPW l.597–620). -/
theorem count_eq_value (K : Component i j S T) :
    (count i j S T K : ℤ) =
      FiberSum.value (fun e => component i j S T (.inl (attachment S (i e))))
        (fun _ => (1 : ℤ)) K := by
  simp only [count, FiberSum.value, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Nat.card_eq_fintype_card]

/-- The first family's interval correction is unchanged whether
counted before or after the other sewing (BHPW l.597–620). -/
theorem assoc_first_count (K : (leftSurface i j k l S T U).Component) :
    sum (k.trans Function.Embedding.inr) l (surface i j S T) U
      (fun a => (count i j S T a : ℤ)) (fun _ => 0) K =
      (count i (j.trans Function.Embedding.inl) S (surface k l T U)
        (assocFacetEquiv i j k l S T U K) : ℤ) := by
  simp only [sum, FiberSum.sum, FiberSum.value_zero, add_zero]
  simp_rw [count_eq_value]
  rw [FiberSum.comp, FiberSum.equiv _ _ (assocFacetEquiv i j k l S T U) K]
  rfl

/-- The second family's interval correction is likewise counted once
on the same final facet in either order (BHPW l.597–620). -/
theorem assoc_second_count (K : (leftSurface i j k l S T U).Component) :
    (count (k.trans Function.Embedding.inr) l (surface i j S T) U K : ℤ) =
      sum i (j.trans Function.Embedding.inl) S (surface k l T U)
        (fun _ => (0 : ℤ)) (fun a => (count k l T U a : ℤ))
        (assocFacetEquiv i j k l S T U K) := by
  simp only [sum, FiberSum.sum, FiberSum.value_zero, zero_add]
  simp_rw [count_eq_value]
  rw [FiberSum.comp, FiberSum.equiv _ _ (assocFacetEquiv i j k l S T U) K]
  rfl

/-- The exact componentwise Euler characteristic agrees for the two
actual interval-sewn surfaces (BHPW l.597–620). -/
theorem assoc_eulerChar (K : (leftSurface i j k l S T U).Component) :
    (leftSurface i j k l S T U).toNilPreFoam.eulerChar K =
      (rightSurface i j k l S T U).toNilPreFoam.eulerChar
        (assocFacetEquiv i j k l S T U K) := by
  change (surface (k.trans Function.Embedding.inr) l (surface i j S T) U).toNilPreFoam.eulerChar K =
    (surface i (j.trans Function.Embedding.inl) S (surface k l T U)).toNilPreFoam.eulerChar _
  rw [surface_eulerChar, surface_eulerChar]
  have hST : (surface i j S T).toNilPreFoam.eulerChar = fun a =>
      sum i j S T S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar a - count i j S T a :=
    funext (surface_eulerChar i j S T)
  have hTU : (surface k l T U).toNilPreFoam.eulerChar = fun a =>
      sum k l T U T.toNilPreFoam.eulerChar U.toNilPreFoam.eulerChar a - count k l T U a :=
    funext (surface_eulerChar k l T U)
  rw [hST, hTU]
  have hsum := assoc_sum i j k l S T U S.toNilPreFoam.eulerChar
    T.toNilPreFoam.eulerChar U.toNilPreFoam.eulerChar K
  have hfirst := assoc_first_count i j k l S T U K
  have hsecond := assoc_second_count i j k l S T U K
  erw [sum_sub_left, sum_sub_right]
  erw [hsum, hfirst, ← hsecond]
  omega

/-- Boundary counts and Euler characteristics determine equality of
the independently constructed nonnegative genera (BHPW l.597–620). -/
theorem assoc_genus (hd : Disjoint (Set.range j) (Set.range k))
    (K : (leftSurface i j k l S T U).Component) :
    (leftSurface i j k l S T U).genus K =
      (rightSurface i j k l S T U).genus (assocFacetEquiv i j k l S T U K) := by
  have h1 := (leftSurface i j k l S T U).toNilPreFoam_eulerChar K
  have h2 := (rightSurface i j k l S T U).toNilPreFoam_eulerChar
    (assocFacetEquiv i j k l S T U K)
  have he := assoc_eulerChar i j k l S T U K
  have hb := assoc_boundaryCount i j k l S T U hd K
  omega

/-- Isomorphism of the actual cut surfaces sewn along the two disjoint
interval families. Original boundary circles, attachments and genera
are all retained (BHPW l.597–620; F l.1213–1219). -/
def surfaceAssociator (hd : Disjoint (Set.range j) (Set.range k)) :
    (leftSurface i j k l S T U).toNilPreFoam.Iso
      (((rightSurface i j k l S T U).reindexBoundary
        (assocBoundaryEquiv i j k l hd)).toNilPreFoam) where
  component := assocFacetEquiv i j k l S T U
  surface_component K := congrArg TauCeti.SurfaceType.orientable
    (assoc_genus i j k l S T U hd K).symm
  component_eq b := (assoc_boundary i j k l S T U hd b).symm
  twist_eq _ _ := rfl

end IntervalSewing

end ExoticS4.Gl2.Blanchet
