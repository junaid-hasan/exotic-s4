module

public import ExoticS4.Lib.Gl2.Blanchet.ClosedPrefoam
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraph

/-!
# Sewing oriented facet surfaces along regular circles

The sewing circles identify the original connected facets. The genus on
each resulting component is the sum of the original genera plus the first
Betti number of its sewing multigraph. This constructs the nonnegative
integral genus and preserves every remaining boundary circle
(BHPW §2.5, l.702–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace FacetSurface

/-- Change the names of parametrized boundary circles, retaining their
connected surfaces and genera (BHPW §2.5, l.730–740). -/
def reindexBoundary {X Y : Type} [Fintype X] [Fintype Y]
    (S : FacetSurface X) (e : Y ≃ X) : FacetSurface Y where
  Component := S.Component
  genus := S.genus
  boundary y := S.boundary (e y)

/-- Relabelling boundary circles preserves the boundary count of each
connected facet (BHPW §2.5, l.730–740). -/
theorem reindexBoundary_boundaryCount {X Y : Type} [Fintype X] [Fintype Y]
    (S : FacetSurface X) (e : Y ≃ X) (K : S.Component) :
    (S.reindexBoundary e).boundaryCount K = S.boundaryCount K :=
  Nat.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))

/-- Relabelling parametrized circles preserves Euler characteristic
(BHPW §2.5, l.730–740). -/
theorem reindexBoundary_eulerChar {X Y : Type} [Fintype X] [Fintype Y]
    (S : FacetSurface X) (e : Y ≃ X) (K : S.Component) :
    (S.reindexBoundary e).toNilPreFoam.eulerChar K = S.toNilPreFoam.eulerChar K := by
  exact ((S.reindexBoundary e).toNilPreFoam_eulerChar K).trans
    ((congrArg (fun b : ℕ => 2 - 2 * (S.genus K : ℤ) - b)
      (S.reindexBoundary_boundaryCount e K)).trans (S.toNilPreFoam_eulerChar K).symm)

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  (S : FacetSurface (B ⊕ E)) (T : FacetSurface (C ⊕ E))

/-- A connected facet after sewing the specified regular boundary
circles. All other boundary circles remain external
(BHPW §2.5, l.702–740; F l.1213–1219). -/
abbrev SewnComponent :=
  FacetGraph.Component (fun e => S.boundary (.inr e)) (fun e => T.boundary (.inr e))

instance : Finite (S.SewnComponent T) := inferInstanceAs (Finite (Quot _))
instance : Fintype (S.SewnComponent T) := Fintype.ofFinite _

/-- The component of an original facet under regular circle sewing
(BHPW §2.5, l.702–740). -/
def sewnComponent : S.Component ⊕ T.Component → S.SewnComponent T :=
  FacetGraph.component _ _

/-- Each sewing circle identifies exactly its two incident facets
(BHPW §2.5, l.702–740). -/
theorem sewnComponent_circle (e : E) :
    S.sewnComponent T (.inl (S.boundary (.inr e))) =
      S.sewnComponent T (.inr (T.boundary (.inr e))) :=
  FacetGraph.component_circle _ _ e

/-- The remaining boundary attachments after regular circle sewing
(BHPW §2.5, l.702–740). -/
def sewnBoundary : B ⊕ C → S.SewnComponent T :=
  Sum.elim (fun b => S.sewnComponent T (.inl (S.boundary (.inl b))))
    (fun c => S.sewnComponent T (.inr (T.boundary (.inl c))))

open Classical in
/-- The sum of original genera in a sewn connected component
(BHPW §2.5, l.702–740). -/
def originalGenus (K : S.SewnComponent T) : ℕ :=
  ∑ v : {v // S.sewnComponent T v = K}, Sum.elim S.genus T.genus v.val

/-- The number of original connected facets in a sewn component
(BHPW §2.5, l.702–740). -/
def originalComponentCount (K : S.SewnComponent T) : ℕ :=
  Nat.card {v // S.sewnComponent T v = K}

/-- The number of sewing circles in a resulting component, counting
parallel circles separately (BHPW §2.5, l.702–740). -/
def sewingCircleCount (K : S.SewnComponent T) : ℕ :=
  Nat.card {e // S.sewnComponent T (.inl (S.boundary (.inr e))) = K}

/-- The connected sewing multigraph has nonnegative first Betti number
(BHPW §2.5, l.702–740). -/
theorem originalComponentCount_le (K : S.SewnComponent T) :
    S.originalComponentCount T K ≤ S.sewingCircleCount T K + 1 :=
  FacetGraph.card_vertex_le_card_circle_add_one _ _ K

/-- The genus is the original genera plus the first Betti number of
the sewing multigraph (BHPW §2.5, l.702–740). -/
def sewnGenus (K : S.SewnComponent T) : ℕ :=
  S.originalGenus T K + (S.sewingCircleCount T K + 1 - S.originalComponentCount T K)

/-- Regular circle sewing constructs oriented facet surfaces with every
remaining boundary attachment retained. The genus is constructed, with
no supplied parity or nonnegativity hypothesis
(BHPW §2.5, l.702–740; F l.1213–1219). -/
def sew : FacetSurface (B ⊕ C) where
  Component := S.SewnComponent T
  genus := S.sewnGenus T
  boundary := S.sewnBoundary T

private def boundaryFiberEquiv {X Y Z : Type} (p : X → Y) (q : Y → Z) (K : Z) :
    (Σ y : {y // q y = K}, {x // p x = y.val}) ≃ {x // q (p x) = K} where
  toFun x := ⟨x.2.val, (congrArg q x.2.property).trans x.1.property⟩
  invFun x := ⟨⟨p x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨y, hy⟩, x, hx⟩
    cases hx
    rfl
  right_inv _ := rfl

open Classical in
private theorem sum_card_fiber_comp {X Y Z : Type} [Finite X] [Fintype Y]
    (p : X → Y) (q : Y → Z) (K : Z) :
    (∑ y : {y // q y = K}, Nat.card {x // p x = y.val}) =
      Nat.card {x // q (p x) = K} := by
  classical
  simpa only [Nat.card_sigma] using Nat.card_congr (boundaryFiberEquiv p q K)

private theorem card_subtype_sum {X Y : Type} [Finite X] [Finite Y]
    (p : X ⊕ Y → Prop) :
    Nat.card {x // p x} = Nat.card {x // p (.inl x)} + Nat.card {y // p (.inr y)} :=
  (Nat.card_congr Equiv.subtypeSum).trans Nat.card_sum

private theorem card_fiber_sumMap {X Y Z V : Type} [Finite X] [Finite Y]
    (p : X → Z) (q : Y → V) (v : Z ⊕ V) :
    Nat.card {x // Sum.map p q x = v} =
      Sum.elim (fun z => Nat.card {x // p x = z})
        (fun v => Nat.card {y // q y = v}) v := by
  cases v <;> simp [card_subtype_sum, Sum.map]

open Classical in
private theorem sum_originalBoundaryCount (K : S.SewnComponent T) :
    (∑ v : {v // S.sewnComponent T v = K},
      Sum.elim S.boundaryCount T.boundaryCount v.val) =
      (S.sew T).boundaryCount K + 2 * S.sewingCircleCount T K := by
  have h := sum_card_fiber_comp (Sum.map S.boundary T.boundary) (S.sewnComponent T) K
  simp only [card_fiber_sumMap] at h
  change (∑ v : {v // S.sewnComponent T v = K},
    Sum.elim S.boundaryCount T.boundaryCount v.val) = _ at h
  simpa only [card_subtype_sum, Sum.map_inl, Sum.map_inr,
    ← S.sewnComponent_circle T, boundaryCount, sew, sewnBoundary, Sum.elim_inl,
    Sum.elim_inr, sewingCircleCount, two_mul, add_assoc, add_left_comm] using h

open Classical in
private theorem sum_originalEulerChar (K : S.SewnComponent T) :
    (∑ v : {v // S.sewnComponent T v = K},
      Sum.elim S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar v.val) =
      2 * (S.originalComponentCount T K : ℤ) - 2 * S.originalGenus T K -
        (S.sew T).boundaryCount K - 2 * S.sewingCircleCount T K := by
  have hb := S.sum_originalBoundaryCount T K
  have hv : ∀ v : S.Component ⊕ T.Component,
      Sum.elim S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar v =
        2 - 2 * ((Sum.elim S.genus T.genus v : ℕ) : ℤ) -
          Sum.elim S.boundaryCount T.boundaryCount v :=
    Sum.rec S.toNilPreFoam_eulerChar T.toNilPreFoam_eulerChar
  simp only [hv, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hb, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, originalComponentCount, originalGenus, Nat.card_eq_fintype_card]
  ring

open Classical in
/-- Componentwise Euler additivity for the constructed surface.
Regular circles have Euler characteristic zero, so there is no
interval correction (BHPW §2.5, l.702–740; F l.1213–1219). -/
theorem sew_eulerChar (K : S.SewnComponent T) :
    (S.sew T).toNilPreFoam.eulerChar K =
      ∑ v : {v // S.sewnComponent T v = K},
        Sum.elim S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar v.val := by
  have h := S.originalComponentCount_le T K
  simp only [toNilPreFoam_eulerChar, sum_originalEulerChar, sew, sewnGenus,
    Nat.cast_add, Nat.cast_sub h, Nat.cast_one]
  ring

end FacetSurface

end ExoticS4.Gl2.Blanchet
