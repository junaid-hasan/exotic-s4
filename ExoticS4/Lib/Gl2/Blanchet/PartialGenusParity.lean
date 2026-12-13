module

public import ExoticS4.Lib.Gl2.Blanchet.PartialSewing
public import ExoticS4.Lib.Gl2.Blanchet.IntervalExchange
public import ExoticS4.Lib.Gl2.Blanchet.FiberCounting

/-!
# Genus parity for general partial-boundary sewing

All computed facet Euler characteristics plus their computed boundary
counts are even. No compatibility, genus condition or proposed composite
is assumed (BHPW l.458–487, 597–627, 728–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialSewing

variable {X Y E C B D : Type} [Fintype X] [Fintype Y] [Fintype E]
  [Fintype C] [Fintype B] [Fintype D]
  {p : Equiv.Perm X} {q : Equiv.Perm Y} (i : E ↪ X) (j : E ↪ Y)
  (S : FacetSurface (B ⊕ (C ⊕ BoundaryCycles p)))
  (T : FacetSurface (D ⊕ (C ⊕ BoundaryCycles q)))

/-- Before sewing, traverse the first boundary and the reflected
second boundary without crossing intervals (BHPW l.458–487, 597–627). -/
abbrev oldNext : Equiv.Perm (X ⊕ Y) := Equiv.Perm.sumCongr p q⁻¹

/-- Attachment of the original boundary cycles to their actual
partially sewn facets (BHPW l.458–487, 597–627). -/
def oldCycleFacet : BoundaryCycles (oldNext (p := p) (q := q)) → Component i j S T :=
  BoundaryCycles.lift (oldNext (p := p) (q := q)) (segmentFacet i j S T)
    (segmentFacet_oldNext i j S T)

/-- Number of original corner-boundary circles on a sewn facet
(BHPW l.458–487, 728–740). -/
def oldCycleCount (K : Component i j S T) : ℕ :=
  Nat.card {c // oldCycleFacet i j S T c = K}

/-- Number of computed corner-boundary circles on a sewn facet
(BHPW l.458–487, 597–627, 728–740). -/
def newCycleCount (K : Component i j S T) : ℕ :=
  Nat.card {c // cycleFacet i j S T c = K}

/-- Number of unsewn original circular boundaries on a sewn facet
(BHPW l.458–487, 597–627). -/
def externalCircleCount (K : Component i j S T) : ℕ :=
  Nat.card {b : B ⊕ D // boundary i j S T (.inl b) = K}

/-- Number of selected regular sewing circles on a sewn facet
(BHPW l.458–487, 597–627). -/
def circleCount (K : Component i j S T) : ℕ :=
  Nat.card {c : C // component i j S T (.inl (leftFacet i S (.inr c))) = K}

/-- The remaining boundary count separates unsewn old circles from
computed corner-boundary cycles (BHPW l.458–487, 597–627). -/
theorem boundaryCount_eq (K : Component i j S T) :
    boundaryCount i j S T K = externalCircleCount i j S T K + newCycleCount i j S T K :=
  FiberCounting.card_sum _

/-- Reflection reverses a boundary permutation without changing its
circles (BHPW l.458–487, 597–627). -/
def inverseCycleEquiv (q : Equiv.Perm Y) : BoundaryCycles q⁻¹ ≃ BoundaryCycles q where
  toFun := Quotient.map id (fun _ _ h => h.of_inv)
  invFun := Quotient.map id (fun _ _ h => h.inv)
  left_inv := Quotient.ind (fun _ => rfl)
  right_inv := Quotient.ind (fun _ => rfl)

/-- The original corner cycles of both surfaces, including reflection
of the second surface (BHPW l.458–487, 597–627). -/
def oldCycleEquiv : BoundaryCycles (oldNext (p := p) (q := q)) ≃
    BoundaryCycles p ⊕ BoundaryCycles q :=
  (Equiv.Perm.sameCycleQuotientSumCongrEquiv p q⁻¹).trans
    (Equiv.sumCongr (Equiv.refl _) (inverseCycleEquiv q))

omit [Fintype E] in
/-- The original cycle equivalence preserves every facet attachment
(BHPW l.458–487, 728–740). -/
theorem oldCycleEquiv_attachment (c : BoundaryCycles (oldNext (p := p) (q := q))) :
    Sum.elim (fun c => component i j S T (.inl (S.boundary (.inr (.inr c)))))
      (fun c => component i j S T (.inr (T.boundary (.inr (.inr c)))))
      (oldCycleEquiv (p := p) (q := q) c) = oldCycleFacet i j S T c := by
  induction c using Quotient.inductionOn with
  | h a =>
    rw [oldCycleEquiv, Equiv.trans_apply]
    cases a <;> simp [oldCycleFacet, BoundaryCycles.lift, segmentFacet,
      inverseCycleEquiv, Equiv.sumCongr_apply]

omit [Fintype E] in
/-- Count original boundary cycles from their two input surfaces,
retaining their actual facet attachments (BHPW l.458–487, 728–740). -/
theorem oldCycleCount_eq (K : Component i j S T) :
    oldCycleCount i j S T K =
      Nat.card {c : BoundaryCycles p //
        component i j S T (.inl (S.boundary (.inr (.inr c)))) = K} +
      Nat.card {c : BoundaryCycles q //
        component i j S T (.inr (T.boundary (.inr (.inr c)))) = K} :=
  (Nat.card_congr (Equiv.subtypeEquiv (p := fun c => oldCycleFacet i j S T c = K)
    (q := fun c => Sum.elim
      (fun c => component i j S T (.inl (S.boundary (.inr (.inr c)))))
      (fun c => component i j S T (.inr (T.boundary (.inr (.inr c))))) c = K)
    (oldCycleEquiv (p := p) (q := q))
    (fun c => (oldCycleEquiv_attachment i j S T c).symm.congr_left))).trans
      (FiberCounting.card_sum _)

open Classical in
/-- Every original boundary circle on a sewn facet is either unsewn,
one of the two occurrences of a sewing circle, or an original corner
cycle (BHPW l.458–487, 597–627, 728–740). -/
theorem sum_originalBoundaryCount (K : Component i j S T) :
    facetSum i j S T S.boundaryCount T.boundaryCount K =
      externalCircleCount i j S T K + 2 * circleCount i j S T K + oldCycleCount i j S T K := by
  have hb := FiberCounting.sum_card_comp (Sum.map S.boundary T.boundary) (component i j S T) K
  simp only [FiberCounting.card_sumMap] at hb
  change facetSum i j S T S.boundaryCount T.boundaryCount K = _ at hb
  have hc (c : C) : component i j S T (.inr (T.boundary (.inr (.inl c)))) =
      component i j S T (.inl (S.boundary (.inr (.inl c)))) :=
    (FacetGraph.component_circle (leftFacet i S) (rightFacet j T) (.inr c)).symm
  rw [hb]
  simp only [FiberCounting.card_sum, Sum.map_inl, Sum.map_inr,
    externalCircleCount, circleCount, oldCycleCount_eq, boundary, Sum.elim_inl, Sum.elim_inr,
    leftFacet, hc]
  omega

/-- Number of original facets in one sewn facet
(BHPW l.458–487, 597–627). -/
def originalComponentCount (K : Component i j S T) : ℕ :=
  Nat.card {v // component i j S T v = K}

/-- Sum of all original genera in one sewn facet
(BHPW l.458–487, 597–627). -/
def originalGenus (K : Component i j S T) : ℕ :=
  facetSum i j S T S.genus T.genus K

omit [Fintype E] in
open Classical in
/-- Add the Euler characteristics of the original facets, keeping
their genera and all their boundary circles (BHPW l.458–487, 728–740). -/
theorem sum_originalEulerChar (K : Component i j S T) :
    facetSum i j S T S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar K =
      2 * (originalComponentCount i j S T K : ℤ) - 2 * originalGenus i j S T K -
        facetSum i j S T S.boundaryCount T.boundaryCount K := by
  have hv : ∀ v : S.Component ⊕ T.Component,
      Sum.elim S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar v =
        2 - 2 * ((Sum.elim S.genus T.genus v : ℕ) : ℤ) -
          Sum.elim S.boundaryCount T.boundaryCount v :=
    Sum.rec S.toNilPreFoam_eulerChar T.toNilPreFoam_eulerChar
  dsimp only [FacetSurface.toNilPreFoam] at hv ⊢
  simp only [originalComponentCount, originalGenus, facetSum, hv, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Nat.cast_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]
  ring

/-- The exact componentwise Euler expression before proving its genus
conditions. External circles cancel, and each selected circle removes
two original boundaries (BHPW l.458–487, 597–627, 728–740). -/
theorem eulerChar_add_boundaryCount_eq (K : Component i j S T) :
    eulerChar i j S T K + boundaryCount i j S T K =
      2 * (originalComponentCount i j S T K : ℤ) - 2 * originalGenus i j S T K -
        2 * circleCount i j S T K - intervalCount i j S T K +
          newCycleCount i j S T K - oldCycleCount i j S T K := by
  simp only [eulerChar, sum_originalEulerChar, sum_originalBoundaryCount,
    boundaryCount_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

omit [Fintype E] in
/-- The selected occurrences of an interval lie on the same actual
sewn facet (BHPW l.458–487, 597–627). -/
theorem segmentFacet_pair (e : E) :
    segmentFacet i j S T ((i.sumMap j) (.inl e)) =
      segmentFacet i j S T ((i.sumMap j) (.inr e)) :=
  FacetGraph.component_circle (leftFacet i S) (rightFacet j T) (.inl e)

omit [Fintype E] in
/-- The selected-interval count is the fibre of its actual attachment
(BHPW l.458–487, 597–627). -/
theorem intervalCount_eq_card_fiber (K : Component i j S T) :
    intervalCount i j S T K =
      Nat.card (IntervalExchange.Fiber (i.sumMap j) (segmentFacet i j S T) K) := by
  rfl

omit [Fintype X] [Fintype Y] in
open Classical in
/-- Sewing traverses an interval exchange followed by the original
boundary (BHPW l.458–487, 597–627). -/
theorem next_eq_mul : next p q i j =
    oldNext (p := p) (q := q) * IntervalExchange.exchange (i.sumMap j) := by
  ext a
  simp only [next, Equiv.trans_apply, Equiv.Perm.mul_apply, oldNext,
    IntervalExchange.exchange, exchange]
  exact congrArg (fun d : DecidableEq (X ⊕ Y) =>
    (Equiv.sumCongr p q.symm)
      ((@Equiv.Perm.viaFintypeEmbedding _ _ _ d (Equiv.sumComm E E) (i.sumMap j)) a))
    (Subsingleton.elim _ _)

open Classical in
/-- The cycle correction is even separately on every actual sewn
facet (BHPW l.458–487, 597–627, 728–740). -/
theorem even_cycleCounts (K : Component i j S T) :
    Even ((oldCycleCount i j S T K : ℤ) + newCycleCount i j S T K - intervalCount i j S T K) := by
  have hc := IntervalExchange.even_cycle_correction
    (BoundaryCycles.onFiber (oldNext (p := p) (q := q)) (segmentFacet i j S T)
      (segmentFacet_oldNext i j S T) K)
    (IntervalExchange.fiberEmbedding (i.sumMap j) (segmentFacet i j S T)
      (segmentFacet_pair i j S T) K)
  have hn : BoundaryCycles.onFiber (next p q i j) (segmentFacet i j S T)
      (segmentFacet_next i j S T) K =
      BoundaryCycles.onFiber (oldNext (p := p) (q := q)) (segmentFacet i j S T)
        (segmentFacet_oldNext i j S T) K *
      IntervalExchange.exchange (IntervalExchange.fiberEmbedding (i.sumMap j)
        (segmentFacet i j S T) (segmentFacet_pair i j S T) K) := by
    rw [← IntervalExchange.onFiber_exchange (i.sumMap j) (segmentFacet i j S T)
      (segmentFacet_pair i j S T) K]
    ext a
    simp only [BoundaryCycles.onFiber, Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply]
    simpa only [Equiv.Perm.mul_apply] using
      congrArg (fun r : Equiv.Perm (X ⊕ Y) => r a.val) (next_eq_mul (p := p) (q := q) i j)
  simp only [oldCycleCount, oldCycleFacet, newCycleCount, cycleFacet,
    BoundaryCycles.card_fiber, intervalCount_eq_card_fiber]
  simpa only [hn] using hc

/-- Genus integrality holds for every computed facet of arbitrary
partial-boundary sewing. This proves the parity half of the genus
conditions without assuming either condition
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
theorem even_eulerChar_add_boundaryCount (K : Component i j S T) :
    Even (eulerChar i j S T K + boundaryCount i j S T K) := by
  obtain ⟨n, hn⟩ := even_cycleCounts i j S T K
  rw [eulerChar_add_boundaryCount_eq]
  exact ⟨(originalComponentCount i j S T K : ℤ) - originalGenus i j S T K -
    circleCount i j S T K + n - oldCycleCount i j S T K, by omega⟩

end ExoticS4.Gl2.Blanchet.PartialSewing
