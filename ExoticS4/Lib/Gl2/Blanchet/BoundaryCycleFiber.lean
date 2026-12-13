module

public import ExoticS4.Lib.Gl2.Blanchet.CornerCycles
public import TauCeti.GroupTheory.Perm.SumCongr
public import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Boundary cycles on a specified facet

Restricting a boundary permutation to a fixed facet retains exactly the
boundary circles attached to that facet. This permits componentwise genus
calculations for partial sewing (BHPW l.458–487, 597–627, 728–740;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BoundaryCycles

variable {A M : Type} [Finite A] (p : Equiv.Perm A) (l : A → M)
  (h : ∀ a, l (p a) = l a)

/-- The boundary permutation restricted to the segments on one facet
(BHPW l.458–487, 728–740). -/
def onFiber (K : M) : Equiv.Perm {a // l a = K} :=
  p.subtypePerm (fun a => (h a).congr_left)

/-- Restriction to a facet keeps exactly its original boundary circles
(BHPW l.458–487, 728–740). -/
def fiberEquiv (K : M) :
    {c : BoundaryCycles p // lift p l h c = K} ≃ BoundaryCycles (onFiber p l h K) :=
  Equiv.subtypeQuotientEquivQuotientSubtype (fun a => l a = K)
    (fun c => lift p l h c = K) (fun _ => Iff.rfl)
    (fun _ _ => Equiv.Perm.sameCycle_subtypePerm)

/-- The number of cycles on a facet is the cycle count of the
restricted permutation (BHPW l.458–487, 728–740). -/
theorem card_fiber (K : M) :
    Nat.card {c : BoundaryCycles p // lift p l h c = K} =
      TauCeti.orbitCount (onFiber p l h K) :=
by
  simpa only [TauCeti.orbitCount_def] using Nat.card_congr (fiberEquiv p l h K)

omit [Finite A] in
/-- Restriction to a facet commutes with composing boundary steps
(BHPW l.458–487, 597–627). -/
theorem onFiber_mul (q : Equiv.Perm A) (hq : ∀ a, l (q a) = l a) (K : M) :
    onFiber (p * q) l (fun a => (h (q a)).trans (hq a)) K =
      onFiber p l h K * onFiber q l hq K := by
  rfl

omit [Finite A] in
/-- Equal boundary permutations restrict equally on each facet
(BHPW l.458–487, 597–627). -/
theorem onFiber_congr (q : Equiv.Perm A) (hq : ∀ a, l (q a) = l a)
    (he : p = q) (K : M) : onFiber p l h K = onFiber q l hq K := by
  cases he
  rfl

end ExoticS4.Gl2.Blanchet.BoundaryCycles
