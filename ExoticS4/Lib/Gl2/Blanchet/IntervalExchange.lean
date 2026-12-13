module

public import ExoticS4.Lib.Gl2.Blanchet.BoundaryCycleFiber
public import Mathlib.Logic.Equiv.Fintype
public import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic

/-!
# The permutation exchanging sewn intervals

An interval identification exchanges its two boundary segments. The
unselected segments are fixed. We compute its cycle count and sign,
including after restriction to a single facet (BHPW l.458–487, 597–627;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalExchange

open TauCeti

variable {A E : Type} [Fintype A] [Fintype E]

open Classical in
/-- Extend the exchanges of the two occurrences of each sewn interval
by the identity on all other segments (BHPW l.597–627). -/
def exchange (i : E ⊕ E ↪ A) : Equiv.Perm A :=
  Equiv.Perm.viaFintypeEmbedding (Equiv.sumComm E E) i

omit [Fintype A] in
open Classical in
/-- Extending a permutation adds one cycle for each new fixed point
(BHPW l.458–487, 597–627). -/
theorem orbitCount_extension [Finite A] {X : Type} [Fintype X] (p : Equiv.Perm X) (i : X ↪ A) :
    orbitCount (p.viaFintypeEmbedding i) + Nat.card X = orbitCount p + Nat.card A := by
  let _ : Fintype A := Fintype.ofFinite _
  have hc := Nat.card_congr ((Equiv.sumCongr i.toEquivRange
    (Equiv.refl {a // a ∉ Set.range i})).trans (Equiv.sumCompl (fun a => a ∈ Set.range i)))
  simp only [Equiv.Perm.viaFintypeEmbedding, Equiv.Perm.extendDomain,
    Equiv.Perm.subtypeCongr, Equiv.orbitCount_permCongr, Equiv.Perm.orbitCount_sumCongr,
    ← Equiv.Perm.one_def, orbitCount_one]
  simpa only [Nat.card_sum, add_comm, add_left_comm, add_assoc] using
    congrArg (fun n => orbitCount p + n) hc

omit [Fintype E] in
open Classical in
/-- Exchanging every paired occurrence has one cycle per interval
(BHPW l.597–627). -/
theorem orbitCount_sumComm [Finite E] : orbitCount (Equiv.sumComm E E) = Nat.card E := by
  let _ : Fintype E := Fintype.ofFinite _
  have h2 : (Equiv.sumComm E E : Equiv.Perm (E ⊕ E)) ^ 2 = 1 := by
    ext (e | e) <;> rfl
  have hf : ∀ a : E ⊕ E, Equiv.sumComm E E a ≠ a := by
    rintro (e | e) <;> simp
  have hc := Equiv.Perm.mul_orbitCount_of_pow_prime_eq_one h2
  simp only [hf, Finset.filter_false, Finset.card_empty, mul_zero, add_zero,
    ← Nat.card_eq_fintype_card, Nat.card_sum] at hc
  omega

omit [Fintype A] in
open Classical in
/-- A sewn interval replaces two fixed occurrences by one cycle.
Every unselected segment still contributes a fixed point
(BHPW l.597–627). -/
theorem orbitCount_exchange [Finite A] (i : E ⊕ E ↪ A) :
    orbitCount (exchange i) + Nat.card E = Nat.card A := by
  let _ : Fintype A := Fintype.ofFinite _
  have hc := orbitCount_extension (Equiv.sumComm E E) i
  simp only [Nat.card_sum, orbitCount_sumComm] at hc
  simp only [exchange]
  omega

open Classical in
/-- Each interval exchange has sign minus one (BHPW l.597–627). -/
theorem sign_exchange (i : E ⊕ E ↪ A) :
    Equiv.Perm.sign (exchange i) = (-1 : ℤˣ) ^ Nat.card E := by
  simp only [exchange, Equiv.Perm.viaFintypeEmbedding_sign,
    Equiv.Perm.sign_sumComm, Nat.card_eq_fintype_card]

omit [Fintype A] in
open Classical in
/-- The cycle-count Euler inequality for arbitrary selected intervals.
The right side counts connected components of the boundary circles
joined by those intervals, before circles on the same facet are
identified (BHPW l.458–487, 597–627, 728–740). -/
theorem cycle_bound [Finite A] (p : Equiv.Perm A) (i : E ⊕ E ↪ A) :
    (orbitCount p : ℤ) + orbitCount (p * exchange i) - Nat.card E ≤
      2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {exchange i, p}) A) := by
  let _ : Fintype A := Fintype.ofFinite _
  have hb := (exchange i).orbitCount_add_orbitCount_add_orbitCount_mul_le p
  have he := orbitCount_exchange i
  omega

omit [Fintype A] in
open Classical in
/-- The cycle-count Euler characteristic of any pair of boundary
permutations is even (BHPW l.458–487, 728–740). -/
theorem even_cycle_sum [Finite A] (p q : Equiv.Perm A) :
    Even ((orbitCount p : ℤ) + orbitCount q + orbitCount (q * p) - Nat.card A) := by
  let _ : Fintype A := Fintype.ofFinite _
  have hp := TauCeti.PermutationTriple.even_eulerChar
    (TauCeti.PermutationTriple.ofTwo ((Fintype.equivFin A).permCongr p)
      ((Fintype.equivFin A).permCongr q))
  simpa only [TauCeti.PermutationTriple.eulerChar_def,
    TauCeti.PermutationTriple.ofTwo_σ0, TauCeti.PermutationTriple.ofTwo_σ1,
    TauCeti.PermutationTriple.ofTwo_σinf, Equiv.Perm.orbitCount_inv,
    ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr,
    Nat.card_eq_fintype_card] using hp

omit [Fintype A] in
open Classical in
/-- The boundary-cycle correction under arbitrary interval sewing has
even Euler characteristic (BHPW l.458–487, 597–627, 728–740). -/
theorem even_cycle_correction [Finite A] (p : Equiv.Perm A) (i : E ⊕ E ↪ A) :
    Even ((orbitCount p : ℤ) + orbitCount (p * exchange i) - Nat.card E) := by
  let _ : Fintype A := Fintype.ofFinite _
  have he := orbitCount_exchange i
  convert even_cycle_sum (exchange i) p using 1
  omega

variable {M : Type} (i : E ⊕ E ↪ A) (l : A → M)
  (h : ∀ e, l (i (.inl e)) = l (i (.inr e)))

omit [Fintype A] in
include h in
open Classical in
/-- Interval exchange preserves any label agreeing on the paired
occurrences (BHPW l.597–627). -/
theorem preserves (a : A) : l (exchange i a) = l a := by
  by_cases ha : a ∈ Set.range i
  · obtain ⟨e | e, rfl⟩ := ha
    · simpa only [exchange, Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.sumComm_apply,
      Sum.swap_inl, Sum.swap_inr] using (h e).symm
    · simpa only [exchange, Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.sumComm_apply,
      Sum.swap_inl, Sum.swap_inr] using h e
  · exact congrArg l (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
      (Equiv.sumComm E E) i ha)

open Classical in
/-- Selected intervals belonging to one resulting facet
(BHPW l.597–627). -/
abbrev Fiber (K : M) := {e : E // l (i (.inl e)) = K}

open Classical in
/-- The two occurrences of each selected interval on a specified facet
remain distinct boundary segments (BHPW l.458–487, 597–627). -/
def fiberEmbedding (K : M) : Fiber i l K ⊕ Fiber i l K ↪ {a // l a = K} where
  toFun
    | .inl e => ⟨i (.inl e.val), e.property⟩
    | .inr e => ⟨i (.inr e.val), (h e.val).symm.trans e.property⟩
  inj' := by
    rintro (a | a) (b | b) hab <;>
      simpa only [Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
        Subtype.ext_iff] using i.injective (congrArg Subtype.val hab)

omit [Fintype A] in
open Classical in
/-- Restricting interval exchange to a facet exchanges precisely the
intervals lying on that facet (BHPW l.458–487, 597–627). -/
theorem onFiber_exchange (K : M) :
    BoundaryCycles.onFiber (exchange i) l (preserves i l h) K =
      exchange (fiberEmbedding i l h K) := by
  let : DecidableEq {a // l a = K} := Classical.decEq _
  ext a
  by_cases ha : a.val ∈ Set.range i
  · obtain ⟨e | e, he⟩ := ha
    · have hk : l (i (.inl e)) = K := (congrArg l he).trans a.property
      have ha : a = fiberEmbedding i l h K (.inl ⟨e, hk⟩) := Subtype.ext he.symm
      rw [ha]
      simp only [BoundaryCycles.onFiber, Equiv.Perm.subtypePerm_apply, exchange,
        Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.sumComm_apply,
        Sum.swap_inl]
      simp [fiberEmbedding]
    · have hk : l (i (.inl e)) = K := (h e).trans ((congrArg l he).trans a.property)
      have ha : a = fiberEmbedding i l h K (.inr ⟨e, hk⟩) := Subtype.ext he.symm
      rw [ha]
      simp only [BoundaryCycles.onFiber, Equiv.Perm.subtypePerm_apply, exchange,
        Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.sumComm_apply,
        Sum.swap_inr]
      simp [fiberEmbedding]
  · have hn : a ∉ Set.range (fiberEmbedding i l h K) := by
      rintro ⟨e | e, he⟩ <;>
        exact ha ⟨_, congrArg Subtype.val he⟩
    simp only [BoundaryCycles.onFiber, Equiv.Perm.subtypePerm_apply, exchange,
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range (Equiv.sumComm E E) i ha]
    exact (congrArg Subtype.val (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
      (Equiv.sumComm (Fiber i l K) (Fiber i l K)) (fiberEmbedding i l h K) hn)).symm

end ExoticS4.Gl2.Blanchet.IntervalExchange
