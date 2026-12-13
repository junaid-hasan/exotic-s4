module

public import ExoticS4.Lib.Gl2.Blanchet.RegularPiecePartition

/-!
# Closed regular subpermutations

A finite permutation embedded in the regular part of a boundary gives
actual regular circles. The embedding retains oriented successors and
all invariant attachments (BHPW (2.19), l.616–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {A X : Type} [Finite A] [Finite X]
  (q : Equiv.Perm A) (p : Equiv.Perm X) (R : X → Prop)
  (ι : A ↪ Piece R) (hι : ∀ a, p (ι a).val = (ι (q a)).val)

include hι

omit [Finite A] [Finite X] in
/-- Iterated regular continuation on the embedded subpermutation never
reaches a binding side (BHPW (2.19), l.616–620). -/
theorem embedded_iterate (a : A) (n : ℕ) :
    (suppressionNext p R).traceStep^[n] (.inr (ι a)) = .inr (ι ((q ^ n) a)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Equiv.traceStep_inr]
    have hs : suppressionNext p R (.inr (ι ((q ^ n) a))) =
        .inr (ι (q ((q ^ n) a))) := by
      apply (suppressionPartition R).injective
      simpa [suppressionNext, Equiv.permCongr_apply, suppressionPartition] using
        hι ((q ^ n) a)
    simpa only [pow_succ', Equiv.Perm.mul_apply] using hs

/-- Every embedded regular piece belongs to an actual closed regular
component; periodicity is proved using the finite source permutation
(BHPW (2.19), l.616–620). -/
def embeddedLoop (a : A) : (suppressionNext p R).traceLoop :=
  ⟨ι a, (Equiv.mem_traceLoop_iff _).mpr ⟨orderOf q, orderOf_pos q, by
    simpa only [pow_orderOf_eq_one, Equiv.Perm.one_apply] using
      embedded_iterate q p R ι hι a (orderOf q)⟩⟩

/-- The induced closed regular pieces follow the original orientation
(BHPW (2.19), l.616–620). -/
theorem embeddedLoop_next (a : A) :
    (suppressionNext p R).traceLoopPerm (embeddedLoop q p R ι hι a) =
      embeddedLoop q p R ι hι (q a) := by
  apply Subtype.ext
  apply Subtype.ext
  exact (loop_next p R _).symm.trans (hι a)

/-- Iterating the actual closed regular permutation agrees with the
source permutation (BHPW (2.19), l.616–620). -/
theorem embeddedLoop_pow (a : A) (n : ℕ) :
    ((suppressionNext p R).traceLoopPerm ^ n) (embeddedLoop q p R ι hι a) =
      embeddedLoop q p R ι hι ((q ^ n) a) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [pow_succ', Equiv.Perm.mul_apply, ih] using
      embeddedLoop_next q p R ι hι ((q ^ n) a)

/-- The embedded source circles are actual regular circles, with no
identification of distinct source circles (BHPW (2.19), l.616–620). -/
def embeddedCircles : BoundaryCycles q ↪ Circle p R where
  toFun := BoundaryCycles.lift q (fun a => ⟦embeddedLoop q p R ι hι a⟧) (fun a => by
    rw [← embeddedLoop_next q p R ι hι a]
    exact Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left))
  inj' := by
    intro c d
    induction c using Quotient.inductionOn with
    | h a =>
      induction d using Quotient.inductionOn with
      | h b =>
        intro h
        obtain ⟨n, hn⟩ := (Quotient.exact h).exists_nat_pow_eq
        rw [embeddedLoop_pow] at hn
        have he := ι.injective (congrArg Subtype.val hn)
        exact Quotient.sound (he ▸ Equiv.Perm.SameCycle.rfl.pow_right)

/-- A circle represented by a source piece maps to that piece's actual
closed regular component (BHPW (2.19), l.616–620). -/
@[simp] theorem embeddedCircles_mk (a : A) :
    embeddedCircles q p R ι hι ⟦a⟧ = ⟦embeddedLoop q p R ι hι a⟧ := rfl

/-- Every actual piece of an embedded circle comes from that same
source circle. Sewing cannot add pieces to a closed regular
subpermutation (BHPW (2.19), l.616–620). -/
theorem embeddedCircles_piece (c : BoundaryCycles q)
    (u : (suppressionNext p R).traceLoop)
    (hu : (⟦u⟧ : Circle p R) = embeddedCircles q p R ι hι c) :
    ∃ a, (⟦a⟧ : BoundaryCycles q) = c ∧ embeddedLoop q p R ι hι a = u := by
  have hc : embeddedCircles q p R ι hι c = ⟦embeddedLoop q p R ι hι c.out⟧ :=
    congrArg (embeddedCircles q p R ι hι) c.out_eq.symm
  obtain ⟨n, hn⟩ := (Quotient.exact (hc.symm.trans hu.symm)).exists_nat_pow_eq
  rw [embeddedLoop_pow] at hn
  exact ⟨(q ^ n) c.out,
    (Quotient.sound (Equiv.Perm.SameCycle.rfl.pow_left)).trans c.out_eq, hn⟩

/-- Every invariant boundary attachment is retained on the embedded
actual regular circles (BHPW l.616–620, 728–740). -/
theorem embeddedCircles_attachment {M : Type} (l : X → M)
    (hl : ∀ x, l (p x) = l x) (c : BoundaryCycles q) :
    circleAttachment p R l hl (embeddedCircles q p R ι hι c) =
      BoundaryCycles.lift q (fun a => l (ι a).val)
        (fun a => (congrArg l (hι a)).symm.trans (hl (ι a).val)) c := by
  induction c using Quotient.inductionOn with
  | h a => exact circleAttachment_mk p R l hl _

end ExoticS4.Gl2.Blanchet.RegularContinuation
