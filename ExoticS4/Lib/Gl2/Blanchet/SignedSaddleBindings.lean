module

public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleBoundary
public import ExoticS4.Lib.Gl2.Blanchet.ClosedBindings

/-!
# Binding circles under a red saddle replacement

For an arbitrary closing prefoam, changing the local matching in BHPW
(2.10), l.514–520, composes the interval-return permutation with the
transposition of the two local intervals. This compares the actual
binding circles, rather than assigning a saddle sign. It is one part of
the evaluation comparison requested at BHPW l.774.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

/-- The orientation coordinate of an arbitrary binding endpoint is
its second coordinate in the four-vertex web (BHPW l.478–487). -/
theorem endpoint_snd (J : BindingIntervals web) (j : J.Interval) (b : Bool) :
    (J.endpoint (j, b)).2 = b := J.orientation j b

/-- Every permutation of two elements is determined by its value at
one element (BHPW (2.10), l.514–520). -/
theorem boolPerm_apply (p : Equiv.Perm Bool) (b : Bool) :
    p b = (b ^^ p false) := by
  have h : p false ≠ p true := p.injective.ne Bool.false_ne_true
  cases hp : p false <;> cases hq : p true <;> cases b <;> simp_all

/-- The identity and transposition are the only return permutations
on the two local intervals (BHPW (2.10), l.514–520). -/
theorem boolPerm_eq (p : Equiv.Perm Bool) :
    p = if p false then Equiv.boolNot else 1 := by
  ext b
  rw [boolPerm_apply p b]
  cases p false <;> cases b <;> rfl

/-- The inverse two-element permutation has the same explicit formula
(BHPW (2.10), l.514–520). -/
theorem boolPerm_symm_apply (p : Equiv.Perm Bool) (b : Bool) :
    p.symm b = (b ^^ p false) := by
  apply p.injective
  rw [p.apply_symm_apply, boolPerm_apply]
  simp

/-- An index for the cycles of the identity or transposition
(BHPW l.514–520, 728–747). -/
def boolCycleLabel (flip : Bool) (b : Bool) : Fin (if flip then 1 else 2) :=
  ⟨if flip then 0 else if b then 1 else 0, by decide +revert⟩

/-- The cycle index is constant under an interval-return step
(BHPW l.514–520, 728–747). -/
theorem boolCycleLabel_next (flip b : Bool) :
    boolCycleLabel flip ((if flip then Equiv.boolNot else 1) b) =
      boolCycleLabel flip b := by decide +revert

/-- The quotient of two intervals is two binding circles for the
identity and one for the transposition (BHPW l.514–520, 728–747). -/
def boolCycleEquiv (flip : Bool) :
    BoundaryCycles (if flip then Equiv.boolNot else 1) ≃ Fin (if flip then 1 else 2) where
  toFun := BoundaryCycles.lift _ (boolCycleLabel flip) (boolCycleLabel_next flip)
  invFun c := ⟦decide (c.val = 1)⟧
  left_inv c := Quotient.inductionOn c (fun b => Quotient.sound
    (sameCycle_of_fin_power _ _ _ (by decide +revert)))
  right_inv := by decide +revert

/-- Exact number of cycles of an arbitrary two-element return
permutation (BHPW l.514–520, 728–747). -/
theorem card_boolCycles (p : Equiv.Perm Bool) :
    Nat.card (BoundaryCycles p) = if p false then 1 else 2 :=
  (congrArg (fun q => Nat.card (BoundaryCycles q)) (boolPerm_eq p)).trans
    ((Nat.card_congr (boolCycleEquiv (p false))).trans (Nat.card_fin _))

/-- The two return permutations differ by the actual transposition of
the local intervals, for every closing matching (BHPW l.514–520, 774). -/
theorem closedNext_saddle (J : BindingIntervals web) (i : Bool) :
    (intervals true).closedNext J i = (intervals false).closedNext J (!i) := by
  simp only [BindingIntervals.closedNext, BindingIntervals.atEndpoint,
    BindingIntervals.intervalAt, Equiv.trans_apply, Equiv.coe_fn_mk]
  simp only [Equiv.symm_mk, Equiv.coe_fn_mk, Bool.true_and, Bool.false_and,
    Bool.xor_true, Bool.xor_false]
  rw [endpoint_snd, Bool.xor_false]

/-- For every closing matching, exactly one of the two local
replacements produces one new binding circle and the other produces
two. These are the actual alternating interval quotients
(BHPW (2.10), l.514–520, l.774). -/
theorem card_gluedCircle_saddle (J : BindingIntervals web) :
    Nat.card ((intervals false).GluedCircle J) +
      Nat.card ((intervals true).GluedCircle J) = 3 := by
  rw [card_boolCycles, card_boolCycles, closedNext_saddle]
  rw [Bool.not_false, boolPerm_apply _ true]
  cases (intervals false).closedNext J false <;> rfl

/-- Relabel the intervals of an arbitrary closing matching by their
initial vertices. This is a bijection of the actual intervals
(BHPW l.458–487, 514–520). -/
def closingIntervalEquiv (J : BindingIntervals web) : Bool ≃ J.Interval :=
  (intervals false).atEndpoint J false

/-- The initial endpoint is exactly the prescribed boundary vertex
under the interval bijection (BHPW l.478–487, 514–520). -/
theorem closingIntervalEquiv_initial (J : BindingIntervals web) (i : Bool) :
    J.endpoint (closingIntervalEquiv J i, false) = (i, false) := by
  simpa only [closingIntervalEquiv, Equiv.coe_fn_mk, Bool.false_and, Bool.xor_false] using
    (intervals false).endpoint_atEndpoint J i false

/-- The return permutation compares the terminal and initial interval
bijections exactly (BHPW l.478–487, 514–520). -/
theorem closingIntervalEquiv_at_terminal (J : BindingIntervals web) (i : Bool) :
    (intervals false).atEndpoint J true (((intervals false).closedNext J).symm i) =
      closingIntervalEquiv J i :=
  ((intervals false).atEndpoint J true).apply_symm_apply
    (((intervals false).atEndpoint J false) i)

/-- Every closing matching, with its own interval type, is one of the
two local oriented matchings under the explicit interval bijection.
The endpoint equation retains both actual boundary vertices
(BHPW (2.10), l.514–520). -/
theorem closingIntervalEquiv_endpoint (J : BindingIntervals web) (i b : Bool) :
    J.endpoint (closingIntervalEquiv J i, b) =
      (intervals (((intervals false).closedNext J) false)).endpoint (i, b) := by
  cases b with
  | false => simpa only [Equiv.coe_fn_mk, Bool.and_false, Bool.xor_false] using
      closingIntervalEquiv_initial J i
  | true =>
    have h := (intervals false).endpoint_atEndpoint J
      (((intervals false).closedNext J).symm i) true
    rw [closingIntervalEquiv_at_terminal] at h
    simpa only [boolPerm_symm_apply, Equiv.coe_fn_mk,
      Bool.false_and, Bool.xor_false, Bool.and_true] using h

end ExoticS4.Gl2.Blanchet.SignedSaddle
