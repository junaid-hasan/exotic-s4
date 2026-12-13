module

public import ExoticS4.Lib.Gl2.Blanchet.RegularContinuation

/-!
# Regular circles as boundary circles avoiding binding pieces

A closed regular component is precisely an actual cut-boundary circle
containing no nonregular piece. This characterization permits comparison
under insertion and suppression of regular marks without choosing cuts
(BHPW l.430–432, 478–487, 616–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} [Finite X] (p : Equiv.Perm X) (R : X → Prop)

/-- Boundary circles with no nonregular piece (BHPW l.430–432, 616–620). -/
abbrev RegularBoundaryCircle :=
  {c : BoundaryCycles p // ∀ b : {x : X // ¬ R x}, c ≠ ⟦b.val⟧}

/-- The actual boundary circle of a regular circle contains no
nonregular piece (BHPW l.430–432, 616–620). -/
theorem circle_avoids_nonregular (c : Circle p R) (b : {x : X // ¬ R x}) :
    (boundaryEquiv p R).symm (.inr c) ≠ ⟦b.val⟧ := by
  intro h
  simpa only [Equiv.apply_symm_apply, boundaryEquiv_nonregular, reduceCtorEq] using
    congrArg (boundaryEquiv p R) h

/-- A boundary circle avoiding all binding pieces lies in the
regular-circle summand of the actual contraction (BHPW l.616–620). -/
theorem regularBoundaryCircle_exists (c : RegularBoundaryCircle p R) :
    ∃ d : Circle p R, boundaryEquiv p R c.val = .inr d := by
  cases h : boundaryEquiv p R c.val with
  | inr d => exact ⟨d, rfl⟩
  | inl d =>
    induction d using Quotient.inductionOn with
    | h b =>
      exact False.elim (c.property b ((boundaryEquiv p R).injective
        (h.trans (boundaryEquiv_nonregular p R b).symm)))

/-- Actual closed regular components are exactly boundary circles
avoiding the nonregular pieces (BHPW l.430–432, 616–620). -/
def circleSupportEquiv : Circle p R ≃ RegularBoundaryCircle p R where
  toFun c := ⟨(boundaryEquiv p R).symm (.inr c), circle_avoids_nonregular p R c⟩
  invFun c := (regularBoundaryCircle_exists p R c).choose
  left_inv c := Sum.inr.inj
    ((regularBoundaryCircle_exists p R
      ⟨(boundaryEquiv p R).symm (.inr c), circle_avoids_nonregular p R c⟩).choose_spec.symm.trans
        ((boundaryEquiv p R).apply_symm_apply (.inr c)))
  right_inv c := Subtype.ext ((Equiv.symm_apply_eq (boundaryEquiv p R)).mpr
    (regularBoundaryCircle_exists p R c).choose_spec.symm)

/-- The support comparison remembers each actual closed regular piece
(BHPW l.430–432, 616–620). -/
@[simp] theorem circleSupportEquiv_mk (u : (suppressionNext p R).traceLoop) :
    (circleSupportEquiv p R ⟦u⟧).val = ⟦u.val.val⟧ :=
  (Equiv.symm_apply_eq (boundaryEquiv p R)).mpr (boundaryEquiv_loop p R u).symm

variable {Y : Type} [Finite Y] (q : Equiv.Perm Y) (S : Y → Prop)
  (e : BoundaryCycles p ≃ BoundaryCycles q)
  (b : {x : X // ¬ R x} ≃ {y : Y // ¬ S y})
  (he : ∀ x, e ⟦x.val⟧ = ⟦(b x).val⟧)

/-- A constructed boundary comparison retaining all nonregular pieces
restricts to the actual regular circles (BHPW l.430–432, 616–620). -/
def regularSupportCongr : RegularBoundaryCircle p R ≃ RegularBoundaryCircle q S :=
  e.subtypeEquiv (fun _ =>
    ⟨fun h y => (b.surjective y).elim (fun x hx hc => h x (e.injective
      (hc.trans ((he x).trans (congrArg (fun z => (⟦z.val⟧ : BoundaryCycles q)) hx)).symm))),
      fun h x hc => h (b x) ((congrArg e hc).trans (he x))⟩)

/-- All actual closed regular components correspond, using only the
boundary comparison and its proved binding-piece compatibility
(BHPW l.430–432, 616–620). -/
def regularCircleCongr : Circle p R ≃ Circle q S :=
  (circleSupportEquiv p R).trans ((regularSupportCongr p R q S e b he).trans
    (circleSupportEquiv q S).symm)

/-- The regular-circle comparison commutes with inclusion into the
actual cut-boundary circles (BHPW l.430–432, 616–620). -/
theorem regularCircleCongr_boundary (c : Circle p R) :
    (circleSupportEquiv q S (regularCircleCongr p R q S e b he c)).val =
      e (circleSupportEquiv p R c).val := by
  exact congrArg Subtype.val ((circleSupportEquiv q S).apply_symm_apply _)

end ExoticS4.Gl2.Blanchet.RegularContinuation
