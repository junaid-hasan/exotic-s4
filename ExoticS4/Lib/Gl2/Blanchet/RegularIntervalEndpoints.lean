module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlagPieces
public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentTransport

/-!
# Trivalent flags of maximal regular intervals

An original trivalent endpoint in a regular support determines a unique
end of a maximal interval. Interior marks do not change that endpoint
(BHPW Figure 1, l.478–487, (2.19), l.616–620, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)

/-- Original piece at the specified end of a maximal regular interval
(BHPW l.616–620, 774). -/
def intervalEndPiece (a : Initial (next F red circle n) R) (b : Bool) :
    RegularPiece F red circle n :=
  if b then ⟨(endpoints (next F red circle n) R a).val.val,
    hR _ (endpoints (next F red circle n) R a).val.property⟩
  else ⟨a.val.val, hR _ a.val.property⟩

/-- Any original initial trivalent endpoint in the support is an
initial interface for a maximal regular interval (BHPW l.478–487, 616–620). -/
theorem initial_of_endpoint (x : Piece R) (e : W.Edge × Bool)
    (hx : endpoint F red circle n ⟨x.val, hR _ x.property⟩ false = some e) :
    ¬ R ((next F red circle n).symm x.val) :=
  fun hp => Option.some_ne_none e (hx.symm.trans
    ((prev_regular_iff F red circle n ⟨x.val, hR _ x.property⟩).mp (hR _ hp)))

/-- The terminal version retains the actual final piece of the
maximal interval (BHPW l.478–487, 616–620). -/
theorem terminal_of_endpoint (x : Piece R) (e : W.Edge × Bool)
    (hx : endpoint F red circle n ⟨x.val, hR _ x.property⟩ true = some e) :
    ¬ R (next F red circle n x.val) :=
  fun hp => Option.some_ne_none e (hx.symm.trans
    ((next_regular_iff F red circle n ⟨x.val, hR _ x.property⟩).mp (hR _ hp)))

/-- An original trivalent flag in the regular support selects its
unique maximal interval, in the specified direction (BHPW l.616–620, 774). -/
def intervalAtEndpoint (x : Piece R) (b : Bool) (e : W.Edge × Bool)
    (hx : endpoint F red circle n ⟨x.val, hR _ x.property⟩ b = some e) :
    Initial (next F red circle n) R :=
  match b with
  | false => ⟨x, initial_of_endpoint F red circle n R hR x e hx⟩
  | true => (endpoints (next F red circle n) R).symm
      ⟨x, terminal_of_endpoint F red circle n R hR x e hx⟩

/-- Continuing to the chosen end returns exactly the original
trivalent piece, including its finite position (BHPW l.616–620, 774). -/
theorem intervalAtEndpoint_piece (x : Piece R) (b : Bool) (e : W.Edge × Bool)
    (hx : endpoint F red circle n ⟨x.val, hR _ x.property⟩ b = some e) :
    intervalEndPiece F red circle n R hR (intervalAtEndpoint F red circle n R hR x b e hx) b =
      ⟨x.val, hR _ x.property⟩ := by
  cases b <;> simp only [intervalEndPiece, intervalAtEndpoint, Bool.false_eq_true,
    ↓reduceIte, Equiv.apply_symm_apply]

/-- A fixed oriented end piece determines its entire maximal interval
(BHPW l.616–620, 774). -/
theorem intervalEndPiece_injective (b : Bool) :
    Function.Injective (fun a => intervalEndPiece F red circle n R hR a b) := by
  cases b
  · exact fun a c he => Subtype.ext (Subtype.ext
      (congrArg (fun x : RegularPiece F red circle n => x.val) he))
  · exact fun a c he => (endpoints (next F red circle n) R).injective
      (Subtype.ext (Subtype.ext (congrArg (fun x : RegularPiece F red circle n => x.val) he)))

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
