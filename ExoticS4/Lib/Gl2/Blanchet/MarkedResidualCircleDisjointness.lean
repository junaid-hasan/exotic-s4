module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedOutputCircles

/-!
# Original interval disjointness from transported whole circles

Disjointness is checked on the original marked inputs. It then implies
disjointness in the actual output marking, after maximal regular
continuation (BHPW (2.19), l.616–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- Original first-input interval disjointness from the chosen original
whole circles suffices after sewing. Circles from the opposite input
are automatically disjoint (BHPW (2.19), l.616–620). -/
theorem residualLeft_avoidsUntouched (red : Bool) {T : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (x : {x : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft //
      x ∉ Set.range (D.sewing red).intervalLeft})
    (hx : ∀ t c, κ t = .inl c →
      (regularPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val).1 ≠
        .inr c.val) :
    D.AvoidsUntouched red κ ((D.sewing red).residualLeft x) := by
  intro t a ha he
  cases a with
  | inl a =>
    have hc : κ t = .inl a.1 := by
      simpa only [MarkedSewing.untouchedCycleEquiv, Equiv.trans_apply,
        Equiv.Perm.sameCycleQuotientSumCongrEquiv_mk_inl,
        Equiv.sumCongr_apply, Sum.map_inl, circlePieceCycles_mk] using ha.symm
    have hp := congrArg Subtype.val ((D.sewing red).residualLeft.injective he)
    exact hx t a.1 hc (congrArg (fun y =>
      (regularPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft y).1) hp.symm)
  | inr a => exact Sum.inr_ne_inl (congrArg (fun z => z.val.val) he)

/-- The same original disjointness criterion applies to second-input
intervals and whole circles (BHPW (2.19), l.616–620). -/
theorem residualRight_avoidsUntouched (red : Bool) {T : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (x : {x : RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight //
      x ∉ Set.range (D.sewing red).intervalRight})
    (hx : ∀ t c, κ t = .inr c →
      (regularPieceEquiv G red (D.sewing red).circleRight (D.sewing red).marksRight x.val).1 ≠
        .inr c.val) :
    D.AvoidsUntouched red κ ((D.sewing red).residualRight x) := by
  intro t a ha he
  cases a with
  | inl a => exact Sum.inl_ne_inr (congrArg (fun z => z.val.val) he)
  | inr a =>
    have hc : κ t = .inr a.1 := by
      simpa only [MarkedSewing.untouchedCycleEquiv, Equiv.trans_apply,
        Equiv.Perm.sameCycleQuotientSumCongrEquiv_mk_inr,
        Equiv.sumCongr_apply, Sum.map_inr, circlePieceCycles_mk] using ha.symm
    have hp := congrArg Subtype.val ((D.sewing red).residualRight.injective he)
    exact hx t a.1 hc (congrArg (fun y =>
      (regularPieceEquiv G red (D.sewing red).circleRight (D.sewing red).marksRight y).1) hp.symm)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
