module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedExternalSides
public import ExoticS4.Lib.Gl2.Blanchet.ExternalCorners

/-!
# Original external flags of the continued open web

The external flags keep their cyclic order and orientation. Each is
identified with one end of an actual maximal regular interval after
marked sewing (BHPW Figure 1, l.458–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- Original regular ends at external trivalent vertices. The second
input is reflected (BHPW Figure 1, l.478–487, 616–627). -/
abbrev ExternalEnd (red b : Bool) :=
  {e : {e : W.Edge // W.redEdge e = red} //
    W.toClosedWeb.incident (e.val, b) ∉ Set.range D.vertexLeft} ⊕
  {e : {e : V.Edge // V.redEdge e = red} //
    V.toClosedWeb.incident (e.val, !b) ∉ Set.range D.vertexRight}

/-- The original corner bijections identify external ordered sides
with their actual adjacent external regular ends
(BHPW Figure 1, l.478–487, 616–627). -/
def externalEndSideEquiv (red b : Bool) :
    D.ExternalOriginalSide red (!b) ≃ D.ExternalEnd red b :=
  Equiv.sumCongr
    (((F.corners red).edgeAtEquiv (!b)).subtypeEquiv (fun s => by
      simpa only [Bool.not_not] using
        not_congr (congrArg (fun v => v ∈ Set.range D.vertexLeft)
          ((F.corners red).edgeAtEquiv_vertex (!b) s)).to_iff.symm))
    (((G.corners red).edgeAtEquiv b).subtypeEquiv (fun s => by
      simpa only [Bool.not_not] using
        not_congr (congrArg (fun v => v ∈ Set.range D.vertexRight)
          ((G.corners red).edgeAtEquiv_vertex b s)).to_iff.symm))

/-- Forget only the recorded color and externality proofs, retaining
both the original edge and reflected direction (BHPW l.478–487). -/
def forgetExternalEnd : (Σ red, Σ b, D.ExternalEnd red b) →
    (W.Edge × Bool) ⊕ (V.Edge × Bool)
  | ⟨_, b, .inl e⟩ => .inl (e.val.val, b)
  | ⟨_, b, .inr e⟩ => .inr (e.val.val, b)

/-- Color and the externality proofs are determined by the actual
colored oriented end (BHPW Figure 1, l.478–487). -/
theorem forgetExternalEnd_injective : Function.Injective D.forgetExternalEnd := by
  rintro ⟨r, b, e | e⟩ ⟨s, c, f | f⟩ he
  · rcases e with ⟨⟨e, hr⟩, hv⟩
    rcases f with ⟨⟨f, hs⟩, hw⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
    dsimp only at hr hs
    subst r
    subst s
    rfl
  · cases he
  · cases he
  · rcases e with ⟨⟨e, hr⟩, hv⟩
    rcases f with ⟨⟨f, hs⟩, hw⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
    dsimp only at hr hs
    subst r
    subst s
    rfl

/-- Partition external flags by their color and oriented regular end.
No trivalent flag is introduced at a common regular boundary point
(BHPW Figure 1, l.478–487, 616–620). -/
def externalFlagEquiv : D.ExternalVertex × Fin 3 ≃ (Σ red, Σ b, D.ExternalEnd red b) where
  toFun x := match x with
    | (.inl v, k) => ⟨W.redEdge (W.ends (v.val, k)).1, (W.ends (v.val, k)).2,
        .inl ⟨⟨(W.ends (v.val, k)).1, rfl⟩, by
          simpa only [W.toClosedWeb.incident_ends] using v.property⟩⟩
    | (.inr v, k) => ⟨V.redEdge (V.ends (v.val, k)).1, !(V.ends (v.val, k)).2,
        .inr ⟨⟨(V.ends (v.val, k)).1, rfl⟩, by
          simpa only [Bool.not_not, V.toClosedWeb.incident_ends] using v.property⟩⟩
  invFun x := match x with
    | ⟨_, b, .inl e⟩ => (.inl ⟨W.toClosedWeb.incident (e.val.val, b), e.property⟩,
        (W.ends.symm (e.val.val, b)).2)
    | ⟨_, b, .inr e⟩ => (.inr ⟨V.toClosedWeb.incident (e.val.val, !b), e.property⟩,
        (V.ends.symm (e.val.val, !b)).2)
  left_inv x := by
    rcases x with ⟨v | v, k⟩
    · simp only [Prod.mk.eta, Equiv.symm_apply_apply, W.toClosedWeb.incident_ends]
    · simp only [Bool.not_not, Prod.mk.eta, Equiv.symm_apply_apply, V.toClosedWeb.incident_ends]
  right_inv x := by
    rcases x with ⟨red, b, e | e⟩
    · have hp : (W.toClosedWeb.incident (e.val.val, b),
          (W.ends.symm (e.val.val, b)).2) = W.ends.symm (e.val.val, b) := by
        rw [TauCeti.ClosedWeb.incident_def]
      have he := (congrArg W.ends hp).trans (W.ends.apply_symm_apply (e.val.val, b))
      dsimp only
      apply D.forgetExternalEnd_injective
      change Sum.inl
        ((W.ends (W.toClosedWeb.incident (e.val.val, b),
          (W.ends.symm (e.val.val, b)).2)).1,
         (W.ends (W.toClosedWeb.incident (e.val.val, b),
          (W.ends.symm (e.val.val, b)).2)).2) = Sum.inl (e.val.val, b)
      simpa only [Prod.mk.eta] using congrArg Sum.inl he
    · have hp : (V.toClosedWeb.incident (e.val.val, !b),
          (V.ends.symm (e.val.val, !b)).2) = V.ends.symm (e.val.val, !b) := by
        rw [TauCeti.ClosedWeb.incident_def]
      have he := (congrArg V.ends hp).trans (V.ends.apply_symm_apply (e.val.val, !b))
      apply D.forgetExternalEnd_injective
      change Sum.inr
        ((V.ends (V.toClosedWeb.incident (e.val.val, !b),
          (V.ends.symm (e.val.val, !b)).2)).1,
         !(V.ends (V.toClosedWeb.incident (e.val.val, !b),
          (V.ends.symm (e.val.val, !b)).2)).2) = Sum.inr (e.val.val, b)
      simpa only [Bool.not_not] using
        congrArg (fun d : V.Edge × Bool => Sum.inr (d.1, !d.2)) he

/-- The actual regular interval incident to each external oriented end
(BHPW Figure 1, l.478–487, 616–620). -/
def regularEndEquiv (red : Bool) (b : Bool) :
    D.ExternalEnd red b ≃ (D.sewing red).RegularInitial :=
  (D.externalEndSideEquiv red b).symm.trans (match b with
    | false => D.regularInitialEquiv red
    | true => (D.regularTerminalEquiv red).trans (D.sewing red).regularEndpoints.symm)

/-- Reorder colored oriented regular ends without changing either their
color or direction (BHPW Figure 1, l.478–487). -/
def coloredEndEquiv : (Σ red, Σ _b : Bool, (D.sewing red).RegularInitial) ≃
    (Σ red, (D.sewing red).RegularInitial) × Bool where
  toFun x := (⟨x.1, x.2.2⟩, x.2.1)
  invFun x := ⟨x.1.1, x.2, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- All external flags are exactly the oriented ends of the actual
continued colored regular intervals (BHPW Figure 1, l.478–487, 616–620). -/
def regularEnds : D.ExternalVertex × Fin 3 ≃
    (Σ red, (D.sewing red).RegularInitial) × Bool :=
  D.externalFlagEquiv.trans
    ((Equiv.sigmaCongrRight (fun red => Equiv.sigmaCongrRight
      (fun b => D.regularEndEquiv red b))).trans D.coloredEndEquiv)

/-- The new end direction is the original first-side direction
(BHPW Figure 1, l.478–487). -/
@[simp] theorem regularEnds_left_direction
    (v : {v : W.Vertex // v ∉ Set.range D.vertexLeft}) (k : Fin 3) :
    (D.regularEnds (.inl v, k)).2 = (W.ends (v.val, k)).2 := rfl

/-- Reflection reverses each original second-side end direction
(BHPW Figure 1, l.478–487, 616–627). -/
@[simp] theorem regularEnds_right_direction
    (v : {v : V.Vertex // v ∉ Set.range D.vertexRight}) (k : Fin 3) :
    (D.regularEnds (.inr v, k)).2 = !(V.ends (v.val, k)).2 := rfl

/-- External ends retain their original first-side color
(BHPW Figure 1, l.478–487). -/
@[simp] theorem regularEnds_left_color
    (v : {v : W.Vertex // v ∉ Set.range D.vertexLeft}) (k : Fin 3) :
    (D.regularEnds (.inl v, k)).1.1 = decide (k = 0) := W.red_ends v.val k

/-- External ends retain their original second-side color
(BHPW Figure 1, l.478–487). -/
@[simp] theorem regularEnds_right_color
    (v : {v : V.Vertex // v ∉ Set.range D.vertexRight}) (k : Fin 3) :
    (D.regularEnds (.inr v, k)).1.1 = decide (k = 0) := V.red_ends v.val k

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
