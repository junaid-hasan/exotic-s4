module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedWebFlattenIncidence

/-!
# The actual output web under flattening

The constructed maximal regular component comparisons retain all external
oriented flags with their cyclic slots, and all vertex-free circles
(BHPW Figure 1, l.478–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)
  (m : (red : Bool) → RegularPiece F red (D.sewing red).circleLeft
    (D.sewing red).marksLeft → ℕ)
  (n : (red : Bool) → RegularPiece G red (D.sewing red).circleRight
    (D.sewing red).marksRight → ℕ)
  (hm : ∀ red i, m red ((D.sewing red).intervalLeft i) = 0)
  (hn : ∀ red i, n red ((D.sewing red).intervalRight i) = 0)

/-- The external oriented-end parametrization is independent of the
inserted regular marks (BHPW l.478–487, 616–620). -/
theorem flatten_externalEndSideEquiv (red b : Bool) :
    (D.flatten m n hm hn).externalEndSideEquiv red b = D.externalEndSideEquiv red b := rfl

/-- At an initial end, the interval is the actual outgoing interface
(BHPW l.478–487, 616–620). -/
theorem regularEndEquiv_initialInterface (red : Bool) (x : D.ExternalEnd red false) :
    D.regularEndEquiv red false x =
      D.regularInitialEquiv red ((D.externalEndSideEquiv red false).symm x) := rfl

/-- At a terminal end, the interval is recovered by reversing the
actual endpoint bijection (BHPW l.478–487, 616–620). -/
theorem regularEndEquiv_terminalInterface (red : Bool) (x : D.ExternalEnd red true) :
    D.regularEndEquiv red true x = (D.sewing red).regularEndpoints.symm
      (D.regularTerminalEquiv red ((D.externalEndSideEquiv red true).symm x)) := rfl

/-- Continuing the interval incident to a terminal oriented end returns
its actual incoming interface (BHPW l.478–487, 616–620). -/
theorem regularEndpoints_regularEndEquiv_terminal (red : Bool) (x : D.ExternalEnd red true) :
    (D.sewing red).regularEndpoints (D.regularEndEquiv red true x) =
      D.regularTerminalEquiv red ((D.externalEndSideEquiv red true).symm x) := by
  rw [D.regularEndEquiv_terminalInterface, Equiv.apply_symm_apply]

/-- Every oriented external regular end retains its actual maximal
regular interval (BHPW l.478–487, 616–620). -/
theorem flatten_regularEndEquiv (red b : Bool) (x : D.ExternalEnd red b) :
    (D.sewing red).flattenRegularInitialEquiv (m red) (n red) (hm red) (hn red)
      (D.regularEndEquiv red b x) =
      (D.flatten m n hm hn).regularEndEquiv red b x := by
  cases b
  · exact (congrArg
      ((D.sewing red).flattenRegularInitialEquiv (m red) (n red) (hm red) (hn red))
      (D.regularEndEquiv_initialInterface red x)).trans
        ((D.flatten_regularInitialEquiv m n hm hn red _).trans
          ((D.flatten m n hm hn).regularEndEquiv_initialInterface red x).symm)
  · have h := (D.sewing red).flatten_regularEndpoints (m red) (n red) (hm red) (hn red)
      (D.regularEndEquiv red true x)
    exact ((D.flatten m n hm hn).sewing red).regularEndpoints.injective
      (h.symm.trans ((congrArg
        ((D.sewing red).flattenRegularTerminalEquiv (m red) (n red) (hm red) (hn red))
        (D.regularEndpoints_regularEndEquiv_terminal red x)).trans
        ((D.flatten_regularTerminalEquiv m n hm hn red _).trans
          ((D.flatten m n hm hn).regularEndpoints_regularEndEquiv_terminal red x).symm)))

/-- External trivalent flags keep their exact original color,
orientation and cyclic slot (BHPW Figure 1, l.478–487). -/
theorem flatten_externalFlagEquiv (x : D.ExternalVertex × Fin 3) :
    (D.flatten m n hm hn).externalFlagEquiv x = D.externalFlagEquiv x := by
  rcases x with ⟨v | v, k⟩ <;> rfl

/-- The output flag map uses precisely its external oriented end
(BHPW Figure 1, l.478–487, 616–620). -/
theorem regularEnds_externalFlag (x : D.ExternalVertex × Fin 3) :
    D.regularEnds x =
      (⟨(D.externalFlagEquiv x).1, D.regularEndEquiv (D.externalFlagEquiv x).1
        (D.externalFlagEquiv x).2.1 (D.externalFlagEquiv x).2.2⟩,
        (D.externalFlagEquiv x).2.1) := rfl

/-- Actual maximal regular output intervals correspond in both colors
(BHPW Figure 1, l.478–487, 616–620). -/
def flattenOutputEdgeEquiv : D.outputWeb.Edge ≃ (D.flatten m n hm hn).outputWeb.Edge :=
  Equiv.sigmaCongrRight (fun red =>
    (D.sewing red).flattenRegularInitialEquiv (m red) (n red) (hm red) (hn red))

/-- Actual maximal regular output circles correspond in both colors
(BHPW l.430–432, 616–620). -/
def flattenOutputCircleEquiv : D.outputWeb.Circle ≃ (D.flatten m n hm hn).outputWeb.Circle :=
  Equiv.sigmaCongrRight (fun red =>
    ((D.sewing red).flattenRegularCircleEquiv (m red) (n red) (hm red) (hn red)).symm)

/-- The constructed edge map retains every actual external flag,
including its orientation and cyclic slot (BHPW l.478–487, 616–620). -/
theorem flatten_outputEnds (x : D.ExternalVertex × Fin 3) :
    (D.flatten m n hm hn).regularEnds x =
      (D.flattenOutputEdgeEquiv m n hm hn (D.regularEnds x).1, (D.regularEnds x).2) := by
  have h := D.flatten_regularEndEquiv m n hm hn (D.externalFlagEquiv x).1
    (D.externalFlagEquiv x).2.1 (D.externalFlagEquiv x).2.2
  have hf := (D.flatten m n hm hn).regularEnds_externalFlag x
  rw [D.flatten_externalFlagEquiv] at hf
  rw [hf, D.regularEnds_externalFlag]
  exact congrArg (fun a =>
    ((⟨(D.externalFlagEquiv x).1, a⟩ : (D.flatten m n hm hn).outputWeb.Edge),
      (D.externalFlagEquiv x).2.1)) h.symm

/-- Flattening gives an actual oriented output-web isomorphism,
retaining every cyclic flag slot and every maximal regular component
(BHPW Figure 1, l.478–487, 616–620). -/
def flattenOutputWebIso :
    D.outputWeb.toClosedWeb.Iso (D.flatten m n hm hn).outputWeb.toClosedWeb where
  vertex := Equiv.refl _
  edge := D.flattenOutputEdgeEquiv m n hm hn
  circle := D.flattenOutputCircleEquiv m n hm hn
  map_ends := D.flatten_outputEnds m n hm hn

/-- Every maximal regular interval retains its actual color
(BHPW Figure 1, l.478–487). -/
@[simp] theorem flattenOutputWebIso_redEdge (e : D.outputWeb.Edge) :
    (D.flatten m n hm hn).outputWeb.redEdge ((D.flattenOutputWebIso m n hm hn).edge e) =
      D.outputWeb.redEdge e := rfl

/-- Every vertex-free regular component retains its actual color
(BHPW l.430–432, 616–620). -/
@[simp] theorem flattenOutputWebIso_redCircle (c : D.outputWeb.Circle) :
    (D.flatten m n hm hn).outputWeb.redCircle ((D.flattenOutputWebIso m n hm hn).circle c) =
      D.outputWeb.redCircle c := rfl

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
