module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedPortContinuation

/-!
# Original trivalent endpoints of retained regular pieces

An original trivalent flag occurs on exactly one marked regular piece.
The common flags selected by `MarkedWebSewing` therefore cannot be reached
by residual regular pieces. Residual trivalent incidence is external
(BHPW Figure 1, l.458–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- A marked regular piece and its oriented endpoint are determined by
any original web end which they reach (BHPW Figure 1, l.458–487, 616–620). -/
theorem endpoint_injective {x y : RegularPiece F red circle n} {b c : Bool}
    {e : W.Edge × Bool} (hx : endpoint F red circle n x b = some e)
    (hy : endpoint F red circle n y c = some e) : x = y ∧ b = c := by
  have hb : b = c := (endpoint_color F red circle n hx).2.symm.trans
    (endpoint_color F red circle n hy).2
  subst c
  rcases x with ⟨⟨((s | d) | z), i⟩, hxi⟩
  · simp only [endpoint, reduceCtorEq] at hx
  · rcases y with ⟨⟨((t | f) | w), j⟩, hyj⟩
    · simp only [endpoint, reduceCtorEq] at hy
    · simp only [endpoint, ite_eq_iff, Option.some.injEq, reduceCtorEq,
        and_false, or_false] at hx hy
      have hd : d = f := Subtype.ext (congrArg Prod.fst (hx.2.trans hy.2.symm))
      subst f
      have hij : i = j := Fin.ext (hx.1.trans hy.1.symm)
      cases hij
      exact ⟨rfl, rfl⟩
    · simp only [endpoint, reduceCtorEq] at hy
  · simp only [endpoint, reduceCtorEq] at hx

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- Every marked regular piece meeting a first-side common trivalent
flag is selected. No residual regular piece reaches that common flag
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem endpointLeft_common_selected
    (x : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
    (b : Bool) (v : D.Vertex) (k : Fin 3)
    (hx : endpoint F red (D.sewing red).circleLeft (D.sewing red).marksLeft x b =
      some (W.ends (D.vertexLeft v, k))) :
    x ∈ Set.range (D.sewing red).intervalLeft := by
  have hc : (D.ends (v, k)).1 = red :=
    ((D.sewing (D.ends (v, k)).1).endpointLeft_color (D.ends_left v k)).1.symm.trans
      (endpoint_color F red (D.sewing red).circleLeft (D.sewing red).marksLeft hx).1
  exact ⟨(D.flagAt red v k hc).1,
    (endpoint_injective F red (D.sewing red).circleLeft (D.sewing red).marksLeft
      (D.endpointLeft_flagAt red v k hc) hx).1⟩

/-- Every marked regular piece meeting a second-side common trivalent
flag is selected (BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem endpointRight_common_selected
    (x : RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight)
    (b : Bool) (v : D.Vertex) (k : Fin 3)
    (hx : endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight x b =
      some (V.ends (D.vertexRight v, k))) :
    x ∈ Set.range (D.sewing red).intervalRight := by
  have hc : (D.ends (v, k)).1 = red :=
    ((D.sewing (D.ends (v, k)).1).endpointRight_color (D.ends_right v k)).1.symm.trans
      (endpoint_color G red (D.sewing red).circleRight (D.sewing red).marksRight hx).1
  exact ⟨(D.flagAt red v k hc).1,
    (endpoint_injective G red (D.sewing red).circleRight (D.sewing red).marksRight
      (D.endpointRight_flagAt red v k hc) hx).1⟩

/-- Any original trivalent endpoint reached by a first-side residual
regular piece is external (BHPW Figure 1, l.458–487, 616–620). -/
theorem endpointLeft_external
    (x : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
    (h : x ∉ Set.range (D.sewing red).intervalLeft) (b : Bool) (e : W.Edge × Bool)
    (hx : endpoint F red (D.sewing red).circleLeft (D.sewing red).marksLeft x b = some e) :
    W.toClosedWeb.incident e ∉ Set.range D.vertexLeft := by
  rintro ⟨v, hv⟩
  obtain ⟨k, hk⟩ := (W.toClosedWeb.incident_eq_iff e (D.vertexLeft v)).mp hv.symm
  exact h (D.endpointLeft_common_selected red x b v k
    (hx.trans (congrArg some hk.symm)))

/-- Any original trivalent endpoint reached by a reflected second-side
residual regular piece is external (BHPW Figure 1, l.458–487, 616–620). -/
theorem endpointRight_external
    (x : RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight)
    (h : x ∉ Set.range (D.sewing red).intervalRight) (b : Bool) (e : V.Edge × Bool)
    (hx : endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight x b = some e) :
    V.toClosedWeb.incident e ∉ Set.range D.vertexRight := by
  rintro ⟨v, hv⟩
  obtain ⟨k, hk⟩ := (V.toClosedWeb.incident_eq_iff e (D.vertexRight v)).mp hv.symm
  exact h (D.endpointRight_common_selected red x b v k
    (hx.trans (congrArg some hk.symm)))

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
