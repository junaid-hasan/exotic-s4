module

public import ExoticS4.Lib.Gl2.Blanchet.InducedClosedSewing

/-!
# Fixed ordered boundary sides in partial sewing

Replacing one input by a prefoam with the same ordered boundary sides
retains sewing compatibility and the ordered sides at the entire
remaining boundary (BHPW Figure 1, l.478–487, 597–627, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialComposition

variable {W V U : BicoloredWeb} {F F' : WebPrefoam V} {G : WebPrefoam U}
  {ι : W.Embedding V} {κ : W.reverse.Embedding U}

/-- Changing the input filling with its ordered sides fixed retains
the actual common-web sewing compatibility
(BHPW Figure 1, l.478–487, 597–627). -/
theorem Compatible.of_blueCornersCompatible_left (h : Compatible F G ι κ)
    (hF : F.BlueCornersCompatible F') : Compatible F' G ι κ :=
  fun v s => (h v s).imp (fun _ he => ⟨(hF _ _).symm.trans he.1, he.2⟩)

/-- Changing the input filling with its ordered sides fixed retains
the ordered sides on every remaining output vertex
(BHPW Figure 1, l.478–487, 597–627, 728–774). -/
theorem webPrefoam_blueCornersCompatible_left (h : Compatible F G ι κ)
    (h' : Compatible F' G ι κ) (hF : F.BlueCornersCompatible F') :
    (webPrefoam F G ι κ h).BlueCornersCompatible (webPrefoam F' G ι κ h') := by
  intro v s
  apply Subtype.ext
  cases v with
  | inl v =>
    erw [webPrefoam_blueEdgeAt_left, webPrefoam_blueEdgeAt_left]
    exact congrArg Sum.inl (Subtype.ext (congrArg (fun e : V.BlueEdge => e.val) (hF v.val s)))
  | inr v =>
    erw [webPrefoam_blueEdgeAt_right, webPrefoam_blueEdgeAt_right]

end ExoticS4.Gl2.Blanchet.PartialComposition
