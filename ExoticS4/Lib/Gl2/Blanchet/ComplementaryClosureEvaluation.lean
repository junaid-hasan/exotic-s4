module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryClosedEuler
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryClosedAttachments
public import ExoticS4.Lib.Gl2.Blanchet.ClosedEvalCongr

/-!
# Evaluation of complementary closures

Compare the actual closed prefoam obtained by closing a partial
composite with the actual closure against its complementary prefoam.
The comparison retains ordered seam attachments, cut-facet genera
and all blue dots (BHPW l.597–627, 728–774; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ComplementaryPrefoam

open PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
  (H : WebPrefoam (externalWeb ι κ))
  (hH : (webPrefoam F G ι κ h).BlueCornersCompatible H)

/-- The complete closed cut boundaries correspond through the actual
binding-circle bijection, preserving every ordered side
(BHPW Figure 1, l.478–487, 597–627, 728–774). -/
def closedCutBoundaryEquiv (red : Bool) :=
  ((webPrefoam (webPrefoam F G ι κ h) H.reverse (.refl (externalWeb ι κ))
    (.refl (externalWeb ι κ).reverse)
    ((compatible_whole_iff _ _).mpr hH)).emptyBoundaryEquiv red).trans
    ((Equiv.prodCongr (closedBindingEquiv F G ι κ h H hH) (Equiv.refl (FacetSide red))).trans
      ((webPrefoam F (prefoam F G ι κ h H hH).reverse (.refl V) (.refl V.reverse)
        ((compatible_whole_iff _ _).mpr
          (blueCornersCompatible F G ι κ h H hH))).emptyBoundaryEquiv red).symm)

/-- The full boundary bijection respects the actual facet attachments
(BHPW Figure 1, l.478–487, 597–627, 728–774). -/
theorem closedCutBoundary_attachment (red : Bool)
    (a : ((webPrefoam (webPrefoam F G ι κ h) H.reverse (.refl (externalWeb ι κ))
      (.refl (externalWeb ι κ).reverse) ((compatible_whole_iff _ _).mpr hH)).corners red).Boundary
        ((webPrefoam F G ι κ h).closedWebComposite H hH).Binding) :
    closedFacetEquiv F G ι κ h H hH red
      (((webPrefoam F G ι κ h).closedCutSurface H hH red).boundary a) =
    (F.closedCutSurface (prefoam F G ι κ h H hH)
      (blueCornersCompatible F G ι κ h H hH) red).boundary
        (closedCutBoundaryEquiv F G ι κ h H hH red a) := by
  obtain ⟨⟨b, s⟩, rfl⟩ :=
    ((webPrefoam (webPrefoam F G ι κ h) H.reverse (.refl (externalWeb ι κ))
      (.refl (externalWeb ι κ).reverse)
      ((compatible_whole_iff _ _).mpr hH)).emptyBoundaryEquiv red).symm.surjective a
  exact closed_attachment F G ι κ h H hH red s b

/-- Corresponding actual closed facets have equal genus. The proof uses
the componentwise Euler formula and the full ordered boundary bijection
(BHPW l.597–627, 728–774). -/
theorem closed_genus (red : Bool) (a : (webPrefoam F G ι κ h).GluedFacet H red) :
    ((webPrefoam F G ι κ h).closedCutSurface H hH red).genus a =
      (F.closedCutSurface (prefoam F G ι κ h H hH)
        (blueCornersCompatible F G ι κ h H hH) red).genus
          (closedFacetEquiv F G ι κ h H hH red a) := by
  have hχ := closed_euler F G ι κ h H hH red a
  have hb := FacetSurface.boundaryCount_congr
    (S := (webPrefoam F G ι κ h).closedCutSurface H hH red)
    (T := F.closedCutSurface (prefoam F G ι κ h H hH)
      (blueCornersCompatible F G ι κ h H hH) red)
    (closedCutBoundaryEquiv F G ι κ h H hH red) (closedFacetEquiv F G ι κ h H hH red)
    (closedCutBoundary_attachment F G ι κ h H hH red) a
  erw [FacetSurface.toNilPreFoam_eulerChar, FacetSurface.toNilPreFoam_eulerChar] at hχ
  omega

/-- Closing the actual partial composite has the same evaluation as
closing the input against the constructed complementary prefoam. All
input genera, dots, internal bindings and remaining boundary tests are
unrestricted (BHPW l.597–627, 728–774; F l.1213–1219). -/
theorem eval_eq (R : Type*) [CommRing R] :
    ((webPrefoam F G ι κ h).closedWebComposite H hH).eval R =
      (F.closedWebComposite (prefoam F G ι κ h H hH)
        (blueCornersCompatible F G ι κ h H hH)).eval R :=
  ClosedPrefoam.eval_congr R (closedBindingEquiv F G ι κ h H hH)
    (closedFacetEquiv F G ι κ h H hH false) (closedFacetEquiv F G ι κ h H hH true)
    (fun b s => closed_attachment F G ι κ h H hH false s b)
    (fun b => closed_attachment F G ι κ h H hH true () b)
    (closed_genus F G ι κ h H hH false) (closed_genus F G ι κ h H hH true)
    (closed_dots F G ι κ h H hH)

end ExoticS4.Gl2.Blanchet.ComplementaryPrefoam
