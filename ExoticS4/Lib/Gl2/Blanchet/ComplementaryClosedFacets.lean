module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryFacetIncidence
public import ExoticS4.Lib.Gl2.Blanchet.RegularWebPartition
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraphRecutting
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraphRelabeling

/-!
# The closed cut-facet comparison for complementary sewing

The two actual closed prefoams have the same connected cut facets.
The comparison retains each original facet of the input, exterior and
closing test (BHPW l.597–627, 728–774; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ComplementaryPrefoam

open PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
  (H : WebPrefoam (externalWeb ι κ))
  (hH : (webPrefoam F G ι κ h).BlueCornersCompatible H)

/-- The original sewing quotient, written using regular facet
attachments (BHPW l.597–627, 728–774). -/
def inputFacetNormalization (red : Bool) : Facet F G ι κ red ≃
    FacetGraph.Component (F.selectedFacet ι red) (G.selectedFacet κ red) :=
  FacetGraph.relabel (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (leftFacet_apply_selected F ι red) (rightFacet_apply_selected G κ red)

/-- The complementary sewing quotient, written using the original
exterior and test attachments (BHPW l.597–627, 728–774). -/
def complementFacetNormalization (red : Bool) :
    Facet G.reverse H (ComplementaryWeb.selection κ)
      (ComplementaryWeb.closingSelection ι κ) red ≃
    FacetGraph.Component (G.selectedFacet κ.complement red)
      (H.selectedFacet (BicoloredWeb.inr _ _) red) :=
  FacetGraph.relabel (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (fun a => by cases a <;> rfl) (fun a => by cases a <;> rfl)

/-- Normalization recovers every original input facet representative
(BHPW l.597–627, 728–774). -/
@[simp] theorem inputFacetNormalization_symm_class (red : Bool)
    (x : (F.surface red).Component ⊕ (G.surface red).Component) :
    (inputFacetNormalization F G ι κ red).symm (FacetGraph.component _ _ x) =
      facetClass F G ι κ red x := by
  cases x <;> rfl

/-- Normalization recovers every original complementary facet representative
(BHPW l.597–627, 728–774). -/
@[simp] theorem complementFacetNormalization_symm_class (red : Bool)
    (x : (G.surface red).Component ⊕ (H.surface red).Component) :
    (complementFacetNormalization G ι κ H red).symm (FacetGraph.component _ _ x) =
      facetClass G.reverse H (ComplementaryWeb.selection κ)
        (ComplementaryWeb.closingSelection ι κ) red x := by
  cases x <;> rfl

/-- Simultaneous regular identifications in the first closed
decomposition (BHPW l.597–627, 728–774). -/
abbrev LeftFacets (red : Bool) := FacetGraph.Recutting.Left
  (F.selectedFacet ι red) (G.selectedFacet κ red)
  (F.selectedFacet ι.complement red) (H.selectedFacet (BicoloredWeb.inl _ _) red)
  (G.selectedFacet κ.complement red) (H.selectedFacet (BicoloredWeb.inr _ _) red)

/-- Simultaneous regular identifications in the complementary closed
decomposition (BHPW l.597–627, 728–774). -/
abbrev RightFacets (red : Bool) := FacetGraph.Recutting.Right
  (F.selectedFacet ι red) (G.selectedFacet κ red)
  (F.selectedFacet ι.complement red) (H.selectedFacet (BicoloredWeb.inl _ _) red)
  (G.selectedFacet κ.complement red) (H.selectedFacet (BicoloredWeb.inr _ _) red)

/-- The first simultaneous quotient is the actual closed-composite
facet quotient (BHPW l.597–627, 728–774). -/
def leftClosedFacetNormalization (red : Bool) : LeftFacets F G ι κ H red ≃
    (webPrefoam F G ι κ h).GluedFacet H red :=
  FacetGraph.relabel (inputFacetNormalization F G ι κ red).symm (Equiv.refl _)
    (BicoloredWeb.regularSum _ _ red)
    (fun a => match a with
      | .inl a => (inputFacetNormalization_symm_class F G ι κ red
          (.inl (F.selectedFacet ι.complement red a))).trans
          ((webPrefoam_regularFacet_left F G ι κ h red a).symm.trans
            (congrArg ((webPrefoam F G ι κ h).regularFacet red)
              (BicoloredWeb.regularSum_inl _ _ red a).symm))
      | .inr a => (inputFacetNormalization_symm_class F G ι κ red
          (.inr (G.selectedFacet κ.complement red a))).trans
          ((webPrefoam_regularFacet_right F G ι κ h red a).symm.trans
            (congrArg ((webPrefoam F G ι κ h).regularFacet red)
              (BicoloredWeb.regularSum_inr _ _ red a).symm)))
    (fun a => match a with
      | .inl a => congrArg (H.regularFacet red) (BicoloredWeb.regularSum_inl _ _ red a).symm
      | .inr a => congrArg (H.regularFacet red) (BicoloredWeb.regularSum_inr _ _ red a).symm)

/-- The second simultaneous quotient is the actual complementary
closed-composite facet quotient (BHPW l.597–627, 728–774). -/
def rightClosedFacetNormalization (red : Bool) : RightFacets F G ι κ H red ≃
    F.GluedFacet (prefoam F G ι κ h H hH) red :=
  FacetGraph.relabel (Equiv.refl _) (complementFacetNormalization G ι κ H red).symm
    (ι.regularPartition red)
    (fun a => by cases a with
      | inl a => simp only [Equiv.refl_apply, Sum.elim_inl,
          BicoloredWeb.Embedding.regularPartition_inl,
          WebPrefoam.selectedFacet, Function.comp_apply]
      | inr a => simp only [Equiv.refl_apply, Sum.elim_inr,
          BicoloredWeb.Embedding.regularPartition_inr,
          WebPrefoam.selectedFacet, Function.comp_apply])
    (fun a => match a with
      | .inl a => (complementFacetNormalization_symm_class G ι κ H red
          (.inl (G.selectedFacet κ red a))).trans
          ((regularFacet_selected F G ι κ h H hH red a).symm.trans
            (congrArg ((prefoam F G ι κ h H hH).regularFacet red)
              (ι.regularPartition_inl red a).symm))
      | .inr a => (complementFacetNormalization_symm_class G ι κ H red
          (.inr (H.selectedFacet (BicoloredWeb.inl _ _) red a))).trans
          ((regularFacet_retained F G ι κ h H hH red a).symm.trans
            (congrArg ((prefoam F G ι κ h H hH).regularFacet red)
              (ι.regularPartition_inr red a).symm)))

/-- The two actual closed prefoams have canonically equivalent cut
facets, retaining all three original pieces and all regular interfaces
(BHPW l.597–627, 728–774; F l.1213–1219). -/
def closedFacetEquiv (red : Bool) :
    (webPrefoam F G ι κ h).GluedFacet H red ≃
      F.GluedFacet (prefoam F G ι κ h H hH) red :=
  (leftClosedFacetNormalization F G ι κ h H red).symm.trans
    ((FacetGraph.Recutting.equiv _ _ _ _ _ _).trans
      (rightClosedFacetNormalization F G ι κ h H hH red))

/-- The comparison retains each original input facet
(BHPW l.597–627, 728–774). -/
@[simp] theorem closedFacetEquiv_input (red : Bool) (a : (F.surface red).Component) :
    closedFacetEquiv F G ι κ h H hH red
      ((webPrefoam F G ι κ h).facetClass H red
        (.inl (facetClass F G ι κ red (.inl a)))) =
      F.facetClass (prefoam F G ι κ h H hH) red (.inl a) := rfl

/-- The comparison retains each original exterior facet
(BHPW l.597–627, 728–774). -/
@[simp] theorem closedFacetEquiv_exterior (red : Bool) (a : (G.surface red).Component) :
    closedFacetEquiv F G ι κ h H hH red
      ((webPrefoam F G ι κ h).facetClass H red
        (.inl (facetClass F G ι κ red (.inr a)))) =
      F.facetClass (prefoam F G ι κ h H hH) red
        (.inr (facetClass G.reverse H (ComplementaryWeb.selection κ)
          (ComplementaryWeb.closingSelection ι κ) red (.inl a))) := rfl

/-- The comparison retains each original closing-test facet
(BHPW l.597–627, 728–774). -/
@[simp] theorem closedFacetEquiv_test (red : Bool) (a : (H.surface red).Component) :
    closedFacetEquiv F G ι κ h H hH red
      ((webPrefoam F G ι κ h).facetClass H red (.inr a)) =
      F.facetClass (prefoam F G ι κ h H hH) red
        (.inr (facetClass G.reverse H (ComplementaryWeb.selection κ)
          (ComplementaryWeb.closingSelection ι κ) red (.inr a))) := rfl

end ExoticS4.Gl2.Blanchet.ComplementaryPrefoam
