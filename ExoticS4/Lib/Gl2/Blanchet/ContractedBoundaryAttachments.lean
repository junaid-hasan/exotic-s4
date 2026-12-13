module

public import ExoticS4.Lib.Gl2.Blanchet.ContractedBoundaryOccurrences
public import ExoticS4.Lib.Gl2.Blanchet.ContractedCutSurface
public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleCuts

/-!
# Original facet attachments of every contracted boundary piece

All contracted pieces retain their original initial and terminal
boundary circles, including untouched interfaces (BHPW l.616–627,
728–740, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X B : Type} [Finite X] [Fintype B] (p : Equiv.Perm X) (R : X → Prop)

/-- Finite original boundary circles (BHPW l.616–627). -/
local instance attachmentOriginalFintype : Fintype (BoundaryCycles p) := Fintype.ofFinite _
/-- Finite contracted boundary circles (BHPW l.616–627). -/
local instance attachmentContractedFintype : Fintype (BoundaryCycles (contractedNext p R)) :=
  Fintype.ofFinite _
/-- Finite whole selected circles (BHPW l.430–432, 616–627). -/
local instance attachmentCircleFintype : Fintype (Circle p R) := Fintype.ofFinite _

variable (S : FacetSurface (B ⊕ BoundaryCycles p))

/-- Contracting intervals retains the original facet of every untouched
piece (BHPW l.616–627, 728–740, 774). -/
theorem contractedSurface_interface (x : {x : X // ¬ R x}) :
    (contractedSurface p R S).boundary (.inr (.inr ⟦contractedInterface p R x⟧)) =
      S.boundary (.inr ⟦x.val⟧) :=
  congrArg (fun c => S.boundary (.inr c))
    ((Equiv.symm_apply_eq (contractionBoundaryEquiv p R)).mpr
      (contractionBoundaryEquiv_interface p R x).symm)

/-- The initial original occurrence computes the actual facet
attachment of every contracted piece (BHPW l.616–627, 728–740, 774). -/
theorem contractedSurface_start (z : ContractedSegment p R) :
    (contractedSurface p R S).boundary (.inr (.inr ⟦z⟧)) =
      S.boundary (.inr ⟦contractedStart p R z⟧) := by
  rcases contractedSegment_cases p R z with ⟨a, rfl⟩ | ⟨x, rfl⟩
  · simpa only [contractedStart_selection] using contractedSurface_interval p R S a
  · simpa only [contractedStart_interface] using contractedSurface_interface p R S x

/-- Both original occurrences of any contracted piece lie on the
same original boundary circle (BHPW l.616–627, 774). -/
theorem contractedStart_end_boundary (z : ContractedSegment p R) :
    (⟦contractedStart p R z⟧ : BoundaryCycles p) = ⟦contractedEnd p R z⟧ := by
  rcases contractedSegment_cases p R z with ⟨a, rfl⟩ | ⟨x, rfl⟩
  · simpa only [contractedStart_selection, contractedEnd_selection] using
      (Quotient.sound (path_sameCycle p R (endpoints_path p R a)) :
        (⟦a.val.val⟧ : BoundaryCycles p) = ⟦(endpoints p R a).val.val⟧)
  · simp only [contractedStart_interface, contractedEnd_interface]

/-- Finite reflected contracted boundary circles (BHPW l.621–627). -/
local instance attachmentReflectedFintype :
    Fintype (BoundaryCycles (contractedNext p R).symm) := Fintype.ofFinite _

/-- The reflected contracted boundary retains each original facet
attachment (BHPW l.621–627, 728–740, 774). -/
theorem reverseContractedSurface_start (z : ContractedSegment p R) :
    (reverseContractedSurface p R S).boundary (.inr (.inr ⟦z⟧)) =
      S.boundary (.inr ⟦contractedStart p R z⟧) :=
  contractedSurface_start p R S z

end ExoticS4.Gl2.Blanchet.RegularContinuation
