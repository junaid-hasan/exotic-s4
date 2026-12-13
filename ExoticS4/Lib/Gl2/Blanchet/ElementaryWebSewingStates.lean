module

public import ExoticS4.Lib.Gl2.Blanchet.DiskSewingIsolation

/-!
# Elementary whole-web sewing in disk coordinates

Reordering the circles of elementary cut surfaces gives the actual disk
sewing of their regular intervals and circles, retaining the old binding
sides as unsewn disks (BHPW l.458–487, 597–627, 728–747).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebCutBoundary

open WebPrefoam


variable {W : BicoloredWeb} (B C : WebCutBoundary W)

/-- Original segment sets are finite (BHPW l.458–487). -/
local instance (B : WebCutBoundary W) (red : Bool) : Fintype (B.intervals.Segment red) :=
  Fintype.ofFinite _
/-- The old unsewn circular boundaries are finite (BHPW l.458–487). -/
local instance (B : WebCutBoundary W) (a : B.BlueIndex) (red : Bool) :
    Fintype ((B.elementary a).UnsewnCircle (.refl W) red) := Fintype.ofFinite _

/-- Reflected original segments are finite (BHPW l.621–627). -/
local instance (B : WebCutBoundary W) (a : B.BlueIndex) (red : Bool) :
    Fintype ((B.elementary a).reverse.intervals.Segment red) := Fintype.ofFinite _

/-- The reflected input has finitely many unsewn circles (BHPW l.621–627). -/
local instance (B : WebCutBoundary W) (a : B.BlueIndex) (red : Bool) :
    Fintype ((B.elementary a).reverse.UnsewnCircle (.refl W.reverse) red) := Fintype.ofFinite _

/-- Whole-web sewing leaves no regular circle unselected
(BHPW l.597–627). -/
local instance (red : Bool) :
    IsEmpty {c : W.CircleOf red // c ∉ Set.range ((BicoloredWeb.Embedding.refl W).circleOf red)} :=
  ⟨fun c => c.property ⟨c.val, rfl⟩⟩

/-- Split the old binding sides from the sides of the external
closed sewing, preserving the order on every binding
(BHPW Figure 1, l.478–487, 728–747). -/
def elementaryBindingSideEquiv (h : B.Compatible C) (a : B.BlueIndex) (b : C.BlueIndex) :
    ((B.elementary a).closedWebComposite (C.elementary b) h).Binding × Fin 2 ≃
      (((B.elementary a).UnsewnCircle (.refl W) false ⊕
        (C.elementary b).UnsewnCircle (.refl W) false) ⊕
        ((B.external.elementary (B.externalIndex a)).closedWebComposite
          (C.external.elementary (C.externalIndex b)) h).Binding × Fin 2) where
  toFun z := match z with
    | (.inl s, t) => .inl (.inl (.inl (s, t)))
    | (.inr (.inl s), t) => .inl (.inr (.inl (s, t)))
    | (.inr (.inr s), t) => .inr (.inr (.inr s), t)
  invFun z := match z with
    | .inl (.inl (.inl (s, t))) => (.inl s, t)
    | .inl (.inr (.inl (s, t))) => (.inr (.inl s), t)
    | .inl (.inl (.inr e)) => isEmptyElim e
    | .inl (.inr (.inr e)) => isEmptyElim e
    | .inr (.inl e, _) => e.elim
    | .inr (.inr (.inl e), _) => e.elim
    | .inr (.inr (.inr s), t) => (.inr (.inr s), t)
  left_inv := by rintro ⟨s | s | s, t⟩ <;> rfl
  right_inv := by
    rintro (((s | e) | (s | e)) | ⟨s | s | s, t⟩) <;>
      first | exact isEmptyElim e | exact s.elim | rfl

/-- The external elementary sewing has no old unsewn circles
(BHPW l.458–487, 597–627). -/
local instance (a : B.external.BlueIndex) (red : Bool) :
    IsEmpty ((B.external.elementary a).UnsewnCircle (.refl W) red) :=
  ⟨Sum.elim (fun z => z.1.elim) isEmptyElim⟩

/-- The actual external binding-side bijection, with its empty old
boundary summand removed (BHPW Figure 1, l.478–487, 597–627). -/
def externalSewnBoundaryEquiv (h : B.Compatible C) (a : B.BlueIndex) (b : C.BlueIndex) :
    ((B.external.elementary (B.externalIndex a)).closedWebComposite
      (C.external.elementary (C.externalIndex b)) h).Binding × Fin 2 ≃
      BoundaryCycles (PartialSewing.next (B.corners false).next (C.corners false).next.symm
        ((B.elementary a).partialEdge (.refl W) false)
        ((C.elementary b).partialEdge (.refl W) false)) :=
  ((B.external.elementary (B.externalIndex a)).wholeSewnBoundaryEquiv
    (C.external.elementary (C.externalIndex b)) h false).trans (Equiv.emptySum _ _)

/-- Splitting old binding sides agrees with the actual computed sewn
boundary bijections, including every new ordered binding
(BHPW Figure 1, l.478–487, 597–627, 728–747). -/
theorem elementaryBindingSideEquiv_eq (h : B.Compatible C) (a : B.BlueIndex) (b : C.BlueIndex) :
    B.elementaryBindingSideEquiv C h a b =
      ((B.elementary a).wholeSewnBoundaryEquiv (C.elementary b) h false).trans
        (Equiv.sumCongr (Equiv.refl _) (B.externalSewnBoundaryEquiv C h a b).symm) := by
  apply Equiv.ext
  rintro ⟨s | s | s, t⟩
  · rfl
  · rfl
  · exact (congrArg Sum.inr ((B.externalSewnBoundaryEquiv C h a b).symm_apply_apply
      ((Sum.inr (Sum.inr s)), t))).symm

variable (R : Type*) [CommRing R]

/-- Reordering the elementary cut circles preserves their disk states
with precisely the transported basis decorations (BHPW l.710–714, 728–747). -/
theorem elementary_partial_blueState (a : B.BlueIndex) :
    ((B.elementary a).partialCutSurface (.refl W) false).blueState R (B.elementary a).dots =
      (PartialSewing.leftDisks (p := (B.corners false).next)
        (B := (B.elementary a).UnsewnCircle (.refl W) false) (C := W.CircleOf false)).blueState R
        (fun z => (a ((B.elementary a).partialBoundaryEquiv (.refl W) false z)).val) := by
  funext k
  exact FacetSurface.blueState_congr R (Equiv.refl _)
    ((B.elementary a).partialBoundaryEquiv (.refl W) false).symm
    (fun z => ((B.elementary a).partialBoundaryEquiv (.refl W) false).symm_apply_apply z)
    (fun _ => rfl) (fun z => congrArg (fun v => (a v).val)
      (((B.elementary a).partialBoundaryEquiv (.refl W) false).apply_symm_apply z).symm) k

/-- Reflection transports each elementary disk decoration through its
actual cut-circle equivalence (BHPW (2.20), l.621–627). -/
theorem elementary_reflected_partial_blueState (a : B.BlueIndex) :
    ((B.elementary a).reverse.partialCutSurface (.refl W.reverse) false).blueState R
      (B.elementary a).dots =
      (PartialSewing.rightDisks (q := (B.corners false).next.symm)
        (D := (B.elementary a).UnsewnCircle (.refl W) false)
        (C := W.CircleOf false)).blueState R
          (fun z => (a ((B.elementary a).reflectedPartialBoundaryEquiv false z)).val) := by
  funext k
  exact FacetSurface.blueState_congr R (Equiv.refl _)
    ((B.elementary a).reflectedPartialBoundaryEquiv false).symm
    (fun z => ((B.elementary a).reflectedPartialBoundaryEquiv false).symm_apply_apply z)
    (fun _ => rfl) (fun z => congrArg (fun v => (a v).val)
      (((B.elementary a).reflectedPartialBoundaryEquiv false).apply_symm_apply z).symm) k

/-- The blue state of the actual elementary closed sewing is the disk
sewing state on the reordered boundaries (BHPW l.458–487, 597–627, 728–747). -/
theorem elementary_closed_blueState (h : B.Compatible C) (a : B.BlueIndex) (b : C.BlueIndex)
    (k : ((B.elementary a).closedWebComposite (C.elementary b) h).Binding × Fin 2 → Fin 2) :
    ((B.elementary a).closedWebComposite (C.elementary b) h).blue.blueState R
      ((B.elementary a).closedWebComposite (C.elementary b) h).dots k =
      (PartialSewing.diskSewing (p := (B.corners false).next) (q := (C.corners false).next.symm)
        (B := (B.elementary a).UnsewnCircle (.refl W) false)
        (D := (C.elementary b).UnsewnCircle (.refl W) false) (C := W.CircleOf false)
        ((B.elementary a).partialEdge (.refl W) false)
        ((C.elementary b).partialEdge (.refl W) false)).blueState R
          (PartialSewing.facetSum ((B.elementary a).partialEdge (.refl W) false)
            ((C.elementary b).partialEdge (.refl W) false)
            (PartialSewing.leftDisks (p := (B.corners false).next))
            (PartialSewing.rightDisks (q := (C.corners false).next.symm))
            (fun z => (a ((B.elementary a).partialBoundaryEquiv (.refl W) false z)).val)
            (fun z => (b ((C.elementary b).reflectedPartialBoundaryEquiv false z)).val))
          (k ∘ ((B.elementary a).wholeSewnBoundaryEquiv (C.elementary b) h false).symm) := by
  change (B.elementary a).BlueCornersCompatible (C.elementary b) at h
  rw [closedWebComposite_blueState, elementary_partial_blueState,
    elementary_reflected_partial_blueState]
  exact PartialSewing.intervalBluePairing_states _ _ _ _ R _ _ _

/-- The basis decorations on the old unsewn binding-side disks
(BHPW Figure 1, l.478–487, 728–747). -/
def oldDiskIndex (a : B.BlueIndex) (b : C.BlueIndex) :
    ((B.elementary a).UnsewnCircle (.refl W) false ⊕
      (C.elementary b).UnsewnCircle (.refl W) false) → Fin 2 :=
  Sum.elim (Sum.elim (fun z => a (.inl z)) isEmptyElim)
    (Sum.elim (fun z => b (.inl z)) isEmptyElim)

/-- Split basis assignments using the actual whole-sewing boundary
bijection (BHPW l.458–487, 597–627, 728–747). -/
theorem elementary_splitAssignment (h : B.Compatible C) (a : B.BlueIndex) (b : C.BlueIndex)
    (u : ((B.elementary a).UnsewnCircle (.refl W) false ⊕
      (C.elementary b).UnsewnCircle (.refl W) false) → Fin 2)
    (v : ((B.external.elementary (B.externalIndex a)).closedWebComposite
      (C.external.elementary (C.externalIndex b)) h).Binding × Fin 2 → Fin 2) :
    (Sum.elim u v ∘ B.elementaryBindingSideEquiv C h a b) ∘
      ((B.elementary a).wholeSewnBoundaryEquiv (C.elementary b) h false).symm =
      Sum.elim u (v ∘ (B.externalSewnBoundaryEquiv C h a b).symm) := by
  rw [elementaryBindingSideEquiv_eq]
  funext z
  refine (congrArg
    (fun t => Sum.elim u v
      ((Equiv.sumCongr (Equiv.refl _) (B.externalSewnBoundaryEquiv C h a b).symm) t))
    (((B.elementary a).wholeSewnBoundaryEquiv (C.elementary b) h false).apply_symm_apply
      z)).trans ?_
  cases z <;> rfl

/-- The blue state on the reduced elementary sewing uses only external
input decorations and the newly closed ordered binding sides
(BHPW l.458–487, 597–627, 728–747). -/
def regularBlueState (h : B.Compatible C) (a : B.BlueIndex) (b : C.BlueIndex)
    (v : ((B.external.elementary (B.externalIndex a)).closedWebComposite
      (C.external.elementary (C.externalIndex b)) h).Binding × Fin 2 → Fin 2) : Coeff R :=
  (PartialSewing.reducedDiskSurface (p := (B.corners false).next)
    (q := (C.corners false).next.symm) (C := W.CircleOf false)
    ((B.elementary a).partialEdge (.refl W) false)
    ((C.elementary b).partialEdge (.refl W) false)).blueState R
      (PartialSewing.facetSum ((B.elementary a).partialEdge (.refl W) false)
        ((C.elementary b).partialEdge (.refl W) false)
        (PartialSewing.leftDisks (p := (B.corners false).next) (B := Empty))
        (PartialSewing.rightDisks (q := (C.corners false).next.symm) (D := Empty))
        (Sum.elim Empty.elim (fun z => (a (.inr z)).val))
        (Sum.elim Empty.elim (fun z => (b (.inr ((Equiv.sumCongr (Equiv.refl _)
          (C.corners false).reverseCircleEquiv) z))).val)))
      (v ∘ (B.externalSewnBoundaryEquiv C h a b).symm)

/-- The elementary blue sewing state factors off the tensor coefficient
of every old binding-side disk (BHPW l.458–487, 597–627, 728–747). -/
theorem elementary_closed_blueState_split (h : B.Compatible C) (a : B.BlueIndex) (b : C.BlueIndex)
    (u : ((B.elementary a).UnsewnCircle (.refl W) false ⊕
      (C.elementary b).UnsewnCircle (.refl W) false) → Fin 2)
    (v : ((B.external.elementary (B.externalIndex a)).closedWebComposite
      (C.external.elementary (C.externalIndex b)) h).Binding × Fin 2 → Fin 2) :
    ((B.elementary a).closedWebComposite (C.elementary b) h).blue.blueState R
      ((B.elementary a).closedWebComposite (C.elementary b) h).dots
      (Sum.elim u v ∘ B.elementaryBindingSideEquiv C h a b) =
      (if B.oldDiskIndex C a b = u then 1 else 0) * B.regularBlueState C R h a b v := by
  classical
  let i := (B.elementary a).partialEdge (.refl W) false
  let j := (C.elementary b).partialEdge (.refl W) false
  let S := PartialSewing.diskSewing (p := (B.corners false).next) (q := (C.corners false).next.symm)
    (B := (B.elementary a).UnsewnCircle (.refl W) false)
    (D := (C.elementary b).UnsewnCircle (.refl W) false) (C := W.CircleOf false) i j
  let f := fun z => (a ((B.elementary a).partialBoundaryEquiv (.refl W) false z)).val
  let g := fun z => (b ((C.elementary b).reflectedPartialBoundaryEquiv false z)).val
  let d := PartialSewing.facetSum i j
    (PartialSewing.leftDisks (p := (B.corners false).next))
    (PartialSewing.rightDisks (q := (C.corners false).next.symm)) f g
  refine (B.elementary_closed_blueState C R h a b _).trans
    ((congrArg (S.blueState R d) (B.elementary_splitAssignment C h a b u v)).trans ?_)
  refine (PartialSewing.disk_blueState i j R f g _).trans ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · have ho : (Sum.elim (fun z => f (.inl z)) (fun z => g (.inl z))) =
        (fun z => (B.oldDiskIndex C a b z).val) := by
      funext z
      rcases z with (s | e) | (s | e) <;> first | exact isEmptyElim e | rfl
    exact (congrArg (fun d => (ThetaPrefoam.diskFacets _).blueState R d u) ho).trans
      (ThetaPrefoam.diskFacets_blueState R (B.oldDiskIndex C a b) u)
  · unfold regularBlueState
    congr 1
    congr 1 <;> funext z <;> rcases z with e | c | k <;> first | exact e.elim | rfl

/-- With all internal circular bindings removed, the reduced blue state
is the blue state of the actual external elementary sewing
(BHPW l.458–487, 597–627, 728–747). -/
theorem external_elementary_blueState (h : B.Compatible C) (a : B.BlueIndex) (b : C.BlueIndex)
    (v : ((B.external.elementary (B.externalIndex a)).closedWebComposite
      (C.external.elementary (C.externalIndex b)) h).Binding × Fin 2 → Fin 2) :
    ((B.external.elementary (B.externalIndex a)).closedWebComposite
      (C.external.elementary (C.externalIndex b)) h).blue.blueState R
      ((B.external.elementary (B.externalIndex a)).closedWebComposite
        (C.external.elementary (C.externalIndex b)) h).dots v =
      B.regularBlueState C R h a b v := by
  let u : ((B.external.elementary (B.externalIndex a)).UnsewnCircle (.refl W) false ⊕
      (C.external.elementary (C.externalIndex b)).UnsewnCircle (.refl W) false) → Fin 2 :=
        isEmptyElim
  have hk : Sum.elim u v ∘ B.external.elementaryBindingSideEquiv C.external h
      (B.externalIndex a) (C.externalIndex b) = v := by
    funext z
    rcases z with ⟨s | s | s, t⟩ <;> first | exact s.elim | rfl
  have he := B.external.elementary_closed_blueState_split C.external R h
    (B.externalIndex a) (C.externalIndex b) u v
  have hi (d : Decidable (B.external.oldDiskIndex C.external (B.externalIndex a)
    (C.externalIndex b) = u)) :
      @ite (Coeff R) _ d 1 0 = 1 := ite_eq_left (Subsingleton.elim _ _)
  exact (congrArg (fun k =>
    ((B.external.elementary (B.externalIndex a)).closedWebComposite
      (C.external.elementary (C.externalIndex b)) h).blue.blueState R
      ((B.external.elementary (B.externalIndex a)).closedWebComposite
        (C.external.elementary (C.externalIndex b)) h).dots k) hk).symm.trans
    (he.trans ((congrArg (fun t => t * B.external.regularBlueState C.external R h
      (B.externalIndex a) (C.externalIndex b) v) (hi _)).trans (one_mul _)))

/-- Original red binding-side disks contribute one; their removal
preserves the actual closed elementary red state
(BHPW l.710–714, 728–747). -/
theorem elementary_closed_redState_external (h : B.Compatible C) (a : B.BlueIndex) (b :
  C.BlueIndex) :
    ((B.elementary a).closedWebComposite (C.elementary b) h).red.redState R =
      ((B.external.elementary (B.externalIndex a)).closedWebComposite
        (C.external.elementary (C.externalIndex b)) h).red.redState R := by
  have h1 := (B.elementary a).closedWebComposite_redState (C.elementary b) R h
  have h2 := (B.external.elementary (B.externalIndex a)).closedWebComposite_redState
    (C.external.elementary (C.externalIndex b)) R h
  have h3 := PartialSewing.disk_redState (p := (B.corners true).next) (q := (C.corners
    true).next.symm)
    (B := (B.elementary a).UnsewnCircle (.refl W) true)
    (D := (C.elementary b).UnsewnCircle (.refl W) true) (C := W.CircleOf true)
    ((B.elementary a).partialEdge (.refl W) true) ((C.elementary b).partialEdge (.refl W) true) R
  let : Fintype ((B.external.elementary (B.externalIndex a)).UnsewnCircle (.refl W) true) :=
    Fintype.ofFinite _
  let : Fintype ((C.external.elementary (C.externalIndex b)).UnsewnCircle (.refl W) true) :=
    Fintype.ofFinite _
  have h4 := PartialSewing.disk_redState (p := (B.corners true).next) (q := (C.corners
    true).next.symm)
    (B := (B.external.elementary (B.externalIndex a)).UnsewnCircle (.refl W) true)
    (D := (C.external.elementary (C.externalIndex b)).UnsewnCircle (.refl W) true) (C :=
      W.CircleOf true)
    ((B.elementary a).partialEdge (.refl W) true) ((C.elementary b).partialEdge (.refl W) true) R
  simp only [elementary, ThetaPrefoam.diskFacets_redState, one_mul] at h1 h2
  exact h1.trans ((h3.trans h4.symm).trans h2.symm)

end ExoticS4.Gl2.Blanchet.WebCutBoundary
