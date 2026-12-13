module

public import ExoticS4.Lib.Gl2.Blanchet.ElementaryWebSewingStates

/-!
# Internal binding factorization of the interval sewing matrix

The old binding-side disks are disjoint from regular sewing. Contracting
them supplies exactly the two ordered binding weights before sewing the
external cut boundaries (BHPW l.458–487, 597–627, 728–747).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebCutBoundary

open TauCeti.CircleAlgebra

variable {W : BicoloredWeb} (B C : WebCutBoundary W)

/-- Original unsewn circles are finite (BHPW l.458–487). -/
local instance (B : WebCutBoundary W) (a : B.BlueIndex) (red : Bool) :
    Fintype ((B.elementary a).UnsewnCircle (.refl W) red) := Fintype.ofFinite _

/-- Separate all original binding circles from the external elementary
closed sewing, without exchanging blue sides (BHPW Figure 1, l.478–487). -/
def elementaryBindingEquiv (h : B.Compatible C) (a : B.BlueIndex) (b : C.BlueIndex) :
    ((B.elementary a).closedWebComposite (C.elementary b) h).Binding ≃
      B.BindingCircle ⊕ (C.BindingCircle ⊕
        ((B.external.elementary (B.externalIndex a)).closedWebComposite
          (C.external.elementary (C.externalIndex b)) h).Binding) where
  toFun := Sum.elim Sum.inl (Sum.elim (fun s => .inr (.inl s))
    (fun s => .inr (.inr (.inr (.inr s)))))
  invFun := Sum.elim Sum.inl (Sum.elim (fun s => .inr (.inl s))
    (Sum.elim Empty.elim (Sum.elim Empty.elim (fun s => .inr (.inr s)))))
  left_inv := by rintro (s | s | s) <;> rfl
  right_inv := by rintro (s | s | s | s | s) <;> first | exact s.elim | rfl

variable (R : Type*) [CommRing R]

/-- The ordered old binding contraction for a specified basis assignment
on the old unsewn blue circles (BHPW Figure 1, l.478–487, 728–747). -/
def oldSeamProduct (a : B.BlueIndex) (b : C.BlueIndex)
    (u : ((B.elementary a).UnsewnCircle (.refl W) false ⊕
      (C.elementary b).UnsewnCircle (.refl W) false) → Fin 2) : Coeff R :=
  (∏ s : B.BindingCircle, seam R (RankTwo.basis R (u (.inl (.inl (s, (0 : Fin 2))))))
    (RankTwo.basis R (u (.inl (.inl (s, (1 : Fin 2)))))) 1) *
  (∏ s : C.BindingCircle, seam R (RankTwo.basis R (u (.inr (.inl (s, (0 : Fin 2))))))
    (RankTwo.basis R (u (.inr (.inl (s, (1 : Fin 2)))))) 1)

/-- The specified original disk decorations contract to precisely the
two original binding weights (BHPW l.728–747). -/
theorem oldSeamProduct_oldDiskIndex (a : B.BlueIndex) (b : C.BlueIndex) :
    B.oldSeamProduct C R a b (B.oldDiskIndex C a b) =
      B.bindingWeight R a * C.bindingWeight R b := rfl

/-- Splitting ordered binding sides factors their seam product into
both original products and the product on the external sewing
(BHPW Figure 1, l.478–487, 728–747). -/
theorem elementary_seamProduct_split (h : B.Compatible C) (a : B.BlueIndex) (b : C.BlueIndex)
    (u : ((B.elementary a).UnsewnCircle (.refl W) false ⊕
      (C.elementary b).UnsewnCircle (.refl W) false) → Fin 2)
    (v : ((B.external.elementary (B.externalIndex a)).closedWebComposite
      (C.external.elementary (C.externalIndex b)) h).Binding × Fin 2 → Fin 2) :
    (∏ s : ((B.elementary a).closedWebComposite (C.elementary b) h).Binding,
      seam R (RankTwo.basis R ((Sum.elim u v ∘ B.elementaryBindingSideEquiv C h a b) (s, (0 :
        Fin 2))))
        (RankTwo.basis R ((Sum.elim u v ∘ B.elementaryBindingSideEquiv C h a b) (s, (1 : Fin
          2)))) 1) =
      B.oldSeamProduct C R a b u *
        ∏ s : ((B.external.elementary (B.externalIndex a)).closedWebComposite
          (C.external.elementary (C.externalIndex b)) h).Binding,
          seam R (RankTwo.basis R (v (s, (0 : Fin 2)))) (RankTwo.basis R (v (s, (1 : Fin 2))))
            1 := by
  classical
  let e := B.elementaryBindingEquiv C h a b
  have he := Fintype.prod_equiv e
    (fun s => seam R
      (RankTwo.basis R ((Sum.elim u v ∘ B.elementaryBindingSideEquiv C h a b) (s, (0 : Fin 2))))
      (RankTwo.basis R ((Sum.elim u v ∘ B.elementaryBindingSideEquiv C h a b) (s, (1 : Fin 2)))) 1)
    (Sum.elim
      (fun s => seam R (RankTwo.basis R (u (.inl (.inl (s, (0 : Fin 2))))))
        (RankTwo.basis R (u (.inl (.inl (s, (1 : Fin 2)))))) 1)
      (Sum.elim
        (fun s => seam R (RankTwo.basis R (u (.inr (.inl (s, (0 : Fin 2))))))
          (RankTwo.basis R (u (.inr (.inl (s, (1 : Fin 2)))))) 1)
        (fun s => seam R (RankTwo.basis R (v (s, (0 : Fin 2)))) (RankTwo.basis R (v (s, (1 :
          Fin 2)))) 1)))
    (by rintro (s | s | s) <;> rfl)
  simpa only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, oldSeamProduct, mul_assoc] using he

open Classical in
/-- Finite tensor contraction fixes the isolated disk indices and
factors their coefficient out of the remaining sum (BHPW l.728–747). -/
theorem sum_isolatedDiskCoefficient {U V : Type} [Fintype U] [Fintype V] [decU : DecidableEq U]
    (o : U) (w : U → Coeff R) (f g : V → Coeff R) (r : Coeff R) :
    r * (∑ u : U, ∑ v : V, (if o = u then 1 else 0) * f v * (w u * g v)) =
      w o * (r * ∑ v : V, f v * g v) := by
  classical
  simp [Finset.mul_sum, mul_left_comm]

open Classical in
/-- Reindexing the actual closed evaluation separates all old disk
indices from the external sewing indices (BHPW l.458–487, 597–627, 728–747). -/
theorem elementary_eval_split_sum (h : B.Compatible C) (a : B.BlueIndex) (b : C.BlueIndex) :
    ((B.elementary a).closedWebComposite (C.elementary b) h).eval R =
      ((B.elementary a).closedWebComposite (C.elementary b) h).red.redState R *
        ∑ u : ((B.elementary a).UnsewnCircle (.refl W) false ⊕
          (C.elementary b).UnsewnCircle (.refl W) false) → Fin 2,
        ∑ v : ((B.external.elementary (B.externalIndex a)).closedWebComposite
          (C.external.elementary (C.externalIndex b)) h).Binding × Fin 2 → Fin 2,
          (if B.oldDiskIndex C a b = u then 1 else 0) * B.regularBlueState C R h a b v *
            (B.oldSeamProduct C R a b u *
              ∏ s : ((B.external.elementary (B.externalIndex a)).closedWebComposite
                (C.external.elementary (C.externalIndex b)) h).Binding,
                seam R (RankTwo.basis R (v (s, 0))) (RankTwo.basis R (v (s, 1))) 1) := by
  classical
  let F := (B.elementary a).closedWebComposite (C.elementary b) h
  let e := (Equiv.sumArrowEquivProdArrow _ _ (Fin 2)).symm.trans
    ((B.elementaryBindingSideEquiv C h a b).symm.arrowCongr (Equiv.refl (Fin 2)))
  refine congrArg (F.red.redState R * ·) ?_
  refine (e.sum_comp (fun k => F.blue.blueState R F.dots k *
    ∏ s : F.Binding, seam R (RankTwo.basis R (k (s, 0))) (RankTwo.basis R (k (s, 1)))
      1)).symm.trans ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ =>
    congrArg₂ (· * ·) (B.elementary_closed_blueState_split C R h a b u v)
      (B.elementary_seamProduct_split C R h a b u v)))

/-- The elementary interval-sewing matrix factors through the ordered
contraction of both original internal circular-binding families. No
restriction is placed on interval matchings or corner permutations
(BHPW l.458–487, 597–627, 728–747). -/
theorem elementary_eval_bindingWeight (h : B.Compatible C) (a : B.BlueIndex) (b : C.BlueIndex) :
    ((B.elementary a).closedWebComposite (C.elementary b) (compatible_elementary h a b)).eval R =
      B.bindingWeight R a * C.bindingWeight R b *
        ((B.external.elementary (B.externalIndex a)).closedWebComposite
          (C.external.elementary (C.externalIndex b))
          (compatible_elementary ((compatible_external_iff B C).mpr h)
            (B.externalIndex a) (C.externalIndex b))).eval R := by
  classical
  let F := (B.elementary a).closedWebComposite (C.elementary b) h
  let G := (B.external.elementary (B.externalIndex a)).closedWebComposite
    (C.external.elementary (C.externalIndex b)) h
  let w := fun v : G.Binding × Fin 2 → Fin 2 =>
    ∏ s : G.Binding, seam R (RankTwo.basis R (v (s, 0))) (RankTwo.basis R (v (s, 1))) 1
  have hs := (B.elementary_eval_split_sum C R h a b).trans
    (sum_isolatedDiskCoefficient R (decU := Fintype.decidablePiFintype) (B.oldDiskIndex C a b)
      (B.oldSeamProduct C R a b)
      (B.regularBlueState C R h a b) w (F.red.redState R))
  have he : F.red.redState R * (∑ v, B.regularBlueState C R h a b v * w v) = G.eval R :=
    congrArg₂ (· * ·) (B.elementary_closed_redState_external C R h a b)
      (Finset.sum_congr rfl (fun v _ => congrArg (fun z => z * w v)
        (B.external_elementary_blueState C R h a b v).symm))
  exact hs.trans (congrArg₂ (· * ·) (B.oldSeamProduct_oldDiskIndex C R a b) he)

/-- The independent interval-sewing pairing factors through both
ordered internal circular-binding contractions, on arbitrary states
(BHPW l.458–487, 597–627, 728–747). -/
theorem pairing_eq_contractCircularBindings (h : B.Compatible C) :
    pairing R h =
      (pairing R ((compatible_external_iff B C).mpr h)).compl₁₂
        (B.contractCircularBindings R) (C.contractCircularBindings R) := by
  refine Finsupp.lhom_ext' (fun a => LinearMap.ext_ring ?_)
  change pairing R h (Finsupp.single a 1) = _
  refine Finsupp.lhom_ext' (fun b => LinearMap.ext_ring ?_)
  change pairing R h (Finsupp.single a 1) (Finsupp.single b 1) =
    pairing R ((compatible_external_iff B C).mpr h)
      (B.contractCircularBindings R (Finsupp.single a 1))
      (C.contractCircularBindings R (Finsupp.single b 1))
  simp only [contractCircularBindings_single, pairing_single, one_mul]
  exact B.elementary_eval_bindingWeight C R h a b

end ExoticS4.Gl2.Blanchet.WebCutBoundary

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

variable {W : BicoloredWeb} (R : Type*) [CommRing R]

/-- Blanchet evaluation of general whole-web gluing is the pairing of
the independently assigned boundary states after contracting every
original internal circular binding. All original genera, dots, interval
matchings and corner cycles are retained
(BHPW l.458–487, 597–627, 710–714, 728–747; F l.1213–1219). -/
theorem closedWebComposite_eval_boundaryStatePairing
    (F G : WebPrefoam W) (h : F.BlueCornersCompatible G) :
    (F.closedWebComposite G h).eval R =
      boundaryStatePairing R F G h (boundaryState R F) (boundaryState R G) :=
  (F.closedWebComposite_eval_pairing G R h).trans
    (congrArg (fun L => L (cutState R F) (cutState R G))
      (WebCutBoundary.pairing_eq_contractCircularBindings
        (WebCutBoundary.ofPrefoam F) (WebCutBoundary.ofPrefoam G) R h))

end ExoticS4.Gl2.Blanchet.WebPrefoam
