module

public import ExoticS4.Lib.Gl2.Blanchet.BindingComponentAssociativity

/-!
# Circular and interval bindings in the closed-web associator

The binding component equivalence preserves external endpoint incidences,
hence preserves intervals and circles separately (BHPW l.478–487, 601–603).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialComposition

variable {W Z V U T : BicoloredWeb.{0}}
  (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)
  (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
  (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ)

/-- Transport an interval binding by the image of its initial endpoint
(BHPW Figure 1, l.478–487, 601–603). -/
def intervalAssocFun
    (i : (leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.Interval) :
    (rightAssociated F G H ι κ σ μ hd hFG hGH).intervals.Interval :=
  (rightAssociated F G H ι κ σ μ hd hFG hGH).intervals.intervalAt
    (externalVertexAssoc ι κ σ μ hd
      ((leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint (i, false)))

/-- The component associator maps an interval to the interval containing
its transported endpoint (BHPW l.478–487, 601–603). -/
theorem allBindingAssoc_interval
    (i : (leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.Interval) :
    allBindingAssoc F G H ι κ σ μ hd hFG hGH (.inr i) =
      .inr (intervalAssocFun F G H ι κ σ μ hd hFG hGH i) := by
  simpa only [BindingIntervals.intervalAt, Equiv.symm_apply_apply, intervalAssocFun] using
    allBindingAssoc_vertex F G H ι κ σ μ hd hFG hGH
      ((leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint (i, false))

/-- Transport of binding intervals is injective, since the component
associator is injective (BHPW l.478–487, 601–603). -/
theorem intervalAssocFun_injective :
    Function.Injective (intervalAssocFun F G H ι κ σ μ hd hFG hGH) := by
  intro i j hij
  exact Sum.inr.inj ((allBindingAssoc F G H ι κ σ μ hd hFG hGH).injective
    ((allBindingAssoc_interval F G H ι κ σ μ hd hFG hGH i).trans
      ((congrArg Sum.inr hij).trans
        (allBindingAssoc_interval F G H ι κ σ μ hd hFG hGH j).symm)))

/-- Transport of the interval incident to an external vertex agrees
with transport of that vertex (BHPW l.478–487, 601–603). -/
theorem intervalAssocFun_intervalAt
    (v : (externalWeb (rightInduced ι κ σ hd) μ).Vertex) :
    intervalAssocFun F G H ι κ σ μ hd hFG hGH
        ((leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.intervalAt v) =
      (rightAssociated F G H ι κ σ μ hd hFG hGH).intervals.intervalAt
        (externalVertexAssoc ι κ σ μ hd v) :=
  Sum.inr.inj ((allBindingAssoc_interval F G H ι κ σ μ hd hFG hGH _).symm.trans
    (allBindingAssoc_vertex F G H ι κ σ μ hd hFG hGH v))

/-- Every final binding interval has a preimage at either original
endpoint (BHPW l.478–487, 601–603). -/
theorem intervalAssocFun_surjective :
    Function.Surjective (intervalAssocFun F G H ι κ σ μ hd hFG hGH) := by
  intro j
  refine ⟨(leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.intervalAt
    ((externalVertexAssoc ι κ σ μ hd).symm
      ((rightAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint (j, false))), ?_⟩
  simpa only [Equiv.apply_symm_apply, BindingIntervals.intervalAt, Equiv.symm_apply_apply] using
    intervalAssocFun_intervalAt F G H ι κ σ μ hd hFG hGH
      ((externalVertexAssoc ι κ σ μ hd).symm
        ((rightAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint (j, false)))

/-- Canonical equivalence of the actual interval bindings in the two
orders of sewing (BHPW l.478–487, 601–603). -/
def intervalAssoc :
    (leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.Interval ≃
      (rightAssociated F G H ι κ σ μ hd hFG hGH).intervals.Interval :=
  Equiv.ofBijective (intervalAssocFun F G H ι κ σ μ hd hFG hGH)
    ⟨intervalAssocFun_injective F G H ι κ σ μ hd hFG hGH,
      intervalAssocFun_surjective F G H ι κ σ μ hd hFG hGH⟩

/-- The associator retains the original initial and terminal orientations
at every external vertex (BHPW l.478–487, 601–603). -/
theorem terminalAt_assoc (v : (externalWeb (rightInduced ι κ σ hd) μ).Vertex) :
    (rightAssociated F G H ι κ σ μ hd hFG hGH).intervals.terminalAt
        (externalVertexAssoc ι κ σ μ hd v) =
      (leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.terminalAt v := by
  rw [BindingIntervals.terminalAt_eq_orientation, BindingIntervals.terminalAt_eq_orientation]
  rcases v with (⟨v | v, hv⟩ | v) <;> rfl

/-- Circular and interval bindings are preserved separately; a newly
closed binding cannot become an interval on reassociation
(BHPW l.478–487, 601–603). -/
theorem allBindingAssoc_isLeft
    (x : (leftAssociated F G H ι κ σ μ hd hFG hGH).AllBinding) :
    (allBindingAssoc F G H ι κ σ μ hd hFG hGH x).isLeft = x.isLeft := by
  cases x with
  | inr i => rw [allBindingAssoc_interval]; rfl
  | inl c =>
    cases he : allBindingAssoc F G H ι κ σ μ hd hFG hGH (.inl c) with
    | inl d => rfl
    | inr j =>
      exact False.elim (Sum.inl_ne_inr
        ((allBindingAssoc F G H ι κ σ μ hd hFG hGH).injective
          (he.trans ((allBindingAssoc_interval F G H ι κ σ μ hd hFG hGH
            ((intervalAssoc F G H ι κ σ μ hd hFG hGH).symm j)).trans
              (congrArg Sum.inr
                ((intervalAssoc F G H ι κ σ μ hd hFG hGH).apply_symm_apply j))).symm)))

/-- The actual circular bindings correspond canonically in the two
orders, including circles formed by sewing (BHPW l.478–487, 601–603). -/
def bindingCircleAssoc :
    (leftAssociated F G H ι κ σ μ hd hFG hGH).BindingCircle ≃
      (rightAssociated F G H ι κ σ μ hd hFG hGH).BindingCircle :=
  Equiv.sumIsLeft.symm.trans
    ((Equiv.subtypeEquiv (allBindingAssoc F G H ι κ σ μ hd hFG hGH)
      (fun x => by simp only [allBindingAssoc_isLeft])).trans Equiv.sumIsLeft)

/-- Restriction to circular bindings agrees with the full component map
(BHPW l.478–487, 601–603). -/
theorem allBindingAssoc_circle
    (c : (leftAssociated F G H ι κ σ μ hd hFG hGH).BindingCircle) :
    allBindingAssoc F G H ι κ σ μ hd hFG hGH (.inl c) =
      .inl (bindingCircleAssoc F G H ι κ σ μ hd hFG hGH c) := by
  exact (Sum.inl_getLeft _ (allBindingAssoc_isLeft F G H ι κ σ μ hd hFG hGH (.inl c))).symm

/-- Both oriented endpoints of every binding interval are retained by
the associator (BHPW Figure 1, l.478–487, 601–603). -/
theorem intervalAssoc_endpoint
    (i : (leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.Interval) (b : Bool) :
    (rightAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint
        (intervalAssoc F G H ι κ σ μ hd hFG hGH i, b) =
      externalVertexAssoc ι κ σ μ hd
        ((leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint (i, b)) := by
  apply (rightAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint.symm.injective
  rw [Equiv.symm_apply_apply]
  apply Prod.ext
  · change intervalAssocFun F G H ι κ σ μ hd hFG hGH i = _
    simpa only [BindingIntervals.intervalAt, Equiv.symm_apply_apply] using
      intervalAssocFun_intervalAt F G H ι κ σ μ hd hFG hGH
        ((leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint (i, b))
  · simpa only [BindingIntervals.terminalAt, Equiv.symm_apply_apply] using
      (terminalAt_assoc F G H ι κ σ μ hd hFG hGH
        ((leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint (i, b))).symm

end ExoticS4.Gl2.Blanchet.PartialComposition
