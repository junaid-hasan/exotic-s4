module

public import ExoticS4.Lib.Gl2.Blanchet.IntervalSewingCollar
public import ExoticS4.Lib.Gl2.Blanchet.CircleSurfaceStates

/-!
# Surface states of the circular collar of an interval sewing

The component, boundary and genus comparison identifies both Frobenius
states of the circularly sewn collar with the actual interval-sewing
states (BHPW l.458–487, 597–627, 710–714, 728–747;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ThetaPrefoam

/-- Independent decorated disks give the tensor circle basis as actual
coefficient functions (BHPW l.710–714, 728–747). -/
theorem diskFacets_blueState_eq_single (R : Type*) [CommRing R]
    {A : Type} [Fintype A] (a : A → Fin 2) :
    (diskFacets A).blueState R (fun z => (a z).val) = Pi.single a 1 := by
  classical
  funext b
  rw [diskFacets_blueState]
  simp [Pi.single_apply, eq_comm]

end ExoticS4.Gl2.Blanchet.ThetaPrefoam

namespace ExoticS4.Gl2.Blanchet.PartialSewing

open TauCeti.CircleAlgebra

variable {X Y E C B D : Type} [Fintype X] [Fintype Y] [Fintype E]
  [Fintype C] [Fintype B] [Fintype D]
  {p : Equiv.Perm X} {q : Equiv.Perm Y} (i : E ↪ X) (j : E ↪ Y)
  (S : FacetSurface (B ⊕ (C ⊕ BoundaryCycles p)))
  (T : FacetSurface (D ⊕ (C ⊕ BoundaryCycles q)))

open Classical in
/-- Circular sewing of the collar preserves all dots on their actual
interval-sewing components (BHPW l.458–464, 597–627). -/
theorem sewCircularCollar_dots (d : S.Component → ℕ) (d' : T.Component → ℕ)
    (K : (sewCircularCollar i j S T).Component) :
    (originalSurfaces S T).sewnDots (circularCollar i j) (Sum.elim d d') (fun _ => 0) K =
      facetSum i j S T d d' (circularCollarComponentEquiv i j S T K) := by
  dsimp only [FacetSurface.sewnDots]
  refine (sum_circularCollar_facets i j S T (Sum.elim d d') (fun _ => 0) K).trans ?_
  simp only [Finset.sum_const_zero, add_zero]
  rfl

/-- Forgetting the empty original external boundary retains every
computed interval-sewing boundary attachment (BHPW l.597–627). -/
theorem sewCircularCollar_boundary (z : Empty ⊕ Boundary (p := p) (q := q) i j (B := B) (D := D)) :
    circularCollarComponentEquiv i j S T ((sewCircularCollar i j S T).boundary z) =
      (sew i j S T).boundary (Equiv.emptySum Empty _ z) := by
  cases z with
  | inl z => exact z.elim
  | inr z =>
    rw [Equiv.emptySum_apply_inr]
    exact circularCollarComponentEquiv_boundary i j S T z

variable (R : Type*) [CommRing R]

/-- The blue state of arbitrary interval sewing is obtained by ordinary
Frobenius circle sewing of the original surfaces to the independently
constructed elementary collar. All boundary indices, dots and genera
are retained (BHPW l.458–487, 597–627, 710–714, 728–747;
F l.1213–1219). -/
theorem blueState_intervalSewing (d : S.Component → ℕ) (d' : T.Component → ℕ)
    (k : Boundary (p := p) (q := q) i j (B := B) (D := D) → Fin 2) :
    sewBlueCircles R ((originalSurfaces S T).blueState R (Sum.elim d d'))
      ((circularCollar (p := p) (q := q) (B := B) (D := D) (C := C) i j).blueState R (fun _ => 0))
      (k ∘ Equiv.emptySum Empty _) =
        (sew i j S T).blueState R (facetSum i j S T d d') k :=
  ((originalSurfaces S T).blueState_sew (circularCollar i j) R (Sum.elim d d') (fun _ => 0) _).trans
    (FacetSurface.blueState_congr R (Equiv.emptySum Empty _)
      (circularCollarComponentEquiv i j S T) (sewCircularCollar_boundary i j S T)
      (sewCircularCollar_genus i j S T) (sewCircularCollar_dots i j S T d d') k)

/-- The red state obeys the same interval-to-circle comparison. Each
circular input contributes the red Frobenius pairing `-1`
(BHPW l.710–714, 728–747; F l.1213–1219). -/
theorem redState_intervalSewing :
    (-1 : Coeff R) ^ Fintype.card
      ((B ⊕ (C ⊕ BoundaryCycles p)) ⊕ (D ⊕ (C ⊕ BoundaryCycles q))) *
      (originalSurfaces S T).redState R *
      (circularCollar (p := p) (q := q) (B := B) (D := D) (C := C) i j).redState R =
        (sew i j S T).redState R :=
  ((originalSurfaces S T).redState_sew (circularCollar i j) R).trans
    (FacetSurface.redState_congr R (Equiv.emptySum Empty _)
      (circularCollarComponentEquiv i j S T) (sewCircularCollar_boundary i j S T)
      (sewCircularCollar_genus i j S T))

open Classical in
/-- The independent red state of the two original surfaces is their
product before circular sewing of the collar (BHPW l.710–714, 728–747). -/
theorem originalSurfaces_redState :
    (originalSurfaces S T).redState R = S.redState R * T.redState R := by
  change (∏ v : S.Component ⊕ T.Component, redStateCoefficient R
    (Sum.elim S.genus T.genus v) ((originalSurfaces S T).boundaryCount v)) = _
  simp_rw [originalSurfaces_boundaryCount]
  rw [Fintype.prod_sum_type]
  rfl

open Classical in
/-- External dual basis factors on the disjoint union restrict to the
boundary circles of the corresponding original facet
(BHPW l.710–714, 728–747). -/
theorem originalSurfaces_blueBoundaryFactors
    (k : ((B ⊕ (C ⊕ BoundaryCycles p)) ⊕ (D ⊕ (C ⊕ BoundaryCycles q))) → Fin 2)
    (v : S.Component ⊕ T.Component) :
    (∏ z : {z // (originalSurfaces S T).boundary z = v},
      blueDual R (k (Equiv.emptySum Empty _ z.val))) =
        Sum.elim
          (fun a => ∏ z : {z // S.boundary z = a}, blueDual R (k (.inl z.val)))
          (fun b => ∏ z : {z // T.boundary z = b}, blueDual R (k (.inr z.val))) v := by
  let e : {z // (originalSurfaces S T).boundary z = v} ≃
      {z // Sum.map S.boundary T.boundary z = v} :=
    Equiv.subtypeEquiv (Equiv.emptySum Empty _) (fun z => by
      cases z with
      | inl z => exact z.elim
      | inr z => rfl)
  exact (e.prod_comp (fun z => blueDual R (k z.val))).trans
    (FiberCounting.prod_sumMap S.boundary T.boundary (fun z => blueDual R (k z)) v)

open Classical in
/-- The independent blue state of the original disjoint surfaces is the
product of their two states, with all cut-boundary indices retained
(BHPW l.710–714, 728–747). -/
theorem originalSurfaces_blueState (d : S.Component → ℕ) (d' : T.Component → ℕ)
    (k : ((B ⊕ (C ⊕ BoundaryCycles p)) ⊕ (D ⊕ (C ⊕ BoundaryCycles q))) → Fin 2) :
    (originalSurfaces S T).blueState R (Sum.elim d d') (k ∘ Equiv.emptySum Empty _) =
      S.blueState R d (fun b => k (.inl b)) * T.blueState R d' (fun c => k (.inr c)) := by
  change (∏ v : S.Component ⊕ T.Component,
    blueTrace R (blueHandle R ^ Sum.elim S.genus T.genus v * RankTwo.x R ^ Sum.elim d d' v *
      ∏ z : {z // (originalSurfaces S T).boundary z = v},
        blueDual R (k (Equiv.emptySum Empty _ z.val)))) = _
  simp_rw [originalSurfaces_blueBoundaryFactors]
  rw [Fintype.prod_sum_type]
  rfl

open Classical in
/-- The collar defines a bilinear blue sewing map on the independently
assigned input surface states. Its coefficients use only the boundary
permutations and the selected intervals and circles
(BHPW l.458–487, 597–627, 710–714, 728–747). -/
def intervalBluePairing
    (k : Boundary (p := p) (q := q) i j (B := B) (D := D) → Fin 2) :
    CircleState R (B ⊕ (C ⊕ BoundaryCycles p)) →ₗ[Coeff R]
      CircleState R (D ⊕ (C ⊕ BoundaryCycles q)) →ₗ[Coeff R] Coeff R :=
  ∑ t : ((B ⊕ (C ⊕ BoundaryCycles p)) ⊕ (D ⊕ (C ⊕ BoundaryCycles q))) → Fin 2 × Fin 2,
    (LinearMap.proj (fun b => (t (.inl b)).1)).smulRight
      ((LinearMap.proj (fun c => (t (.inr c)).1)).smulRight
        ((∏ c, bluePair R (RankTwo.basis R (t c).1) (RankTwo.basis R (t c).2)) *
          (circularCollar i j).blueState R (fun _ => 0) (Sum.elim k (fun c => (t c).2))))

/-- The bilinear collar pairing of the two independent blue surface
states is the state of their actual interval sewing
(BHPW l.597–627, 710–714, 728–747; F l.1213–1219). -/
theorem intervalBluePairing_states (d : S.Component → ℕ) (d' : T.Component → ℕ)
    (k : Boundary (p := p) (q := q) i j (B := B) (D := D) → Fin 2) :
    intervalBluePairing i j R k (S.blueState R d) (T.blueState R d') =
      (sew i j S T).blueState R (facetSum i j S T d d') k := by
  refine Eq.trans ?_ (blueState_intervalSewing i j S T R d d' k)
  simp only [intervalBluePairing, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul, sewBlueCircles]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun t _ => ?_
  have hi : (Sum.elim (fun b : Empty => (k ∘ Equiv.emptySum Empty _) (.inl b))
      (fun e => (t e).1)) = (fun e => (t e).1) ∘ Equiv.emptySum Empty _ := by
    funext z
    cases z with
    | inl z => exact z.elim
    | inr z => simp only [Function.comp_apply, Equiv.emptySum_apply_inr, Sum.elim_inr]
  rw [hi, originalSurfaces_blueState]
  simp only [Function.comp_apply, Equiv.emptySum_apply_inr]
  ring

open Classical in
/-- Bilinearity expands the collar pairing in the tensor circle bases.
This uses independently assigned surface coefficients
(BHPW l.710–714, 728–747). -/
theorem intervalBluePairing_eq_sum
    (f : CircleState R (B ⊕ (C ⊕ BoundaryCycles p)))
    (g : CircleState R (D ⊕ (C ⊕ BoundaryCycles q)))
    (k : Boundary (p := p) (q := q) i j (B := B) (D := D) → Fin 2) :
    intervalBluePairing i j R k f g =
      ∑ a, ∑ b, f a * g b * intervalBluePairing i j R k
        (Pi.single a 1) (Pi.single b 1) := by
  have hf : (∑ a, f a • Pi.single a 1) = f := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
      (Pi.basisFun (Coeff R) _).sum_repr f
  have hg : (∑ b, g b • Pi.single b 1) = g := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
      (Pi.basisFun (Coeff R) _).sum_repr g
  conv_lhs => rw [← hf, ← hg]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

open Classical in
/-- Arbitrary blue cut surfaces can be replaced by their elementary
disk expansion inside actual interval sewing. The component and genus
comparison is included in the proof, rather than assumed
(BHPW l.458–487, 597–627, 710–714, 728–747; F l.1213–1219). -/
theorem blueState_eq_sum_diskSewing (d : S.Component → ℕ) (d' : T.Component → ℕ)
    (k : Boundary (p := p) (q := q) i j (B := B) (D := D) → Fin 2) :
    (sew i j S T).blueState R (facetSum i j S T d d') k =
      ∑ a : (B ⊕ (C ⊕ BoundaryCycles p)) → Fin 2,
        ∑ b : (D ⊕ (C ⊕ BoundaryCycles q)) → Fin 2,
          S.blueState R d a * T.blueState R d' b *
            (diskSewing i j).blueState R
              (facetSum i j (leftDisks (p := p)) (rightDisks (q := q))
                (fun z => (a z).val) (fun z => (b z).val)) k := by
  rw [← intervalBluePairing_states, intervalBluePairing_eq_sum]
  simp_rw [← ThetaPrefoam.diskFacets_blueState_eq_single R, intervalBluePairing_states]
  rfl

/-- In the rank-one red theory, replacing the original cut surfaces by
disks multiplies the interval-sewing state by the two original red
states (BHPW l.710–714, 728–747; F l.1213–1219). -/
theorem redState_eq_mul_diskSewing :
    (sew i j S T).redState R = S.redState R * T.redState R *
      (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).redState R := by
  have h := redState_intervalSewing i j S T R
  have h0 := redState_intervalSewing i j
    (leftDisks (p := p) (B := B) (C := C)) (rightDisks (q := q) (D := D) (C := C)) R
  rw [originalSurfaces_redState] at h h0
  simp only [leftDisks, rightDisks, ThetaPrefoam.diskFacets_redState, mul_one] at h0
  change _ = (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).redState R at h0
  rw [← h, ← h0]
  ring

end ExoticS4.Gl2.Blanchet.PartialSewing
