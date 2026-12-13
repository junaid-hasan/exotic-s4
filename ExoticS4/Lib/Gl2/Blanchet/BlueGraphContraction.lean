module

public import ExoticS4.Lib.Gl2.Blanchet.CircleGraphContraction

/-!
# Blue Frobenius contractions allowing loops

Contracting a separating sewing circle identifies its two incident facets.
Other sewing circles may then become loops, each of which contributes a
handle. This module keeps both incidences of a loop in the vertex trace
(BHPW l.710–714, 728–747; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra

namespace BlueGraph

variable (R : Type*) [CommRing R]

/-- The regular blue pairing with the two basis indices kept together
(BHPW l.710–714, 728–747). -/
def pairing (k : Fin 2 × Fin 2) : Coeff R :=
  bluePair R (RankTwo.basis R k.1) (RankTwo.basis R k.2)

open Classical in
/-- The contribution of one circle incidence at its attached facet
(BHPW l.728–747). -/
def incidence {V : Type} (x y : V) (z : Blue R) : Blue R :=
  if x = y then z else 1

open Classical in
/-- Both incidences of every sewing circle contribute to their incident
facets, including when those facets coincide (BHPW l.728–747). -/
def factors {V E : Type} [Fintype E] (f g : E → V)
    (k : E → Fin 2 × Fin 2) (v : V) : Blue R :=
  (∏ e, incidence R (f e) v (blueDual R (k e).1)) *
    ∏ e, incidence R (g e) v (blueDual R (k e).2)

open Classical in
/-- The independent blue contraction of a finite multigraph, permitting
loops and arbitrary multiplicative facet decorations (BHPW l.728–747). -/
def contraction {V E : Type} [Fintype V] [Fintype E]
    (f g : E → V) (a : V → Blue R) : Coeff R :=
  ∑ k : E → Fin 2 × Fin 2,
    (∏ e, pairing R (k e)) * ∏ v, blueTrace R (a v * factors R f g k v)

/-- Identify a distinguished facet with another facet
(BHPW l.728–747; F l.1213–1219). -/
def merge {V : Type} (v : V) : Option V → V := fun z => z.elim v id

open Classical in
/-- Decorations multiply when two incident facets are identified
(BHPW l.728–747). -/
def mergeDecoration {V : Type} (v : V) (a : Option V → Blue R) (w : V) : Blue R :=
  if w = v then a none * a (some w) else a (some w)

/-- The paired-index separating contraction is the trace of the product
(BHPW l.710–714, 728–747). -/
theorem sew (a b : Blue R) :
    (∑ k : Fin 2 × Fin 2, pairing R k *
      (blueTrace R (a * blueDual R k.1) * blueTrace R (b * blueDual R k.2))) =
      blueTrace R (a * b) := by
  refine (Fintype.sum_prod_type _).trans (Eq.trans ?_ (blue_sew R a b))
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

open Classical in
private theorem merge_factor {V : Type} (v w : V) (x : Option V) (z : Blue R) :
    incidence R (merge v x) w z =
      (if w = v then incidence R x none z else 1) * incidence R x (some w) z := by
  cases x <;> by_cases h : w = v <;> simp_all [merge, incidence, eq_comm]

open Classical in
/-- Both incidences are retained when two facets are identified, so an
edge between them becomes a loop (BHPW l.728–747). -/
theorem factors_merge {V E : Type} [Fintype E] (v w : V)
    (f g : E → Option V) (k : E → Fin 2 × Fin 2) :
    factors R (merge v ∘ f) (merge v ∘ g) k w =
      (if w = v then factors R f g k none else 1) * factors R f g k (some w) := by
  simp only [factors, Function.comp_apply, merge_factor, Finset.prod_mul_distrib]
  by_cases h : w = v <;> simp only [h, ite_true, ite_false, Finset.prod_const_one, one_mul]
  exact mul_mul_mul_comm (G := Blue R) _ _ _ _

open Classical in
private theorem prod_trace_ite {V : Type} [Fintype V]
    (v : V) (a : V → Blue R) (b : Blue R) :
    (∏ w, blueTrace R (a w * (if w = v then b else 1))) =
      blueTrace R (a v * b) * ∏ w : {w // w ≠ v}, blueTrace R (a w.val) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ v]
  simp only [ite_true]
  congr 1
  exact Finset.prod_congr rfl fun w _ => by rw [ite_eq_right w.property, mul_one]

open Classical in
private theorem prod_trace_merge {V : Type} [Fintype V]
    (v : V) (a : Option V → Blue R) :
    (∏ w, blueTrace R (mergeDecoration R v a w)) =
      blueTrace R (a none * a (some v)) *
        ∏ w : {w // w ≠ v}, blueTrace R (a (some w.val)) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ v]
  simp only [mergeDecoration, ite_true]
  congr 1
  exact Finset.prod_congr rfl fun w _ => by rw [ite_eq_right w.property]

open Classical in
/-- Contracting a circle between a distinguished facet and another
facet replaces their traces by the trace of their product. All other
facets retain their traces (BHPW l.728–747). -/
theorem sew_vertex {V : Type} [Fintype V] (v : V) (a : Option V → Blue R) :
    (∑ k : Fin 2 × Fin 2, pairing R k * blueTrace R (a none * blueDual R k.1) *
      ∏ w, blueTrace R (a (some w) * (if w = v then blueDual R k.2 else 1))) =
      ∏ w, blueTrace R (mergeDecoration R v a w) := by
  simp_rw [prod_trace_ite, prod_trace_merge, ← mul_assoc]
  simpa only [← mul_assoc, ← Finset.sum_mul] using
    congrArg (fun z => z * ∏ w : {w // w ≠ v}, blueTrace R (a (some w.val)))
      (sew R (a none) (a (some v)))

open Classical in
/-- Separate one sewing circle from the other incidences, without
omitting either incidence of a loop (BHPW l.728–747). -/
theorem factors_option {V E : Type} [Fintype E] (f g : Option E → V)
    (i : Fin 2 × Fin 2) (k : E → Fin 2 × Fin 2) (w : V) :
    factors R f g (fun e => e.elim i k) w =
      incidence R (f none) w (blueDual R i.1) * incidence R (g none) w (blueDual R i.2) *
        factors R (f ∘ some) (g ∘ some) k w := by
  simp only [factors, Fintype.prod_option, Option.elim_none, Option.elim_some,
    Function.comp_apply]
  exact mul_mul_mul_comm (G := Blue R) _ _ _ _

private theorem blue_mul_assoc (a b c : Blue R) : a * b * c = a * (b * c) :=
  mul_assoc a b c

private theorem blue_mul_comm (a b : Blue R) : a * b = b * a := mul_comm a b

open Classical in
private theorem sew_vertex_context {V : Type} [Fintype V]
    (v : V) (a d : Option V → Blue R) :
    (∑ i : Fin 2 × Fin 2, pairing R i * ∏ u : Option V,
      blueTrace R (a u * (incidence R none u (blueDual R i.1) *
        incidence R (some v) u (blueDual R i.2) * d u))) =
      ∏ w, blueTrace R (mergeDecoration R v (fun u => a u * d u) w) := by
  let W (i : Fin 2 × Fin 2) (u : Option V) :=
    blueTrace R (a u * (incidence R none u (blueDual R i.1) *
      incidence R (some v) u (blueDual R i.2) * d u))
  have wn (i : Fin 2 × Fin 2) : W i none = blueTrace R ((a none * d none) * blueDual R i.1) := by
    simp [W, incidence, blue_mul_assoc, blue_mul_comm]
  have ws (i : Fin 2 × Fin 2) (w : V) : W i (some w) =
      blueTrace R ((a (some w) * d (some w)) * (if w = v then blueDual R i.2 else 1)) := by
    by_cases h : v = w <;> simp only [W, incidence, reduceCtorEq, h, eq_comm (a := w) (b := v),
      ite_true, ite_false, one_mul]
    · exact congrArg (blueTrace R)
        ((mul_assoc (a (some w)) (blueDual R i.2) (d (some w))).symm.trans
          (mul_right_comm (a (some w)) (blueDual R i.2) (d (some w))))
    · rw [ite_eq_right (fun he => h (Option.some.inj he)), one_mul, mul_one]
  change (∑ i, pairing R i * ∏ u, W i u) = _
  simpa only [Fintype.prod_option, wn, ws, ← mul_assoc] using
    sew_vertex R v (fun u => a u * d u)

open Classical in
private theorem mergeDecoration_factors {V E : Type} [Fintype E]
    (v w : V) (a : Option V → Blue R) (f g : E → Option V) (k : E → Fin 2 × Fin 2) :
    mergeDecoration R v (fun u => a u * factors R f g k u) w =
      mergeDecoration R v a w * factors R (merge v ∘ f) (merge v ∘ g) k w := by
  rw [factors_merge]
  by_cases h : w = v <;> simp only [mergeDecoration, h, ite_true, ite_false, one_mul]
  exact mul_mul_mul_comm (G := Blue R) _ _ _ _

open Classical in
/-- Contracting one separating sewing circle gives the independent
contraction on the graph with those two facets identified. Remaining
parallel circles become loops (BHPW l.728–747; F l.1213–1219). -/
theorem contraction_fuse {V E : Type} [Fintype V] [Fintype E]
    (v : V) (f g : Option E → Option V) (a : Option V → Blue R)
    (hf : f none = none) (hg : g none = some v) :
    contraction R f g a =
      contraction R (merge v ∘ f ∘ some) (merge v ∘ g ∘ some) (mergeDecoration R v a) := by
  let : DecidableEq (Option E) := fun x y => Classical.propDecidable (x = y)
  unfold contraction
  refine (Fintype.sum_equiv
    (Equiv.piOptionEquivProd (β := fun _ : Option E => Fin 2 × Fin 2)) _
    (fun z => (pairing R z.1 * ∏ e, pairing R (z.2 e)) *
      ∏ u, blueTrace R (a u * factors R f g (fun e => e.elim z.1 z.2) u)) ?_).trans ?_
  · intro k
    have eta : (fun e : Option E => e.elim (k none) (fun x => k (some x))) = k :=
      funext fun e => by cases e <;> rfl
    simp [Equiv.piOptionEquivProd, Fintype.prod_option, eta]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [factors_option, hf, hg]
    have factor (i : Fin 2 × Fin 2) (c w : Coeff R) :
        (pairing R i * c) * w = c * (pairing R i * w) := by ring
    simp_rw [factor]
    rw [← Finset.mul_sum, sew_vertex_context]
    simp_rw [mergeDecoration_factors]


open Classical in
private theorem factors_reindex_vertices {V W E : Type} [Fintype E]
    (u : V ≃ W) (f g : E → V) (k : E → Fin 2 × Fin 2) (v : V) :
    factors R (u ∘ f) (u ∘ g) k (u v) = factors R f g k v := by
  simp only [factors, incidence, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]

open Classical in
/-- Renaming facets preserves the independent contraction
(BHPW l.728–747). -/
theorem contraction_reindex_vertices {V W E : Type}
    [Fintype V] [Fintype W] [Fintype E] (u : V ≃ W) (f g : E → V) (a : V → Blue R) :
    contraction R (u ∘ f) (u ∘ g) (a ∘ u.symm) = contraction R f g a := by
  unfold contraction
  refine Finset.sum_congr rfl fun k _ => congrArg ((∏ e, pairing R (k e)) * ·) ?_
  rw [← u.prod_comp (fun w => blueTrace R ((a ∘ u.symm) w * factors R (u ∘ f) (u ∘ g) k w))]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, factors_reindex_vertices]

open Classical in
private theorem factors_reindex_circles {V D E : Type} [Fintype D] [Fintype E]
    (h : D ≃ E) (f g : E → V) (k : E → Fin 2 × Fin 2) (v : V) :
    factors R (f ∘ h) (g ∘ h) (k ∘ h) v = factors R f g k v :=
  congrArg₂ (· * ·)
    (h.prod_comp (fun e => incidence R (f e) v (blueDual R (k e).1)))
    (h.prod_comp (fun e => incidence R (g e) v (blueDual R (k e).2)))

open Classical in
/-- Renaming sewing circles preserves the independent contraction
(BHPW l.728–747). -/
theorem contraction_reindex_circles {V D E : Type}
    [Fintype V] [Fintype D] [Fintype E] (h : D ≃ E) (f g : E → V) (a : V → Blue R) :
    contraction R (f ∘ h) (g ∘ h) a = contraction R f g a := by
  unfold contraction
  refine Fintype.sum_equiv (Equiv.arrowCongr h (Equiv.refl _)) _ _ fun k => ?_
  change _ = (∏ e, pairing R ((k ∘ h.symm) e)) *
    ∏ v, blueTrace R (a v * factors R f g (k ∘ h.symm) v)
  rw [← h.prod_comp (fun e => pairing R ((k ∘ h.symm) e))]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← factors_reindex_circles R h f g (k ∘ h.symm) v]
  simp only [Function.comp_def, Equiv.symm_apply_apply]

open Classical in
/-- A graph with one facet has one self-sewing per circle, and hence
one handle per circle (BHPW l.728–747). -/
theorem contraction_unique {V E : Type} [Unique V] [Fintype V] [Fintype E]
    (f g : E → V) (a : V → Blue R) :
    contraction R f g a = blueTrace R ((∏ v, a v) * blueHandle R ^ Fintype.card E) := by
  simpa only [contraction, Fintype.prod_unique, factors, incidence, Unique.eq_default,
    ite_true, ← Finset.prod_mul_distrib, pairing] using
    blue_multiple_self_sew R E (a default)

end BlueGraph

end ExoticS4.Gl2.Blanchet
