import Mathlib.Topology.Subpath
import ExoticS4.Paper.Manifold.FourPlatCrossingCircleRadius
import ExoticS4.Paper.Manifold.FourPlatCrossingCircleTimes
import ExoticS4.Paper.Manifold.FourPlatCrossingCircleUntwist

/-!
# The five arcs of the native crossing circle

Between consecutive intersections with the two edges of the twisting annulus, the
native crossing circle runs outside the annulus, through it, inside it, through it,
and outside it. Untwisting inserts two negative and two positive inner circuits at
the corresponding endpoints of the middle arc. See X, lines 947–955 and 1034–1039.
-/

open Complex Set
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem subpath_property {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (P : X → Prop) {a b : I} (hab : a ≤ b)
    (hP : ∀ t ∈ Icc a b, P (γ t)) (s : I) : P (γ.subpath a b s) := by
  have hs : γ.subpath a b s ∈ range (γ.subpath a b) := mem_range_self s
  rw [Path.range_subpath_of_le γ a b hab] at hs
  obtain ⟨t, ht, he⟩ := hs
  exact he ▸ hP t ht

/-- The four cut parameters and the norm bounds on the five arcs. -/
structure CrossingCircleSubdivision (h : Height) where
  /-- The inward intersection with the outer boundary. -/
  t₁ : I
  /-- The inward intersection with the inner boundary. -/
  t₂ : I
  /-- The outward intersection with the inner boundary. -/
  t₃ : I
  /-- The outward intersection with the outer boundary. -/
  t₄ : I
  first_eq : normSq (crossingCircleSlice h t₁).val = h.val / 2 + 7 / 16
  second_eq : normSq (crossingCircleSlice h t₂).val = h.val / 2 + 3 / 8
  third_eq : normSq (crossingCircleSlice h t₃).val = h.val / 2 + 3 / 8
  fourth_eq : normSq (crossingCircleSlice h t₄).val = h.val / 2 + 7 / 16
  outside_first : ∀ t, h.val / 2 + 7 / 16 ≤
    normSq (((crossingCircleSlice h).subpath 0 t₁) t).val
  inward : ∀ t, h.val / 2 + 3 / 8 ≤ normSq (((crossingCircleSlice h).subpath t₁ t₂) t).val ∧
    normSq (((crossingCircleSlice h).subpath t₁ t₂) t).val ≤ h.val / 2 + 7 / 16
  inside : ∀ t, normSq (((crossingCircleSlice h).subpath t₂ t₃) t).val ≤ h.val / 2 + 3 / 8
  outward : ∀ t, h.val / 2 + 3 / 8 ≤ normSq (((crossingCircleSlice h).subpath t₃ t₄) t).val ∧
    normSq (((crossingCircleSlice h).subpath t₃ t₄) t).val ≤ h.val / 2 + 7 / 16
  outside_last : ∀ t, h.val / 2 + 7 / 16 ≤
    normSq (((crossingCircleSlice h).subpath t₄ 1) t).val

theorem crossingCircleSubdivision_nonempty (h : Height) :
    Nonempty (CrossingCircleSubdivision h) := by
  obtain ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, ea, eb, ec, ed, h₁, h₂, h₃, h₄, h₅⟩ :=
    CrossingCircleTimes.crossing_times_bands h.val h.property.1 h.property.2
  let t₁ : I := ⟨a, by constructor <;> linarith⟩
  let t₂ : I := ⟨b, by constructor <;> linarith⟩
  let t₃ : I := ⟨c, by constructor <;> linarith⟩
  let t₄ : I := ⟨d, by constructor <;> linarith⟩
  have hf (t : I) : normSq (crossingCircleSlice h t).val = CrossingCircleTimes.f t :=
    normSq_crossingCircleSlice h t
  refine ⟨⟨t₁, t₂, t₃, t₄, (hf t₁).trans ea, (hf t₂).trans eb, (hf t₃).trans ec,
    (hf t₄).trans ed, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine subpath_property (crossingCircleSlice h) (fun w => _ ≤ normSq w.val)
      t₁.property.1 ?_
    intro t ht
    rw [hf]
    exact h₁ t ht
  · refine subpath_property (crossingCircleSlice h) (fun w => _ ≤ normSq w.val ∧ normSq w.val ≤ _)
      hab.le ?_
    intro t ht
    rw [hf]
    exact h₂ t ht
  · refine subpath_property (crossingCircleSlice h) (fun w => normSq w.val ≤ _)
      (hb.trans hc).le ?_
    intro t ht
    rw [hf]
    exact h₃ t ht
  · refine subpath_property (crossingCircleSlice h) (fun w => _ ≤ normSq w.val ∧ normSq w.val ≤ _)
      hcd.le ?_
    intro t ht
    rw [hf]
    exact h₄ t ht
  · refine subpath_property (crossingCircleSlice h) (fun w => _ ≤ normSq w.val)
      t₄.property.2 ?_
    intro t ht
    rw [hf]
    exact h₅ t ht

/-- Traverse the five original arcs, adding the four inner turns where the annular arcs
meet the inner boundary. -/
noncomputable def CrossingCircleSubdivision.comparison {h : Height}
    (s : CrossingCircleSubdivision h) :
    Path (crossingCircleMap h 1) (crossingCircleMap h 1) :=
  let γ := crossingCircleSlice h
  let inwardTurn := (innerCircuitAt h (γ s.t₂) s.second_eq).symm
  let outwardTurn := innerCircuitAt h (γ s.t₃) s.third_eq
  ((γ.subpath 0 s.t₁).trans (((γ.subpath s.t₁ s.t₂).trans (inwardTurn.trans inwardTurn)).trans
    ((γ.subpath s.t₂ s.t₃).trans (((outwardTurn.trans outwardTurn).trans
      (γ.subpath s.t₃ s.t₄)).trans (γ.subpath s.t₄ 1))))).cast γ.source.symm γ.target.symm

theorem slicePlanarAuto_crossingCircle_base (h : Height) :
    slicePlanarAuto h (crossingCircleMap h 1) = crossingCircleMap h 1 := by
  let w := crossingCircleMap h 1
  apply Subtype.ext
  change slicePlanarHomeo h.val w.val = w.val
  rw [slicePlanarHomeo_apply]
  refine congrArg Prod.fst (planarize_slice_fixed w.val h.val (Or.inr ?_))
  have hr := normSq_crossingCircleSlice h 0
  rw [(crossingCircleSlice h).source] at hr
  simp at hr
  change h.val / 2 + 7 / 16 ≤ normSq (crossingCircleMap h 1).val
  linarith [h.property.2]

/-- Angular untwisting applied to the physical crossing circle with its original basepoint. -/
noncomputable def crossingCircleUntwisted (h : Height) :
    Path (crossingCircleMap h 1) (crossingCircleMap h 1) :=
  ((crossingCircleSlice h).map (slicePlanarAuto h).continuous).cast
    (slicePlanarAuto_crossingCircle_base h).symm (slicePlanarAuto_crossingCircle_base h).symm

/-- Angular untwisting of the actual crossing circle is homotopic to the comparison path
with the signed insertions. The endpoints of the circle are fixed by the untwisting. -/
theorem CrossingCircleSubdivision.untwist_homotopic {h : Height} (s : CrossingCircleSubdivision h) :
    (crossingCircleUntwisted h).Homotopic s.comparison := by
  let γ := crossingCircleSlice h
  have h₀ : slicePlanarAuto h (γ 0) = γ 0 := by
    rw [γ.source, slicePlanarAuto_crossingCircle_base]
  have h₁ : slicePlanarAuto h (γ 1) = γ 1 := by
    rw [γ.target, slicePlanarAuto_crossingCircle_base]
  have hsub := Path.Homotopic.subpath_trans_subpath γ 0 s.t₁ 1
  have hsplit := (Path.Homotopic.refl (γ.subpath 0 s.t₁)).hcomp
    (((Path.Homotopic.refl (γ.subpath s.t₁ s.t₂)).hcomp
      (((Path.Homotopic.refl (γ.subpath s.t₂ s.t₃)).hcomp
        (Path.Homotopic.subpath_trans_subpath γ s.t₃ s.t₄ 1)).trans
        (Path.Homotopic.subpath_trans_subpath γ s.t₂ s.t₃ 1))).trans
      (Path.Homotopic.subpath_trans_subpath γ s.t₁ s.t₂ 1))
  have hcompare := untwist_inward_outward h (γ.subpath 0 s.t₁) (γ.subpath s.t₁ s.t₂)
    (γ.subpath s.t₂ s.t₃) (γ.subpath s.t₃ s.t₄) (γ.subpath s.t₄ 1)
    (fun t => Or.inr (s.outside_first t)) s.inward (fun t => Or.inl (s.inside t)) s.outward
    (fun t => Or.inr (s.outside_last t)) s.first_eq s.second_eq s.third_eq s.fourth_eq h₀ h₁
  have homotopy := (((hsplit.trans hsub).symm.map (slicePlanarAuto h).toContinuousMap).pathCast
    h₀.symm h₁.symm).trans hcompare
  have based := homotopy.pathCast γ.source.symm γ.target.symm
  rwa [Path.subpath_zero_one] at based

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
