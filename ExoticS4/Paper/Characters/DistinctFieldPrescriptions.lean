module

public import ExoticS4.Paper.Characters.FixedEdgeTrace
public import ExoticS4.Paper.Characters.MarkingTestFields

/-! # One word on the cycle pants face at distinct test fields

X 1552–1577, 1591–1594. Give the pants face vertex labels `1, μ, w`, with `μ`
the regular split cycle word. The two edges meeting the free vertex have
words `w⁻¹` and `μ * w⁻¹`.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Matrix

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-- For the cycle face `(1, μ, w)`, prescribe both free-edge traces at once
at each test field, by one choice of `w` (X 1567–1577, 1591–1594).
The anchor is given in its test eigenbasis. With that lift of `μ` fixed,
the center allows a simultaneous sign on the two traces at each point.
The sign may vary between points. -/
theorem exists_word_on_cycleFace_distinct_tests {Γ ι : Type*} [Group Γ] [Finite ι]
    (F : ι → Type*) [∀ i, Field (F i)] [∀ i, NeZero (2 : F i)]
    (hsize : ∀ i, 4 ≤ Nat.card (F i))
    (hcard : Function.Injective fun i ↦ Nat.card (F i))
    (ρ : ∀ i, Γ →* SL₂ (F i))
    (hρ : ∀ i, Function.Surjective ((projectiveQuotient (F i)).comp (ρ i)))
    (μ : Γ) (z : ∀ i, F i) (hz : ∀ i, z i ≠ 0) (hreg : ∀ i, z i ^ 2 ≠ 1)
    (hμ : ∀ i, (ρ i μ).val = !![z i, 0; 0, (z i)⁻¹])
    (s t : ∀ i, F i) :
    ∃ w : Γ, ∀ i,
      (SL2.tr (ρ i w⁻¹) = s i ∧ SL2.tr (ρ i (μ * w⁻¹)) = t i) ∨
      (SL2.tr (ρ i w⁻¹) = -s i ∧ SL2.tr (ρ i (μ * w⁻¹)) = -t i) :=
  have localTest (i : ι) := exists_SL2_trace_pair (hz i) (hreg i) (s i) (t i)
  let M (i : ι) := (localTest i).choose
  let ⟨v, hv⟩ := surjective_projective_prescriptions_of_distinct_test_fields F hsize hcard
    (fun i ↦ (projectiveQuotient (F i)).comp (ρ i)) hρ
    (fun i ↦ projectiveQuotient (F i) (M i))
  ⟨v⁻¹, fun i ↦
    have hlift := eq_or_eq_neg_of_projective_eq (congrFun hv i)
    have hs : SL2.tr (M i) = s i := (localTest i).choose_spec.1
    have ht : ((ρ i μ).val * (M i).val).trace = t i :=
      (hμ i).symm ▸ (localTest i).choose_spec.2.1
    hlift.elim
      (fun he ↦ Or.inl (by
        simpa only [inv_inv, map_mul, he, SL2.tr, Matrix.SpecialLinearGroup.coe_mul]
          using (And.intro hs ht)))
      (fun he ↦ Or.inr (by
        simpa only [inv_inv, map_mul, he, mul_neg, SL2.tr, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
          using (And.intro (congrArg Neg.neg hs) (congrArg Neg.neg ht))))⟩

end ExoticS4.Characters.Marking
