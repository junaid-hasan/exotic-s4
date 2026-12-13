/-
Truncated free algebra `TruncFree N α`, universal BCH polynomial `universalBCH N`, general Dynkin
BCH formula, and Lie-subalgebra closure `bch_mem_lieSubalgebra` for arbitrary nilpotency index.
-/
module

public import ExoticS4.Lib.Algebra.DynkinFriedrichs

/-!
# Universal BCH Polynomial and General Lie-Subalgebra Closure

Continuing `ExoticS4.Lib.Algebra.DynkinFriedrichs`: constructs `TruncFree N α`, `universalBCH N`,
proves `bch_eq_dynkin_sum`, `bchComm_eq_dynkin_sum`, and `bch_mem_lieSubalgebra`.
-/

@[expose] public noncomputable section

namespace ExoticS4.NilpotentBCHMalcev

open Finset
open scoped Nat commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

section FreeAlgebraHopfDynkin

open TensorProduct

variable {α : Type*}

/-! #### Truncated free algebra, universal BCH polynomial, and general Lie-subalgebra closure -/

/-- The `N`-truncated free associative `ℚ`-algebra `FreeAlgebra ℚ α ⧸ degGeIdeal N α`. -/
abbrev TruncFree (N : ℕ) (α : Type*) : Type _ :=
  (degGeIdeal N α).ringCon.Quotient

/-- Canonical quotient map `FreeAlgebra ℚ α →ₐ[ℚ] TruncFree N α`. -/
def truncMk (N : ℕ) (α : Type*) : FreeAlgebra ℚ α →ₐ[ℚ] TruncFree N α :=
  RingCon.mkₐ ℚ (degGeIdeal N α).ringCon

/-- Canonical linear section `TruncFree N α →ₗ[ℚ] FreeAlgebra ℚ α` landing in degree `< N`. -/
def truncSec (N : ℕ) (α : Type*) : TruncFree N α →ₗ[ℚ] FreeAlgebra ℚ α where
  toFun := Quotient.lift (projLt N) fun p q h => by
    have hsub : p - q ∈ degGeIdeal N α := (TwoSidedIdeal.rel_iff _ _ _).mp h
    rw [mem_degGeIdeal, map_sub, sub_eq_zero] at hsub
    exact hsub
  map_add' x y := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    obtain ⟨q, rfl⟩ := Quotient.exists_rep y
    exact map_add (projLt N) p q
  map_smul' c x := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    exact map_smul (projLt N) c p

@[simp]
theorem truncSec_truncMk (N : ℕ) (p : FreeAlgebra ℚ α) :
    truncSec N α (truncMk N α p) = projLt N p := rfl

@[simp]
theorem truncMk_truncSec (N : ℕ) (x : TruncFree N α) :
    truncMk N α (truncSec N α x) = x := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  change truncMk N α (projLt N p) = truncMk N α p
  have hsub : projLt N p - p ∈ degGeIdeal N α := by
    rw [mem_degGeIdeal, map_sub, projLt_idem, sub_self]
  exact (RingCon.eq (degGeIdeal N α).ringCon).mpr ((TwoSidedIdeal.rel_iff _ _ _).mpr hsub)

@[simp]
theorem projLt_truncSec (N : ℕ) (x : TruncFree N α) :
    projLt N (truncSec N α x) = truncSec N α x := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  exact projLt_idem N p

/-- The augmentation ideal of `TruncFree N α`. -/
def truncAugIdeal (N : ℕ) (α : Type*) : TwoSidedIdeal (TruncFree N α) :=
  (augIdeal α).map (truncMk N α)

theorem idealPow_truncAugIdeal_eq_bot (N : ℕ) (α : Type*) :
    idealPow (truncAugIdeal N α) N = ⊥ := by
  rw [eq_bot_iff, idealPow_eq_span_listProd (truncAugIdeal N α) N, TwoSidedIdeal.span_le]
  rintro z ⟨l, hl, hmem, rfl⟩
  rw [SetLike.mem_coe, mem_bot_twoSidedIdeal]
  have hsurj : ∀ y ∈ truncAugIdeal N α, ∃ p ∈ augIdeal α, truncMk N α p = y := by
    intro y hy
    induction hy using TwoSidedIdeal.span_induction with
    | mem w hw => rcases hw with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    | zero => exact ⟨0, TwoSidedIdeal.zero_mem _, map_zero _⟩
    | add u v _ _ hu hv =>
      rcases hu with ⟨p, hp, rfl⟩
      rcases hv with ⟨q, hq, rfl⟩
      exact ⟨p + q, TwoSidedIdeal.add_mem _ hp hq, map_add _ p q⟩
    | neg u _ hu =>
      rcases hu with ⟨p, hp, rfl⟩
      exact ⟨-p, TwoSidedIdeal.neg_mem _ hp, map_neg _ p⟩
    | left_absorb r u _ hu =>
      rcases hu with ⟨p, hp, rfl⟩
      obtain ⟨r₀, rfl⟩ := Quotient.exists_rep r
      exact ⟨r₀ * p, TwoSidedIdeal.mul_mem_left _ r₀ p hp, map_mul _ r₀ p⟩
    | right_absorb r u _ hu =>
      rcases hu with ⟨p, hp, rfl⟩
      obtain ⟨r₀, rfl⟩ := Quotient.exists_rep r
      exact ⟨p * r₀, TwoSidedIdeal.mul_mem_right _ p r₀ hp, map_mul _ p r₀⟩
  have hlift : ∀ (l : List (TruncFree N α)), (∀ y ∈ l, y ∈ truncAugIdeal N α) →
      ∃ l₀ : List (FreeAlgebra ℚ α), l₀.length = l.length ∧
        (∀ p ∈ l₀, p ∈ augIdeal α) ∧ l₀.map (truncMk N α) = l := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl, fun _ h => by simp at h, rfl⟩
    | cons y l ih =>
      intro h
      obtain ⟨p, hp, rfl⟩ := hsurj y (h y List.mem_cons_self)
      obtain ⟨l₀, hlen, hmem₀, hmap⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
      refine ⟨p :: l₀, by simp [hlen], ?_, by simp [hmap]⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hp
      · exact hmem₀ q hq'
  obtain ⟨l₀, hlen, hmem₀, rfl⟩ := hlift l hmem
  rw [← map_list_prod (truncMk N α)]
  have hprod : l₀.prod ∈ degGeIdeal N α := by
    apply idealPow_augIdeal_le_degGeIdeal N α
    rw [← hl, ← hlen]
    exact listProd_mem_idealPow hmem₀
  exact (RingCon.eq (degGeIdeal N α).ringCon).mpr hprod

theorem isNilpotentIdeal_truncAugIdeal (N : ℕ) (α : Type*) :
    IsNilpotentIdeal (truncAugIdeal N α) :=
  ⟨N, idealPow_truncAugIdeal_eq_bot N α⟩

theorem truncMk_ι_mem_truncAugIdeal (N : ℕ) (a : α) :
    truncMk N α (FreeAlgebra.ι ℚ a) ∈ truncAugIdeal N α :=
  TwoSidedIdeal.subset_span ⟨FreeAlgebra.ι ℚ a,
    mem_augIdeal_iff_counit_eq_zero.mpr (counitAlgHom_ι a), rfl⟩

/-- Total-degree truncation `totalProjLt N` on `FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α`,
retaining pure tensors `wordMonomial u ⊗ₜ wordMonomial v` with `wordLen u + wordLen v < N`. -/
def totalProjLt (N : ℕ) :
    FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α →ₗ[ℚ] FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α :=
  ∑ k ∈ range N, TensorProduct.map (homogPart k) (projLt (N - k))

theorem totalProjLt_tmul_wordMonomial (N : ℕ) (u v : FreeMonoid α) :
    totalProjLt N (wordMonomial u ⊗ₜ[ℚ] wordMonomial v) =
      if wordLen u + wordLen v < N then wordMonomial u ⊗ₜ[ℚ] wordMonomial v else 0 := by
  unfold totalProjLt
  rw [LinearMap.sum_apply]
  by_cases huv : wordLen u + wordLen v < N
  · simp only [huv, ↓reduceIte]
    rw [sum_eq_single (wordLen u)]
    · simp only [TensorProduct.map_tmul, homogPart_wordMonomial, ↓reduceIte,
        projLt_wordMonomial, show wordLen v < N - wordLen u by omega]
    · intro k _ hk
      simp [TensorProduct.map_tmul, homogPart_wordMonomial, Ne.symm hk]
    · intro hmem
      exact absurd (mem_range.mpr (by omega)) hmem
  · simp only [huv, ↓reduceIte]
    refine sum_eq_zero fun k hk => ?_
    simp only [TensorProduct.map_tmul, homogPart_wordMonomial, projLt_wordMonomial]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp

theorem totalProjLt_tmul_one (N : ℕ) (p : FreeAlgebra ℚ α) :
    totalProjLt N (p ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ α)) = projLt N p ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ α) := by
  conv_lhs => rw [eq_sum_wordMonomial p]
  conv_rhs => rw [eq_sum_wordMonomial p]
  rw [sum_tmul, map_sum, map_sum, sum_tmul]
  refine sum_congr rfl fun u _ => ?_
  rw [← TensorProduct.smul_tmul', map_smul, ← wordMonomial_one, totalProjLt_tmul_wordMonomial,
    wordLen_one, add_zero, map_smul, projLt_wordMonomial]
  split_ifs <;> simp [TensorProduct.smul_tmul']

theorem totalProjLt_one_tmul (N : ℕ) (p : FreeAlgebra ℚ α) :
    totalProjLt N ((1 : FreeAlgebra ℚ α) ⊗ₜ[ℚ] p) = (1 : FreeAlgebra ℚ α) ⊗ₜ[ℚ] projLt N p := by
  conv_lhs => rw [eq_sum_wordMonomial p]
  conv_rhs => rw [eq_sum_wordMonomial p]
  rw [tmul_sum, map_sum, map_sum, tmul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [TensorProduct.tmul_smul, map_smul, ← wordMonomial_one, totalProjLt_tmul_wordMonomial,
    wordLen_one, zero_add, map_smul, projLt_wordMonomial]
  split_ifs <;> simp [TensorProduct.tmul_smul]

theorem totalProjLt_idem (N : ℕ) (t : FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α) :
    totalProjLt N (totalProjLt N t) = totalProjLt N t := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | tmul p q =>
    rw [eq_sum_wordMonomial p, eq_sum_wordMonomial q]
    simp only [sum_tmul, tmul_sum, map_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
      map_smul, map_smul, totalProjLt_tmul_wordMonomial]
    split_ifs with h
    · rw [totalProjLt_tmul_wordMonomial]
      simp [h]
    · simp

theorem totalProjLt_mul_eq_zero_of_right {N : ℕ}
    {r t : FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α} (ht : totalProjLt N t = 0) :
    totalProjLt N (r * t) = 0 := by
  induction r using TensorProduct.inductionOn with
  | add r₁ r₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
  | tmul p q =>
    rw [eq_sum_wordMonomial p, eq_sum_wordMonomial q]
    simp only [sum_tmul, tmul_sum, sum_mul, map_sum]
    refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_mul_assoc, smul_mul_assoc,
      map_smul, map_smul]
    suffices totalProjLt N ((wordMonomial v ⊗ₜ[ℚ] wordMonomial u) * t) = 0 by
      rw [this, smul_zero, smul_zero]
    have hfactor : ∀ s : FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α,
        totalProjLt N ((wordMonomial v ⊗ₜ[ℚ] wordMonomial u) * s) =
          totalProjLt N ((wordMonomial v ⊗ₜ[ℚ] wordMonomial u) * totalProjLt N s) := by
      intro s
      induction s using TensorProduct.inductionOn with
      | add s₁ s₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, map_add, h₁, h₂]
      | tmul p' q' =>
        rw [eq_sum_wordMonomial p', eq_sum_wordMonomial q']
        simp only [sum_tmul, tmul_sum, mul_sum, map_sum]
        refine sum_congr rfl fun u' _ => sum_congr rfl fun v' _ => ?_
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul_comm, mul_smul_comm,
          map_smul, map_smul, map_smul, map_smul, totalProjLt_tmul_wordMonomial]
        split_ifs with h'
        · rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul]
        · have hge : ¬ wordLen v + wordLen v' + (wordLen u + wordLen u') < N := by omega
          rw [Algebra.TensorProduct.tmul_mul_tmul, ← wordMonomial_mul, ← wordMonomial_mul,
            totalProjLt_tmul_wordMonomial, wordLen_mul, wordLen_mul]
          simp [hge]
    rw [hfactor t, ht, mul_zero, map_zero]

theorem totalProjLt_mul_eq_zero_of_left {N : ℕ}
    {t r : FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α} (ht : totalProjLt N t = 0) :
    totalProjLt N (t * r) = 0 := by
  induction r using TensorProduct.inductionOn with
  | add r₁ r₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, add_zero]
  | tmul p q =>
    rw [eq_sum_wordMonomial p, eq_sum_wordMonomial q]
    simp only [sum_tmul, tmul_sum, mul_sum, map_sum]
    refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul_comm, mul_smul_comm,
      map_smul, map_smul]
    suffices totalProjLt N (t * (wordMonomial v ⊗ₜ[ℚ] wordMonomial u)) = 0 by
      rw [this, smul_zero, smul_zero]
    have hfactor : ∀ s : FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α,
        totalProjLt N (s * (wordMonomial v ⊗ₜ[ℚ] wordMonomial u)) =
          totalProjLt N (totalProjLt N s * (wordMonomial v ⊗ₜ[ℚ] wordMonomial u)) := by
      intro s
      induction s using TensorProduct.inductionOn with
      | add s₁ s₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, map_add, h₁, h₂]
      | tmul p' q' =>
        rw [eq_sum_wordMonomial p', eq_sum_wordMonomial q']
        simp only [sum_tmul, tmul_sum, sum_mul, map_sum]
        refine sum_congr rfl fun u' _ => sum_congr rfl fun v' _ => ?_
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_mul_assoc, smul_mul_assoc,
          map_smul, map_smul, map_smul, map_smul, totalProjLt_tmul_wordMonomial]
        split_ifs with h'
        · rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul]
        · have hge : ¬ wordLen v' + wordLen v + (wordLen u' + wordLen u) < N := by omega
          rw [Algebra.TensorProduct.tmul_mul_tmul, ← wordMonomial_mul, ← wordMonomial_mul,
            totalProjLt_tmul_wordMonomial, wordLen_mul, wordLen_mul]
          simp [hge]
    rw [hfactor t, ht, zero_mul, map_zero]

/-- Two-sided ideal of `FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α` of tensors of total degree `≥ N`. -/
def totalDegGeIdeal (N : ℕ) (α : Type*) :
    TwoSidedIdeal (FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α) :=
  TwoSidedIdeal.mk'
    {t | totalProjLt N t = 0}
    (map_zero _)
    (fun ha hb => by change totalProjLt N (_ + _) = 0; rw [map_add, ha, hb, add_zero])
    (fun ha => by change totalProjLt N (-_) = 0; rw [map_neg, ha, neg_zero])
    (fun {_ _} ht => totalProjLt_mul_eq_zero_of_right ht)
    (fun {_ _} ht => totalProjLt_mul_eq_zero_of_left ht)

@[simp]
theorem mem_totalDegGeIdeal {N : ℕ} {t : FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α} :
    t ∈ totalDegGeIdeal N α ↔ totalProjLt N t = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ t

/-- Coproduct commutes with total-degree truncation:
`totalProjLt N (comulAlgHom p) = comulAlgHom (projLt N p)`. -/
theorem totalProjLt_comul (N : ℕ) (p : FreeAlgebra ℚ α) :
    totalProjLt N (comulAlgHom p) = comulAlgHom (projLt N p) := by
  have hword : ∀ w : FreeMonoid α, ∀ M : ℕ,
      totalProjLt M (comulAlgHom (wordMonomial w)) = comulAlgHom (projLt M (wordMonomial w)) := by
    intro w
    rw [← FreeMonoid.ofList_toList w]
    suffices ∀ l : List α, ∀ M : ℕ,
        totalProjLt M (comulAlgHom (wordMonomial (FreeMonoid.ofList l))) =
          comulAlgHom (projLt M (wordMonomial (FreeMonoid.ofList l))) by
      intro M
      exact this (FreeMonoid.toList w) M
    intro l
    induction l with
    | nil =>
      intro M
      change totalProjLt M (comulAlgHom (wordMonomial 1)) =
        comulAlgHom (projLt M (wordMonomial 1))
      rw [projLt_wordMonomial, wordLen_one, wordMonomial_one, map_one,
        Algebra.TensorProduct.one_def, ← wordMonomial_one, totalProjLt_tmul_wordMonomial,
        wordLen_one, add_zero]
      split_ifs <;> simp [Algebra.TensorProduct.one_def]
    | cons a rest ih =>
      intro M
      have hcons : wordMonomial (FreeMonoid.ofList (a :: rest)) =
          FreeAlgebra.ι ℚ a * wordMonomial (FreeMonoid.ofList rest) := by
        rw [wordMonomial_list_prod, wordMonomial_list_prod]
        simp
      rw [projLt_wordMonomial]
      have hlen_eq : wordLen (FreeMonoid.ofList (a :: rest)) = rest.length + 1 := by
        simp [wordLen]
      rw [hlen_eq, hcons, map_mul, comulAlgHom_ι]
      have hshift : ∀ t : FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α, ∀ k : ℕ,
          (∀ K : ℕ, totalProjLt K t = if k < K then t else 0) →
          totalProjLt M ((FreeAlgebra.ι ℚ a ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ a) * t) =
            if k + 1 < M then
              (FreeAlgebra.ι ℚ a ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ a) * t else 0 := by
        intro t k ht
        have hstep : ∀ s : FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α,
            totalProjLt M ((FreeAlgebra.ι ℚ a ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ a) * s) =
              (FreeAlgebra.ι ℚ a ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ a) * totalProjLt (M - 1) s := by
          intro s
          induction s using TensorProduct.inductionOn with
          | add s₁ s₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
          | tmul p' q' =>
            rw [eq_sum_wordMonomial p', eq_sum_wordMonomial q']
            simp only [sum_tmul, tmul_sum, mul_sum, map_sum]
            refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
            rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul_comm, mul_smul_comm,
              map_smul, map_smul, map_smul, map_smul, totalProjLt_tmul_wordMonomial]
            rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              one_mul, one_mul, map_add, ← wordMonomial_of a, ← wordMonomial_mul,
              ← wordMonomial_mul, totalProjLt_tmul_wordMonomial, totalProjLt_tmul_wordMonomial,
              wordLen_mul, wordLen_mul, wordLen_of]
            by_cases hlt : wordLen v + wordLen u < M - 1
            · have h1 : 1 + wordLen v + wordLen u < M := by omega
              have h2 : wordLen v + (1 + wordLen u) < M := by omega
              simp only [h1, h2, hlt, ↓reduceIte, mul_smul_comm,
                add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← wordMonomial_mul]
            · have h1 : ¬ (1 + wordLen v + wordLen u < M) := by omega
              have h2 : ¬ (wordLen v + (1 + wordLen u) < M) := by omega
              simp only [h1, h2, hlt, ↓reduceIte, add_zero, smul_zero, mul_zero]
        rw [hstep t, ht (M - 1)]
        by_cases hM : k + 1 < M
        · have hM' : k < M - 1 := by omega
          simp [hM, hM']
        · have hM' : ¬ k < M - 1 := by omega
          simp [hM, hM']
      have ht_rest : ∀ K : ℕ,
          totalProjLt K (comulAlgHom (wordMonomial (FreeMonoid.ofList rest))) =
            if rest.length < K then comulAlgHom (wordMonomial (FreeMonoid.ofList rest)) else 0 := by
        intro K
        rw [ih K, projLt_wordMonomial]
        have hlen_rest : wordLen (FreeMonoid.ofList rest) = rest.length := by simp [wordLen]
        rw [hlen_rest]
        split_ifs <;> simp
      rw [hshift _ rest.length ht_rest]
      split_ifs with hlt
      · rw [map_mul, comulAlgHom_ι]
      · simp
  conv_lhs => rw [eq_sum_wordMonomial p]
  conv_rhs => rw [eq_sum_wordMonomial p]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [map_smul, map_smul, map_smul, map_smul, hword w N]

/-- Total-degree truncated tensor square
`(FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α) ⧸ totalDegGeIdeal N α`. -/
abbrev TruncFreeTensor (N : ℕ) (α : Type*) : Type _ :=
  (totalDegGeIdeal N α).ringCon.Quotient

/-- Quotient map into `TruncFreeTensor N α`. -/
def truncTensorMk (N : ℕ) (α : Type*) :
    FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α →ₐ[ℚ] TruncFreeTensor N α :=
  RingCon.mkₐ ℚ (totalDegGeIdeal N α).ringCon

/-- Canonical linear section `TruncFreeTensor N α →ₗ[ℚ] FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α`. -/
def truncTensorSec (N : ℕ) (α : Type*) :
    TruncFreeTensor N α →ₗ[ℚ] FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α where
  toFun := Quotient.lift (totalProjLt N) fun t₁ t₂ h => by
    have hsub : t₁ - t₂ ∈ totalDegGeIdeal N α := (TwoSidedIdeal.rel_iff _ _ _).mp h
    rw [mem_totalDegGeIdeal, map_sub, sub_eq_zero] at hsub
    exact hsub
  map_add' x y := by
    obtain ⟨t₁, rfl⟩ := Quotient.exists_rep x
    obtain ⟨t₂, rfl⟩ := Quotient.exists_rep y
    exact map_add (totalProjLt N) t₁ t₂
  map_smul' c x := by
    obtain ⟨t₁, rfl⟩ := Quotient.exists_rep x
    exact map_smul (totalProjLt N) c t₁

@[simp]
theorem truncTensorSec_truncTensorMk (N : ℕ) (t : FreeAlgebra ℚ α ⊗[ℚ] FreeAlgebra ℚ α) :
    truncTensorSec N α (truncTensorMk N α t) = totalProjLt N t := rfl

/-- Left embedding `TruncFree N α →ₐ[ℚ] TruncFreeTensor N α` sending `p ↦ p ⊗ₜ 1`. -/
def truncTensorInl (N : ℕ) (α : Type*) : TruncFree N α →ₐ[ℚ] TruncFreeTensor N α :=
  RingCon.liftₐ (degGeIdeal N α).ringCon
    ((truncTensorMk N α).comp Algebra.TensorProduct.includeLeft)
    (fun {p q} h => by
      have hsub : p - q ∈ degGeIdeal N α := (TwoSidedIdeal.rel_iff _ _ _).mp h
      have hmem : (p - q) ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ α) ∈ totalDegGeIdeal N α := by
        rw [mem_totalDegGeIdeal, totalProjLt_tmul_one, mem_degGeIdeal.mp hsub, zero_tmul]
      rw [sub_tmul] at hmem
      exact (RingCon.eq (totalDegGeIdeal N α).ringCon).mpr ((TwoSidedIdeal.rel_iff _ _ _).mpr hmem))

/-- Right embedding `TruncFree N α →ₐ[ℚ] TruncFreeTensor N α` sending `p ↦ 1 ⊗ₜ p`. -/
def truncTensorInr (N : ℕ) (α : Type*) : TruncFree N α →ₐ[ℚ] TruncFreeTensor N α :=
  RingCon.liftₐ (degGeIdeal N α).ringCon
    ((truncTensorMk N α).comp Algebra.TensorProduct.includeRight)
    (fun {p q} h => by
      have hsub : p - q ∈ degGeIdeal N α := (TwoSidedIdeal.rel_iff _ _ _).mp h
      have hmem : (1 : FreeAlgebra ℚ α) ⊗ₜ[ℚ] (p - q) ∈ totalDegGeIdeal N α := by
        rw [mem_totalDegGeIdeal, totalProjLt_one_tmul, mem_degGeIdeal.mp hsub, tmul_zero]
      rw [tmul_sub] at hmem
      exact (RingCon.eq (totalDegGeIdeal N α).ringCon).mpr ((TwoSidedIdeal.rel_iff _ _ _).mpr hmem))

/-- Induced total-degree coproduct `TruncFree N α →ₐ[ℚ] TruncFreeTensor N α`. -/
def truncComul (N : ℕ) (α : Type*) : TruncFree N α →ₐ[ℚ] TruncFreeTensor N α :=
  RingCon.liftₐ (degGeIdeal N α).ringCon
    ((truncTensorMk N α).comp comulAlgHom)
    (fun {p q} h => by
      have hsub : p - q ∈ degGeIdeal N α := (TwoSidedIdeal.rel_iff _ _ _).mp h
      have hmem : comulAlgHom (p - q) ∈ totalDegGeIdeal N α := by
        rw [mem_totalDegGeIdeal, totalProjLt_comul, mem_degGeIdeal.mp hsub, map_zero]
      rw [map_sub] at hmem
      exact (RingCon.eq (totalDegGeIdeal N α).ringCon).mpr ((TwoSidedIdeal.rel_iff _ _ _).mpr hmem))

@[simp]
theorem truncTensorInl_mk (N : ℕ) (p : FreeAlgebra ℚ α) :
    truncTensorInl N α (truncMk N α p) = truncTensorMk N α (p ⊗ₜ[ℚ] 1) := rfl

@[simp]
theorem truncTensorInr_mk (N : ℕ) (p : FreeAlgebra ℚ α) :
    truncTensorInr N α (truncMk N α p) = truncTensorMk N α (1 ⊗ₜ[ℚ] p) := rfl

@[simp]
theorem truncComul_mk (N : ℕ) (p : FreeAlgebra ℚ α) :
    truncComul N α (truncMk N α p) = truncTensorMk N α (comulAlgHom p) := rfl

theorem commute_truncTensorInl_truncTensorInr (N : ℕ) (x y : TruncFree N α) :
    Commute (truncTensorInl N α x) (truncTensorInr N α y) := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  obtain ⟨q, rfl⟩ := Quotient.exists_rep y
  change truncTensorMk N α (p ⊗ₜ[ℚ] 1) * truncTensorMk N α (1 ⊗ₜ[ℚ] q) =
    truncTensorMk N α (1 ⊗ₜ[ℚ] q) * truncTensorMk N α (p ⊗ₜ[ℚ] 1)
  rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]

/-- The universal degree-`< N` Baker–Campbell–Hausdorff polynomial in `FreeAlgebra ℚ (Fin 2)`. -/
def universalBCH (N : ℕ) : FreeAlgebra ℚ (Fin 2) :=
  truncSec N (Fin 2)
    (bch (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0)) (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)))

/-- The universal degree-`< N` BCH commutator polynomial in `FreeAlgebra ℚ (Fin 2)`. -/
def universalBCHComm (N : ℕ) : FreeAlgebra ℚ (Fin 2) :=
  truncSec N (Fin 2)
    (bchComm (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0)) (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)))

theorem projLt_universalBCH (N : ℕ) : projLt N (universalBCH N) = universalBCH N :=
  projLt_truncSec N _

theorem projLt_universalBCHComm (N : ℕ) : projLt N (universalBCHComm N) = universalBCHComm N :=
  projLt_truncSec N _

/-- Helper: if `z ∈ truncAugIdeal N α` satisfies `truncComul N α z = inl z + inr z`, then its
canonical section `truncSec N α z` is primitive in `FreeAlgebra ℚ α`. -/
private theorem isPrimitive_truncSec_of_truncComul {N : ℕ} {z : TruncFree N α}
    (hz : truncComul N α z = truncTensorInl N α z + truncTensorInr N α z) :
    IsPrimitive (truncSec N α z) := by
  unfold IsPrimitive
  have hsec := congr_arg (truncTensorSec N α) hz
  have hL : truncTensorSec N α (truncComul N α z) = comulAlgHom (truncSec N α z) := by
    conv_lhs => rw [← truncMk_truncSec N z]
    rw [truncComul_mk, truncTensorSec_truncTensorMk, totalProjLt_comul, projLt_truncSec]
  have hR : truncTensorSec N α (truncTensorInl N α z + truncTensorInr N α z) =
      truncSec N α z ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ α) +
        (1 : FreeAlgebra ℚ α) ⊗ₜ[ℚ] truncSec N α z := by
    rw [map_add]
    conv_lhs => rw [← truncMk_truncSec N z]
    rw [truncTensorInl_mk, truncTensorInr_mk, truncTensorSec_truncTensorMk,
      truncTensorSec_truncTensorMk, totalProjLt_tmul_one, totalProjLt_one_tmul, projLt_truncSec]
  rw [hL, hR] at hsec
  exact hsec

/-- Helper: if `z₁, z₂ ∈ truncAugIdeal N α` are primitive for `truncComul`, then so is `bch z₁ z₂`.
-/
private theorem truncComul_bch_of_primitive {N : ℕ} {z₁ z₂ : TruncFree N α}
    (hz₁ : z₁ ∈ truncAugIdeal N α) (hz₂ : z₂ ∈ truncAugIdeal N α)
    (hp₁ : truncComul N α z₁ = truncTensorInl N α z₁ + truncTensorInr N α z₁)
    (hp₂ : truncComul N α z₂ = truncTensorInl N α z₂ + truncTensorInr N α z₂) :
    truncComul N α (bch z₁ z₂) =
      truncTensorInl N α (bch z₁ z₂) + truncTensorInr N α (bch z₁ z₂) := by
  have hI := isNilpotentIdeal_truncAugIdeal N α
  have hz₁_nil := isNilpotent_of_mem hI hz₁
  have hz₂_nil := isNilpotent_of_mem hI hz₂
  have hbch_mem : bch z₁ z₂ ∈ truncAugIdeal N α := bch_mem hI hz₁ hz₂
  have hbch_nil := isNilpotent_of_mem hI hbch_mem
  have hL_nil : IsNilpotent (truncTensorInl N α (bch z₁ z₂)) := hbch_nil.map _
  have hR_nil : IsNilpotent (truncTensorInr N α (bch z₁ z₂)) := hbch_nil.map _
  have hLR_comm : Commute (truncTensorInl N α (bch z₁ z₂)) (truncTensorInr N α (bch z₁ z₂)) :=
    commute_truncTensorInl_truncTensorInr N _ _
  refine nilExp_injective_on_nilpotent (hbch_nil.map _)
    (hLR_comm.isNilpotent_add hL_nil hR_nil) ?_
  rw [← map_nilExp (truncComul N α) hbch_nil, nilExp_bch hI hz₁ hz₂, map_mul,
    map_nilExp (truncComul N α) hz₁_nil, map_nilExp (truncComul N α) hz₂_nil, hp₁, hp₂,
    nilExp_add_of_commute (commute_truncTensorInl_truncTensorInr N z₁ z₁)
      (hz₁_nil.map _) (hz₁_nil.map _),
    nilExp_add_of_commute (commute_truncTensorInl_truncTensorInr N z₂ z₂)
      (hz₂_nil.map _) (hz₂_nil.map _),
    nilExp_add_of_commute hLR_comm hL_nil hR_nil,
    ← map_nilExp (truncTensorInl N α) hz₁_nil, ← map_nilExp (truncTensorInr N α) hz₁_nil,
    ← map_nilExp (truncTensorInl N α) hz₂_nil, ← map_nilExp (truncTensorInr N α) hz₂_nil,
    ← map_nilExp (truncTensorInl N α) hbch_nil, ← map_nilExp (truncTensorInr N α) hbch_nil,
    nilExp_bch hI hz₁ hz₂, map_mul, map_mul]
  have hc : Commute (truncTensorInr N α (nilExp z₁)) (truncTensorInl N α (nilExp z₂)) :=
    (commute_truncTensorInl_truncTensorInr N (nilExp z₂) (nilExp z₁)).symm
  calc truncTensorInl N α (nilExp z₁) * truncTensorInr N α (nilExp z₁) *
        (truncTensorInl N α (nilExp z₂) * truncTensorInr N α (nilExp z₂))
      = truncTensorInl N α (nilExp z₁) *
          (truncTensorInr N α (nilExp z₁) * truncTensorInl N α (nilExp z₂)) *
          truncTensorInr N α (nilExp z₂) := by simp only [mul_assoc]
    _ = truncTensorInl N α (nilExp z₁) *
          (truncTensorInl N α (nilExp z₂) * truncTensorInr N α (nilExp z₁)) *
          truncTensorInr N α (nilExp z₂) := by rw [hc.eq]
    _ = truncTensorInl N α (nilExp z₁) * truncTensorInl N α (nilExp z₂) *
          (truncTensorInr N α (nilExp z₁) * truncTensorInr N α (nilExp z₂)) := by
        simp only [mul_assoc]

/-- The universal BCH polynomial `universalBCH N` is primitive in `FreeAlgebra ℚ (Fin 2)`. -/
theorem isPrimitive_universalBCH (N : ℕ) : IsPrimitive (universalBCH N) := by
  refine isPrimitive_truncSec_of_truncComul ?_
  refine truncComul_bch_of_primitive
    (truncMk_ι_mem_truncAugIdeal N (0 : Fin 2))
    (truncMk_ι_mem_truncAugIdeal N (1 : Fin 2)) ?_ ?_
  · rw [truncComul_mk, comulAlgHom_ι, map_add, ← truncTensorInl_mk, ← truncTensorInr_mk]
  · rw [truncComul_mk, comulAlgHom_ι, map_add, ← truncTensorInl_mk, ← truncTensorInr_mk]

/-- The universal BCH commutator `universalBCHComm N` is primitive in `FreeAlgebra ℚ (Fin 2)`. -/
theorem isPrimitive_universalBCHComm (N : ℕ) : IsPrimitive (universalBCHComm N) := by
  refine isPrimitive_truncSec_of_truncComul ?_
  set x₀ := truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0)
  set y₀ := truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)
  have hx₀ : x₀ ∈ truncAugIdeal N (Fin 2) := truncMk_ι_mem_truncAugIdeal N 0
  have hy₀ : y₀ ∈ truncAugIdeal N (Fin 2) := truncMk_ι_mem_truncAugIdeal N 1
  have hI := isNilpotentIdeal_truncAugIdeal N (Fin 2)
  have hpx : truncComul N (Fin 2) x₀ =
      truncTensorInl N (Fin 2) x₀ + truncTensorInr N (Fin 2) x₀ := by
    rw [truncComul_mk, comulAlgHom_ι, map_add, ← truncTensorInl_mk, ← truncTensorInr_mk]
  have hpy : truncComul N (Fin 2) y₀ =
      truncTensorInl N (Fin 2) y₀ + truncTensorInr N (Fin 2) y₀ := by
    rw [truncComul_mk, comulAlgHom_ι, map_add, ← truncTensorInl_mk, ← truncTensorInr_mk]
  have hpnx : truncComul N (Fin 2) (-x₀) =
      truncTensorInl N (Fin 2) (-x₀) + truncTensorInr N (Fin 2) (-x₀) := by
    rw [map_neg, map_neg, map_neg, hpx, neg_add]
  have hpny : truncComul N (Fin 2) (-y₀) =
      truncTensorInl N (Fin 2) (-y₀) + truncTensorInr N (Fin 2) (-y₀) := by
    rw [map_neg, map_neg, map_neg, hpy, neg_add]
  exact truncComul_bch_of_primitive (bch_mem hI hx₀ hy₀)
    (bch_mem hI ((truncAugIdeal N (Fin 2)).neg_mem hx₀) ((truncAugIdeal N (Fin 2)).neg_mem hy₀))
    (truncComul_bch_of_primitive hx₀ hy₀ hpx hpy)
    (truncComul_bch_of_primitive ((truncAugIdeal N (Fin 2)).neg_mem hx₀)
      ((truncAugIdeal N (Fin 2)).neg_mem hy₀) hpnx hpny)

/-- The universal BCH polynomial `universalBCH N` is a Lie polynomial for every `N`. -/
theorem universalBCH_mem_freeLieSubalgebra (N : ℕ) :
    universalBCH N ∈ freeLieSubalgebra (Fin 2) :=
  mem_freeLieSubalgebra_iff_isPrimitive.mpr (isPrimitive_universalBCH N)

/-- The universal BCH commutator `universalBCHComm N` is a Lie polynomial for every `N`. -/
theorem universalBCHComm_mem_freeLieSubalgebra (N : ℕ) :
    universalBCHComm N ∈ freeLieSubalgebra (Fin 2) :=
  mem_freeLieSubalgebra_iff_isPrimitive.mpr (isPrimitive_universalBCHComm N)

/-- Evaluation of `universalBCH N` at `x, y ∈ I` (with `idealPow I N = ⊥`) equals `bch x y`. -/
theorem eval_universalBCH {A : Type*} [Ring A] [Algebra ℚ A]
    {I : TwoSidedIdeal A} {N : ℕ} (hN : idealPow I N = ⊥)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    FreeAlgebra.lift ℚ ![x, y] (universalBCH N) = bch x y := by
  let ev : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] A := FreeAlgebra.lift ℚ ![x, y]
  have hvan : ∀ p ∈ degGeIdeal N (Fin 2), ev p = 0 := by
    intro p hp
    rw [eq_sum_wordMonomial p, map_sum]
    refine sum_eq_zero fun w hw => ?_
    have hw_ge : N ≤ wordLen w := by
      by_contra hlt
      push Not at hlt
      have h0 : wordCoeff w (projLt N p) = 0 := by rw [mem_degGeIdeal.mp hp, wordCoeff_zero]
      rw [wordCoeff_projLt] at h0
      simp only [hlt, ↓reduceIte] at h0
      exact (Finsupp.mem_support_iff.mp hw) h0
    rw [map_smul]
    have hmem : ev (wordMonomial w) ∈ idealPow I (wordLen w) := by
      rw [lift_wordMonomial]
      have hlen : ((FreeMonoid.toList w).map ![x, y]).length = wordLen w := by
        simp [wordLen]
      rw [← hlen]
      refine listProd_mem_idealPow fun a ha => ?_
      rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      fin_cases i
      · exact hx
      · exact hy
    rw [eq_zero_of_mem_idealPow_eq_bot hN (idealPow_anti I hw_ge hmem), smul_zero]
  let evN : TruncFree N (Fin 2) →ₐ[ℚ] A :=
    RingCon.liftₐ (degGeIdeal N (Fin 2)).ringCon ev fun {p q} h => by
      have h0 := hvan (p - q) ((TwoSidedIdeal.rel_iff _ _ _).mp h)
      rwa [map_sub, sub_eq_zero] at h0
  have hevN_mk : ∀ p, evN (truncMk N (Fin 2) p) = ev p := fun _ => rfl
  have h0 : evN (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0)) = x := by
    rw [hevN_mk]; simp [ev]
  have h1 : evN (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)) = y := by
    rw [hevN_mk]; simp [ev]
  calc ev (universalBCH N)
      = evN (truncMk N (Fin 2) (universalBCH N)) := (hevN_mk _).symm
    _ = evN (bch (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0))
          (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1))) := by
        rw [universalBCH, truncMk_truncSec]
    _ = bch (evN (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0)))
          (evN (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1))) :=
        map_bch evN (isNilpotentIdeal_truncAugIdeal N (Fin 2))
          (truncMk_ι_mem_truncAugIdeal N 0) (truncMk_ι_mem_truncAugIdeal N 1)
    _ = bch x y := by rw [h0, h1]

/-- Evaluation of `universalBCHComm N` at `x, y ∈ I` (with `idealPow I N = ⊥`) equals `bchComm x y`.
-/
theorem eval_universalBCHComm {A : Type*} [Ring A] [Algebra ℚ A]
    {I : TwoSidedIdeal A} {N : ℕ} (hN : idealPow I N = ⊥)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    FreeAlgebra.lift ℚ ![x, y] (universalBCHComm N) = bchComm x y := by
  let ev : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] A := FreeAlgebra.lift ℚ ![x, y]
  have hvan : ∀ p ∈ degGeIdeal N (Fin 2), ev p = 0 := by
    intro p hp
    rw [eq_sum_wordMonomial p, map_sum]
    refine sum_eq_zero fun w hw => ?_
    have hw_ge : N ≤ wordLen w := by
      by_contra hlt
      push Not at hlt
      have h0 : wordCoeff w (projLt N p) = 0 := by rw [mem_degGeIdeal.mp hp, wordCoeff_zero]
      rw [wordCoeff_projLt] at h0
      simp only [hlt, ↓reduceIte] at h0
      exact (Finsupp.mem_support_iff.mp hw) h0
    rw [map_smul]
    have hmem : ev (wordMonomial w) ∈ idealPow I (wordLen w) := by
      rw [lift_wordMonomial]
      have hlen : ((FreeMonoid.toList w).map ![x, y]).length = wordLen w := by
        simp [wordLen]
      rw [← hlen]
      refine listProd_mem_idealPow fun a ha => ?_
      rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      fin_cases i
      · exact hx
      · exact hy
    rw [eq_zero_of_mem_idealPow_eq_bot hN (idealPow_anti I hw_ge hmem), smul_zero]
  let evN : TruncFree N (Fin 2) →ₐ[ℚ] A :=
    RingCon.liftₐ (degGeIdeal N (Fin 2)).ringCon ev fun {p q} h => by
      have h0 := hvan (p - q) ((TwoSidedIdeal.rel_iff _ _ _).mp h)
      rwa [map_sub, sub_eq_zero] at h0
  have hevN_mk : ∀ p, evN (truncMk N (Fin 2) p) = ev p := fun _ => rfl
  have h0 : evN (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0)) = x := by
    rw [hevN_mk]; simp [ev]
  have h1 : evN (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)) = y := by
    rw [hevN_mk]; simp [ev]
  calc ev (universalBCHComm N)
      = evN (truncMk N (Fin 2) (universalBCHComm N)) := (hevN_mk _).symm
    _ = evN (bchComm (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0))
          (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1))) := by
        rw [universalBCHComm, truncMk_truncSec]
    _ = bchComm (evN (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0)))
          (evN (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1))) :=
        map_bchComm evN (isNilpotentIdeal_truncAugIdeal N (Fin 2))
          (truncMk_ι_mem_truncAugIdeal N 0) (truncMk_ι_mem_truncAugIdeal N 1)
    _ = bchComm x y := by rw [h0, h1]

/-- **General Dynkin formula for BCH** (valid for arbitrary nilpotency index `N`):
`bch x y = ∑ m ∈ Ico 1 N, (m : ℚ)⁻¹ • ev (leftDynkinBracket (homogPart m (universalBCH N)))`. -/
theorem bch_eq_dynkin_sum {A : Type*} [Ring A] [Algebra ℚ A]
    {I : TwoSidedIdeal A} {N : ℕ} (hN : idealPow I N = ⊥)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bch x y = ∑ m ∈ Ico 1 N, (m : ℚ)⁻¹ •
      FreeAlgebra.lift ℚ ![x, y] (leftDynkinBracket (homogPart m (universalBCH N))) := by
  rw [← eval_universalBCH hN hx hy]
  conv_lhs => rw [eq_sum_leftDynkinBracket_of_isPrimitive (isPrimitive_universalBCH N)
    (projLt_universalBCH N)]
  rw [map_sum]
  refine sum_congr rfl fun m _ => by rw [map_smul]

/-- **General Dynkin formula for `bchComm`** (valid for arbitrary nilpotency index `N`):
`bchComm x y = ∑ m ∈ Ico 1 N, (m : ℚ)⁻¹ • ev (leftDynkinBracket (homogPart m _))`. -/
theorem bchComm_eq_dynkin_sum {A : Type*} [Ring A] [Algebra ℚ A]
    {I : TwoSidedIdeal A} {N : ℕ} (hN : idealPow I N = ⊥)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bchComm x y = ∑ m ∈ Ico 1 N, (m : ℚ)⁻¹ •
      FreeAlgebra.lift ℚ ![x, y] (leftDynkinBracket (homogPart m (universalBCHComm N))) := by
  rw [← eval_universalBCHComm hN hx hy]
  conv_lhs => rw [eq_sum_leftDynkinBracket_of_isPrimitive (isPrimitive_universalBCHComm N)
    (projLt_universalBCHComm N)]
  rw [map_sum]
  refine sum_congr rfl fun m _ => by rw [map_smul]

/-- **General Lie-subalgebra closure of `bch`**: for ANY `ℚ`-Lie subalgebra `L` of `A`, any
nilpotent two-sided ideal `I`, and `x, y ∈ L` with `x, y ∈ I`, we have `bch x y ∈ L`. -/
theorem bch_mem_lieSubalgebra {A : Type*} [Ring A] [Algebra ℚ A]
    {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ A) {x y : A} (hxI : x ∈ I) (hyI : y ∈ I)
    (hxL : x ∈ L) (hyL : y ∈ L) :
    bch x y ∈ L := by
  rcases hI with ⟨N, hN⟩
  rw [← eval_universalBCH hN hxI hyI]
  let ev := FreeAlgebra.lift ℚ ![x, y]
  let S : LieSubalgebra ℚ (FreeAlgebra ℚ (Fin 2)) :=
    { carrier := {p | ev p ∈ L}
      zero_mem' := by simp [ev]
      add_mem' := fun ha hb => by change ev (_ + _) ∈ L; rw [map_add]; exact L.add_mem ha hb
      smul_mem' := fun c _ hp => by change ev (c • _) ∈ L; rw [map_smul]; exact L.smul_mem c hp
      lie_mem' := fun ha hb => by
        change ev ⁅_, _⁆ ∈ L
        rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]
        exact L.lie_mem ha hb }
  have hle : freeLieSubalgebra (Fin 2) ≤ S := by
    rw [freeLieSubalgebra, LieSubalgebra.lieSpan_le]
    rintro _ ⟨i, rfl⟩
    change ev (FreeAlgebra.ι ℚ i) ∈ L
    fin_cases i
    · simpa [ev] using hxL
    · simpa [ev] using hyL
  exact hle (universalBCH_mem_freeLieSubalgebra N)


end FreeAlgebraHopfDynkin

end ExoticS4.NilpotentBCHMalcev
