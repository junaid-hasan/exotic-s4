module

public import ExoticS4.Lib.Homological.Hochschild.MatrixMorita.Products

/-!
# Generalized trace and corner inclusion

Given an associative algebra over a commutative ring, these constructions concern
ordinary Hochschild homology. They supply algebraic results relevant to the
Hochschild chains in X 1754–1768; no comparison with the geometric complexes is asserted.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.MatrixMorita

open scoped BigOperators TensorProduct

/-! ### Section 2: Generalized Trace (`cotraceMap`) and Corner Inclusion (`cornerIncl`) -/

section MatrixMaps

variable (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pure tensor of elementary matrices `E_{r_0, s_0}(a_0) ⊗ ⋯ ⊗ E_{r_n, s_n}(a_n)`. -/
def matrixSingleTprod {n : ℕ} (r s : Fin (n + 1) → ι) (a : Fin (n + 1) → A) :
    HochschildChain k (Matrix ι ι A) n :=
  PiTensorProduct.tprod k (fun t => Matrix.single (r t) (s t) (a t))

theorem matrixSingleTprod_congr {n : ℕ} {r₁ r₂ s₁ s₂ : Fin (n + 1) → ι} {a₁ a₂ : Fin (n + 1) → A}
    (hr : ∀ t, r₁ t = r₂ t) (hs : ∀ t, s₁ t = s₂ t) (ha : ∀ t, a₁ t = a₂ t) :
    matrixSingleTprod k A r₁ s₁ a₁ = matrixSingleTprod k A r₂ s₂ a₂ := by
  simp only [matrixSingleTprod, funext hr, funext hs, funext ha]

theorem matrix_eq_sum_single (M : Matrix ι ι A) :
    M = ∑ p : ι × ι, Matrix.single p.1 p.2 (M p.1 p.2) := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Two `k`-linear maps out of `HochschildChain k (Matrix ι ι A) n` are equal if they agree
on all elementary matrix pure tensors `E_{r_0, s_0}(a_0) ⊗ ⋯ ⊗ E_{r_n, s_n}(a_n)`. -/
theorem matrix_piTensorProduct_ext {E : Type*} [AddCommMonoid E] [Module k E]
    {n : ℕ} {f g : HochschildChain k (Matrix ι ι A) n →ₗ[k] E}
    (h : ∀ (r s : Fin (n + 1) → ι) (a : Fin (n + 1) → A),
      f (matrixSingleTprod k A r s a) = g (matrixSingleTprod k A r s a)) :
    f = g := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext; intro M
  have hM : M = fun t => ∑ p : ι × ι, Matrix.single p.1 p.2 (M t p.1 p.2) := by
    funext t; exact matrix_eq_sum_single A (M t)
  simp only [LinearMap.compMultilinearMap_apply]
  conv_lhs => rw [hM]
  conv_rhs => rw [hM]
  rw [(PiTensorProduct.tprod k).map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun rs _ => ?_
  exact h (fun t => (rs t).1) (fun t => (rs t).2) (fun t => M t (rs t).1 (rs t).2)

/-- Action of `faceMap i` (`i < n + 1`) on an elementary matrix pure tensor. -/
theorem faceMap_matrixSingleTprod_lt {n : ℕ} {i : Fin (n + 2)} (hi : i.val < n + 1)
    (r s : Fin (n + 2) → ι) (a : Fin (n + 2) → A) :
    faceMap k (Matrix ι ι A) i (matrixSingleTprod k A r s a) =
      if s ⟨i.val, by omega⟩ = r ⟨i.val + 1, by omega⟩ then
        matrixSingleTprod k A
          (fun t => if t.val ≤ i.val then r t.castSucc else r t.succ)
          (fun t => if t.val < i.val then s t.castSucc else s t.succ)
          (faceFun A i a)
      else 0 := by
  rw [matrixSingleTprod, faceMap_tprod]
  by_cases hsr : s ⟨i.val, by omega⟩ = r ⟨i.val + 1, by omega⟩
  · simp only [hsr, ↓reduceIte, matrixSingleTprod]
    congr 1; funext t
    rcases lt_trichotomy t.val i.val with hti | hti | hti
    · have hle : t.val ≤ i.val := by omega
      rw [faceFun_lt_of_lt _ hi _ hti, faceFun_lt_of_lt _ hi _ hti]
      simp [hti, hle]
    · have hle : t.val ≤ i.val := by omega
      have hnl : ¬ t.val < i.val := by omega
      rw [faceFun_lt_of_eq _ hi _ hti, faceFun_lt_of_eq _ hi _ hti, hsr,
        Matrix.single_mul_single_same]
      simp only [hle, ↓reduceIte, hnl]
      congr 1
      · exact congrArg r (Fin.ext (by simp [hti]))
      · exact congrArg s (Fin.ext (by simp [hti]))
    · have hnl : ¬ t.val ≤ i.val := by omega
      have hnlt : ¬ t.val < i.val := by omega
      rw [faceFun_lt_of_gt _ hi _ hti, faceFun_lt_of_gt _ hi _ hti]
      simp [hnl, hnlt]
  · simp only [hsr, ↓reduceIte]
    refine (PiTensorProduct.tprod k).map_coord_zero ⟨i.val, hi⟩ ?_
    rw [faceFun_lt_of_eq _ hi _ rfl]
    simp [hsr]

/-- Action of the last face map `faceMap (n + 1)` on an elementary matrix pure tensor. -/
theorem faceMap_matrixSingleTprod_last {n : ℕ} {i : Fin (n + 2)} (hi : ¬ i.val < n + 1)
    (r s : Fin (n + 2) → ι) (a : Fin (n + 2) → A) :
    faceMap k (Matrix ι ι A) i (matrixSingleTprod k A r s a) =
      if s (Fin.last (n + 1)) = r 0 then
        matrixSingleTprod k A
          (fun t => if t.val = 0 then r (Fin.last (n + 1)) else r t.castSucc)
          (fun t => s t.castSucc)
          (faceFun A i a)
      else 0 := by
  rw [matrixSingleTprod, faceMap_tprod]
  by_cases hsr : s (Fin.last (n + 1)) = r 0
  · simp only [hsr, ↓reduceIte, matrixSingleTprod]
    congr 1; funext t
    by_cases ht0 : t.val = 0
    · rw [faceFun_last_zero _ hi _ ht0, faceFun_last_zero _ hi _ ht0, hsr,
        Matrix.single_mul_single_same]
      simp only [ht0, ↓reduceIte]
      congr 1
      exact congrArg s (Fin.ext (by simp [ht0]))
    · rw [faceFun_last_pos _ hi _ ht0, faceFun_last_pos _ hi _ ht0]
      simp [ht0]
  · simp only [hsr, ↓reduceIte]
    refine (PiTensorProduct.tprod k).map_coord_zero (0 : Fin (n + 1)) ?_
    rw [faceFun_last_zero _ hi _ rfl]
    simp [hsr]

/-- Non-unital algebra inclusion `a ↦ E_{i₀, i₀}(a)` into the `(i₀, i₀)` matrix corner. -/
def cornerNonUnitalAlgHom (i₀ : ι) : A →ₙₐ[k] Matrix ι ι A where
  toFun a := Matrix.single i₀ i₀ a
  map_zero' := by simp
  map_add' a b := by simp [Matrix.single_add]
  map_mul' a b := by simp
  map_smul' c a := by simp

/-- Top-left (or `(i₀, i₀)`-corner) inclusion on Hochschild chains:
`a_0 ⊗ ⋯ ⊗ a_n ↦ E_{i₀, i₀}(a_0) ⊗ ⋯ ⊗ E_{i₀, i₀}(a_n)`. -/
def cornerIncl (i₀ : ι) (n : ℕ) :
    HochschildChain k A n →ₗ[k] HochschildChain k (Matrix ι ι A) n :=
  hochschildChainMapOfNonUnital (cornerNonUnitalAlgHom k A i₀) n

@[simp]
theorem cornerIncl_tprod (i₀ : ι) {n : ℕ} (v : Fin (n + 1) → A) :
    cornerIncl k A i₀ n (PiTensorProduct.tprod k v) =
      matrixSingleTprod k A (fun _ => i₀) (fun _ => i₀) v := by
  simp [cornerIncl, cornerNonUnitalAlgHom, matrixSingleTprod]

theorem cornerIncl_comp_faceMap (i₀ : ι) {n : ℕ} (i : Fin (n + 2)) :
    (cornerIncl k A i₀ n).comp (faceMap k A i) =
      (faceMap k (Matrix ι ι A) i).comp (cornerIncl k A i₀ (n + 1)) :=
  hochschildChainMapOfNonUnital_comp_faceMap (cornerNonUnitalAlgHom k A i₀) i

theorem cornerIncl_comp_boundary (i₀ : ι) (n : ℕ) :
    (hochschildBoundary k (Matrix ι ι A) n).comp (cornerIncl k A i₀ (n + 1)) =
      (cornerIncl k A i₀ n).comp (hochschildBoundary k A n) :=
  hochschildChainMapOfNonUnital_comp_boundary (cornerNonUnitalAlgHom k A i₀) n

/-- Generalized trace (cotrace) map on Hochschild chains of a matrix algebra:
`M_0 ⊗ ⋯ ⊗ M_n ↦ ∑_{α : Fin (n + 1) → ι} (M_0)_{α 0, α 1} ⊗ ⋯ ⊗ (M_n)_{α n, α 0}`. -/
def cotraceMap (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    HochschildChain k (Matrix ι ι A) n →ₗ[k] HochschildChain k A n :=
  ∑ α : Fin (n + 1) → ι,
    liftMkMultilinear (fun (M : Fin (n + 1) → Matrix ι ι A) r => M r (α r) (α (cycSucc r)))
      fun m p => by
        refine ⟨p, { toFun := fun X => X (α p) (α (cycSucc p))
                     map_add' := fun _ _ => rfl
                     map_smul' := fun _ _ => rfl }, fun z => ?_⟩
        funext r
        by_cases hrp : r = p
        · subst hrp; simp; rfl
        · simp [Function.update_of_ne hrp]

@[simp]
theorem cotraceMap_tprod (ι : Type*) [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : Fin (n + 1) → Matrix ι ι A) :
    cotraceMap k A ι n (PiTensorProduct.tprod k M) =
      ∑ α : Fin (n + 1) → ι, PiTensorProduct.tprod k (fun r => M r (α r) (α (cycSucc r))) := by
  simp [cotraceMap, LinearMap.sum_apply]

/-- Evaluation of `cotraceMap` on an elementary matrix pure tensor. -/
theorem cotraceMap_matrixSingleTprod {n : ℕ} (r s : Fin (n + 1) → ι) (a : Fin (n + 1) → A) :
    cotraceMap k A ι n (matrixSingleTprod k A r s a) =
      if ∀ t : Fin (n + 1), s t = r (cycSucc t) then PiTensorProduct.tprod k a else 0 := by
  rw [matrixSingleTprod, cotraceMap_tprod]
  by_cases hcyc : ∀ t : Fin (n + 1), s t = r (cycSucc t)
  · rw [ite_eq_left_iff.mpr fun h => absurd hcyc h]
    rw [Finset.sum_eq_single r]
    · exact congrArg (PiTensorProduct.tprod k) (funext fun t => by
        rw [← hcyc t]; simp)
    · intro α _ hne
      have hex : ∃ t : Fin (n + 1), α t ≠ r t := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨t, ht⟩ := hex
      refine (PiTensorProduct.tprod k).map_coord_zero t ?_
      simp [Ne.symm ht]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · rw [ite_eq_right_iff.mpr fun h => absurd h hcyc]
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hα : α = r
    · subst hα
      push Not at hcyc
      obtain ⟨t, ht⟩ := hcyc
      refine (PiTensorProduct.tprod k).map_coord_zero t ?_
      simp [ht]
    · have hex : ∃ t : Fin (n + 1), α t ≠ r t := by
        by_contra hall
        push Not at hall
        exact hα (funext hall)
      obtain ⟨t, ht⟩ := hex
      refine (PiTensorProduct.tprod k).map_coord_zero t ?_
      simp [Ne.symm ht]

/-- `cotraceMap` commutes with every Hochschild face map `d_i`. -/
theorem cotrace_comp_faceMap {n : ℕ} (i : Fin (n + 2)) :
    (cotraceMap k A ι n).comp (faceMap k (Matrix ι ι A) i) =
      (faceMap k A i).comp (cotraceMap k A ι (n + 1)) := by
  apply matrix_piTensorProduct_ext k A
  intro r s a
  simp only [LinearMap.comp_apply, cotraceMap_matrixSingleTprod]
  by_cases hi : i.val < n + 1
  · rw [faceMap_matrixSingleTprod_lt k A hi r s a]
    by_cases hcyc : ∀ u : Fin (n + 2), s u = r (cycSucc u)
    · have hsr : s ⟨i.val, by omega⟩ = r ⟨i.val + 1, by omega⟩ := by
        have h := hcyc ⟨i.val, by omega⟩
        have hcs : cycSucc (⟨i.val, by omega⟩ : Fin (n + 2)) = ⟨i.val + 1, by omega⟩ :=
          Fin.ext (by rw [cycSucc_val_of_lt (by dsimp; omega)])
        rwa [hcs] at h
      rw [ite_eq_left_iff.mpr (fun h => absurd hsr h),
        ite_eq_left_iff.mpr (fun h => absurd hcyc h),
        cotraceMap_matrixSingleTprod, faceMap_tprod]
      have hcyc' : ∀ t : Fin (n + 1),
          (if t.val < i.val then s t.castSucc else s t.succ) =
          (if (cycSucc t).val ≤ i.val then r (cycSucc t).castSucc else r (cycSucc t).succ) := by
        intro t
        by_cases hti : t.val < i.val
        · have hle : (cycSucc t).val ≤ i.val := by
            rw [cycSucc_val_of_lt (by omega)]; omega
          simp only [hti, ↓reduceIte, hle]
          have h := hcyc t.castSucc
          have hcs : cycSucc t.castSucc = (cycSucc t).castSucc := by
            apply Fin.ext
            rw [cycSucc_val_of_lt (by simp only [Fin.val_castSucc]; omega),
              Fin.val_castSucc, Fin.val_castSucc, cycSucc_val_of_lt (by omega)]
          rwa [hcs] at h
        · simp only [hti, ↓reduceIte]
          by_cases htn : t.val < n
          · have hnle : ¬ (cycSucc t).val ≤ i.val := by
              rw [cycSucc_val_of_lt htn]; omega
            simp only [hnle, ↓reduceIte]
            have h := hcyc t.succ
            have hcs : cycSucc t.succ = (cycSucc t).succ := by
              apply Fin.ext
              rw [cycSucc_val_of_lt (by simp only [Fin.val_succ]; omega),
                Fin.val_succ, Fin.val_succ, cycSucc_val_of_lt htn]
            rwa [hcs] at h
          · have htlast : t = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
            subst htlast
            simp only [cycSucc_last, Fin.val_zero, Nat.zero_le, ↓reduceIte]
            have h := hcyc (Fin.last n).succ
            have hcs : cycSucc (Fin.last n).succ = (0 : Fin (n + 1)).castSucc := by
              have hfl : (Fin.last n).succ = Fin.last (n + 1) := rfl
              rw [hfl, cycSucc_last]; rfl
            rwa [hcs] at h
      rw [ite_eq_left_iff.mpr fun h => absurd hcyc' h]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcyc), map_zero]
      by_cases hsr : s ⟨i.val, by omega⟩ = r ⟨i.val + 1, by omega⟩
      · rw [ite_eq_left_iff.mpr (fun h => absurd hsr h), cotraceMap_matrixSingleTprod]
        have hncyc' : ¬ ∀ t : Fin (n + 1),
            (if t.val < i.val then s t.castSucc else s t.succ) =
            (if (cycSucc t).val ≤ i.val then r (cycSucc t).castSucc else r (cycSucc t).succ) := by
          intro h'
          apply hcyc; intro u
          rcases lt_trichotomy u.val i.val with hui | hui | hui
          · have h := h' ⟨u.val, by omega⟩
            have hlt : (⟨u.val, by omega⟩ : Fin (n + 1)).val < i.val := hui
            have hle : (cycSucc (⟨u.val, by omega⟩ : Fin (n + 1))).val ≤ i.val := by
              rw [cycSucc_val_of_lt (by dsimp; omega)]; dsimp; omega
            simp only [hlt, ↓reduceIte, hle] at h
            have hs_eq : s u = s (⟨u.val, by omega⟩ : Fin (n + 1)).castSucc :=
              congrArg s (Fin.ext rfl)
            have hr_eq : r (cycSucc u) =
                r (cycSucc (⟨u.val, by omega⟩ : Fin (n + 1))).castSucc :=
              congrArg r (Fin.ext (by
                rw [cycSucc_val_of_lt (by omega), Fin.val_castSucc,
                  cycSucc_val_of_lt (by dsimp; omega)]))
            rw [hs_eq, hr_eq]; exact h
          · have hcs : cycSucc u = ⟨i.val + 1, by omega⟩ :=
              Fin.ext (by rw [cycSucc_val_of_lt (by omega)]; dsimp; omega)
            have hs_eq : s u = s ⟨i.val, by omega⟩ := congrArg s (Fin.ext hui)
            rw [hcs, hs_eq]; exact hsr
          · have h := h' ⟨u.val - 1, by omega⟩
            have hnl : ¬ (⟨u.val - 1, by omega⟩ : Fin (n + 1)).val < i.val := by dsimp; omega
            simp only [hnl, ↓reduceIte] at h
            by_cases hun : u.val < n + 1
            · have hnle : ¬ (cycSucc (⟨u.val - 1, by omega⟩ : Fin (n + 1))).val ≤ i.val := by
                rw [cycSucc_val_of_lt (by dsimp; omega)]; dsimp; omega
              simp only [hnle, ↓reduceIte] at h
              have hs_eq : s u = s (⟨u.val - 1, by omega⟩ : Fin (n + 1)).succ :=
                congrArg s (Fin.ext (by simp; omega))
              have hr_eq : r (cycSucc u) =
                  r (cycSucc (⟨u.val - 1, by omega⟩ : Fin (n + 1))).succ :=
                congrArg r (Fin.ext (by
                  rw [cycSucc_val_of_lt hun, Fin.val_succ, cycSucc_val_of_lt (by dsimp; omega)]
                  dsimp; omega))
              rw [hs_eq, hr_eq]; exact h
            · have hulast : u = Fin.last (n + 1) := Fin.ext (by simp [Fin.last]; omega)
              have htlast : (⟨u.val - 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
                Fin.ext (by simp [Fin.last]; omega)
              rw [htlast, cycSucc_last] at h
              simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte] at h
              rw [hulast, cycSucc_last]
              have hs_eq : s (Fin.last (n + 1)) = s (Fin.last n).succ := rfl
              have hr_eq : r (0 : Fin (n + 2)) = r (0 : Fin (n + 1)).castSucc := rfl
              rw [hs_eq, hr_eq]; exact h
        rw [ite_eq_right_iff.mpr fun h => absurd h hncyc']
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]
  · rw [faceMap_matrixSingleTprod_last k A hi r s a]
    by_cases hcyc : ∀ u : Fin (n + 2), s u = r (cycSucc u)
    · have hsr : s (Fin.last (n + 1)) = r 0 := by
        simpa [cycSucc_last] using hcyc (Fin.last (n + 1))
      rw [ite_eq_left_iff.mpr (fun h => absurd hsr h),
        ite_eq_left_iff.mpr (fun h => absurd hcyc h),
        cotraceMap_matrixSingleTprod, faceMap_tprod]
      have hcyc' : ∀ t : Fin (n + 1),
          s t.castSucc =
          (if (cycSucc t).val = 0 then r (Fin.last (n + 1)) else r (cycSucc t).castSucc) := by
        intro t
        by_cases htn : t.val < n
        · have hne0 : (cycSucc t).val ≠ 0 := by rw [cycSucc_val_of_lt htn]; omega
          simp only [hne0, ↓reduceIte]
          have h := hcyc t.castSucc
          have hcs : cycSucc t.castSucc = (cycSucc t).castSucc := by
            apply Fin.ext
            rw [cycSucc_val_of_lt (by simp only [Fin.val_castSucc]; omega),
              Fin.val_castSucc, Fin.val_castSucc, cycSucc_val_of_lt htn]
          rwa [hcs] at h
        · have htlast : t = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
          subst htlast
          simp only [cycSucc_last, Fin.val_zero, ↓reduceIte]
          have h := hcyc (Fin.last n).castSucc
          have hcs : cycSucc (Fin.last n).castSucc = Fin.last (n + 1) := by
            apply Fin.ext
            rw [cycSucc_val_of_lt (by simp [Fin.last]), Fin.val_castSucc, Fin.val_last,
              Fin.val_last]
          rwa [hcs] at h
      rw [ite_eq_left_iff.mpr fun h => absurd hcyc' h]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcyc), map_zero]
      by_cases hsr : s (Fin.last (n + 1)) = r 0
      · rw [ite_eq_left_iff.mpr (fun h => absurd hsr h), cotraceMap_matrixSingleTprod]
        have hncyc' : ¬ ∀ t : Fin (n + 1),
            s t.castSucc =
            (if (cycSucc t).val = 0 then r (Fin.last (n + 1)) else r (cycSucc t).castSucc) := by
          intro h'
          apply hcyc; intro u
          by_cases hun : u.val < n + 1
          · have h := h' ⟨u.val, hun⟩
            by_cases hun' : u.val < n
            · have hne0 : (cycSucc (⟨u.val, hun⟩ : Fin (n + 1))).val ≠ 0 := by
                rw [cycSucc_val_of_lt (by dsimp; exact hun')]; dsimp; omega
              simp only [hne0, ↓reduceIte] at h
              have hs_eq : s u = s (⟨u.val, hun⟩ : Fin (n + 1)).castSucc :=
                congrArg s (Fin.ext rfl)
              have hr_eq : r (cycSucc u) =
                  r (cycSucc (⟨u.val, hun⟩ : Fin (n + 1))).castSucc :=
                congrArg r (Fin.ext (by
                  rw [cycSucc_val_of_lt hun, Fin.val_castSucc,
                    cycSucc_val_of_lt (by dsimp; exact hun')]))
              rw [hs_eq, hr_eq]; exact h
            · have htlast : (⟨u.val, hun⟩ : Fin (n + 1)) = Fin.last n :=
                Fin.ext (by simp [Fin.last]; omega)
              rw [htlast, cycSucc_last] at h
              simp only [Fin.val_zero, ↓reduceIte] at h
              have hs_eq : s u = s (Fin.last n).castSucc :=
                congrArg s (Fin.ext (by simp [Fin.last]; omega))
              have hr_eq : r (cycSucc u) = r (Fin.last (n + 1)) :=
                congrArg r (Fin.ext (by rw [cycSucc_val_of_lt hun, Fin.val_last]; omega))
              rw [hs_eq, hr_eq]; exact h
          · have hulast : u = Fin.last (n + 1) := Fin.ext (by simp [Fin.last]; omega)
            rw [hulast, cycSucc_last]
            exact hsr
        rw [ite_eq_right_iff.mpr fun h => absurd h hncyc']
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]

/-- `cotraceMap` is a chain map commuting with `hochschildBoundary`. -/
theorem cotrace_comp_boundary (n : ℕ) :
    (hochschildBoundary k A n).comp (cotraceMap k A ι (n + 1)) =
      (cotraceMap k A ι n).comp (hochschildBoundary k (Matrix ι ι A) n) := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, hochschildBoundary_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := LinearMap.congr_fun (cotrace_comp_faceMap k A i) x
  simpa [LinearMap.comp_apply] using congrArg (fun t => ((-1 : k) ^ i.val) • t) h.symm

/-- Strict one-sided inverse at the chain level: `cotraceMap ∘ cornerIncl = id`. -/
theorem cotrace_comp_cornerIncl (i₀ : ι) (n : ℕ) :
    (cotraceMap k A ι n).comp (cornerIncl k A i₀ n) = LinearMap.id := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext; intro v
  simp [cotraceMap_matrixSingleTprod]


end MatrixMaps

end ExoticS4.Hochschild.MatrixMorita
