module

public import ExoticS4.Lib.Homological.Hochschild.MatrixMorita.HomotopyTerms

/-!
# Dennis–Igusa homotopy identities

Given an associative algebra over a commutative ring, these constructions concern
ordinary Hochschild homology. They supply algebraic results relevant to the
Hochschild chains in X 1754–1768; no comparison with the geometric complexes is asserted.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.MatrixMorita

open scoped BigOperators TensorProduct

section MatrixMaps

variable (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k A]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Simplicial homotopy endpoint 2: `d_{n+1} ∘ h_n = cornerIncl i₀ ∘ cotraceMap`. -/
theorem face_last_comp_moritaHomotopyTerm_last (i₀ : ι) (n : ℕ) :
    (faceMap k (Matrix ι ι A) (Fin.last (n + 1))).comp
      (moritaHomotopyTerm k A i₀ n (Fin.last n)) =
    (cornerIncl k A i₀ n).comp (cotraceMap k A ι n) := by
  apply matrix_piTensorProduct_ext k A
  intro r s a
  simp only [LinearMap.comp_apply, moritaHomotopyTerm_matrixSingleTprod,
    cotraceMap_matrixSingleTprod]
  have hlast : ¬ (Fin.last (n + 1) : Fin (n + 2)).val < n + 1 := by simp [Fin.last]
  by_cases hcyc : ∀ t : Fin (n + 1), s t = r (cycSucc t)
  · have hcm : chainMatch (Fin.last n) r s := by
      intro t
      have htlt : t.val < n := t.isLt
      have h := hcyc ⟨t.val, by omega⟩
      have hcs : cycSucc (⟨t.val, by omega⟩ : Fin (n + 1)) = ⟨t.val + 1, by omega⟩ :=
        Fin.ext (by rw [cycSucc_val_of_lt (by dsimp; exact htlt)])
      rwa [hcs] at h
    have hs0 : s (Fin.last n) = r 0 := by simpa [cycSucc_last] using hcyc (Fin.last n)
    rw [ite_eq_left_iff.mpr (fun h => absurd hcm h),
      ite_eq_left_iff.mpr (fun h => absurd hcyc h), cornerIncl_tprod,
      faceMap_matrixSingleTprod_last k A hlast]
    have hcond : (if (Fin.last (n + 1)).val ≤ (Fin.last n).val then i₀
        else if (Fin.last (n + 1)).val = (Fin.last n).val + 1 then s (Fin.last n)
        else s ⟨(Fin.last (n + 1)).val - 1, by omega⟩) =
        (if (0 : Fin (n + 2)).val = 0 then r 0
        else if (0 : Fin (n + 2)).val ≤ (Fin.last n).val + 1 then i₀
        else r ⟨(0 : Fin (n + 2)).val - 1, by omega⟩) := by
      simp only [Fin.val_last, Fin.val_zero, Nat.not_succ_le_self, ↓reduceIte]
      exact hs0
    rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
    refine matrixSingleTprod_congr k A (fun t => ?_) (fun t => ?_) (fun t => ?_)
    · by_cases ht0 : t.val = 0
      · simp [ht0, Fin.val_last]
      · simp [ht0, Fin.val_last]
    · simp only [Fin.val_castSucc, Fin.val_last, show t.val ≤ n by omega, ↓reduceIte]
    · by_cases ht0 : t.val = 0
      · rw [faceFun_last_zero A hlast _ ht0]
        simp only [Fin.val_last, Fin.val_zero, Nat.not_succ_le_self,
          dite_false, ↓reduceIte, Nat.zero_le, one_mul]
        exact congrArg a (Fin.ext ht0.symm)
      · rw [faceFun_last_pos A hlast _ ht0]
        have hle : t.castSucc.val ≤ (Fin.last n).val := by simp [Fin.val_last]; omega
        simp only [hle, dite_true]
        rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hcyc), map_zero]
    by_cases hcm : chainMatch (Fin.last n) r s
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcm h),
        faceMap_matrixSingleTprod_last k A hlast]
      have hne : s (Fin.last n) ≠ r 0 := by
        intro hs0
        apply hcyc; intro t
        by_cases htn : t.val < n
        · have h := hcm ⟨t.val, by simp [Fin.val_last]; omega⟩
          have hcs : cycSucc t = ⟨t.val + 1, by omega⟩ :=
            Fin.ext (by rw [cycSucc_val_of_lt htn])
          rwa [hcs]
        · have htlast : t = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
          rw [htlast, cycSucc_last]
          exact hs0
      have hcond : ¬ ((if (Fin.last (n + 1)).val ≤ (Fin.last n).val then i₀
          else if (Fin.last (n + 1)).val = (Fin.last n).val + 1 then s (Fin.last n)
          else s ⟨(Fin.last (n + 1)).val - 1, by omega⟩) =
          (if (0 : Fin (n + 2)).val = 0 then r 0
          else if (0 : Fin (n + 2)).val ≤ (Fin.last n).val + 1 then i₀
          else r ⟨(0 : Fin (n + 2)).val - 1, by omega⟩)) := by
        simp only [Fin.val_last, Fin.val_zero, Nat.not_succ_le_self, ↓reduceIte]
        exact hne
      rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcm), map_zero]

/-- Simplicial homotopy identity (H1): `d_i ∘ h_j = h_{j-1} ∘ d_i` for `i < j`. -/
theorem face_comp_moritaHomotopyTerm_lt (i₀ : ι) (m : ℕ) (i : Fin (m + 3)) (j : Fin (m + 2))
    (hij : i.val < j.val) :
    (faceMap k (Matrix ι ι A) i).comp (moritaHomotopyTerm k A i₀ (m + 1) j) =
      (moritaHomotopyTerm k A i₀ m ⟨j.val - 1, by omega⟩).comp
        (faceMap k (Matrix ι ι A) ⟨i.val, by omega⟩) := by
  apply matrix_piTensorProduct_ext k A
  intro r s a
  have hi1 : i.val < m + 2 := by omega
  have hi2 : (⟨i.val, by omega⟩ : Fin (m + 2)).val < m + 1 := by dsimp; omega
  simp only [LinearMap.comp_apply, moritaHomotopyTerm_matrixSingleTprod,
    faceMap_matrixSingleTprod_lt k A hi2]
  by_cases hcm : chainMatch j r s
  · have hsr : s ⟨i.val, by omega⟩ = r ⟨i.val + 1, by omega⟩ := hcm ⟨i.val, hij⟩
    have hcm' : chainMatch (⟨j.val - 1, by omega⟩ : Fin (m + 1))
        (fun t : Fin (m + 1) => if t.val ≤ i.val then r t.castSucc else r t.succ)
        (fun t : Fin (m + 1) => if t.val < i.val then s t.castSucc else s t.succ) := by
      intro t
      have htlt : t.val < j.val - 1 := t.isLt
      rcases lt_trichotomy t.val i.val with hti | hti | hti
      · have hle : t.val + 1 ≤ i.val := by omega
        simp only [hti, ↓reduceIte, hle]
        exact hcm ⟨t.val, by omega⟩
      · have hnl : ¬ t.val < i.val := by omega
        have hnle : ¬ t.val + 1 ≤ i.val := by omega
        simp only [hnl, ↓reduceIte, hnle]
        exact hcm ⟨t.val + 1, by omega⟩
      · have hnl : ¬ t.val < i.val := by omega
        have hnle : ¬ t.val + 1 ≤ i.val := by omega
        simp only [hnl, ↓reduceIte, hnle]
        exact hcm ⟨t.val + 1, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hcm h),
      ite_eq_left_iff.mpr (fun h => absurd hsr h),
      moritaHomotopyTerm_matrixSingleTprod,
      ite_eq_left_iff.mpr (fun h => absurd hcm' h),
      faceMap_matrixSingleTprod_lt k A hi1]
    have hcond : (if i.val ≤ j.val then i₀ else if i.val = j.val + 1 then s j
        else s ⟨i.val - 1, by omega⟩) =
        (if i.val + 1 = 0 then r 0 else if i.val + 1 ≤ j.val + 1 then i₀
        else r ⟨i.val + 1 - 1, by omega⟩) := by
      have h1 : i.val ≤ j.val := by omega
      have h3 : i.val + 1 ≤ j.val + 1 := by omega
      simp [h1, h3]
    rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
    refine matrixSingleTprod_congr k A (fun t => ?_) (fun t => ?_) (fun t => ?_)
    · by_cases ht0 : t.val = 0
      · simp [ht0]
      · by_cases htj : t.val ≤ j.val
        · by_cases hti : t.val ≤ i.val
          · simp [ht0, hti, show t.val ≤ j.val + 1 by omega, show t.val ≤ j.val - 1 + 1 by omega]
          · simp [ht0, hti, show t.val + 1 ≤ j.val + 1 by omega,
              show t.val ≤ j.val - 1 + 1 by omega]
        · have hti : ¬ t.val ≤ i.val := by omega
          have h1 : ¬ t.val + 1 ≤ j.val + 1 := by omega
          have h2 : ¬ t.val ≤ j.val - 1 + 1 := by omega
          have h3 : ¬ t.val - 1 ≤ i.val := by omega
          simp only [ht0, hti, h1, h2, h3, Fin.val_succ, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte]
          exact congrArg r (Fin.ext (by simp; omega))
    · by_cases htj : t.val ≤ j.val - 1
      · by_cases hti : t.val < i.val
        · simp [hti, htj, show t.val ≤ j.val by omega]
        · simp [hti, htj, show t.val + 1 ≤ j.val by omega]
      · by_cases hteq : t.val = j.val
        · have h1 : ¬ t.val < i.val := by omega
          have h3 : t.val + 1 = j.val + 1 := by omega
          have h5 : t.val = j.val - 1 + 1 := by omega
          have h6 : ¬ j.val - 1 < i.val := by omega
          simp only [Fin.val_succ, h1, h3, htj, ↓reduceIte]
          rw [ite_eq_left_iff.mpr (fun h => absurd h5 h),
            ite_eq_right_iff.mpr (fun h => absurd h h6),
            ite_eq_right_iff.mpr (fun h => absurd h (Nat.not_succ_le_self j.val))]
          exact congrArg s (Fin.ext (by simp only [Fin.val_succ]; omega))
        · simp only [Fin.val_succ, show ¬ t.val < i.val by omega,
            show ¬ t.val + 1 ≤ j.val by omega, show t.val + 1 ≠ j.val + 1 by omega,
            show ¬ t.val ≤ j.val - 1 by omega, show t.val ≠ j.val - 1 + 1 by omega,
            show ¬ t.val - 1 < i.val by omega, ↓reduceIte]
          exact congrArg s (Fin.ext (by dsimp; omega))
    · rcases lt_trichotomy t.val i.val with hti | hti | hti
      · rw [faceFun_lt_of_lt A hi1 _ hti]
        have h1 : t.val ≤ j.val := by omega
        have h2 : t.val ≤ j.val - 1 := by omega
        simp only [Fin.val_castSucc, h1, h2, dite_true]
        rw [faceFun_lt_of_lt A hi2 _ (by dsimp; omega)]
        exact congrArg a (Fin.ext (by simp))
      · rw [faceFun_lt_of_eq A hi1 _ hti]
        have h1 : i.val ≤ j.val := by omega
        have h2 : i.val + 1 ≤ j.val := by omega
        have h3 : t.val ≤ j.val - 1 := by omega
        simp only [h1, h2, h3, dite_true]
        rw [faceFun_lt_of_eq A hi2 _ (by dsimp; omega)]
      · rw [faceFun_lt_of_gt A hi1 _ hti]
        by_cases htj : t.val ≤ j.val - 1
        · have h1 : t.val + 1 ≤ j.val := by omega
          simp only [Fin.val_succ, h1, htj, dite_true]
          rw [faceFun_lt_of_gt A hi2 _ (by dsimp; omega)]
          exact congrArg a (Fin.ext (by simp))
        · by_cases hteq : t.val = j.val
          · have h1 : ¬ t.val + 1 ≤ j.val := by omega
            have h2 : t.val + 1 = j.val + 1 := by omega
            have h4 : t.val = j.val - 1 + 1 := by omega
            simp only [Fin.val_succ, h1, htj, dite_false]
            rw [ite_eq_left_iff.mpr (fun h => absurd h2 h),
              ite_eq_left_iff.mpr (fun h => absurd h4 h)]
          · have h1 : ¬ t.val + 1 ≤ j.val := by omega
            have h2 : t.val + 1 ≠ j.val + 1 := by omega
            have h3 : t.val ≠ j.val - 1 + 1 := by omega
            simp only [Fin.val_succ, h1, h2, htj, h3, dite_false, ↓reduceIte]
            rw [faceFun_lt_of_gt A hi2 _ (by dsimp; omega)]
            exact congrArg a (Fin.ext (by simp; omega))
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hcm), map_zero]
    by_cases hsr : s ⟨i.val, by omega⟩ = r ⟨i.val + 1, by omega⟩
    · rw [ite_eq_left_iff.mpr (fun h => absurd hsr h), moritaHomotopyTerm_matrixSingleTprod]
      have hncm' : ¬ chainMatch (⟨j.val - 1, by omega⟩ : Fin (m + 1))
          (fun t : Fin (m + 1) => if t.val ≤ i.val then r t.castSucc else r t.succ)
          (fun t : Fin (m + 1) => if t.val < i.val then s t.castSucc else s t.succ) := by
        intro hcm'
        apply hcm; intro u
        have hult : u.val < j.val := u.isLt
        rcases lt_trichotomy u.val i.val with hui | hui | hui
        · have h := hcm' ⟨u.val, by dsimp; omega⟩
          have hle : u.val + 1 ≤ i.val := by omega
          simp only [hui, ↓reduceIte, hle] at h
          exact h
        · have hu1 : (⟨u.val, by omega⟩ : Fin (m + 2)) = ⟨i.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hu2 : (⟨u.val + 1, by omega⟩ : Fin (m + 2)) = ⟨i.val + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hu1, hu2]; exact hsr
        · have h := hcm' ⟨u.val - 1, by dsimp; omega⟩
          have hnl : ¬ u.val - 1 < i.val := by omega
          have hnle : ¬ u.val - 1 + 1 ≤ i.val := by omega
          simp only [hnl, ↓reduceIte, hnle] at h
          convert h using 1
          · exact congrArg s (Fin.ext (by simp; omega))
          · exact congrArg r (Fin.ext (by simp; omega))
      rw [ite_eq_right_iff.mpr fun h => absurd h hncm']
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]

/-- Simplicial homotopy identity (H2): `d_i ∘ h_j = h_j ∘ d_{i-1}` for `j + 1 < i`. -/
theorem face_comp_moritaHomotopyTerm_gt (i₀ : ι) (m : ℕ) (i : Fin (m + 3)) (j : Fin (m + 2))
    (hji : j.val + 1 < i.val) :
    (faceMap k (Matrix ι ι A) i).comp (moritaHomotopyTerm k A i₀ (m + 1) j) =
      (moritaHomotopyTerm k A i₀ m ⟨j.val, by omega⟩).comp
        (faceMap k (Matrix ι ι A) ⟨i.val - 1, by omega⟩) := by
  apply matrix_piTensorProduct_ext k A
  intro r s a
  simp only [LinearMap.comp_apply, moritaHomotopyTerm_matrixSingleTprod]
  by_cases hi1 : i.val < m + 2
  · have hi2 : (⟨i.val - 1, by omega⟩ : Fin (m + 2)).val < m + 1 := by dsimp; omega
    rw [faceMap_matrixSingleTprod_lt k A hi2]
    have hcm_iff : chainMatch j r s ↔
        chainMatch (⟨j.val, by omega⟩ : Fin (m + 1))
          (fun t : Fin (m + 1) => if t.val ≤ i.val - 1 then r t.castSucc else r t.succ)
          (fun t : Fin (m + 1) => if t.val < i.val - 1 then s t.castSucc else s t.succ) := by
      constructor
      · intro hcm t
        have htlt : t.val < j.val := t.isLt
        have h1 : t.val < i.val - 1 := by omega
        have h2 : t.val + 1 ≤ i.val - 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact hcm ⟨t.val, htlt⟩
      · intro hcm' t
        have htlt : t.val < j.val := t.isLt
        have h := hcm' ⟨t.val, htlt⟩
        have h1 : t.val < i.val - 1 := by omega
        have h2 : t.val + 1 ≤ i.val - 1 := by omega
        simp only [h1, h2, ↓reduceIte] at h
        exact h
    by_cases hcm : chainMatch j r s
    · have hcm' := hcm_iff.mp hcm
      rw [ite_eq_left_iff.mpr (fun h => absurd hcm h), faceMap_matrixSingleTprod_lt k A hi1]
      have hnlj : ¬ i.val ≤ j.val := by omega
      have hnej : i.val ≠ j.val + 1 := by omega
      have hni0 : i.val + 1 ≠ 0 := by omega
      have hnlj1 : ¬ i.val + 1 ≤ j.val + 1 := by omega
      simp only [hnlj, hnej, hni0, hnlj1, ↓reduceIte]
      by_cases hsr : s ⟨i.val - 1, by omega⟩ = r ⟨i.val - 1 + 1, by omega⟩
      · have hsr' : s ⟨i.val - 1, by omega⟩ = r ⟨i.val + 1 - 1, by omega⟩ := by
          convert hsr using 2; exact Fin.ext (by dsimp; omega)
        rw [ite_eq_left_iff.mpr (fun h => absurd hsr' h),
          ite_eq_left_iff.mpr (fun h => absurd hsr h),
          moritaHomotopyTerm_matrixSingleTprod,
          ite_eq_left_iff.mpr (fun h => absurd hcm' h)]
        refine matrixSingleTprod_congr k A (fun t => ?_) (fun t => ?_) (fun t => ?_)
        · by_cases ht0 : t.val = 0
          · simp [ht0]
          · by_cases htj : t.val ≤ j.val + 1
            · simp [ht0, htj, show t.val ≤ i.val by omega]
            · by_cases hti : t.val ≤ i.val
              · simp [ht0, htj, hti, show t.val - 1 ≤ i.val - 1 by omega]
              · have h1 : ¬ t.val - 1 ≤ i.val - 1 := by omega
                have h2 : ¬ t.val + 1 ≤ j.val + 1 := by omega
                simp only [ht0, htj, hti, h1, h2, Fin.val_succ, Nat.add_eq_zero_iff,
                  one_ne_zero, and_false, ↓reduceIte]
                exact congrArg r (Fin.ext (by simp; omega))
        · by_cases htj : t.val ≤ j.val
          · simp [htj, show t.val < i.val by omega]
          · by_cases hteq : t.val = j.val + 1
            · simp [hteq, hji, show j.val < i.val - 1 by omega]
            · by_cases hti : t.val < i.val
              · simp [htj, hteq, hti, show t.val - 1 < i.val - 1 by omega]
              · have h1 : ¬ t.val - 1 < i.val - 1 := by omega
                have h2 : ¬ t.val + 1 ≤ j.val := by omega
                have h3 : t.val + 1 ≠ j.val + 1 := by omega
                simp only [htj, hteq, hti, h1, h2, h3, Fin.val_succ, ↓reduceIte]
                exact congrArg s (Fin.ext (by dsimp; omega))
        · by_cases htj : t.val ≤ j.val
          · rw [faceFun_lt_of_lt A hi1 _ (by omega)]
            simp only [Fin.val_castSucc, htj, dite_true]
            rw [faceFun_lt_of_lt A hi2 _ (by dsimp; omega)]
            exact congrArg a (Fin.ext (by simp))
          · by_cases hteq : t.val = j.val + 1
            · rw [faceFun_lt_of_lt A hi1 _ (by omega)]
              simp [Fin.val_castSucc, hteq]
            · rcases lt_trichotomy t.val i.val with hti | hti | hti
              · rw [faceFun_lt_of_lt A hi1 _ hti]
                simp only [Fin.val_castSucc, htj, hteq, dite_false, ↓reduceIte]
                rw [faceFun_lt_of_lt A hi2 _ (by dsimp; omega)]
                exact congrArg a (Fin.ext (by simp))
              · rw [faceFun_lt_of_eq A hi1 _ hti]
                simp only [htj, hteq, hnlj, hnej, dite_false, ↓reduceIte,
                  show ¬ i.val + 1 ≤ j.val by omega, show i.val + 1 ≠ j.val + 1 by omega]
                rw [faceFun_lt_of_eq A hi2 _ (by dsimp; omega)]
                exact congrArg₂ (· * ·) (congrArg a (Fin.ext (by dsimp)))
                  (congrArg a (Fin.ext (by dsimp; omega)))
              · rw [faceFun_lt_of_gt A hi1 _ hti]
                simp only [Fin.val_succ, htj, hteq, dite_false, ↓reduceIte,
                  show ¬ t.val + 1 ≤ j.val by omega, show t.val + 1 ≠ j.val + 1 by omega]
                rw [faceFun_lt_of_gt A hi2 _ (by dsimp; omega)]
                exact congrArg a (Fin.ext (by simp; omega))
      · have hsr' : s ⟨i.val - 1, by omega⟩ ≠ r ⟨i.val + 1 - 1, by omega⟩ := by
          intro h; apply hsr; convert h using 2; exact Fin.ext (by dsimp; omega)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hsr'),
          ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcm), map_zero]
      by_cases hsr : s ⟨i.val - 1, by omega⟩ = r ⟨i.val - 1 + 1, by omega⟩
      · have hncm' : ¬ chainMatch (⟨j.val, by omega⟩ : Fin (m + 1)) _ _ :=
          fun h => hcm (hcm_iff.mpr h)
        rw [ite_eq_left_iff.mpr (fun h => absurd hsr h), moritaHomotopyTerm_matrixSingleTprod,
          ite_eq_right_iff.mpr fun h => absurd h hncm']
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]
  · -- Last face map case: i = m + 2, i - 1 = m + 1
    have hi2 : ¬ (⟨i.val - 1, by omega⟩ : Fin (m + 2)).val < m + 1 := by dsimp; omega
    rw [faceMap_matrixSingleTprod_last k A hi2]
    have hcm_iff : chainMatch j r s ↔
        chainMatch (⟨j.val, by omega⟩ : Fin (m + 1))
          (fun t : Fin (m + 1) => if t.val = 0 then r (Fin.last (m + 1)) else r t.castSucc)
          (fun t : Fin (m + 1) => s t.castSucc) := by
      constructor
      · intro hcm t
        have htlt : t.val < j.val := t.isLt
        have hne0 : t.val + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        exact hcm ⟨t.val, htlt⟩
      · intro hcm' t
        have htlt : t.val < j.val := t.isLt
        have h := hcm' ⟨t.val, htlt⟩
        have hne0 : t.val + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte] at h
        exact h
    by_cases hcm : chainMatch j r s
    · have hcm' := hcm_iff.mp hcm
      rw [ite_eq_left_iff.mpr (fun h => absurd hcm h), faceMap_matrixSingleTprod_last k A hi1]
      have hnlj : ¬ (Fin.last (m + 2)).val ≤ j.val := by simp [Fin.val_last]
      have hnej : (Fin.last (m + 2)).val ≠ j.val + 1 := by simp [Fin.val_last]; omega
      simp only [hnlj, hnej, Fin.val_zero, ↓reduceIte]
      by_cases hsr : s (Fin.last (m + 1)) = r 0
      · have hsr' : s ⟨(Fin.last (m + 2)).val - 1, by omega⟩ = r 0 := by
          convert hsr using 2; exact Fin.ext (by simp [Fin.val_last])
        rw [ite_eq_left_iff.mpr (fun h => absurd hsr' h),
          ite_eq_left_iff.mpr (fun h => absurd hsr h),
          moritaHomotopyTerm_matrixSingleTprod,
          ite_eq_left_iff.mpr (fun h => absurd hcm' h)]
        refine matrixSingleTprod_congr k A (fun t => ?_) (fun t => ?_) (fun t => ?_)
        · by_cases ht0 : t.val = 0
          · have h1 : ¬ m + 1 ≤ j.val := by omega
            simp only [ht0, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              add_le_add_iff_right, h1, ↓reduceIte]
            exact congrArg r (Fin.ext (by simp [Fin.val_last]))
          · by_cases htj : t.val ≤ j.val + 1
            · simp [ht0, htj]
            · simp [ht0, htj, show t.val - 1 ≠ 0 by omega]
        · by_cases htj : t.val ≤ j.val
          · simp [htj]
          · by_cases hteq : t.val = j.val + 1
            · simp [hteq]
            · simp [htj, hteq]
        · by_cases ht0 : t.val = 0
          · rw [faceFun_last_zero A hi1 _ ht0]
            simp only [ht0, Nat.zero_le, dite_true, dite_false, ↓reduceIte, hnlj, hnej,
              Fin.val_zero]
            rw [faceFun_last_zero A hi2 _ (by dsimp)]
            exact congrArg₂ (· * ·) (congrArg a (Fin.ext (by simp [Fin.val_last]))) rfl
          · rw [faceFun_last_pos A hi1 _ ht0]
            by_cases htj : t.val ≤ j.val
            · simp only [Fin.val_castSucc, htj, dite_true]
              rw [faceFun_last_pos A hi2 _ (by dsimp; exact ht0)]
              exact congrArg a (Fin.ext (by simp))
            · by_cases hteq : t.val = j.val + 1
              · simp [Fin.val_castSucc, hteq]
              · simp only [Fin.val_castSucc, htj, hteq, dite_false, ↓reduceIte]
                rw [faceFun_last_pos A hi2 _ (by dsimp; omega)]
                exact congrArg a (Fin.ext (by simp))
      · have hsr' : s ⟨(Fin.last (m + 2)).val - 1, by omega⟩ ≠ r 0 := by
          intro h; apply hsr; convert h using 2; exact Fin.ext (by simp [Fin.last])
        rw [ite_eq_right_iff.mpr (fun h => absurd h hsr'),
          ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcm), map_zero]
      by_cases hsr : s (Fin.last (m + 1)) = r 0
      · have hncm' : ¬ chainMatch (⟨j.val, by omega⟩ : Fin (m + 1)) _ _ :=
          fun h => hcm (hcm_iff.mpr h)
        rw [ite_eq_left_iff.mpr (fun h => absurd hsr h), moritaHomotopyTerm_matrixSingleTprod,
          ite_eq_right_iff.mpr fun h => absurd h hncm']
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]

/-- Simplicial homotopy identity (H3): `d_{j+1} ∘ h_j = d_{j+1} ∘ h_{j+1}` for `j < n`. -/
theorem face_comp_moritaHomotopyTerm_diag (i₀ : ι) (n : ℕ) (j : Fin n) :
    (faceMap k (Matrix ι ι A) j.castSucc.succ).comp (moritaHomotopyTerm k A i₀ n j.castSucc) =
      (faceMap k (Matrix ι ι A) j.castSucc.succ).comp (moritaHomotopyTerm k A i₀ n j.succ) := by
  apply matrix_piTensorProduct_ext k A
  intro r s a
  have hi : j.castSucc.succ.val < n + 1 := by simp
  simp only [LinearMap.comp_apply, moritaHomotopyTerm_matrixSingleTprod]
  have hcm_succ_iff : chainMatch j.succ r s ↔
      chainMatch j.castSucc r s ∧ s j.castSucc = r j.succ := by
    constructor
    · intro h
      refine ⟨fun t => h ⟨t.val, by simp; omega⟩, ?_⟩
      have h1 := h ⟨j.val, by simp⟩
      exact h1
    · rintro ⟨h1, h2⟩ t
      have htlt : t.val < j.val + 1 := t.isLt
      by_cases htj : t.val < j.val
      · exact h1 ⟨t.val, htj⟩
      · have ht_eq : t.val = j.val := by omega
        convert h2 using 1
        · exact congrArg s (Fin.ext (by simp [ht_eq]))
        · exact congrArg r (Fin.ext (by simp [ht_eq]))
  by_cases hcm : chainMatch j.castSucc r s
  · rw [ite_eq_left_iff.mpr (fun h => absurd hcm h), faceMap_matrixSingleTprod_lt k A hi]
    have hnl : ¬ (j.val + 1 ≤ j.val) := by omega
    have hne0 : j.val + 1 + 1 ≠ 0 := by omega
    have hnl1 : ¬ (j.val + 1 + 1 ≤ j.val + 1) := by omega
    simp only [Fin.val_succ, Fin.val_castSucc, hnl, hne0, hnl1, ↓reduceIte]
    by_cases hsr : s j.castSucc = r j.succ
    · have hcm_succ : chainMatch j.succ r s := hcm_succ_iff.mpr ⟨hcm, hsr⟩
      have hsr' : s j.castSucc = r ⟨j.val + 1 + 1 - 1, by omega⟩ := by
        convert hsr using 2; exact Fin.ext (by simp)
      rw [ite_eq_left_iff.mpr (fun h => absurd hsr' h),
        ite_eq_left_iff.mpr (fun h => absurd hcm_succ h),
        faceMap_matrixSingleTprod_lt k A hi]
      have h1 : j.val + 1 ≤ j.val + 1 := le_rfl
      have h2 : j.val + 1 + 1 ≤ j.val + 1 + 1 := le_rfl
      simp only [Fin.val_succ, Fin.val_castSucc, h1, h2, hne0, ↓reduceIte]
      refine matrixSingleTprod_congr k A (fun t => ?_) (fun t => ?_) (fun t => ?_)
      · by_cases ht0 : t.val = 0
        · simp [ht0]
        · by_cases htj : t.val ≤ j.val + 1
          · simp [ht0, htj, show t.val ≤ j.val + 1 + 1 by omega]
          · simp [ht0, htj, show ¬ t.val + 1 ≤ j.val + 1 by omega,
              show ¬ t.val + 1 ≤ j.val + 1 + 1 by omega]
      · rcases lt_trichotomy t.val (j.val + 1) with htj | htj | htj
        · simp [htj, show t.val ≤ j.val by omega, show t.val ≤ j.val + 1 by omega]
        · have h1 : ¬ j.val + 1 + 1 ≤ j.val := by omega
          have h2 : j.val + 1 + 1 ≠ j.val + 1 := by omega
          simp only [htj, lt_irrefl, h1, h2, hnl1, ↓reduceIte]
          exact congrArg s (Fin.ext (by simp [Fin.val_succ]))
        · simp [show ¬ t.val < j.val + 1 by omega,
            show ¬ t.val + 1 ≤ j.val by omega,
            show ¬ t.val + 1 ≤ j.val + 1 by omega,
            show t.val ≠ j.val by omega,
            show t.val ≠ j.val + 1 by omega]
      · rcases lt_trichotomy t.val (j.val + 1) with htj | htj | htj
        · rw [faceFun_lt_of_lt A hi _ (by simp; omega), faceFun_lt_of_lt A hi _ (by simp; omega)]
          simp [show t.val ≤ j.val by omega, show t.val ≤ j.val + 1 by omega]
        · rw [faceFun_lt_of_eq A hi _ (by simp only [Fin.val_succ, Fin.val_castSucc]; exact htj),
            faceFun_lt_of_eq A hi _ (by simp only [Fin.val_succ, Fin.val_castSucc]; exact htj)]
          simp only [Fin.val_succ, Fin.val_castSucc, hnl, hnl1, h1, dite_true, dite_false,
            ↓reduceIte, show ¬ j.val + 1 + 1 ≤ j.val by omega,
            show j.val + 1 + 1 ≠ j.val + 1 by omega, one_mul, mul_one]
          exact congrArg a (Fin.ext (by simp))
        · rw [faceFun_lt_of_gt A hi _ (by simp; omega), faceFun_lt_of_gt A hi _ (by simp; omega)]
          simp [show ¬ t.val + 1 ≤ j.val by omega,
            show ¬ t.val + 1 ≤ j.val + 1 by omega,
            show t.val ≠ j.val by omega,
            show t.val ≠ j.val + 1 by omega]
    · have hncm_succ : ¬ chainMatch j.succ r s := fun h => hsr (hcm_succ_iff.mp h).2
      have hsr' : s j.castSucc ≠ r ⟨j.val + 1 + 1 - 1, by omega⟩ := by
        intro h; apply hsr; convert h using 2; exact Fin.ext (by simp)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hsr'),
        ite_eq_right_iff.mpr (fun h => absurd h hncm_succ), map_zero]
  · have hncm_succ : ¬ chainMatch j.succ r s := fun h => hcm (hcm_succ_iff.mp h).1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hcm),
      ite_eq_right_iff.mpr (fun h => absurd h hncm_succ), map_zero]

/-- Dennis–Igusa chain homotopy identity in degree 0:
`b_0 ∘ h_0 = id - cornerIncl i₀ 0 ∘ cotraceMap 0`. -/
theorem morita_homotopy_identity_zero (i₀ : ι) :
    (hochschildBoundary k (Matrix ι ι A) 0).comp (moritaHomotopy k A i₀ 0) =
      LinearMap.id - (cornerIncl k A i₀ 0).comp (cotraceMap k A ι 0) := by
  have hmain := presimplicial_homotopy_eq (moritaHomotopyTerm k A i₀)
    (face_comp_moritaHomotopyTerm_lt k A i₀)
    (face_comp_moritaHomotopyTerm_gt k A i₀)
    (face_comp_moritaHomotopyTerm_diag k A i₀)
  dsimp only at hmain
  change (hochschildBoundary k (Matrix ι ι A) 0).comp (moritaHomotopy k A i₀ 0) = _
  rw [moritaHomotopy, hmain.1, face_zero_comp_moritaHomotopyTerm_zero k A i₀ 0]
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h1, h0, face_last_comp_moritaHomotopyTerm_last k A i₀ 0]

/-- Dennis–Igusa chain homotopy identity in positive degrees:
`b_{m+1} ∘ h_{m+1} + h_m ∘ b_m = id - cornerIncl i₀ (m + 1) ∘ cotraceMap (m + 1)`. -/
theorem morita_homotopy_identity (i₀ : ι) (m : ℕ) :
    (hochschildBoundary k (Matrix ι ι A) (m + 1)).comp (moritaHomotopy k A i₀ (m + 1)) +
      (moritaHomotopy k A i₀ m).comp (hochschildBoundary k (Matrix ι ι A) m) =
      LinearMap.id - (cornerIncl k A i₀ (m + 1)).comp (cotraceMap k A ι (m + 1)) := by
  have hmain := presimplicial_homotopy_eq (moritaHomotopyTerm k A i₀)
    (face_comp_moritaHomotopyTerm_lt k A i₀)
    (face_comp_moritaHomotopyTerm_gt k A i₀)
    (face_comp_moritaHomotopyTerm_diag k A i₀)
  dsimp only at hmain
  rw [moritaHomotopy, moritaHomotopy, hmain.2 m,
    face_zero_comp_moritaHomotopyTerm_zero k A i₀ (m + 1),
    face_last_comp_moritaHomotopyTerm_last k A i₀ (m + 1)]

end MatrixMaps

end ExoticS4.Hochschild.MatrixMorita
