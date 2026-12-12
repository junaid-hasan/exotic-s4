module

public import ExoticS4.Lib.Homological.Hochschild.MatrixMorita.Trace

/-!
# Dennis–Igusa homotopy operators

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

/-! ### Section 3: Dennis–Igusa Chain Homotopy (`moritaHomotopy`) -/

/-- Tuple action of the `j`-th Dennis–Igusa homotopy term for index sequence
`α : Fin (j.val + 2) → ι`. -/
def moritaHomotopyFun (i₀ : ι) {n : ℕ} (j : Fin (n + 1)) (α : Fin (j.val + 2) → ι)
    (M : Fin (n + 1) → Matrix ι ι A) : Fin (n + 2) → Matrix ι ι A :=
  fun t =>
    if ht0 : t.val = 0 then
      Matrix.single (α 0) i₀ (M 0 (α 0) (α ⟨1, by omega⟩))
    else if htj : t.val ≤ j.val then
      Matrix.single i₀ i₀ (M ⟨t.val, by omega⟩ (α ⟨t.val, by omega⟩) (α ⟨t.val + 1, by omega⟩))
    else if t.val = j.val + 1 then
      Matrix.single i₀ (α (Fin.last (j.val + 1))) 1
    else
      M ⟨t.val - 1, by omega⟩

omit [Fintype ι] in
theorem moritaHomotopyFun_zero (i₀ : ι) {n : ℕ} (j : Fin (n + 1)) (α : Fin (j.val + 2) → ι)
    (M : Fin (n + 1) → Matrix ι ι A) {t : Fin (n + 2)} (ht : t.val = 0) :
    moritaHomotopyFun A i₀ j α M t =
      Matrix.single (α 0) i₀ (M 0 (α 0) (α ⟨1, by omega⟩)) := by
  simp [moritaHomotopyFun, ht]

omit [Fintype ι] in
theorem moritaHomotopyFun_mid (i₀ : ι) {n : ℕ} (j : Fin (n + 1)) (α : Fin (j.val + 2) → ι)
    (M : Fin (n + 1) → Matrix ι ι A) {t : Fin (n + 2)} (ht0 : t.val ≠ 0) (htj : t.val ≤ j.val) :
    moritaHomotopyFun A i₀ j α M t =
      Matrix.single i₀ i₀
        (M ⟨t.val, by omega⟩ (α ⟨t.val, by omega⟩) (α ⟨t.val + 1, by omega⟩)) := by
  simp [moritaHomotopyFun, ht0, htj]

omit [Fintype ι] in
theorem moritaHomotopyFun_ins (i₀ : ι) {n : ℕ} (j : Fin (n + 1)) (α : Fin (j.val + 2) → ι)
    (M : Fin (n + 1) → Matrix ι ι A) {t : Fin (n + 2)} (ht : t.val = j.val + 1) :
    moritaHomotopyFun A i₀ j α M t = Matrix.single i₀ (α (Fin.last (j.val + 1))) 1 := by
  have h2 : ¬ t.val ≤ j.val := by omega
  simp [moritaHomotopyFun, ht]

omit [Fintype ι] in
theorem moritaHomotopyFun_gt (i₀ : ι) {n : ℕ} (j : Fin (n + 1)) (α : Fin (j.val + 2) → ι)
    (M : Fin (n + 1) → Matrix ι ι A) {t : Fin (n + 2)} (ht : j.val + 1 < t.val) :
    moritaHomotopyFun A i₀ j α M t = M ⟨t.val - 1, by omega⟩ := by
  have h1 : t.val ≠ 0 := by omega
  have h2 : ¬ t.val ≤ j.val := by omega
  have h3 : t.val ≠ j.val + 1 := by omega
  simp [moritaHomotopyFun, h1, h2, h3]

/-- The `j`-th Dennis–Igusa presimplicial homotopy operator
`h_j : C_n(M_ι(A)) →ₗ[k] C_{n+1}(M_ι(A))`. -/
def moritaHomotopyTerm (i₀ : ι) (n : ℕ) (j : Fin (n + 1)) :
    HochschildChain k (Matrix ι ι A) n →ₗ[k] HochschildChain k (Matrix ι ι A) (n + 1) :=
  ∑ α : Fin (j.val + 2) → ι,
    liftMkMultilinear (moritaHomotopyFun A i₀ j α) fun m p => by
      by_cases hp0 : p.val = 0
      · refine ⟨0, { toFun := fun X => Matrix.single (α 0) i₀ (X (α 0) (α ⟨1, by omega⟩))
                     map_add' := fun _ _ => by simp [Matrix.single_add]
                     map_smul' := fun _ _ => by simp }, fun z => ?_⟩
        funext t
        by_cases ht0 : t.val = 0
        · have ht_eq : t = 0 := Fin.ext ht0
          have hp_eq : (0 : Fin (n + 1)) = p := Fin.ext hp0.symm
          rw [moritaHomotopyFun_zero A i₀ j α _ ht0, ht_eq, Function.update_self, hp_eq,
            Function.update_self]
          rfl
        · have ht_ne : t ≠ 0 := fun h => ht0 (congrArg Fin.val h)
          by_cases htj : t.val ≤ j.val
          · have hp_ne : (⟨t.val, by omega⟩ : Fin (n + 1)) ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [moritaHomotopyFun_mid A i₀ j α _ ht0 htj, Function.update_of_ne ht_ne,
              moritaHomotopyFun_mid A i₀ j α _ ht0 htj, Function.update_of_ne hp_ne]
          · by_cases hteq : t.val = j.val + 1
            · rw [moritaHomotopyFun_ins A i₀ j α _ hteq, Function.update_of_ne ht_ne,
                moritaHomotopyFun_ins A i₀ j α _ hteq]
            · have htgt : j.val + 1 < t.val := by omega
              have hp_ne : (⟨t.val - 1, by omega⟩ : Fin (n + 1)) ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [moritaHomotopyFun_gt A i₀ j α _ htgt, Function.update_of_ne ht_ne,
                moritaHomotopyFun_gt A i₀ j α _ htgt, Function.update_of_ne hp_ne]
      · by_cases hpj : p.val ≤ j.val
        · refine ⟨⟨p.val, by omega⟩,
            { toFun := fun X => Matrix.single i₀ i₀ (X (α ⟨p.val, by omega⟩)
                (α ⟨p.val + 1, by omega⟩))
              map_add' := fun _ _ => by simp [Matrix.single_add]
              map_smul' := fun _ _ => by simp }, fun z => ?_⟩
          funext t
          by_cases ht0 : t.val = 0
          · have ht_ne : t ≠ ⟨p.val, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hp_ne : (0 : Fin (n + 1)) ≠ p := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            rw [moritaHomotopyFun_zero A i₀ j α _ ht0, Function.update_of_ne ht_ne,
              moritaHomotopyFun_zero A i₀ j α _ ht0, Function.update_of_ne hp_ne]
          · by_cases htj : t.val ≤ j.val
            · rw [moritaHomotopyFun_mid A i₀ j α _ ht0 htj]
              by_cases htp : t = ⟨p.val, by omega⟩
              · have hp_eq : (⟨t.val, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by
                  have := congrArg Fin.val htp; dsimp at this ⊢; exact this)
                have htv : t.val = p.val := congrArg Fin.val htp
                rw [hp_eq, Function.update_self]
                simp only [htp, Function.update_self, LinearMap.coe_mk, AddHom.coe_mk]
              · have hp_ne : (⟨t.val, by omega⟩ : Fin (n + 1)) ≠ p := fun h => htp (Fin.ext (by
                  have := congrArg Fin.val h; dsimp at this ⊢; exact this))
                rw [Function.update_of_ne htp, moritaHomotopyFun_mid A i₀ j α _ ht0 htj,
                  Function.update_of_ne hp_ne]
            · by_cases hteq : t.val = j.val + 1
              · have ht_ne : t ≠ ⟨p.val, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                rw [moritaHomotopyFun_ins A i₀ j α _ hteq, Function.update_of_ne ht_ne,
                  moritaHomotopyFun_ins A i₀ j α _ hteq]
              · have htgt : j.val + 1 < t.val := by omega
                have ht_ne : t ≠ ⟨p.val, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                have hp_ne : (⟨t.val - 1, by omega⟩ : Fin (n + 1)) ≠ p := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                rw [moritaHomotopyFun_gt A i₀ j α _ htgt, Function.update_of_ne ht_ne,
                  moritaHomotopyFun_gt A i₀ j α _ htgt, Function.update_of_ne hp_ne]
        · refine ⟨⟨p.val + 1, by omega⟩, LinearMap.id, fun z => ?_⟩
          funext t
          by_cases ht0 : t.val = 0
          · have ht_ne : t ≠ ⟨p.val + 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hp_ne : (0 : Fin (n + 1)) ≠ p := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            rw [moritaHomotopyFun_zero A i₀ j α _ ht0, Function.update_of_ne ht_ne,
              moritaHomotopyFun_zero A i₀ j α _ ht0, Function.update_of_ne hp_ne]
          · by_cases htj : t.val ≤ j.val
            · have ht_ne : t ≠ ⟨p.val + 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hp_ne : (⟨t.val, by omega⟩ : Fin (n + 1)) ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [moritaHomotopyFun_mid A i₀ j α _ ht0 htj, Function.update_of_ne ht_ne,
                moritaHomotopyFun_mid A i₀ j α _ ht0 htj, Function.update_of_ne hp_ne]
            · by_cases hteq : t.val = j.val + 1
              · have ht_ne : t ≠ ⟨p.val + 1, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                rw [moritaHomotopyFun_ins A i₀ j α _ hteq, Function.update_of_ne ht_ne,
                  moritaHomotopyFun_ins A i₀ j α _ hteq]
              · have htgt : j.val + 1 < t.val := by omega
                rw [moritaHomotopyFun_gt A i₀ j α _ htgt]
                by_cases htp : t = ⟨p.val + 1, by omega⟩
                · have hp_eq : (⟨t.val - 1, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by
                    have := congrArg Fin.val htp; dsimp at this ⊢; omega)
                  rw [hp_eq, htp]; simp
                · have hp_ne : (⟨t.val - 1, by omega⟩ : Fin (n + 1)) ≠ p := fun h =>
                    htp (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
                  rw [Function.update_of_ne htp, moritaHomotopyFun_gt A i₀ j α _ htgt,
                    Function.update_of_ne hp_ne]

@[simp]
theorem moritaHomotopyTerm_tprod (i₀ : ι) {n : ℕ} (j : Fin (n + 1))
    (M : Fin (n + 1) → Matrix ι ι A) :
    moritaHomotopyTerm k A i₀ n j (PiTensorProduct.tprod k M) =
      ∑ α : Fin (j.val + 2) → ι, PiTensorProduct.tprod k (moritaHomotopyFun A i₀ j α M) := by
  simp [moritaHomotopyTerm, LinearMap.sum_apply]

/-- The Dennis–Igusa chain homotopy `h_n = ∑_{j=0}^n (-1)^j • h_{n, j}`. -/
def moritaHomotopy (i₀ : ι) (n : ℕ) :
    HochschildChain k (Matrix ι ι A) n →ₗ[k] HochschildChain k (Matrix ι ι A) (n + 1) :=
  ∑ j : Fin (n + 1), ((-1 : k) ^ j.val) • moritaHomotopyTerm k A i₀ n j

/-- Initial chain-matching condition `s_0 = r_1 ∧ ⋯ ∧ s_{j-1} = r_j`. -/
def chainMatch {n : ℕ} (j : Fin (n + 1)) (r s : Fin (n + 1) → ι) : Prop :=
  ∀ t : Fin j.val, s ⟨t.val, by omega⟩ = r ⟨t.val + 1, by omega⟩

instance instDecidableChainMatch {n : ℕ} (j : Fin (n + 1)) (r s : Fin (n + 1) → ι) :
    Decidable (chainMatch j r s) :=
  Fintype.decidableForallFintype

/-- Explicit evaluation of `moritaHomotopyTerm` on an elementary matrix pure tensor. -/
theorem moritaHomotopyTerm_matrixSingleTprod (i₀ : ι) {n : ℕ} (j : Fin (n + 1))
    (r s : Fin (n + 1) → ι) (a : Fin (n + 1) → A) :
    moritaHomotopyTerm k A i₀ n j (matrixSingleTprod k A r s a) =
      if chainMatch j r s then
        matrixSingleTprod k A
          (fun t => if t.val = 0 then r 0 else if t.val ≤ j.val + 1 then i₀
            else r ⟨t.val - 1, by omega⟩)
          (fun t => if t.val ≤ j.val then i₀ else if t.val = j.val + 1 then s j
            else s ⟨t.val - 1, by omega⟩)
          (fun t => if ht : t.val ≤ j.val then a ⟨t.val, by omega⟩
            else if t.val = j.val + 1 then 1 else a ⟨t.val - 1, by omega⟩)
      else 0 := by
  rw [matrixSingleTprod, moritaHomotopyTerm_tprod]
  let M : Fin (n + 1) → Matrix ι ι A := fun t => Matrix.single (r t) (s t) (a t)
  by_cases hcm : chainMatch j r s
  · simp only [hcm, ↓reduceIte, matrixSingleTprod]
    let α₀ : Fin (j.val + 2) → ι := fun u =>
      if hu : u.val ≤ j.val then r ⟨u.val, by omega⟩ else s j
    rw [Finset.sum_eq_single α₀]
    · exact congrArg (PiTensorProduct.tprod k) (funext fun t => by
        by_cases ht0 : t.val = 0
        · have hα0 : α₀ 0 = r 0 := by simp [α₀]
          have hα1 : α₀ ⟨1, by omega⟩ = s 0 := by
            by_cases hj0 : j.val = 0
            · have hj_eq : j = 0 := Fin.ext hj0
              simp [α₀, hj_eq]
            · have hle : (1 : ℕ) ≤ j.val := by omega
              have h1 := hcm ⟨0, by omega⟩
              simpa [α₀, hle] using h1.symm
          rw [moritaHomotopyFun_zero A i₀ j α₀ M ht0]
          simp only [ht0, ↓reduceIte, M, hα0, hα1, Matrix.single_apply_same]
          rfl
        · by_cases htj : t.val ≤ j.val
          · have hle1 : t.val ≤ j.val + 1 := by omega
            have hαt : α₀ ⟨t.val, by omega⟩ = r ⟨t.val, by omega⟩ := by simp [α₀, htj]
            have hαt1 : α₀ ⟨t.val + 1, by omega⟩ = s ⟨t.val, by omega⟩ := by
              by_cases htj' : t.val + 1 ≤ j.val
              · have h1 := hcm ⟨t.val, by omega⟩
                simpa [α₀, htj'] using h1.symm
              · have ht_eq : (⟨t.val, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
                simp [α₀, htj', ht_eq]
            rw [moritaHomotopyFun_mid A i₀ j α₀ M ht0 htj]
            simp only [ht0, ↓reduceIte, dite_true, hle1, htj, M, hαt, hαt1,
              Matrix.single_apply_same]
          · by_cases hteq : t.val = j.val + 1
            · have hαlast : α₀ (Fin.last (j.val + 1)) = s j := by simp [α₀, Fin.last]
              rw [moritaHomotopyFun_ins A i₀ j α₀ M hteq]
              simp [hteq, hαlast]
            · have htgt : j.val + 1 < t.val := by omega
              have hnle1 : ¬ t.val ≤ j.val + 1 := by omega
              rw [moritaHomotopyFun_gt A i₀ j α₀ M htgt]
              simp [ht0, hnle1, htj, hteq, M])
    · intro α _ hne
      have hex : ∃ u : Fin (j.val + 2), α u ≠ α₀ u := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨u, hu⟩ := hex
      by_cases huj : u.val ≤ j.val
      · have hne_r : α u ≠ r ⟨u.val, by omega⟩ := by simpa [α₀, huj] using hu
        refine (PiTensorProduct.tprod k).map_coord_zero ⟨u.val, by omega⟩ ?_
        by_cases hu0 : u.val = 0
        · rw [moritaHomotopyFun_zero A i₀ j α M hu0]
          have hα0 : α 0 = α u := congrArg α (Fin.ext hu0.symm)
          have hr0 : r 0 = r ⟨u.val, by omega⟩ := congrArg r (Fin.ext hu0.symm)
          have hne0 : r 0 ≠ α 0 := by rw [hα0, hr0]; exact hne_r.symm
          simp [M, hne0]
        · rw [moritaHomotopyFun_mid A i₀ j α M hu0 huj]
          have hne' : r ⟨u.val, by omega⟩ ≠ α ⟨u.val, by omega⟩ := fun h => hne_r h.symm
          simp [M, hne']
      · have hu_last : u = Fin.last (j.val + 1) := Fin.ext (by simp [Fin.last]; omega)
        have hne_s : α (Fin.last (j.val + 1)) ≠ s j := by
          simpa [α₀, hu_last, Fin.last] using hu
        refine (PiTensorProduct.tprod k).map_coord_zero ⟨j.val, by omega⟩ ?_
        by_cases hj0 : j.val = 0
        · rw [moritaHomotopyFun_zero A i₀ j α M hj0]
          have hα1 : α 1 = α (Fin.last (j.val + 1)) :=
            congrArg α (Fin.ext (by simp [Fin.last, hj0]))
          have hs0 : s 0 = s j := congrArg s (Fin.ext hj0.symm)
          have hne' : s 0 ≠ α 1 := by rw [hα1, hs0]; exact hne_s.symm
          have h1eq : (⟨1, by omega⟩ : Fin (j.val + 2)) = 1 :=
            Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < j.val + 2)])
          rw [h1eq]
          simp [M, hne']
        · rw [moritaHomotopyFun_mid A i₀ j α M hj0 le_rfl]
          have hne' : s ⟨j.val, by omega⟩ ≠ α ⟨j.val + 1, by omega⟩ := by
            intro h; apply hne_s
            have h1 : α ⟨j.val + 1, by omega⟩ = α (Fin.last (j.val + 1)) :=
              congrArg α (Fin.ext (by simp [Fin.last]))
            rw [← h1, ← h]
          simp [M, hne']
    · intro h; exact absurd (Finset.mem_univ α₀) h
  · simp only [hcm, ↓reduceIte]
    refine Finset.sum_eq_zero fun α _ => ?_
    unfold chainMatch at hcm
    push Not at hcm
    obtain ⟨u, hu⟩ := hcm
    by_cases hαs : α ⟨u.val + 1, by omega⟩ = s ⟨u.val, by omega⟩
    · have hne : r ⟨u.val + 1, by omega⟩ ≠ α ⟨u.val + 1, by omega⟩ :=
        fun h => hu (hαs.symm.trans h.symm)
      refine (PiTensorProduct.tprod k).map_coord_zero ⟨u.val + 1, by omega⟩ ?_
      rw [moritaHomotopyFun_mid A i₀ j α M (by dsimp; omega) (by dsimp; omega)]
      simp [M, hne]
    · refine (PiTensorProduct.tprod k).map_coord_zero ⟨u.val, by omega⟩ ?_
      by_cases hu0 : u.val = 0
      · rw [moritaHomotopyFun_zero A i₀ j α M hu0]
        have h1eq : (⟨1, by omega⟩ : Fin (j.val + 2)) = 1 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < j.val + 2)])
        have h1 : α 1 = α ⟨u.val + 1, by omega⟩ :=
          congrArg α (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < j.val + 2), hu0]))
        have h2 : s 0 = s ⟨u.val, by omega⟩ := congrArg s (Fin.ext hu0.symm)
        have hne : s 0 ≠ α 1 := by rw [h1, h2]; exact Ne.symm hαs
        rw [h1eq]
        simp [M, hne]
      · rw [moritaHomotopyFun_mid A i₀ j α M hu0 (by dsimp; omega)]
        simp [M, Ne.symm hαs]

/-- Simplicial homotopy endpoint 1: `d_0 ∘ h_0 = id`. -/
theorem face_zero_comp_moritaHomotopyTerm_zero (i₀ : ι) (n : ℕ) :
    (faceMap k (Matrix ι ι A) 0).comp (moritaHomotopyTerm k A i₀ n 0) = LinearMap.id := by
  apply matrix_piTensorProduct_ext k A
  intro r s a
  simp only [LinearMap.comp_apply, LinearMap.id_apply, moritaHomotopyTerm_matrixSingleTprod]
  have hcm : chainMatch (0 : Fin (n + 1)) r s := fun t => Fin.elim0 t
  simp only [hcm, ↓reduceIte]
  have h0lt : (0 : Fin (n + 2)).val < n + 1 := by simp only [Fin.val_zero]; omega
  rw [faceMap_matrixSingleTprod_lt k A h0lt, ite_eq_left_iff.mpr (by simp)]
  refine matrixSingleTprod_congr k A (fun t => ?_) (fun t => ?_) (fun t => ?_)
  · by_cases ht0 : t.val = 0
    · simp only [Fin.val_zero, ht0, le_refl, ↓reduceIte, Fin.val_castSucc]
      exact congrArg r (Fin.ext ht0.symm)
    · simp [ht0]
  · by_cases ht0 : t.val = 0
    · simp only [Fin.val_zero, ht0, lt_irrefl, ↓reduceIte, Fin.val_succ, zero_add]
      exact congrArg s (Fin.ext ht0.symm)
    · simp [ht0]
  · by_cases ht0 : t.val = 0
    · rw [faceFun_lt_of_eq A h0lt _ (by simp [ht0])]
      have h1 : (0 : ℕ) ≤ 0 := le_rfl
      have h2 : ¬ ((0 : ℕ) + 1 ≤ 0) := Nat.not_succ_le_zero 0
      simp only [Fin.val_zero, h1, h2, dite_false, ↓reduceIte, mul_one]
      exact congrArg a (Fin.ext ht0.symm)
    · rw [faceFun_lt_of_gt A h0lt _ (by simp only [Fin.val_zero]; omega)]
      have h1 : ¬ (t.val + 1 ≤ 0) := by omega
      have h2 : t.val + 1 ≠ 1 := by omega
      simp only [Fin.val_succ, Fin.val_zero, h1, h2, ↓reduceDIte, ↓reduceIte]
      exact congrArg a (Fin.ext (by simp))


end MatrixMaps

end ExoticS4.Hochschild.MatrixMorita
