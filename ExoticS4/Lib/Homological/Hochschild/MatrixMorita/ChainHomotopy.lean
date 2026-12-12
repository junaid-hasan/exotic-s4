module

public import ExoticS4.Lib.Homological.Hochschild.MatrixMorita.Complex

/-!
# Hochschild chain maps, homotopies and degree zero

Given an associative algebra over a commutative ring, these constructions concern
ordinary Hochschild homology. They supply algebraic results relevant to the
Hochschild chains in X 1754–1768; no comparison with the geometric complexes is asserted.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.MatrixMorita

open scoped BigOperators TensorProduct

section Complex

variable (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k A]

/-! ### Abstract Chain Maps and Presimplicial Homotopies -/

section ChainMaps

variable {k} {A}
variable {B : Type*} [Ring B] [Algebra k B] {C : Type*} [Ring C] [Algebra k C]

/-- A chain map between Hochschild complexes induces a `k`-linear map on `HH`. -/
def inducedHHMap
    (f : ∀ n, HochschildChain k A n →ₗ[k] HochschildChain k B n)
    (hf : ∀ n, (hochschildBoundary k B n).comp (f (n + 1)) =
      (f n).comp (hochschildBoundary k A n))
    (n : ℕ) : HH k A n →ₗ[k] HH k B n :=
  Submodule.mapQ
    ((hochschildBoundaries k A n).comap (hochschildCycles k A n).subtype)
    ((hochschildBoundaries k B n).comap (hochschildCycles k B n).subtype)
    ((f n).restrict fun x hx => by
      cases n with
      | zero => trivial
      | succ m =>
        change hochschildBoundary k B m (f (m + 1) x) = 0
        have h := LinearMap.congr_fun (hf m) x
        simp only [LinearMap.comp_apply] at h
        rw [h, show hochschildBoundary k A m x = 0 from hx, map_zero])
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.restrict_apply]
      change f n x ∈ LinearMap.range (hochschildBoundary k B n)
      refine ⟨f (n + 1) y, ?_⟩
      have h := LinearMap.congr_fun (hf n) y
      simp only [LinearMap.comp_apply] at h
      rw [h, hy]
      rfl)

@[simp]
theorem inducedHHMap_mk
    (f : ∀ n, HochschildChain k A n →ₗ[k] HochschildChain k B n)
    (hf : ∀ n, (hochschildBoundary k B n).comp (f (n + 1)) =
      (f n).comp (hochschildBoundary k A n))
    {n : ℕ} (z : hochschildCycles k A n) :
    inducedHHMap f hf n (HH.mk k A z) =
      HH.mk k B ⟨f n z.val, by
        cases n with
        | zero => trivial
        | succ m =>
          change hochschildBoundary k B m (f (m + 1) z.val) = 0
          have h := LinearMap.congr_fun (hf m) z.val
          simp only [LinearMap.comp_apply] at h
          rw [h, show hochschildBoundary k A m z.val = 0 from z.property, map_zero]⟩ := rfl

theorem inducedHHMap_id (n : ℕ) :
    inducedHHMap (fun m => (LinearMap.id : HochschildChain k A m →ₗ[k] _))
      (fun _ => by simp) n = LinearMap.id := by
  ext ⟨x, hx⟩
  rfl

theorem inducedHHMap_comp
    (g : ∀ n, HochschildChain k B n →ₗ[k] HochschildChain k C n)
    (hg : ∀ n, (hochschildBoundary k C n).comp (g (n + 1)) =
      (g n).comp (hochschildBoundary k B n))
    (f : ∀ n, HochschildChain k A n →ₗ[k] HochschildChain k B n)
    (hf : ∀ n, (hochschildBoundary k B n).comp (f (n + 1)) =
      (f n).comp (hochschildBoundary k A n))
    (n : ℕ) :
    (inducedHHMap g hg n).comp (inducedHHMap f hf n) =
      inducedHHMap (fun m => (g m).comp (f m))
        (fun m => by rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf,
          ← LinearMap.comp_assoc]) n := by
  ext ⟨x, hx⟩
  rfl

/-- Chain-homotopic chain maps induce the same map on Hochschild homology `HH`. -/
theorem inducedHHMap_eq_of_homotopy
    (f g : ∀ n, HochschildChain k A n →ₗ[k] HochschildChain k B n)
    (hf : ∀ n, (hochschildBoundary k B n).comp (f (n + 1)) =
      (f n).comp (hochschildBoundary k A n))
    (hg : ∀ n, (hochschildBoundary k B n).comp (g (n + 1)) =
      (g n).comp (hochschildBoundary k A n))
    (H : ∀ n, HochschildChain k A n →ₗ[k] HochschildChain k B (n + 1))
    (h0 : (hochschildBoundary k B 0).comp (H 0) = f 0 - g 0)
    (hsucc : ∀ m, (hochschildBoundary k B (m + 1)).comp (H (m + 1)) +
      (H m).comp (hochschildBoundary k A m) = f (m + 1) - g (m + 1))
    (n : ℕ) :
    inducedHHMap f hf n = inducedHHMap g hg n := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q fun z => ?_
  change inducedHHMap f hf n (HH.mk k A z) = inducedHHMap g hg n (HH.mk k A z)
  rw [inducedHHMap_mk, inducedHHMap_mk, HH.mk_eq_mk_iff]
  cases n with
  | zero =>
    refine ⟨H 0 z.val, ?_⟩
    have h := LinearMap.congr_fun h0 z.val
    simpa [LinearMap.comp_apply, LinearMap.sub_apply] using h
  | succ m =>
    refine ⟨H (m + 1) z.val, ?_⟩
    have h := LinearMap.congr_fun (hsucc m) z.val
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at h
    have hz : hochschildBoundary k A m z.val = 0 := z.property
    rw [hz, map_zero, add_zero] at h
    exact h

/-- Abstract presimplicial homotopy theorem: if operators `h n j : C_n(A) →ₗ[k] C_{n+1}(A)`
satisfy the presimplicial homotopy identities (H1), (H2), (H3), then the alternating sum
`H n = ∑ j, (-1)^j • h n j` satisfies `b ∘ H + H ∘ b = d_0 ∘ h_0 - d_{n+1} ∘ h_n`. -/
theorem presimplicial_homotopy_eq
    (h : ∀ n, Fin (n + 1) → HochschildChain k A n →ₗ[k] HochschildChain k A (n + 1))
    (h_lt : ∀ (m : ℕ) (i : Fin (m + 3)) (j : Fin (m + 2)) (_ : i.val < j.val),
      (faceMap k A i).comp (h (m + 1) j) =
        (h m ⟨j.val - 1, by omega⟩).comp (faceMap k A ⟨i.val, by omega⟩))
    (h_gt : ∀ (m : ℕ) (i : Fin (m + 3)) (j : Fin (m + 2)) (_ : j.val + 1 < i.val),
      (faceMap k A i).comp (h (m + 1) j) =
        (h m ⟨j.val, by omega⟩).comp (faceMap k A ⟨i.val - 1, by omega⟩))
    (h_diag : ∀ (n : ℕ) (j : Fin n),
      (faceMap k A j.castSucc.succ).comp (h n j.castSucc) =
        (faceMap k A j.castSucc.succ).comp (h n j.succ)) :
    let H : ∀ n, HochschildChain k A n →ₗ[k] HochschildChain k A (n + 1) :=
      fun n => ∑ j : Fin (n + 1), ((-1 : k) ^ j.val) • h n j
    ((hochschildBoundary k A 0).comp (H 0) =
      (faceMap k A 0).comp (h 0 0) - (faceMap k A 1).comp (h 0 0)) ∧
    (∀ m, (hochschildBoundary k A (m + 1)).comp (H (m + 1)) +
      (H m).comp (hochschildBoundary k A m) =
      (faceMap k A 0).comp (h (m + 1) 0) -
        (faceMap k A (Fin.last (m + 2))).comp (h (m + 1) (Fin.last (m + 1)))) := by
  intro H
  constructor
  · apply LinearMap.ext; intro x
    simp [H, hochschildBoundary_apply, Fin.sum_univ_two, sub_eq_add_neg]
  · intro m
    apply LinearMap.ext; intro x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      hochschildBoundary_apply, H, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 2)))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 2)))),
      ← Finset.sum_product', ← Finset.sum_product',
      Finset.univ_product_univ, Finset.univ_product_univ]
    have hmul1 : ∀ (p : Fin (m + 3) × Fin (m + 2)),
        ((-1 : k) ^ p.2.val * (-1 : k) ^ p.1.val) = ((-1 : k) ^ p.1.val * (-1 : k) ^ p.2.val) :=
      fun p => mul_comm _ _
    have hmul2 : ∀ (q : Fin (m + 1) × Fin (m + 2)),
        ((-1 : k) ^ q.2.val * (-1 : k) ^ q.1.val) = ((-1 : k) ^ q.1.val * (-1 : k) ^ q.2.val) :=
      fun q => mul_comm _ _
    simp_rw [hmul1, hmul2]
    let P := (Finset.univ : Finset (Fin (m + 3) × Fin (m + 2)))
    let Q := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 2)))
    let F : Fin (m + 3) × Fin (m + 2) → HochschildChain k A (m + 1) :=
      fun p => (((-1 : k) ^ p.1.val * (-1 : k) ^ p.2.val) • faceMap k A p.1 (h (m + 1) p.2 x))
    let G : Fin (m + 1) × Fin (m + 2) → HochschildChain k A (m + 1) :=
      fun q => (((-1 : k) ^ q.1.val * (-1 : k) ^ q.2.val) • h m q.1 (faceMap k A q.2 x))
    change (∑ p ∈ P, F p) + (∑ q ∈ Q, G q) = _
    have hP1 := Finset.sum_filter_add_sum_filter_not P (fun p => p.1.val < p.2.val) F
    have hP2 := Finset.sum_filter_add_sum_filter_not
      (P.filter fun p => ¬ p.1.val < p.2.val) (fun p => p.2.val + 1 < p.1.val) F
    have hQ1 := Finset.sum_filter_add_sum_filter_not Q (fun q => q.2.val ≤ q.1.val) G
    rw [← hP1, ← hP2, ← hQ1]
    -- Region A: (i < j) in P cancels (i' ≤ j') in Q
    have hcancelA :
        (∑ p ∈ P.filter (fun p => p.1.val < p.2.val), F p) +
        (∑ q ∈ Q.filter (fun q => q.2.val ≤ q.1.val), G q) = 0 := by
      have hbij :
          ∑ p ∈ P.filter (fun p => p.1.val < p.2.val), F p =
          ∑ q ∈ Q.filter (fun q => q.2.val ≤ q.1.val), - G q := by
        refine Finset.sum_bij
          (fun p hp =>
            have hlt : p.1.val < p.2.val := by
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp
            (⟨p.2.val - 1, by omega⟩, ⟨p.1.val, by omega⟩))
          ?_ ?_ ?_ ?_
        · intro p hp
          simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          simp only [Fin.ext_iff] at h1 h2
          ext <;> omega
        · intro q hq
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(⟨q.2.val, by omega⟩, ⟨q.1.val + 1, by omega⟩), ?_, ?_⟩
          · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · ext <;> simp
        · intro p hp
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hl := LinearMap.congr_fun (h_lt m p.1 p.2 hp) x
          simp only [LinearMap.comp_apply] at hl
          simp only [F, G, hl, ← neg_smul]
          congr 1
          have hpos : 1 ≤ p.2.val := by omega
          have hpow : (-1 : k) ^ p.2.val = - ((-1 : k) ^ (p.2.val - 1)) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
            ring
          rw [hpow]; ring
      rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
    -- Region D: (j + 1 < i) in P cancels (¬ i' ≤ j') in Q
    have hcancelD :
        (∑ p ∈ (P.filter (fun p => ¬ p.1.val < p.2.val)).filter (fun p => p.2.val + 1 < p.1.val),
          F p) +
        (∑ q ∈ Q.filter (fun q => ¬ q.2.val ≤ q.1.val), G q) = 0 := by
      have hbij :
          ∑ p ∈ (P.filter (fun p => ¬ p.1.val < p.2.val)).filter (fun p => p.2.val + 1 < p.1.val),
            F p =
          ∑ q ∈ Q.filter (fun q => ¬ q.2.val ≤ q.1.val), - G q := by
        refine Finset.sum_bij
          (fun p hp =>
            have hgt : p.2.val + 1 < p.1.val := by
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2
            (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩))
          ?_ ?_ ?_ ?_
        · intro p hp
          simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          simp only [Fin.ext_iff] at h1 h2
          ext <;> omega
        · intro q hq
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(⟨q.2.val + 1, by omega⟩, ⟨q.1.val, by omega⟩), ?_, ?_⟩
          · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · ext <;> simp
        · intro p hp
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hg := LinearMap.congr_fun (h_gt m p.1 p.2 hp.2) x
          simp only [LinearMap.comp_apply] at hg
          simp only [F, G, hg, ← neg_smul]
          congr 1
          have hpos : 1 ≤ p.1.val := by omega
          have hpow : (-1 : k) ^ p.1.val = - ((-1 : k) ^ (p.1.val - 1)) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
            ring
          rw [hpow]; ring
      rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
    -- Remaining band: i = j or i = j + 1
    let R := (P.filter (fun p => ¬ p.1.val < p.2.val)).filter (fun p => ¬ p.2.val + 1 < p.1.val)
    have hrearr :
        (∑ p ∈ P.filter (fun p => p.1.val < p.2.val), F p) +
        ((∑ p ∈ (P.filter (fun p => ¬ p.1.val < p.2.val)).filter (fun p => p.2.val + 1 < p.1.val),
          F p) + ∑ p ∈ R, F p) +
        ((∑ q ∈ Q.filter (fun q => q.2.val ≤ q.1.val), G q) +
          ∑ q ∈ Q.filter (fun q => ¬ q.2.val ≤ q.1.val), G q) =
        ∑ p ∈ R, F p := by
      have h1 :
          (∑ p ∈ P.filter (fun p => p.1.val < p.2.val), F p) +
          ((∑ p ∈ (P.filter (fun p => ¬ p.1.val < p.2.val)).filter (fun p => p.2.val + 1 < p.1.val),
            F p) + ∑ p ∈ R, F p) +
          ((∑ q ∈ Q.filter (fun q => q.2.val ≤ q.1.val), G q) +
            ∑ q ∈ Q.filter (fun q => ¬ q.2.val ≤ q.1.val), G q) =
          ((∑ p ∈ P.filter (fun p => p.1.val < p.2.val), F p) +
            ∑ q ∈ Q.filter (fun q => q.2.val ≤ q.1.val), G q) +
          ((∑ p ∈ (P.filter (fun p => ¬ p.1.val < p.2.val)).filter (fun p => p.2.val + 1 < p.1.val),
            F p) + ∑ q ∈ Q.filter (fun q => ¬ q.2.val ≤ q.1.val), G q) +
          ∑ p ∈ R, F p := by abel
      rw [h1, hcancelA, hcancelD, zero_add, zero_add]
    rw [hrearr]
    rw [← Finset.sum_filter_add_sum_filter_not R (fun p => p.1.val = p.2.val) F]
    have hB : ∑ p ∈ R.filter (fun p => p.1.val = p.2.val), F p =
        ∑ j : Fin (m + 2), faceMap k A j.castSucc (h (m + 1) j x) := by
      refine Finset.sum_nbij' (fun p => p.2) (fun j => (j.castSucc, j)) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j _
        simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        exact ⟨⟨by omega, by omega⟩, trivial⟩
      · intro p hp
        simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        ext <;> simp [hp.2]
      · intro _ _; rfl
      · intro p hp
        simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [F, hp.2, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_smul]
        rw [show p.1 = p.2.castSucc from Fin.ext hp.2]
    have hC : ∑ p ∈ R.filter (fun p => ¬ p.1.val = p.2.val), F p =
        - ∑ j : Fin (m + 2), faceMap k A j.succ (h (m + 1) j x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun p => p.2) (fun j => (j.succ, j)) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j _
        simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro p hp
        simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        ext <;> simp; omega
      · intro _ _; rfl
      · intro p hp
        simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hpeq : p.1.val = p.2.val + 1 := by omega
        have hsign : (-1 : k) ^ p.1.val * (-1 : k) ^ p.2.val = -1 := by
          rw [hpeq, pow_succ, mul_right_comm, ← mul_pow]; ring
        simp only [F, hsign, neg_one_smul]
        rw [show p.1 = p.2.succ from Fin.ext (by simp [hpeq])]
    rw [hB, hC, ← sub_eq_add_neg]
    rw [Fin.sum_univ_succ (f := fun j : Fin (m + 2) =>
          faceMap k A j.castSucc (h (m + 1) j x)),
        Fin.sum_univ_castSucc (f := fun j : Fin (m + 2) =>
          faceMap k A j.succ (h (m + 1) j x))]
    have hmid :
        ∑ j : Fin (m + 1), faceMap k A j.succ.castSucc (h (m + 1) j.succ x) =
        ∑ j : Fin (m + 1), faceMap k A j.castSucc.succ (h (m + 1) j.castSucc x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hd := LinearMap.congr_fun (h_diag (m + 1) j).symm x
      simpa [LinearMap.comp_apply] using hd
    rw [hmid]
    have h0eq : (0 : Fin (m + 2)).castSucc = 0 := rfl
    have hlast : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
    rw [h0eq, hlast]
    abel

end ChainMaps

/-! ### Functoriality for `NonUnitalAlgHom` and `AlgHom` -/

section Functoriality

variable {k} {A}
variable {B : Type*} [Ring B] [Algebra k B] {C : Type*} [Ring C] [Algebra k C]

/-- Chain map on Hochschild chains induced by a (possibly non-unital) `k`-algebra homomorphism. -/
def hochschildChainMapOfNonUnital (f : A →ₙₐ[k] B) (n : ℕ) :
    HochschildChain k A n →ₗ[k] HochschildChain k B n :=
  liftMkMultilinear (fun v r => f (v r)) fun m p => by
    refine ⟨p, f.toLinearMap, fun z => ?_⟩
    funext r
    by_cases hrp : r = p
    · subst hrp; simp
    · simp [Function.update_of_ne hrp]

@[simp]
theorem hochschildChainMapOfNonUnital_tprod (f : A →ₙₐ[k] B) {n : ℕ} (v : Fin (n + 1) → A) :
    hochschildChainMapOfNonUnital f n (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun r => f (v r)) :=
  liftMkMultilinear_tprod _ _ v

theorem hochschildChainMapOfNonUnital_comp_faceMap (f : A →ₙₐ[k] B) {n : ℕ} (i : Fin (n + 2)) :
    (hochschildChainMapOfNonUnital f n).comp (faceMap k A i) =
      (faceMap k B i).comp (hochschildChainMapOfNonUnital f (n + 1)) := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    hochschildChainMapOfNonUnital_tprod, faceMap_tprod]
  congr 1
  funext r
  by_cases hi : i.val < n + 1
  · simp only [faceFun, hi, dite_true]
    split_ifs <;> simp [map_mul]
  · simp only [faceFun, hi, dite_false]
    split_ifs <;> simp [map_mul]

theorem hochschildChainMapOfNonUnital_comp_boundary (f : A →ₙₐ[k] B) (n : ℕ) :
    (hochschildBoundary k B n).comp (hochschildChainMapOfNonUnital f (n + 1)) =
      (hochschildChainMapOfNonUnital f n).comp (hochschildBoundary k A n) := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, hochschildBoundary_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := LinearMap.congr_fun (hochschildChainMapOfNonUnital_comp_faceMap f i) x
  simpa [LinearMap.comp_apply] using congrArg (fun t => ((-1 : k) ^ i.val) • t) h.symm

/-- Chain map on Hochschild chains induced by a unital `k`-algebra homomorphism `f : A →ₐ[k] B`. -/
def hochschildMap (f : A →ₐ[k] B) (n : ℕ) :
    HochschildChain k A n →ₗ[k] HochschildChain k B n :=
  hochschildChainMapOfNonUnital f.toNonUnitalAlgHom n

@[simp]
theorem hochschildMap_tprod (f : A →ₐ[k] B) {n : ℕ} (v : Fin (n + 1) → A) :
    hochschildMap f n (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun r => f (v r)) := by
  simp [hochschildMap]

theorem hochschildMap_comp_boundary (f : A →ₐ[k] B) (n : ℕ) :
    (hochschildBoundary k B n).comp (hochschildMap f (n + 1)) =
      (hochschildMap f n).comp (hochschildBoundary k A n) :=
  hochschildChainMapOfNonUnital_comp_boundary f.toNonUnitalAlgHom n

theorem hochschildMap_id (n : ℕ) :
    hochschildMap (AlgHom.id k A) n = LinearMap.id := by
  apply PiTensorProduct.ext; ext v; simp

theorem hochschildMap_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (n : ℕ) :
    hochschildMap (g.comp f) n = (hochschildMap g n).comp (hochschildMap f n) := by
  apply PiTensorProduct.ext; ext v; simp

/-- Induced `k`-linear map on Hochschild homology `HH k A n →ₗ[k] HH k B n`. -/
def HHMap (f : A →ₐ[k] B) (n : ℕ) : HH k A n →ₗ[k] HH k B n :=
  inducedHHMap (hochschildMap f) (hochschildMap_comp_boundary f) n

theorem HHMap_id (n : ℕ) : HHMap (AlgHom.id k A) n = LinearMap.id := by
  apply LinearMap.ext; intro q
  refine Submodule.Quotient.induction_on _ q fun z => ?_
  change inducedHHMap (hochschildMap (AlgHom.id k A)) (hochschildMap_comp_boundary _) n
    (HH.mk k A z) = HH.mk k A z
  rw [inducedHHMap_mk]
  congr 1; ext; simp [hochschildMap_id]

theorem HHMap_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (n : ℕ) :
    HHMap (g.comp f) n = (HHMap g n).comp (HHMap f n) := by
  apply LinearMap.ext; intro q
  refine Submodule.Quotient.induction_on _ q fun z => ?_
  change inducedHHMap (hochschildMap (g.comp f)) (hochschildMap_comp_boundary _) n (HH.mk k A z) =
    inducedHHMap (hochschildMap g) (hochschildMap_comp_boundary _) n
      (inducedHHMap (hochschildMap f) (hochschildMap_comp_boundary _) n (HH.mk k A z))
  simp only [inducedHHMap_mk]
  congr 1; ext; simp [hochschildMap_comp]

/-- An algebra equivalence induces a `k`-linear equivalence on Hochschild homology. -/
def HHEquivOfAlgEquiv (e : A ≃ₐ[k] B) (n : ℕ) : HH k A n ≃ₗ[k] HH k B n :=
  LinearEquiv.ofLinearMap (HHMap e.toAlgHom n) (HHMap e.symm.toAlgHom n)
    (by rw [← HHMap_comp]; convert HHMap_id n; ext x; simp)
    (by rw [← HHMap_comp]; convert HHMap_id n; ext x; simp)

end Functoriality

/-! ### Degree-0 Identification `HH_0(A) ≃ₗ[k] A ⧸ [A, A]` -/

/-- The `k`-submodule of `A` spanned by commutators `a * b - b * a`. -/
def commutatorSpan : Submodule k A :=
  Submodule.span k {x : A | ∃ a b : A, x = a * b - b * a}

/-- The degree-0 Hochschild chain space `C_0(A) = ⨂_{Fin 1} A` is canonically `A`. -/
def chainZeroEquiv : HochschildChain k A 0 ≃ₗ[k] A :=
  PiTensorProduct.subsingletonEquiv (0 : Fin 1)

@[simp]
theorem chainZeroEquiv_tprod (v : Fin 1 → A) :
    chainZeroEquiv k A (PiTensorProduct.tprod k v) = v 0 := by
  simp [chainZeroEquiv]

theorem chainZeroEquiv_map_boundaries :
    (hochschildBoundaries k A 0).map (chainZeroEquiv k A).toLinearMap =
      commutatorSpan k A := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [map_smul, map_smul]
      apply Submodule.smul_mem
      have hb : chainZeroEquiv k A (hochschildBoundary k A 0 (PiTensorProduct.tprod k v)) =
          v 0 * v 1 - v 1 * v 0 := by
        simp [hochschildBoundary_apply, Fin.sum_univ_two, faceFun, sub_eq_add_neg]
      change chainZeroEquiv k A (hochschildBoundary k A 0 (PiTensorProduct.tprod k v)) ∈ _
      rw [hb]
      exact Submodule.subset_span ⟨v 0, v 1, rfl⟩
    | add x y hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
  · rw [commutatorSpan, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    refine ⟨hochschildBoundary k A 0 (PiTensorProduct.tprod k ![a, b]), ⟨_, rfl⟩, ?_⟩
    simp [hochschildBoundary_apply, Fin.sum_univ_two, faceFun, sub_eq_add_neg]

/-- Degree-0 Hochschild homology is the abelianization `A ⧸ [A, A]`. -/
def HHZeroEquiv : HH k A 0 ≃ₗ[k] A ⧸ commutatorSpan k A :=
  let e1 : HH k A 0 ≃ₗ[k] (HochschildChain k A 0 ⧸ hochschildBoundaries k A 0) :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ _ _ (hochschildCycles k A 0).subtype (by
        rintro ⟨x, _⟩ hx; exact hx))
      (Submodule.mapQ _ _ (LinearEquiv.ofTop (hochschildCycles k A 0) rfl).symm.toLinearMap (by
        intro x hx; exact hx))
      (by ext x; rfl)
      (by ext ⟨x, hx⟩; rfl)
  let e2 : (HochschildChain k A 0 ⧸ hochschildBoundaries k A 0) ≃ₗ[k]
      (A ⧸ (hochschildBoundaries k A 0).map (chainZeroEquiv k A).toLinearMap) :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ _ _ (chainZeroEquiv k A).toLinearMap (Submodule.le_comap_map _ _))
      (Submodule.mapQ _ _ (chainZeroEquiv k A).symm.toLinearMap (by
        rintro _ ⟨x, hx, rfl⟩; simpa using hx))
      (by apply LinearMap.ext; intro q; refine Submodule.Quotient.induction_on _ q fun a => by simp)
      (by apply LinearMap.ext; intro q; refine Submodule.Quotient.induction_on _ q fun x => by simp)
  e1.trans (e2.trans (Submodule.quotEquivOfEq _ _ (chainZeroEquiv_map_boundaries k A)))


end Complex

end ExoticS4.Hochschild.MatrixMorita
