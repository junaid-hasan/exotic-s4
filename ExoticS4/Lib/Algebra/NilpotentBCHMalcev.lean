/-
The Malcev subgroup correspondence `malcevSubgroupEquiv : LieSubalgebra ℚ (toLieIdeal I) ≃o
MalcevSubgroup I hI`, normality ↔ Lie ideals, center ↔ Lie center, and lower central series
correspondence (Paper X §7.5, l.4746–4920; §8.3, l.5097; §10.5, l.6524).
-/
module

public import ExoticS4.Lib.Algebra.MalcevSubgroup

/-!
# Malcev Subgroup Correspondence and Lower Central Series

Continuing `ExoticS4.Lib.Algebra.MalcevSubgroup` (and publicly re-exporting the nilpotent
`exp`/`log`, BCH, Dynkin–Specht–Wever, and Friedrichs library): proves `malcevSubgroupEquiv`,
`isNormal_iff_isLieIdeal`, `mem_center_bchGroup_iff_mem_lieCenter`, and
`lowerCentralSeries_bchGroup_eq_lieLowerCentralSeries`.
-/

@[expose] public noncomputable section

namespace ExoticS4.NilpotentBCHMalcev

open Finset
open scoped Nat commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

section MalcevCorrespondence

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-! #### The Malcev order isomorphism `malcevSubgroupEquiv` -/

/-- Map a `ℚ`-Lie subalgebra `L ≤ toLieIdeal I` to its Malcev subgroup `exp(L)`. -/
def expMalcevSubgroup {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) : MalcevSubgroup I hI where
  toSubgroup := nilExpSubgroup hI L
  qpow_mem' q {g} hg := by
    change (nilExpEquiv I hI).symm (qpow q g) ∈ L
    unfold qpow
    rw [Equiv.symm_apply_apply]
    exact LieSubalgebra.smul_mem L q hg

/-- Map a Malcev subgroup `H : MalcevSubgroup I hI` to its `ℚ`-Lie subalgebra `log(H) ≤ I`. -/
def logLieSubalgebra {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (H : MalcevSubgroup I hI) : LieSubalgebra ℚ (toLieIdeal I) where
  carrier := {x : toLieIdeal I | nilExpEquiv I hI x ∈ H}
  zero_mem' := by
    change nilExpEquiv I hI 0 ∈ H
    rw [nilExpEquiv_zero]
    exact H.one_mem'
  smul_mem' q {x} hx := by
    change nilExpEquiv I hI (q • x) ∈ H
    have hq : nilExpEquiv I hI (q • x) = qpow q (nilExpEquiv I hI x) := by
      simp [qpow]
    rw [hq]
    exact H.qpow_mem q hx
  add_mem' {x y} hx hy := by
    let N := hI.choose
    have hN : idealPow I N = ⊥ := hI.choose_spec
    have hN' : idealPow I (max N 2) = ⊥ :=
      le_bot_iff.mp ((idealPow_anti I (le_max_left N 2)).trans (le_of_eq hN))
    set M := max N 2
    have h2M : 2 ≤ M := le_max_right N 2
    let S : Set A := {z : A | ∃ hz : z ∈ I, nilExpEquiv I hI ⟨z, hz⟩ ∈ H}
    have hSI : S ⊆ I := fun _ hz => hz.1
    have hbchS : ∀ a ∈ S, ∀ b ∈ S, bch a b ∈ S := by
      rintro a ⟨haI, haH⟩ b ⟨hbI, hbH⟩
      refine ⟨bch_mem hI haI hbI, ?_⟩
      have heq : nilExpEquiv I hI ⟨bch a b, bch_mem hI haI hbI⟩ =
          nilExpEquiv I hI ⟨a, haI⟩ * nilExpEquiv I hI ⟨b, hbI⟩ := by
        ext
        simp only [Subgroup.coe_mul, Units.val_mul]
        exact nilExp_bch hI haI hbI
      rw [heq]
      exact H.mul_mem' haH hbH
    have hsmulS : ∀ (q : ℚ), ∀ a ∈ S, q • a ∈ S := by
      rintro q a ⟨haI, haH⟩
      refine ⟨smul_mem_twoSidedIdeal q haI, ?_⟩
      have heq : nilExpEquiv I hI ⟨q • a, smul_mem_twoSidedIdeal q haI⟩ =
          qpow q (nilExpEquiv I hI ⟨a, haI⟩) := by
        unfold qpow
        rw [Equiv.symm_apply_apply]
        rfl
      rw [heq]
      exact H.qpow_mem q haH
    have hxS : (x : A) ∈ S := ⟨x.property, hx⟩
    have hyS : (y : A) ∈ S := ⟨y.property, hy⟩
    have hcurve : ∀ t : ℚ,
        t ^ 1 • ((x : A) + (y : A)) +
          ∑ j ∈ Ico 2 M, t ^ j •
            FreeAlgebra.lift ℚ ![(x : A), (y : A)] (homogPart j (universalBCH M)) ∈ S := by
      intro t
      have heq : t ^ 1 • ((x : A) + (y : A)) +
          ∑ j ∈ Ico 2 M, t ^ j •
            FreeAlgebra.lift ℚ ![(x : A), (y : A)] (homogPart j (universalBCH M)) =
          bch (t • (x : A)) (t • (y : A)) := by
        rw [bch_smul_eq_sum_homog hN' x.property y.property t,
          ← sum_Ico_consecutive _ (by omega : 1 ≤ 2) h2M]
        have h12 : Ico (1 : ℕ) 2 = {1} := by decide
        rw [h12, sum_singleton, homogPart_one_universalBCH h2M]
        simp
      rw [heq]
      exact hbchS _ (hsmulS t _ hxS) _ (hsmulS t _ hyS)
    have hr : IsGradPolyFrom M I 2
        (fun t => ∑ j ∈ Ico 2 M, t ^ j •
          FreeAlgebra.lift ℚ ![(x : A), (y : A)] (homogPart j (universalBCH M))) := by
      refine ⟨fun j => FreeAlgebra.lift ℚ ![(x : A), (y : A)] (homogPart j (universalBCH M)),
        fun j => lift_homogPart_mem_idealPow
          (fun i => by fin_cases i <;> [exact x.property; exact y.property])
          j (universalBCH M), fun _ => rfl⟩
    have haddS : (x : A) + (y : A) ∈ S :=
      extract_leading_coeff_mem_of_malcev hN' hSI hbchS hsmulS (by omega : 1 ≤ 1)
        (by omega : 1 < 2) h2M (by rw [idealPow_one]; exact I.add_mem x.property y.property)
        hr hcurve
    exact haddS.2
  lie_mem' {x y} hx hy := by
    let N := hI.choose
    have hN : idealPow I N = ⊥ := hI.choose_spec
    have hN' : idealPow I (max N 3) = ⊥ :=
      le_bot_iff.mp ((idealPow_anti I (le_max_left N 3)).trans (le_of_eq hN))
    set M := max N 3
    have h3M : 3 ≤ M := le_max_right N 3
    let S : Set A := {z : A | ∃ hz : z ∈ I, nilExpEquiv I hI ⟨z, hz⟩ ∈ H}
    have hSI : S ⊆ I := fun _ hz => hz.1
    have hbchS : ∀ a ∈ S, ∀ b ∈ S, bch a b ∈ S := by
      rintro a ⟨haI, haH⟩ b ⟨hbI, hbH⟩
      refine ⟨bch_mem hI haI hbI, ?_⟩
      have heq : nilExpEquiv I hI ⟨bch a b, bch_mem hI haI hbI⟩ =
          nilExpEquiv I hI ⟨a, haI⟩ * nilExpEquiv I hI ⟨b, hbI⟩ := by
        ext
        simp only [Subgroup.coe_mul, Units.val_mul]
        exact nilExp_bch hI haI hbI
      rw [heq]
      exact H.mul_mem' haH hbH
    have hsmulS : ∀ (q : ℚ), ∀ a ∈ S, q • a ∈ S := by
      rintro q a ⟨haI, haH⟩
      refine ⟨smul_mem_twoSidedIdeal q haI, ?_⟩
      have heq : nilExpEquiv I hI ⟨q • a, smul_mem_twoSidedIdeal q haI⟩ =
          qpow q (nilExpEquiv I hI ⟨a, haI⟩) := by
        unfold qpow
        rw [Equiv.symm_apply_apply]
        rfl
      rw [heq]
      exact H.qpow_mem q haH
    have hxS : (x : A) ∈ S := ⟨x.property, hx⟩
    have hyS : (y : A) ∈ S := ⟨y.property, hy⟩
    have hcurve : ∀ t : ℚ,
        t ^ 2 • ⁅(x : A), (y : A)⁆ +
          ∑ j ∈ Ico 3 M, t ^ j •
            FreeAlgebra.lift ℚ ![(x : A), (y : A)] (homogPart j (universalBCHComm M)) ∈ S := by
      intro t
      rw [← bchComm_smul_eq_sum_homog hN' h3M x.property y.property t]
      unfold bchComm
      have hntx : -(t • (x : A)) = (-t) • (x : A) := by rw [neg_smul]
      have hnty : -(t • (y : A)) = (-t) • (y : A) := by rw [neg_smul]
      rw [hntx, hnty]
      exact hbchS _ (hbchS _ (hsmulS t _ hxS) _ (hsmulS t _ hyS)) _
        (hbchS _ (hsmulS (-t) _ hxS) _ (hsmulS (-t) _ hyS))
    have hr : IsGradPolyFrom M I 3
        (fun t => ∑ j ∈ Ico 3 M, t ^ j •
          FreeAlgebra.lift ℚ ![(x : A), (y : A)] (homogPart j (universalBCHComm M))) := by
      refine ⟨fun j => FreeAlgebra.lift ℚ ![(x : A), (y : A)] (homogPart j (universalBCHComm M)),
        fun j => lift_homogPart_mem_idealPow
          (fun i => by fin_cases i <;> [exact x.property; exact y.property]) j (universalBCHComm M),
        fun _ => rfl⟩
    have hx1 : (x : A) ∈ idealPow I 1 := by rw [idealPow_one]; exact x.property
    have hy1 : (y : A) ∈ idealPow I 1 := by rw [idealPow_one]; exact y.property
    have hlieS : ⁅(x : A), (y : A)⁆ ∈ S :=
      extract_leading_coeff_mem_of_malcev hN' hSI hbchS hsmulS (by omega : 1 ≤ 2)
        (by omega : 2 < 3) h3M (lie_mem_idealPow hx1 hy1) hr hcurve
    exact hlieS.2

@[simp]
theorem mem_expMalcevSubgroup {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) {g : UnipotentSubgroup I hI} :
    g ∈ expMalcevSubgroup hI L ↔ (nilExpEquiv I hI).symm g ∈ L := Iff.rfl

@[simp]
theorem mem_logLieSubalgebra {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (H : MalcevSubgroup I hI) {x : toLieIdeal I} :
    x ∈ logLieSubalgebra hI H ↔ nilExpEquiv I hI x ∈ H := Iff.rfl

/-- **Malcev Subgroup Correspondence**: order-preserving bijection between `ℚ`-Lie subalgebras
of `toLieIdeal I` and Malcev subgroups of `UnipotentSubgroup I hI`. -/
def malcevSubgroupEquiv (I : TwoSidedIdeal A) (hI : IsNilpotentIdeal I) :
    LieSubalgebra ℚ (toLieIdeal I) ≃o MalcevSubgroup I hI where
  toFun := expMalcevSubgroup hI
  invFun := logLieSubalgebra hI
  left_inv L := by
    ext x
    simp
  right_inv H := by
    ext g
    simp
  map_rel_iff' {L₁ L₂} := by
    constructor
    · intro h x hx
      have h1 : nilExpEquiv I hI x ∈ expMalcevSubgroup hI L₁ := by simpa using hx
      have h2 : nilExpEquiv I hI x ∈ expMalcevSubgroup hI L₂ := h h1
      simpa using h2
    · intro h g hg
      exact h hg

/-! #### Normality ↔ Lie ideals, commutativity ↔ abelianness, center ↔ Lie center -/

/-- **Normality ↔ Lie ideals**: a Malcev subgroup `exp(L)` is normal in `UnipotentSubgroup I hI`
if and only if `L` is a Lie ideal of `toLieIdeal I`. -/
theorem isNormal_iff_isLieIdeal {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) :
    (expMalcevSubgroup hI L).toSubgroup.Normal ↔
      ∀ (x : toLieIdeal I) {y : toLieIdeal I}, y ∈ L → ⁅x, y⁆ ∈ L := by
  let N := hI.choose
  have hN : idealPow I N = ⊥ := hI.choose_spec
  constructor
  · intro hnorm x y hy
    have hconj : ∀ t : ℚ,
        ⟨nilExp (adMap (t • (x : A))) (y : A),
          by
            rw [← bch_conj hI (smul_mem_twoSidedIdeal t x.property) y.property]
            exact bch_mem hI (bch_mem hI (smul_mem_twoSidedIdeal t x.property) y.property)
              (I.neg_mem (smul_mem_twoSidedIdeal t x.property))⟩ ∈ L := by
      intro t
      let g := nilExpEquiv I hI (t • x)
      let h := nilExpEquiv I hI y
      have hh : h ∈ (expMalcevSubgroup hI L).toSubgroup := by
        change (nilExpEquiv I hI).symm (nilExpEquiv I hI y) ∈ L
        simpa using hy
      have hmem : g * h * g⁻¹ ∈ (expMalcevSubgroup hI L).toSubgroup :=
        hnorm.conj_mem h hh g
      have hlog : (nilExpEquiv I hI).symm (g * h * g⁻¹) ∈ L := hmem
      convert hlog using 1
      apply (nilExpEquiv I hI).injective
      ext
      simp only [Equiv.apply_symm_apply, Subgroup.coe_mul, Units.val_mul, nilExpEquiv_val, g, h,
        ← nilExpEquiv_neg]
      rw [nilExp_adMap_eq_conj (isNilpotent_of_mem hI (smul_mem_twoSidedIdeal t x.property)) y.val]
      let u := nilExpUnit (t • x.val) (isNilpotent_of_mem hI (smul_mem_twoSidedIdeal t x.property))
      exact (nilExp_conj u (isNilpotent_of_mem hI y.property)).symm
    have had_smul : ∀ (t : ℚ) (k : ℕ),
        (adMap (t • (x : A)))^[k] (y : A) = t ^ k • (adMap (x : A))^[k] (y : A) := by
      intro t k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, adMap_apply,
          adMap_apply, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
          ← smul_sub, ← smul_sub, smul_smul, pow_succ']
    let v : ℕ → toLieIdeal I := fun k =>
      ⟨(k.factorial : ℚ)⁻¹ • (adMap (x : A))^[k] (y : A),
        smul_mem_twoSidedIdeal _ (by
          have hy1 : (y : A) ∈ idealPow I 1 := by rw [idealPow_one]; exact y.property
          have hmem := adMap_iterate_mem_idealPow x.property hy1 k
          exact idealPow_le_self (by omega : 1 ≤ k + 1) hmem)⟩
    have hpoly : ∀ t : ℚ, ∑ k ∈ range (max N 2), t ^ k • v k ∈ L.toSubmodule := by
      intro t
      have hN' : idealPow I (max N 2) = ⊥ :=
        le_bot_iff.mp ((idealPow_anti I (le_max_left N 2)).trans (le_of_eq hN))
      have hsum_eq : (∑ k ∈ range (max N 2), t ^ k • v k : toLieIdeal I) =
          ⟨nilExp (adMap (t • (x : A))) (y : A),
            by
              rw [← bch_conj hI (smul_mem_twoSidedIdeal t x.property) y.property]
              exact bch_mem hI (bch_mem hI (smul_mem_twoSidedIdeal t x.property) y.property)
                (I.neg_mem (smul_mem_twoSidedIdeal t x.property))⟩ := by
        ext
        change (toLieIdeal I).toSubmodule.subtype (∑ k ∈ range (max N 2), t ^ k • v k) =
          nilExp (adMap (t • (x : A))) (y : A)
        rw [map_sum]
        rw [nilExp_adMap_eq_conj (isNilpotent_of_mem hI (smul_mem_twoSidedIdeal t x.property)),
          conj_nilExp_eq_adExp_of_mem hN' (smul_mem_twoSidedIdeal t x.property) y.property]
        refine sum_congr rfl fun k _ => ?_
        simp only [Submodule.coe_subtype, coe_toLieIdeal_smul, v, had_smul t k, smul_comm (t ^ k)]
      rw [hsum_eq]
      exact hconj t
    have hv1 := mem_submodule_of_forall_sum_pow_smul_mem L.toSubmodule (max N 2) v hpoly 1
      (by omega)
    have h1eq : v 1 = ⁅x, y⁆ := by
      ext
      simp [v]
      rfl
    rwa [h1eq] at hv1
  · intro hideal
    refine ⟨fun h hh g => ?_⟩
    set x := (nilExpEquiv I hI).symm g
    set y := (nilExpEquiv I hI).symm h
    have hy : y ∈ L := hh
    have hiter : ∀ k : ℕ, ∃ z : toLieIdeal I, z ∈ L ∧ (z : A) = (adMap (x : A))^[k] (y : A) := by
      intro k
      induction k with
      | zero => exact ⟨y, hy, rfl⟩
      | succ k ih =>
        rcases ih with ⟨z, hz, heqz⟩
        refine ⟨⁅x, z⁆, hideal x hz, ?_⟩
        rw [Function.iterate_succ_apply', ← heqz]
        rfl
    have hconj_mem : (nilExpEquiv I hI).symm (g * h * g⁻¹) ∈ L := by
      have hval : (((nilExpEquiv I hI).symm (g * h * g⁻¹) : toLieIdeal I) : A) =
          nilExp (x : A) * (y : A) * nilExp (-(x : A)) := by
        have h1 : g * h * g⁻¹ = nilExpEquiv I hI
            ⟨nilExp (x : A) * (y : A) * nilExp (-(x : A)),
              I.mul_mem_right _ _ (I.mul_mem_left _ _ y.property)⟩ := by
          ext
          simp only [Subgroup.coe_mul, Units.val_mul, nilExpEquiv_val]
          have hg : ((g : Aˣ) : A) = nilExp (x : A) :=
            congr_arg (fun w : UnipotentSubgroup I hI => ((w : Aˣ) : A))
              ((nilExpEquiv I hI).apply_symm_apply g).symm
          have hginv : (((g⁻¹ : UnipotentSubgroup I hI) : Aˣ) : A) = nilExp (-(x : A)) := by
            have hinv := congr_arg (fun w : UnipotentSubgroup I hI => ((w : Aˣ) : A))
              ((nilExpEquiv I hI).apply_symm_apply g⁻¹).symm
            rw [nilExpEquiv_symm_inv] at hinv
            exact hinv
          have hh' : ((h : Aˣ) : A) = nilExp (y : A) :=
            congr_arg (fun w : UnipotentSubgroup I hI => ((w : Aˣ) : A))
              ((nilExpEquiv I hI).apply_symm_apply h).symm
          rw [hg, hginv, hh']
          let u := nilExpUnit (x : A) (isNilpotent_of_mem hI x.property)
          exact nilExp_conj u (isNilpotent_of_mem hI y.property)
        rw [h1, Equiv.symm_apply_apply]
      rw [conj_nilExp_eq_adExp_of_mem hN x.property y.property] at hval
      choose f hfL hfeq using hiter
      have hsumL : (∑ k ∈ range N, (k.factorial : ℚ)⁻¹ • f k : toLieIdeal I) ∈ L :=
        sum_mem fun k _ => LieSubalgebra.smul_mem L _ (hfL k)
      have heq_sub : (nilExpEquiv I hI).symm (g * h * g⁻¹) =
          ∑ k ∈ range N, (k.factorial : ℚ)⁻¹ • f k := by
        ext
        change (((nilExpEquiv I hI).symm (g * h * g⁻¹) : toLieIdeal I) : A) =
          (toLieIdeal I).toSubmodule.subtype (∑ k ∈ range N, (k.factorial : ℚ)⁻¹ • f k)
        rw [hval, map_sum]
        refine sum_congr rfl fun k _ => by simp [hfeq k]
      rwa [heq_sub]
    exact hconj_mem

/-- **Center ↔ Lie center**: an element `x` lies in `Subgroup.center (BCHGroup I hI L)` if and
only if `x.val` lies in the Lie center of `L` (`∀ y : L, ⁅x.val, y⁆ = 0`). -/
theorem mem_center_bchGroup_iff_mem_lieCenter {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) (x : BCHGroup I hI L) :
    x ∈ Subgroup.center (BCHGroup I hI L) ↔ ∀ y : L, ⁅x.val, y⁆ = 0 := by
  let N := hI.choose
  have hN : idealPow I N = ⊥ := hI.choose_spec
  constructor
  · intro hx y
    have had : ∀ t : ℚ, nilExp (adMap (t • (y.val : A))) (x.toA) = x.toA := by
      intro t
      let yt : BCHGroup I hI L := ⟨t • y⟩
      have hcomm : yt * x = x * yt := Subgroup.mem_center_iff.mp hx yt
      have hconj : yt * x * yt⁻¹ = x := by rw [hcomm, mul_inv_cancel_right]
      have htoA := congr_arg BCHGroup.toA hconj
      rwa [BCHGroup.conj_toA] at htoA
    have had_smul : ∀ (t : ℚ) (k : ℕ),
        (adMap (t • (y.val : A)))^[k] x.toA = t ^ k • (adMap (y.val : A))^[k] x.toA := by
      intro t k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, adMap_apply,
          adMap_apply, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
          ← smul_sub, ← smul_sub, smul_smul, pow_succ']
    have hN' : idealPow I (max N 2) = ⊥ :=
      le_bot_iff.mp ((idealPow_anti I (le_max_left N 2)).trans (le_of_eq hN))
    let v : ℕ → A := fun k =>
      if k = 0 then 0 else (k.factorial : ℚ)⁻¹ • (adMap (y.val : A))^[k] x.toA
    have hpoly : ∀ t : ℚ, ∑ k ∈ range (max N 2), t ^ k • v k = 0 := by
      intro t
      have h0 := had t
      rw [nilExp_adMap_eq_conj (isNilpotent_of_mem hI (smul_mem_twoSidedIdeal t y.val.property)),
        conj_nilExp_eq_adExp_of_mem hN' (smul_mem_twoSidedIdeal t y.val.property) x.toA_mem_ideal]
        at h0
      have hpos : 0 < max N 2 := by omega
      rw [sum_range_eq_add_Ico _ hpos] at h0 ⊢
      simp only [v, ↓reduceIte, smul_zero, zero_add]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, Function.iterate_zero_apply,
        one_smul] at h0
      have hrest : ∑ k ∈ Ico 1 (max N 2),
          (k.factorial : ℚ)⁻¹ • (adMap (t • (y.val : A)))^[k] x.toA = 0 := by
        simpa using congr_arg (fun w => -x.toA + w) h0
      rw [← hrest]
      refine sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (mem_Ico.mp hk).1; omega
      simp only [hk0, ↓reduceIte, had_smul t k, smul_comm (t ^ k)]
    have hv1 := eq_zero_of_forall_sum_pow_smul_eq_zero (max N 2) v hpoly 1 (by omega)
    simp only [v, one_ne_zero, ↓reduceIte, Nat.factorial_one, Nat.cast_one, inv_one,
      Function.iterate_one, one_smul, adMap_eq_bracket] at hv1
    apply Subtype.ext
    apply Subtype.ext
    change ⁅x.toA, (y.val : A)⁆ = 0
    rw [← lie_skew, hv1, neg_zero]
  · intro hlie
    rw [Subgroup.mem_center_iff]
    intro y
    apply BCHGroup.toA_injective
    rw [BCHGroup.mul_toA, BCHGroup.mul_toA]
    have hcomm : Commute y.toA x.toA := by
      have h0 : ⁅x.val, y.val⁆ = 0 := hlie y.val
      have h0A : x.toA * y.toA - y.toA * x.toA = 0 := congr_arg (fun z : L => (z.val : A)) h0
      exact (sub_eq_zero.mp h0A).symm
    rw [bch_commute hI y.toA_mem_ideal x.toA_mem_ideal hcomm,
      bch_commute hI x.toA_mem_ideal y.toA_mem_ideal hcomm.symm, add_comm]

/-- **Commutativity ↔ Abelian Lie algebra**: `BCHGroup I hI L` is commutative if and only if
`L` is an abelian Lie algebra (`IsLieAbelian L`). -/
theorem isCommutative_bchGroup_iff_isLieAbelian {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) :
    (∀ x y : BCHGroup I hI L, x * y = y * x) ↔ IsLieAbelian L := by
  constructor
  · intro hcomm
    refine ⟨fun x y => ?_⟩
    have hx : (⟨x⟩ : BCHGroup I hI L) ∈ Subgroup.center (BCHGroup I hI L) :=
      Subgroup.mem_center_iff.mpr fun z => hcomm z ⟨x⟩
    exact (mem_center_bchGroup_iff_mem_lieCenter hI L ⟨x⟩).mp hx y
  · intro hab x y
    have hx : x ∈ Subgroup.center (BCHGroup I hI L) :=
      (mem_center_bchGroup_iff_mem_lieCenter hI L x).mpr fun z => hab.trivial x.val z
    exact (Subgroup.mem_center_iff.mp hx y).symm

/-! #### Lower central series correspondence and nilpotency of `BCHGroup` -/

/-- Subgroup of `BCHGroup I hI L` corresponding to a Lie ideal `J : LieIdeal ℚ L`. -/
def bchSubgroupOfLieIdeal {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    {L : LieSubalgebra ℚ (toLieIdeal I)} (J : LieIdeal ℚ L) :
    Subgroup (BCHGroup I hI L) where
  carrier := {x | x.val ∈ J}
  one_mem' := zero_mem J
  mul_mem' {x y} hx hy := by
    let JA : LieSubalgebra ℚ A :=
      { carrier := {a : A | ∃ z : L, z ∈ J ∧ (z.val : A) = a}
        zero_mem' := ⟨0, zero_mem J, rfl⟩
        add_mem' := by
          rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
          exact ⟨z₁ + z₂, add_mem hz₁ hz₂, rfl⟩
        smul_mem' := by
          rintro c _ ⟨z, hz, rfl⟩
          exact ⟨c • z, SMulMemClass.smul_mem c hz, rfl⟩
        lie_mem' := by
          rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
          exact ⟨⁅z₁, z₂⁆, J.lie_mem hz₂, rfl⟩ }
    have hmemA : bch x.toA y.toA ∈ JA :=
      bch_mem_lieSubalgebra hI JA x.toA_mem_ideal y.toA_mem_ideal
        ⟨x.val, hx, rfl⟩ ⟨y.val, hy, rfl⟩
    rcases hmemA with ⟨z, hz, heqz⟩
    have hxeq : (x * y).val = z := Subtype.ext (Subtype.ext heqz.symm)
    change (x * y).val ∈ J
    rwa [hxeq]
  inv_mem' {x} hx := neg_mem hx

@[simp]
theorem mem_bchSubgroupOfLieIdeal {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    {L : LieSubalgebra ℚ (toLieIdeal I)} (J : LieIdeal ℚ L) {x : BCHGroup I hI L} :
    x ∈ bchSubgroupOfLieIdeal J ↔ x.val ∈ J := Iff.rfl

instance bchSubgroupOfLieIdeal_normal {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    {L : LieSubalgebra ℚ (toLieIdeal I)} (J : LieIdeal ℚ L) :
    (bchSubgroupOfLieIdeal (hI := hI) J).Normal := by
  let N := hI.choose
  have hN : idealPow I N = ⊥ := hI.choose_spec
  refine ⟨fun y hy x => ?_⟩
  change (x * y * x⁻¹).val ∈ J
  have hval : (x * y * x⁻¹).toA = ∑ k ∈ range N, (k.factorial : ℚ)⁻¹ • (adMap x.toA)^[k] y.toA := by
    rw [BCHGroup.conj_toA, nilExp_adMap_eq_conj (isNilpotent_of_mem hI x.toA_mem_ideal),
      conj_nilExp_eq_adExp_of_mem hN x.toA_mem_ideal y.toA_mem_ideal]
  have hiter : ∀ k : ℕ, ∃ z : L, z ∈ J ∧ (z.val : A) = (adMap x.toA)^[k] y.toA := by
    intro k
    induction k with
    | zero => exact ⟨y.val, hy, rfl⟩
    | succ k ih =>
      rcases ih with ⟨z, hz, heqz⟩
      refine ⟨⁅x.val, z⁆, J.lie_mem hz, ?_⟩
      rw [Function.iterate_succ_apply', ← heqz]
      rfl
  choose f hfJ hfeq using hiter
  have hsumJ : (∑ k ∈ range N, (k.factorial : ℚ)⁻¹ • f k : L) ∈ J :=
    sum_mem fun k _ => SMulMemClass.smul_mem _ (hfJ k)
  have heq : (x * y * x⁻¹).val = ∑ k ∈ range N, (k.factorial : ℚ)⁻¹ • f k := by
    apply Subtype.ext
    apply Subtype.ext
    change (x * y * x⁻¹).toA = ((toLieIdeal I).toSubmodule.subtype
      (L.toSubmodule.subtype (∑ k ∈ range N, (k.factorial : ℚ)⁻¹ • f k)))
    rw [hval, map_sum, map_sum]
    refine sum_congr rfl fun k _ => by simp [hfeq k]
  rwa [heq]

private theorem lieLowerCentralSeries_le_idealPow {I : TwoSidedIdeal A}
    (L : LieSubalgebra ℚ (toLieIdeal I)) (k : ℕ) {z : L}
    (hz : z ∈ LieModule.lowerCentralSeries ℚ L L k) :
    (z.val : A) ∈ idealPow I (k + 1) := by
  induction k generalizing z with
  | zero =>
    rw [idealPow_one]
    exact z.val.property
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
    have hspan : (z.val : A) ∈ (idealPow I (k + 2) : Set A) := by
      induction hz using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨a, _, b, hb, rfl⟩
        have hb' : (b.val : A) ∈ idealPow I (k + 1) := ih hb
        have ha' : (a.val : A) ∈ idealPow I 1 := by rw [idealPow_one]; exact a.val.property
        have hbr := lie_mem_idealPow ha' hb'
        rwa [show 1 + (k + 1) = k + 2 by omega] at hbr
      | zero => exact TwoSidedIdeal.zero_mem _
      | add u v _ _ hu hv => exact TwoSidedIdeal.add_mem _ hu hv
      | smul c u _ hu => exact smul_mem_twoSidedIdeal c hu
    exact hspan

/-- Helper: lift `bch_sub_add_mem_lieIdeal` to `L : LieSubalgebra ℚ (toLieIdeal I)`. -/
private theorem bch_sub_add_mem_lieIdeal_L {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) (J : LieIdeal ℚ L) (x : L) {y : L} (hy : y ∈ J) :
    ((⟨x⟩ : BCHGroup I hI L) * ⟨y⟩).val - (x + y) ∈ ⁅(⊤ : LieIdeal ℚ L), J⁆ := by
  let e : L ≃ₗ⁅ℚ⁆ lieSubalgebraToAmbient L :=
    { toFun := fun z => ⟨(z.val : A), mem_lieSubalgebraToAmbient_coe.mpr z.property⟩
      invFun := fun z =>
        ⟨⟨z.val, by rcases z.property with ⟨w, _, hw⟩; rw [← hw]; exact w.property⟩,
          mem_lieSubalgebraToAmbient_coe.mp z.property⟩
      left_inv := fun z => by ext; rfl
      right_inv := fun z => by ext; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := rfl }
  let J' : LieIdeal ℚ (lieSubalgebraToAmbient L) :=
    { carrier := {w | e.symm w ∈ J}
      zero_mem' := by change e.symm 0 ∈ J; rw [map_zero]; exact zero_mem J
      add_mem' := fun ha hb => by
        change e.symm (_ + _) ∈ J; rw [map_add]; exact add_mem ha hb
      smul_mem' := fun c _ hx => by
        change e.symm (c • _) ∈ J; rw [map_smul]; exact SMulMemClass.smul_mem c hx
      lie_mem := fun {a b} hb => by
        change e.symm ⁅a, b⁆ ∈ J; rw [e.symm.map_lie]; exact J.lie_mem hb }
  have hres := bch_sub_add_mem_lieIdeal hI (lieSubalgebraToAmbient L)
    (fun z => by rcases z.property with ⟨w, _, hw⟩; rw [← hw]; exact w.property)
    J' (e x) (show e y ∈ J' by change e.symm (e y) ∈ J; simpa using hy)
  rcases hres with ⟨z, hz, heqz⟩
  have hmem : e.symm z ∈ ⁅(⊤ : LieIdeal ℚ L), J⁆ := by
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz ⊢
    have hpre : ∀ w ∈ Submodule.span ℚ {u | ∃ a ∈ (⊤ : LieIdeal ℚ (lieSubalgebraToAmbient L)),
        ∃ b ∈ J', ⁅a, b⁆ = u},
        e.symm w ∈ Submodule.span ℚ {u | ∃ a ∈ (⊤ : LieIdeal ℚ L), ∃ b ∈ J, ⁅a, b⁆ = u} := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨a, _, b, hb, rfl⟩
        rw [e.symm.map_lie]
        exact Submodule.subset_span ⟨e.symm a, trivial, e.symm b, hb, rfl⟩
      | zero => simp
      | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
      | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
    exact hpre z hz
  have hEq : ((⟨x⟩ : BCHGroup I hI L) * ⟨y⟩).val - (x + y) = e.symm z := by
    apply Subtype.ext; apply Subtype.ext
    have hcoe : ((((⟨x⟩ : BCHGroup I hI L) * ⟨y⟩).val - (x + y)).val : A) =
        bch (x.val : A) (y.val : A) - ((x.val : A) + (y.val : A)) := rfl
    rw [hcoe]
    exact heqz.symm
  rwa [hEq]

/-- Helper: lift `bchComm_sub_lie_mem_doubleBracket` to `L : LieSubalgebra ℚ (toLieIdeal I)`. -/
private theorem bchComm_sub_lie_mem_doubleBracket_L {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) (J : LieIdeal ℚ L) (x : L) {y : L} (hy : y ∈ J) :
    (⁅(⟨x⟩ : BCHGroup I hI L), ⟨y⟩⁆ : BCHGroup I hI L).val - ⁅x, y⁆ ∈
      ⁅(⊤ : LieIdeal ℚ L), ⁅(⊤ : LieIdeal ℚ L), J⁆⁆ := by
  let e : L ≃ₗ⁅ℚ⁆ lieSubalgebraToAmbient L :=
    { toFun := fun z => ⟨(z.val : A), mem_lieSubalgebraToAmbient_coe.mpr z.property⟩
      invFun := fun z =>
        ⟨⟨z.val, by rcases z.property with ⟨w, _, hw⟩; rw [← hw]; exact w.property⟩,
          mem_lieSubalgebraToAmbient_coe.mp z.property⟩
      left_inv := fun z => by ext; rfl
      right_inv := fun z => by ext; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := rfl }
  let J' : LieIdeal ℚ (lieSubalgebraToAmbient L) :=
    { carrier := {w | e.symm w ∈ J}
      zero_mem' := by change e.symm 0 ∈ J; rw [map_zero]; exact zero_mem J
      add_mem' := fun ha hb => by
        change e.symm (_ + _) ∈ J; rw [map_add]; exact add_mem ha hb
      smul_mem' := fun c _ hx => by
        change e.symm (c • _) ∈ J; rw [map_smul]; exact SMulMemClass.smul_mem c hx
      lie_mem := fun {a b} hb => by
        change e.symm ⁅a, b⁆ ∈ J; rw [e.symm.map_lie]; exact J.lie_mem hb }
  have hres := bchComm_sub_lie_mem_doubleBracket hI (lieSubalgebraToAmbient L)
    (fun z => by rcases z.property with ⟨w, _, hw⟩; rw [← hw]; exact w.property)
    J' (e x) (show e y ∈ J' by change e.symm (e y) ∈ J; simpa using hy)
  rcases hres with ⟨z, hz, heqz⟩
  have hmap_br : ∀ (K' : LieIdeal ℚ (lieSubalgebraToAmbient L)) (K : LieIdeal ℚ L),
      (∀ w ∈ K', e.symm w ∈ K) →
      ∀ w ∈ ⁅(⊤ : LieIdeal ℚ (lieSubalgebraToAmbient L)), K'⁆,
        e.symm w ∈ ⁅(⊤ : LieIdeal ℚ L), K⁆ := by
    intro K' K hKK w hw
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hw ⊢
    induction hw using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨a, _, b, hb, rfl⟩
      rw [e.symm.map_lie]
      exact Submodule.subset_span ⟨e.symm a, trivial, e.symm b, hKK b hb, rfl⟩
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  have hmem : e.symm z ∈ ⁅(⊤ : LieIdeal ℚ L), ⁅(⊤ : LieIdeal ℚ L), J⁆⁆ :=
    hmap_br _ _ (hmap_br J' J (fun _ hw => hw)) z hz
  have hEq : (⁅(⟨x⟩ : BCHGroup I hI L), ⟨y⟩⁆ : BCHGroup I hI L).val - ⁅x, y⁆ = e.symm z := by
    apply Subtype.ext; apply Subtype.ext
    have hcoe : (((⁅(⟨x⟩ : BCHGroup I hI L), ⟨y⟩⁆ : BCHGroup I hI L).val - ⁅x, y⁆).val : A) =
        (⁅(⟨x⟩ : BCHGroup I hI L), ⟨y⟩⁆ : BCHGroup I hI L).toA - ⁅(x.val : A), (y.val : A)⁆ := rfl
    rw [hcoe, BCHGroup.commutatorElement_toA]
    exact heqz.symm
  rwa [hEq]

/-- Helper for `add` step of lower central series: for `u, v ∈ L_lcs (m + 1)`, the correction
`(⟨u⟩ * ⟨v⟩)⁻¹ * ⟨u + v⟩` lies in `bchSubgroupOfLieIdeal (L_lcs (m + 2))`. -/
private theorem bchSubgroupOfLieIdeal_lcs_add_err
    {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) (m : ℕ) {u v : L}
    (hu : u ∈ LieModule.lowerCentralSeries ℚ L L (m + 1))
    (hv : v ∈ LieModule.lowerCentralSeries ℚ L L (m + 1)) :
    ((⟨u⟩ : BCHGroup I hI L) * ⟨v⟩)⁻¹ * ⟨u + v⟩ ∈
      bchSubgroupOfLieIdeal (hI := hI) (LieModule.lowerCentralSeries ℚ L L (m + 2)) := by
  obtain ⟨p, hp⟩ : ∃ p : BCHGroup I hI L, p = (⟨u⟩ : BCHGroup I hI L) * ⟨v⟩ := ⟨_, rfl⟩
  rw [← hp, mem_bchSubgroupOfLieIdeal]
  have h1 : p.val - (u + v) ∈ LieModule.lowerCentralSeries ℚ L L (m + 2) := by
    rw [hp, LieModule.lowerCentralSeries_succ]
    exact bch_sub_add_mem_lieIdeal_L hI L (LieModule.lowerCentralSeries ℚ L L (m + 1)) u hv
  have hpinv : p⁻¹ = (⟨-p.val⟩ : BCHGroup I hI L) := rfl
  have h2 : (p⁻¹ * ⟨u + v⟩).val - (-p.val + (u + v)) ∈
      LieModule.lowerCentralSeries ℚ L L (m + 2) := by
    rw [hpinv, LieModule.lowerCentralSeries_succ]
    exact bch_sub_add_mem_lieIdeal_L hI L (LieModule.lowerCentralSeries ℚ L L (m + 1))
      (-p.val) (add_mem hu hv)
  have hdecomp : (p⁻¹ * ⟨u + v⟩).val =
      ((p⁻¹ * ⟨u + v⟩).val - (-p.val + (u + v))) - (p.val - (u + v)) := by abel
  rw [hdecomp]
  exact sub_mem h2 h1

/-- Helper for `mem` step of lower central series: for `a : L` and `b ∈ L_lcs m`, the correction
`⁅⟨a⟩, ⟨b⟩⁆⁻¹ * ⟨⁅a, b⁆⟩` lies in `bchSubgroupOfLieIdeal (L_lcs (m + 2))`. -/
private theorem bchSubgroupOfLieIdeal_lcs_comm_err
    {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) (m : ℕ) (a : L) {b : L}
    (hb : b ∈ LieModule.lowerCentralSeries ℚ L L m) :
    (⁅(⟨a⟩ : BCHGroup I hI L), (⟨b⟩ : BCHGroup I hI L)⁆ : BCHGroup I hI L)⁻¹ * ⟨⁅a, b⁆⟩ ∈
      bchSubgroupOfLieIdeal (hI := hI) (LieModule.lowerCentralSeries ℚ L L (m + 2)) := by
  obtain ⟨c, hc⟩ : ∃ c : BCHGroup I hI L,
      c = ⁅(⟨a⟩ : BCHGroup I hI L), (⟨b⟩ : BCHGroup I hI L)⁆ := ⟨_, rfl⟩
  rw [← hc, mem_bchSubgroupOfLieIdeal]
  have h1 : c.val - ⁅a, b⁆ ∈ LieModule.lowerCentralSeries ℚ L L (m + 2) := by
    rw [hc, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ]
    exact bchComm_sub_lie_mem_doubleBracket_L hI L (LieModule.lowerCentralSeries ℚ L L m) a hb
  have hbr_mem : ⁅a, b⁆ ∈ LieModule.lowerCentralSeries ℚ L L (m + 1) := by
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial hb
  have hcinv : c⁻¹ = (⟨-c.val⟩ : BCHGroup I hI L) := rfl
  have h2 : (c⁻¹ * ⟨⁅a, b⁆⟩).val - (-c.val + ⁅a, b⁆) ∈
      LieModule.lowerCentralSeries ℚ L L (m + 2) := by
    rw [hcinv, LieModule.lowerCentralSeries_succ]
    exact bch_sub_add_mem_lieIdeal_L hI L (LieModule.lowerCentralSeries ℚ L L (m + 1))
      (-c.val) hbr_mem
  have hdecomp : (c⁻¹ * ⟨⁅a, b⁆⟩).val =
      ((c⁻¹ * ⟨⁅a, b⁆⟩).val - (-c.val + ⁅a, b⁆)) - (c.val - ⁅a, b⁆) := by abel
  rw [hdecomp]
  exact sub_mem h2 h1

/-- Helper for `mem` step: for `a : L` and `z ∈ bchSubgroupOfLieIdeal (L_lcs (m + 1))`, the
group commutator `⁅⟨a⟩, z⁆` lies in `bchSubgroupOfLieIdeal (L_lcs (m + 2))`. -/
private theorem bchSubgroupOfLieIdeal_lcs_comm_mem
    {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) (m : ℕ) (a : L) {z : BCHGroup I hI L}
    (hz : z ∈ bchSubgroupOfLieIdeal (hI := hI) (LieModule.lowerCentralSeries ℚ L L (m + 1))) :
    (⁅(⟨a⟩ : BCHGroup I hI L), z⁆ : BCHGroup I hI L) ∈
      bchSubgroupOfLieIdeal (hI := hI) (LieModule.lowerCentralSeries ℚ L L (m + 2)) := by
  rw [mem_bchSubgroupOfLieIdeal]
  have h1 := bchComm_sub_lie_mem_doubleBracket_L hI L
    (LieModule.lowerCentralSeries ℚ L L (m + 1)) a hz
  have hbr : ⁅a, z.val⁆ ∈ LieModule.lowerCentralSeries ℚ L L (m + 2) := by
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial hz
  have hle2 : ⁅(⊤ : LieIdeal ℚ L),
      ⁅(⊤ : LieIdeal ℚ L), LieModule.lowerCentralSeries ℚ L L (m + 1)⁆⁆ ≤
      LieModule.lowerCentralSeries ℚ L L (m + 2) := by
    rw [LieModule.lowerCentralSeries_succ ℚ L L (m + 1)]
    apply LieSubmodule.lie_le_right
  have heq : (⁅(⟨a⟩ : BCHGroup I hI L), z⁆ : BCHGroup I hI L).val =
      ⁅a, z.val⁆ + ((⁅(⟨a⟩ : BCHGroup I hI L), z⁆ : BCHGroup I hI L).val - ⁅a, z.val⁆) := by abel
  rw [heq]
  exact add_mem hbr (hle2 h1)

/-- Inductive step for Direction 2 of the lower central series correspondence:
assuming `H_lcs m ≤ G_lcs m ⊔ H_lcs (m + 1)`, we deduce
`H_lcs (m + 1) ≤ G_lcs (m + 1) ⊔ H_lcs (m + 2)`. -/
private theorem bchSubgroupOfLieIdeal_lcs_le_sup_succ
    {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) (m : ℕ)
    (ihm : bchSubgroupOfLieIdeal (hI := hI) (LieModule.lowerCentralSeries ℚ L L m) ≤
      (⊤ : Subgroup (BCHGroup I hI L)).lowerCentralSeries m ⊔
        bchSubgroupOfLieIdeal (hI := hI) (LieModule.lowerCentralSeries ℚ L L (m + 1))) :
    bchSubgroupOfLieIdeal (hI := hI) (LieModule.lowerCentralSeries ℚ L L (m + 1)) ≤
      (⊤ : Subgroup (BCHGroup I hI L)).lowerCentralSeries (m + 1) ⊔
        bchSubgroupOfLieIdeal (hI := hI) (LieModule.lowerCentralSeries ℚ L L (m + 2)) := by
  intro x hx
  rw [mem_bchSubgroupOfLieIdeal, LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  have hgen : ∀ w ∈ Submodule.span ℚ
      {u | ∃ a ∈ (⊤ : LieIdeal ℚ L),
        ∃ b ∈ LieModule.lowerCentralSeries ℚ L L m, ⁅a, b⁆ = u},
      ∀ q : ℚ, (⟨q • w⟩ : BCHGroup I hI L) ∈
        (⊤ : Subgroup (BCHGroup I hI L)).lowerCentralSeries (m + 1) ⊔
          bchSubgroupOfLieIdeal (hI := hI) (LieModule.lowerCentralSeries ℚ L L (m + 2)) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | zero =>
      intro q
      rw [smul_zero]
      exact one_mem _
    | add u v hu hv ihu ihv =>
      intro q
      have huL : q • u ∈ LieModule.lowerCentralSeries ℚ L L (m + 1) := by
        rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
          LieSubmodule.lieIdeal_oper_eq_linear_span']
        exact Submodule.smul_mem _ q hu
      have hvL : q • v ∈ LieModule.lowerCentralSeries ℚ L L (m + 1) := by
        rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
          LieSubmodule.lieIdeal_oper_eq_linear_span']
        exact Submodule.smul_mem _ q hv
      have hprod := mul_mem (ihu q) (ihv q)
      have herr := bchSubgroupOfLieIdeal_lcs_add_err hI L m huL hvL
      have heq : (⟨q • (u + v)⟩ : BCHGroup I hI L) =
          ((⟨q • u⟩ : BCHGroup I hI L) * ⟨q • v⟩) *
            (((⟨q • u⟩ : BCHGroup I hI L) * ⟨q • v⟩)⁻¹ * ⟨q • u + q • v⟩) := by
        rw [smul_add, mul_inv_cancel_left]
      rw [heq]
      exact mul_mem hprod (Subgroup.mem_sup_right herr)
    | smul c u _ ihu =>
      intro q
      rw [smul_smul]
      exact ihu (q * c)
    | mem u hu =>
      intro q
      rcases hu with ⟨a₀, _, b, hb, rfl⟩
      set a : L := q • a₀
      have hqa : q • ⁅a₀, b⁆ = ⁅a, b⁆ := (smul_lie q a₀ b).symm
      rw [hqa]
      have hb_sup := ihm ((mem_bchSubgroupOfLieIdeal _).mpr hb)
      rw [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at hb_sup
      rcases hb_sup with ⟨g, hg, z, hz, hgz⟩
      rw [SetLike.mem_coe] at hg hz
      have hcomm_g : (⁅g, (⟨a⟩ : BCHGroup I hI L)⁆ : BCHGroup I hI L) ∈
          (⊤ : Subgroup (BCHGroup I hI L)).lowerCentralSeries (m + 1) :=
        Subgroup.commutator_mem_commutator hg trivial
      have hcomm_ga : (⁅(⟨a⟩ : BCHGroup I hI L), g⁆ : BCHGroup I hI L) ∈
          (⊤ : Subgroup (BCHGroup I hI L)).lowerCentralSeries (m + 1) := by
        rw [← commutatorElement_inv]
        exact inv_mem hcomm_g
      have hcomm_z := bchSubgroupOfLieIdeal_lcs_comm_mem hI L m a hz
      have hcomm_gz : (⁅(⟨a⟩ : BCHGroup I hI L), g * z⁆ : BCHGroup I hI L) ∈
          (⊤ : Subgroup (BCHGroup I hI L)).lowerCentralSeries (m + 1) ⊔
            bchSubgroupOfLieIdeal (hI := hI) (LieModule.lowerCentralSeries ℚ L L (m + 2)) := by
        have hid : (⁅(⟨a⟩ : BCHGroup I hI L), g * z⁆ : BCHGroup I hI L) =
            ⁅(⟨a⟩ : BCHGroup I hI L), g⁆ * (g * ⁅(⟨a⟩ : BCHGroup I hI L), z⁆ * g⁻¹) := by
          simp only [commutatorElement_def]
          group
        rw [hid]
        exact mul_mem (Subgroup.mem_sup_left hcomm_ga) (Subgroup.mem_sup_right
          ((bchSubgroupOfLieIdeal_normal (hI := hI)
            (LieModule.lowerCentralSeries ℚ L L (m + 2))).conj_mem _ hcomm_z g))
      rw [hgz] at hcomm_gz
      have hdiff := bchSubgroupOfLieIdeal_lcs_comm_err hI L m a hb
      have heq : (⟨⁅a, b⁆⟩ : BCHGroup I hI L) =
          ⁅(⟨a⟩ : BCHGroup I hI L), (⟨b⟩ : BCHGroup I hI L)⁆ *
            ((⁅(⟨a⟩ : BCHGroup I hI L), (⟨b⟩ : BCHGroup I hI L)⁆ : BCHGroup I hI L)⁻¹ *
              ⟨⁅a, b⁆⟩) :=
        (mul_inv_cancel_left _ _).symm
      rw [heq]
      exact mul_mem hcomm_gz (Subgroup.mem_sup_right hdiff)
  have h1 := hgen x.val hx 1
  simpa using h1

/-- **Lower Central Series Correspondence**: for every `k : ℕ`, the `k`-th term of the
group-theoretic lower central series of `BCHGroup I hI L` equals the subgroup corresponding to
the `k`-th term of the Lie-algebraic lower central series `LieModule.lowerCentralSeries ℚ L L k`.
-/
theorem lowerCentralSeries_bchGroup_eq_lieLowerCentralSeries
    {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) (k : ℕ) :
    (⊤ : Subgroup (BCHGroup I hI L)).lowerCentralSeries k =
      bchSubgroupOfLieIdeal (hI := hI) (LieModule.lowerCentralSeries ℚ L L k) := by
  let G := BCHGroup I hI L
  let G_lcs : ℕ → Subgroup G := fun j => (⊤ : Subgroup G).lowerCentralSeries j
  let L_lcs : ℕ → LieIdeal ℚ L := fun j => LieModule.lowerCentralSeries ℚ L L j
  let H_lcs : ℕ → Subgroup G := fun j => bchSubgroupOfLieIdeal (hI := hI) (L_lcs j)
  apply le_antisymm
  · -- Direction 1: `G_lcs k ≤ H_lcs k` by upward induction on `k`.
    induction k with
    | zero =>
      intro x _
      exact trivial
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro g hg h _
      have hg' : g.val ∈ L_lcs k := ih hg
      have hcomm := bchComm_sub_lie_mem_doubleBracket_L hI L (L_lcs k) h.val hg'
      have hinv : (⁅g, h⁆ : G) = (⁅h, g⁆ : G)⁻¹ := (commutatorElement_inv h g).symm
      rw [hinv]
      refine inv_mem ?_
      change (⁅h, g⁆ : G).val ∈ L_lcs (k + 1)
      have hbr : ⁅h.val, g.val⁆ ∈ L_lcs (k + 1) := by
        change ⁅h.val, g.val⁆ ∈ LieModule.lowerCentralSeries ℚ L L (k + 1)
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie trivial hg'
      have hle2 : ⁅(⊤ : LieIdeal ℚ L), ⁅(⊤ : LieIdeal ℚ L), L_lcs k⁆⁆ ≤ L_lcs (k + 1) := by
        change ⁅(⊤ : LieIdeal ℚ L), ⁅(⊤ : LieIdeal ℚ L), L_lcs k⁆⁆ ≤
          LieModule.lowerCentralSeries ℚ L L (k + 1)
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_le_right _ _
      have heq : (⁅h, g⁆ : G).val = ⁅h.val, g.val⁆ + ((⁅h, g⁆ : G).val - ⁅h.val, g.val⁆) := by
        abel
      rw [heq]
      exact add_mem hbr (hle2 hcomm)
  · -- Direction 2: `H_lcs k ≤ G_lcs k` via `∀ r, ∀ j, H_lcs j ≤ G_lcs j ⊔ H_lcs r`, then `r = N`!
    let N := hI.choose
    have hN : idealPow I N = ⊥ := hI.choose_spec
    have hG_anti : Antitone G_lcs := by
      refine antitone_nat_of_succ_le fun j => ?_
      change (⊤ : Subgroup G).lowerCentralSeries (j + 1) ≤ (⊤ : Subgroup G).lowerCentralSeries j
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro g hg h _
      have hnorm : (G_lcs j).Normal := inferInstance
      have h1 : h * g⁻¹ * h⁻¹ ∈ G_lcs j := hnorm.conj_mem g⁻¹ (inv_mem hg) h
      have heq : (⁅g, h⁆ : G) = g * (h * g⁻¹ * h⁻¹) := by
        simp only [commutatorElement_def]
        group
      rw [heq]
      exact mul_mem hg h1
    have hL_anti : Antitone L_lcs := by
      refine antitone_nat_of_succ_le fun j => ?_
      change LieModule.lowerCentralSeries ℚ L L (j + 1) ≤ LieModule.lowerCentralSeries ℚ L L j
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_le_right _ _
    have hH_anti : Antitone H_lcs := fun i j hij x hx => hL_anti hij hx
    have hmain : ∀ r : ℕ, ∀ j : ℕ, H_lcs j ≤ G_lcs j ⊔ H_lcs r := by
      intro r
      induction r with
      | zero =>
        intro j x _
        exact le_sup_right (a := G_lcs j) (b := H_lcs 0) (show x ∈ H_lcs 0 from trivial)
      | succ r ihr =>
        have hstep : H_lcs r ≤ G_lcs r ⊔ H_lcs (r + 1) := by
          cases r with
          | zero =>
            intro x _
            exact le_sup_left (a := G_lcs 0) (b := H_lcs 1) (show x ∈ G_lcs 0 from trivial)
          | succ m =>
            exact bchSubgroupOfLieIdeal_lcs_le_sup_succ hI L m (ihr m)
        intro j
        by_cases hj : r ≤ j
        · by_cases hjeq : j = r
          · subst hjeq; exact hstep
          · have hlt : r + 1 ≤ j := by omega
            exact (hH_anti hlt).trans le_sup_right
        · have hjr : j ≤ r := by omega
          calc H_lcs j ≤ G_lcs j ⊔ H_lcs r := ihr j
            _ ≤ G_lcs j ⊔ (G_lcs r ⊔ H_lcs (r + 1)) := sup_le_sup_left hstep _
            _ = (G_lcs j ⊔ G_lcs r) ⊔ H_lcs (r + 1) := (sup_assoc _ _ _).symm
            _ = G_lcs j ⊔ H_lcs (r + 1) := by rw [sup_eq_left.mpr (hG_anti hjr)]
    have hbot : H_lcs N = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      apply BCHGroup.toA_injective
      rw [BCHGroup.one_toA]
      have hmem := lieLowerCentralSeries_le_idealPow L N hx
      exact eq_zero_of_mem_idealPow_eq_bot hN (idealPow_anti I (Nat.le_succ N) hmem)
    have hfin := hmain N k
    rwa [hbot, sup_bot_eq] at hfin

/-- Every `BCHGroup I hI L` is a nilpotent group (`Group.IsNilpotent`). -/
theorem bchGroup_isNilpotent {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) :
    Group.IsNilpotent (BCHGroup I hI L) := by
  let N := hI.choose
  have hN : idealPow I N = ⊥ := hI.choose_spec
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨N, ?_⟩
  rw [lowerCentralSeries_bchGroup_eq_lieLowerCentralSeries hI L N, eq_bot_iff]
  intro x hx
  apply BCHGroup.toA_injective
  rw [BCHGroup.one_toA]
  exact eq_zero_of_mem_idealPow_eq_bot hN
    (idealPow_anti I (Nat.le_succ N) (lieLowerCentralSeries_le_idealPow L N hx))

end MalcevCorrespondence

end ExoticS4.NilpotentBCHMalcev
