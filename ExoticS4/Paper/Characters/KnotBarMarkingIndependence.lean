module

public import ExoticS4.Paper.Characters.SatellitePinPrimeReduction
public import ExoticS4.Paper.Characters.KnotBarMarkingTargets
import all TauCeti.FieldTheory.FunctionField.Basic

/-!
# Full-component knot-bar narrow marking words and eigenvalue-ratio independence

Given a complex matched pin `pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)` with
transcendental shared meridian squared traces (proved unconditionally by
`exists_two_prime_rigid_matchedPin_complex_indep`), a knot bar `b : Fin 2`, and any combinatorial
`ZonedTriangulation` `T`, we construct a full vertex word assignment
`knotBarMarkingWord pin hc hgl0 hC hgl1 b T : Fin (T.genus + 1) → H b.castSucc` such that:
1. `word 0 = 1`,
2. `∀ j : BarGenerator, word (T.generatorVertex j) = knotBarGenerator p₁ p₂ b j`
   (hence `Subgroup.closure (Set.range word) = ⊤`),
3. every edge cuff `word (T.edge e).1 * (word (T.edge e).2)⁻¹` lies in some constituent piece
   `(incl b.castSucc j).range` (narrowness, X 1489–1522),
4. for every triangle face `P : Fin (2 * T.genus - 2)`, the three cuff matrices under
   `pin.ρ b.castSucc` satisfy `EigenvalueRatiosIndependent` in `ℂ`
   (paper X, Proposition 3.4(2), lines 1523–1618).
-/

@[expose] public section

namespace ExoticS4.Characters

open Matrix SL2 KnotBar.Satellite ProjectiveLine Marking
open scoped MatrixGroups Polynomial

local notation "SL" R => SpecialLinearGroup (Fin 2) R
local notation "SLmap" => SpecialLinearGroup.map (n := Fin 2)

/-! ### 1. Pin-zone and meridian index bridges -/

section PinIndexBridge

/-- The zone index `Fin 6` (used in `pinZoneGroup`) corresponding to knot bar `b : Fin 2` and
constituent zone `z : Fin 3`. -/
def knotZoneIdx (b : Fin 2) (z : Fin 3) : Fin 6 :=
  ⟨3 * b.val + z.val, by omega⟩

theorem pinZoneBar_knotZoneIdx (b : Fin 2) (z : Fin 3) :
    pinZoneBar (knotZoneIdx b z) = b.castSucc := by
  fin_cases b <;> fin_cases z <;> rfl

theorem pinZonePiece_knotZoneIdx (b : Fin 2) (z : Fin 3) :
    pinZonePiece (knotZoneIdx b z) = z := by
  fin_cases b <;> fin_cases z <;> rfl

/-- The shared meridian index `Fin 4` corresponding to knot bar `b : Fin 2` and separating cycle
`c : Fin 2` (`0` for `selfA * selfB`, `1` for `gluingMeridian`). -/
def knotMeridianIdx (b c : Fin 2) : Fin 4 :=
  ⟨2 * b.val + c.val, by omega⟩

theorem sharedMeridian_knotMeridianIdx {R : Type} [CommRing R]
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (M : IntegralMatchedPin R (satelliteBarGroups p₁ p₂ hp₁ hp₂)) (b c : Fin 2) :
    M.sharedMeridian (knotMeridianIdx b c) =
      M.ρ b.castSucc (knotCycleMeridian (hp₁ := hp₁) (hp₂ := hp₂) b c) := by
  fin_cases b <;> fin_cases c <;>
    simp [knotMeridianIdx, knotCycleMeridian, IntegralMatchedPin.sharedMeridian]

private lemma pinZone_eval_cast {R : Type} [CommRing R]
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (M : IntegralMatchedPin R (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (b : Fin 2) (z : Fin 3)
    (w' : (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece
      (pinZoneBar (knotZoneIdx b z)) (pinZonePiece (knotZoneIdx b z))) :
    M.ρ b.castSucc ((satelliteBarGroups p₁ p₂ hp₁ hp₂).incl b.castSucc z
      (cast (by rw [pinZoneBar_knotZoneIdx, pinZonePiece_knotZoneIdx]) w')) =
    M.zoneRep (knotZoneIdx b z) w' := by
  fin_cases b <;> fin_cases z <;> rfl

end PinIndexBridge

/-- Eigenvalue-ratio multiplicative independence for a triple of `SL₂(ℂ)` cuff matrices
(matching `PlacedBarPantsMarking.Independent` and `NarrowMarking.independent` definitionally). -/
def CuffEigenvalueRatiosIndependent (M : Fin 3 → SL ℂ) : Prop :=
  ∀ r : Fin 3 → AlgebraicClosure ℂ,
    (∀ t, r t ≠ 0 ∧ r t + (r t)⁻¹ = algebraMap ℂ (AlgebraicClosure ℂ) ((M t).val.trace ^ 2 - 2)) →
    ∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic ℚ (∏ t, r t ^ e t)

/-! ### 2. Lifting free-vertex words and proving `CuffEigenvalueRatiosIndependent` -/

section KnotBarMarkingConstruction

/-- Lift free-vertex words from simultaneous projective surjectivity on `Localization.Away s`,
producing conflicting odd-degree finite-field discriminant tests for every non-cycle edge and
every pair of distinct non-cycle edges of each triangle. -/
private theorem exists_knotBar_freeWords_of_slice
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    {A Aloc B₀ Cring : Type} {p : ℕ} [Fact p.Prime] (hp_ge : 41 ≤ p)
    [CommRing A] [CommRing Aloc] [Field B₀] [Finite B₀] [CharP B₀ p]
    [CommRing Cring] [Algebra B₀ Cring]
    (M : IntegralMatchedPin A (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (qLoc : A →+* Aloc) (Mloc : IntegralMatchedPin Aloc (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hMloc : Mloc = M.map qLoc)
    (eigLoc : Fin 4 → Alocˣ)
    (hEigenLoc : ∀ k : Fin 4, (Mloc.sharedMeridian k).val.charpoly.IsRoot (eigLoc k : Aloc))
    (σ : Aloc →+* Cring) (s : Cring)
    (hpresc : ∀ (m minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
      ∃ xU : ∀ j : Fin m,
        Localization.Away s →ₐ[B₀] FiniteField.Extension B₀ p (2 * (d + j.val) + 1),
      (∀ j : Fin m, ∀ k : Fin 4,
        (Nat.card (FiniteField.Extension B₀ p (2 * (d + j.val) + 1))).sqrt + 1 <
          orderOf (Units.map ((xU j).toRingHom.comp ((algebraMap Cring _).comp σ)).toMonoidHom
            (eigLoc k) ^ 2)) ∧
      ∀ i : Fin 6, Function.Surjective (fun w : (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece
          (pinZoneBar i) (pinZonePiece i) =>
        fun j : Fin m => projectiveQuotient (FiniteField.Extension B₀ p (2 * (d + j.val) + 1))
          (SLmap ((xU j).toRingHom.comp ((algebraMap Cring _).comp σ)) (Mloc.zoneRep i w))))
    (b : Fin 2) (T : ZonedTriangulation) :
    let U := Localization.Away s
    let φU : A →+* U := ((algebraMap Cring U).comp σ).comp qLoc
    ∃ (freeWord : ∀ (v : Fin (T.genus + 1)) (hv : T.IsFree v),
        (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece b.castSucc
          (T.exists_interior_zone_of_isFree hv).choose)
      (d : ℕ)
      (xU : ∀ j : Fin (Fintype.card (KnotBarTestIdx T)),
        U →ₐ[B₀] FiniteField.Extension B₀ p (2 * (d + j.val) + 1)),
      let word := zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord
      let ΔU (e : Fin (3 * T.genus - 3)) : U :=
        traceDiscriminant (SLmap φU (M.ρ b.castSucc (word (T.edge e).1 * (word (T.edge e).2)⁻¹)))
      (∀ e : Fin (3 * T.genus - 3), ¬ T.IsCycleEdge e →
        ∃ j₁ j₂, IsUnit (xU j₁ (ΔU e)) ∧ IsUnit (xU j₂ (ΔU e)) ∧
          IsSquare (xU j₁ (ΔU e)) ∧ ¬ IsSquare (xU j₂ (ΔU e))) ∧
      (∀ (P : Fin (2 * T.genus - 2)) {t₁ t₂ : Fin 3}, t₁ ≠ t₂ →
        ¬ T.IsCycleEdge (T.pants P t₁) → ¬ T.IsCycleEdge (T.pants P t₂) →
        ∃ j₁ j₂, IsUnit (xU j₁ (ΔU (T.pants P t₁) * ΔU (T.pants P t₂))) ∧
          IsUnit (xU j₂ (ΔU (T.pants P t₁) * ΔU (T.pants P t₂))) ∧
          IsSquare (xU j₁ (ΔU (T.pants P t₁) * ΔU (T.pants P t₂))) ∧
          ¬ IsSquare (xU j₂ (ΔU (T.pants P t₁) * ΔU (T.pants P t₂)))) := by
  classical
  let Bgrp := satelliteBarGroups p₁ p₂ hp₁ hp₂
  let U := Localization.Away s
  let φU : A →+* U := ((algebraMap Cring U).comp σ).comp qLoc
  have hcharB₀ : ringChar B₀ ≠ 2 := by rw [ringChar.eq B₀ p]; omega
  let eIdx : KnotBarTestIdx T ≃ Fin (Fintype.card (KnotBarTestIdx T)) :=
    Fintype.equivFin (KnotBarTestIdx T)
  obtain ⟨d, hd, xU, hord_raw, hsurj_raw⟩ :=
    hpresc (Fintype.card (KnotBarTestIdx T)) T.maxCyclePowerDiff
  let E (j : Fin (Fintype.card (KnotBarTestIdx T))) :=
    FiniteField.Extension B₀ p (2 * (d + j.val) + 1)
  have hcharE (j) : ringChar (E j) ≠ 2 := by rw [← Algebra.ringChar_eq B₀ (E j)]; exact hcharB₀
  have hsizeE (j) : 4 ≤ Nat.card (E j) := by
    have : CharP (E j) p := charP_of_injective_algebraMap (algebraMap B₀ (E j)).injective p
    exact (by omega : 4 ≤ p).trans (Nat.le_of_dvd Nat.card_pos (dvd_card_field (p := p)))
  have hord_bound (j) (k : Fin 4) :
      T.maxCyclePowerDiff < orderOf
        (Units.map ((xU j).toRingHom.comp ((algebraMap Cring U).comp σ)).toMonoidHom
          (eigLoc k) ^ 2) := by
    have h1 : (Nat.card (E j)).sqrt + 1 <
        orderOf (Units.map ((xU j).toRingHom.comp ((algebraMap Cring U).comp σ)).toMonoidHom
          (eigLoc k) ^ 2) := hord_raw j k
    have hpow : 2 ^ d ≤ (Nat.card (E j)).sqrt := by
      rw [Nat.le_sqrt, ← pow_two, ← pow_mul, mul_comm d 2, FiniteField.natCard_extension B₀ p]
      calc 2 ^ (2 * d) ≤ 2 ^ (2 * (d + j.val) + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ (Nat.card B₀) ^ (2 * (d + j.val) + 1) := Nat.pow_le_pow_left Finite.one_lt_card _
    have hlt_pow : T.maxCyclePowerDiff < 2 ^ d := lt_of_le_of_lt hd Nat.lt_two_pow_self
    omega
  let evA (j) : A →+* E j := (xU j).toRingHom.comp φU
  let σE (j) : Bgrp.H b.castSucc →* SL (E j) := (SLmap (evA j)).comp (M.ρ b.castSucc)
  let zE (j) (c : Fin 2) : (E j)ˣ :=
    Units.map ((xU j).toRingHom.comp ((algebraMap Cring U).comp σ)).toMonoidHom
      (eigLoc (knotMeridianIdx b c))
  have hzE (j) (c : Fin 2) : (σE j (knotCycleMeridian b c)).val.charpoly.IsRoot (zE j c : E j) := by
    have hmer : σE j (knotCycleMeridian b c) =
        SLmap ((xU j).toRingHom.comp ((algebraMap Cring U).comp σ))
          (Mloc.sharedMeridian (knotMeridianIdx b c)) := by
      rw [sharedMeridian_knotMeridianIdx Mloc b c, hMloc]; ext r s'; rfl
    rw [hmer, sl_val_map, Matrix.charpoly_map]
    exact (hEigenLoc (knotMeridianIdx b c)).map _
  obtain ⟨target, htarget⟩ := exists_testIdx_targets b eIdx
    hcharE hsizeE σE zE hzE (fun j c => hord_bound j (knotMeridianIdx b c))
  have hfree_exists (v : Fin (T.genus + 1)) (hv : T.IsFree v) :
      ∃ w : Bgrp.piece b.castSucc (T.exists_interior_zone_of_isFree hv).choose,
        ∀ idx : KnotBarTestIdx T,
          projectiveQuotient (E (eIdx idx))
            (σE (eIdx idx) (Bgrp.incl b.castSucc
              (T.exists_interior_zone_of_isFree hv).choose w)) =
          projectiveQuotient (E (eIdx idx)) (target (eIdx idx) v) := by
    let z := (T.exists_interior_zone_of_isFree hv).choose
    let iZone := knotZoneIdx b z
    let tgtProj : ∀ j : Fin (Fintype.card (KnotBarTestIdx T)),
        ProjectiveSpecialLinearGroup (Fin 2) (E j) :=
      fun j => projectiveQuotient (E j) (target j v)
    obtain ⟨w', hw'⟩ := hsurj_raw iZone tgtProj
    let w : Bgrp.piece b.castSucc z :=
      cast (by rw [pinZoneBar_knotZoneIdx, pinZonePiece_knotZoneIdx]) w'
    refine ⟨w, fun idx => ?_⟩
    have h1 := congrFun hw' (eIdx idx)
    dsimp only [tgtProj] at h1
    rw [← h1]
    congr 1
    have hcast := pinZone_eval_cast M b z w'
    apply Subtype.ext; ext r s'
    rw [hMloc]
    change (xU (eIdx idx)) (φU ((M.ρ b.castSucc (Bgrp.incl b.castSucc z w)).val r s')) =
      (xU (eIdx idx)) (algebraMap Cring U (σ (qLoc ((M.zoneRep iZone w').val r s'))))
    rw [show M.ρ b.castSucc (Bgrp.incl b.castSucc z w) = M.zoneRep iZone w' from hcast]
    rfl
  choose freeWord hfreeWord using hfree_exists
  let word := zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord
  let ΔU (e : Fin (3 * T.genus - 3)) : U :=
    traceDiscriminant (SLmap φU (M.ρ b.castSucc (word (T.edge e).1 * (word (T.edge e).2)⁻¹)))
  have hproj_word (idx : KnotBarTestIdx T) (v : Fin (T.genus + 1)) :
      projectiveQuotient (E (eIdx idx)) (σE (eIdx idx) (word v)) =
      projectiveQuotient (E (eIdx idx))
        (if T.IsFree v then target (eIdx idx) v else σE (eIdx idx) (zonedFixedWord T b v)) := by
    by_cases hv : T.IsFree v
    · simp only [hv, ↓reduceIte, word, zonedFullWord, ↓reduceDIte]; exact hfreeWord v hv idx
    · simp only [hv, ↓reduceIte, word, zonedFullWord_of_isFixed T b freeWord (not_not.mp hv)]
  have heval_ΔU (idx : KnotBarTestIdx T) (e : Fin (3 * T.genus - 3)) :
      xU (eIdx idx) (ΔU e) =
        let val v :=
          if T.IsFree v then target (eIdx idx) v else σE (eIdx idx) (zonedFixedWord T b v)
        traceDiscriminant (val (T.edge e).1 * (val (T.edge e).2)⁻¹) := by
    have hmap : xU (eIdx idx) (ΔU e) =
        traceDiscriminant (σE (eIdx idx) (word (T.edge e).1) *
          (σE (eIdx idx) (word (T.edge e).2))⁻¹) := by
      dsimp only [ΔU]
      have h1 : xU (eIdx idx) (traceDiscriminant (SLmap φU
          (M.ρ b.castSucc (word (T.edge e).1 * (word (T.edge e).2)⁻¹)))) =
          traceDiscriminant (SLmap (xU (eIdx idx)).toRingHom
            (SLmap φU (M.ρ b.castSucc (word (T.edge e).1 * (word (T.edge e).2)⁻¹)))) := by
        simp only [traceDiscriminant, SL2.tr, map_sub, map_pow, map_ofNat]
        congr 2; exact AddMonoidHom.map_trace (xU (eIdx idx)).toRingHom _
      rw [h1]; congr 1; rw [← map_inv, ← map_mul]; ext r s'; rfl
    rw [hmap]
    exact traceDiscriminant_mul_inv_of_proj_eq (hproj_word idx _) (hproj_word idx _)
  refine ⟨freeWord, d, xU, fun e he => ?_, fun P t₁ t₂ hne h1 h2 => ?_⟩
  · let j₁ := KnotBarTestIdx.singleEdge e true
    let j₂ := KnotBarTestIdx.singleEdge e false
    have ht1 := htarget j₁ he; have ht2 := htarget j₂ he
    dsimp only at ht1 ht2
    rw [← heval_ΔU j₁ e] at ht1; rw [← heval_ΔU j₂ e] at ht2
    exact ⟨eIdx j₁, eIdx j₂, ht1.1, ht2.1, ht1.2, ht2.2⟩
  · let j₁ := KnotBarTestIdx.pairEdge P t₁ t₂ true
    let j₂ := KnotBarTestIdx.pairEdge P t₁ t₂ false
    have ht1 := htarget j₁ hne h1 h2; have ht2 := htarget j₂ hne h1 h2
    dsimp only at ht1 ht2
    rw [← heval_ΔU j₁ (T.pants P t₁), ← heval_ΔU j₁ (T.pants P t₂), ← map_mul] at ht1
    rw [← heval_ΔU j₂ (T.pants P t₁), ← heval_ΔU j₂ (T.pants P t₂), ← map_mul] at ht2
    exact ⟨eIdx j₁, eIdx j₂, ht1.1, ht2.1, ht1.2, ht2.2⟩

/-- Core slice-to-independence construction: combines `exists_knotBar_freeWords_of_slice` with the
geometric compositum `G` over `B₀` to deduce `EigenvalueRatiosIndependent` in `ℂ`. -/
private theorem exists_knotBar_word_of_slice
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    {A Aloc B₀ Cring F : Type} {p : ℕ} [Fact p.Prime] (hp_ge : 41 ≤ p)
    [CommRing A] [CommRing Aloc]
    [Field B₀] [Finite B₀] [CharP B₀ p]
    [CommRing Cring] [IsDomain Cring] [Algebra B₀ Cring] [IsIntegrallyClosed Cring]
    [Field F] [Algebra B₀ F] [Algebra Cring F] [IsScalarTower B₀ Cring F] [IsFractionRing Cring F]
    (hF : TauCeti.IsFunctionField B₀ F) (hex : IsIntegrallyClosedIn B₀ F)
    (ιA : A →+* ℂ) (hιA : Function.Injective ιA)
    (M : IntegralMatchedPin A (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hρ : ∀ b, (SLmap ιA).comp (M.ρ b) = pin.ρ b)
    (qLoc : A →+* Aloc) (Mloc : IntegralMatchedPin Aloc (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hMloc : Mloc = M.map qLoc)
    (eigLoc : Fin 4 → Alocˣ)
    (hEigenLoc : ∀ k : Fin 4, (Mloc.sharedMeridian k).val.charpoly.IsRoot (eigLoc k : Aloc))
    (σ : Aloc →+* Cring) (s : Cring) (hs : s ≠ 0)
    (hmerC : ∀ k : Fin 4, Transcendental B₀ (σ ((Mloc.sharedMeridian k).val.trace ^ 2)))
    (hpresc : ∀ (m minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
      ∃ xU : ∀ j : Fin m,
        Localization.Away s →ₐ[B₀] FiniteField.Extension B₀ p (2 * (d + j.val) + 1),
      (∀ j : Fin m, ∀ k : Fin 4,
        (Nat.card (FiniteField.Extension B₀ p (2 * (d + j.val) + 1))).sqrt + 1 <
          orderOf (Units.map ((xU j).toRingHom.comp ((algebraMap Cring _).comp σ)).toMonoidHom
            (eigLoc k) ^ 2)) ∧
      ∀ i : Fin 6, Function.Surjective (fun w : (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece
          (pinZoneBar i) (pinZonePiece i) =>
        fun j : Fin m => projectiveQuotient (FiniteField.Extension B₀ p (2 * (d + j.val) + 1))
          (SLmap ((xU j).toRingHom.comp ((algebraMap Cring _).comp σ)) (Mloc.zoneRep i w))))
    (b : Fin 2) (T : ZonedTriangulation) :
    ∃ freeWord : ∀ (v : Fin (T.genus + 1)) (hv : T.IsFree v),
        (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece b.castSucc
          (T.exists_interior_zone_of_isFree hv).choose,
      let word := zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord
      ∀ P : Fin (2 * T.genus - 2),
        CuffEigenvalueRatiosIndependent (fun t : Fin 3 =>
          pin.ρ b.castSucc
            (word (T.edge (T.pants P t)).1 * (word (T.edge (T.pants P t)).2)⁻¹)) := by
  let Bgrp := satelliteBarGroups p₁ p₂ hp₁ hp₂
  let U := Localization.Away s
  have hU_dom : IsDomain U := (isDomain_localizationAway hs).1
  have hU_inj : Function.Injective (algebraMap Cring U) := (isDomain_localizationAway hs).2
  have hU_normal : IsIntegrallyClosed U := isIntegrallyClosed_localizationAway hs
  let : Algebra U F := localizationAwayFractionAlgebra hs
  have : IsScalarTower Cring U F := isScalarTower_localizationAwayFraction hs
  have : IsScalarTower B₀ U F := isScalarTower_base_localizationAwayFraction hs
  have hU_frac : IsFractionRing U F := isFractionRing_localizationAway hs
  obtain ⟨G, _, _, _, _, Cfield, _, _, hU_Cfield, _, hexC, hgeom⟩ :=
    exists_geometric_compositum_for_slice (B := B₀) (Cring := U) (F := F) hF hex
  have hcharB₀ : ringChar B₀ ≠ 2 := by rw [ringChar.eq B₀ p]; omega
  have : CharP G p := charP_of_injective_algebraMap (algebraMap B₀ G).injective p
  have : NeZero (2 : G) := NeZero.of_not_dvd (R := G) (n := 2) (p := p) (fun hdvd => by
    have := Nat.le_of_dvd (by decide) hdvd; omega)
  let : Algebra (ZMod p) B₀ := ZMod.algebra B₀ p
  let : Algebra (ZMod p) G := ZMod.algebra G p
  have : IsScalarTower (ZMod p) B₀ G := IsScalarTower.of_algebraMap_eq fun x => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x; simp
  let φU : A →+* U := ((algebraMap Cring U).comp σ).comp qLoc
  let φG : A →+* G := (algebraMap Cfield G).comp ((algebraMap U Cfield).comp φU)
  obtain ⟨freeWord, d, xU, hsingle_tests, hpair_tests⟩ :=
    exists_knotBar_freeWords_of_slice hp_ge M qLoc Mloc hMloc eigLoc hEigenLoc σ s hpresc b T
  let word := zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord
  let ΔU (e : Fin (3 * T.genus - 3)) : U :=
    traceDiscriminant (SLmap φU (M.ρ b.castSucc (word (T.edge e).1 * (word (T.edge e).2)⁻¹)))
  have hodd (j : Fin (Fintype.card (KnotBarTestIdx T))) :
      Odd (Module.finrank B₀ (FiniteField.Extension B₀ p (2 * (d + j.val) + 1))) := by
    rw [FiniteField.finrank_extension B₀ p]; exact ⟨d + j.val, rfl⟩
  have hΔU_to_G (e : Fin (3 * T.genus - 3)) :
      ((algebraMap U Cfield (ΔU e) : Cfield) : G) =
        traceDiscriminant (SLmap φG (M.ρ b.castSucc
          (word (T.edge e).1 * (word (T.edge e).2)⁻¹))) := by
    change algebraMap Cfield G (algebraMap U Cfield (ΔU e)) = _
    dsimp only [ΔU, traceDiscriminant, SL2.tr]
    simp only [map_sub, map_pow, map_ofNat]
    congr 2
    have h1 : ((SLmap φG (M.ρ b.castSucc (word (T.edge e).1 * (word (T.edge e).2)⁻¹))).val).trace =
        φG ((M.ρ b.castSucc (word (T.edge e).1 * (word (T.edge e).2)⁻¹)).val.trace) :=
      (AddMonoidHom.map_trace φG _).symm
    have h2 : ((SLmap φU (M.ρ b.castSucc (word (T.edge e).1 * (word (T.edge e).2)⁻¹))).val).trace =
        φU ((M.ρ b.castSucc (word (T.edge e).1 * (word (T.edge e).2)⁻¹)).val.trace) :=
      (AddMonoidHom.map_trace φU _).symm
    rw [h1, h2]; rfl
  have hbij := bijective_geometric_scalar_extension (B := B₀) (C := Cfield) (G := G) hexC hgeom
  have hnoncycle_nsq (e : Fin (3 * T.genus - 3)) (he : ¬ T.IsCycleEdge e) :
      ¬ IsSquare (traceDiscriminant (SLmap φG (M.ρ b.castSucc
        (word (T.edge e).1 * (word (T.edge e).2)⁻¹)))) := by
    rw [← hΔU_to_G e]
    obtain ⟨j₁, j₂, hu1, hu2, hsq1, hnsq2⟩ := hsingle_tests e he
    exact not_geometric_square_of_conflicting_tests hcharB₀ hbij (xU j₁) (xU j₂)
      (hodd j₁) (hodd j₂) (ΔU e) hu1 hu2 hsq1 hnsq2
  have hpair_nsq (P : Fin (2 * T.genus - 2)) {t₁ t₂ : Fin 3} (hne : t₁ ≠ t₂)
      (h1 : ¬ T.IsCycleEdge (T.pants P t₁)) (h2 : ¬ T.IsCycleEdge (T.pants P t₂)) :
      ¬ IsSquare (traceDiscriminant (SLmap φG (M.ρ b.castSucc
          (word (T.edge (T.pants P t₁)).1 * (word (T.edge (T.pants P t₁)).2)⁻¹))) *
        traceDiscriminant (SLmap φG (M.ρ b.castSucc
          (word (T.edge (T.pants P t₂)).1 * (word (T.edge (T.pants P t₂)).2)⁻¹)))) := by
    rw [← hΔU_to_G (T.pants P t₁), ← hΔU_to_G (T.pants P t₂), ← MulMemClass.coe_mul, ← map_mul]
    obtain ⟨j₁, j₂, hu1, hu2, hsq1, hnsq2⟩ := hpair_tests P hne h1 h2
    exact not_geometric_square_of_conflicting_tests hcharB₀ hbij (xU j₁) (xU j₂)
      (hodd j₁) (hodd j₂) (ΔU (T.pants P t₁) * ΔU (T.pants P t₂)) hu1 hu2 hsq1 hnsq2
  have hcycle_props (e : Fin (3 * T.genus - 3)) (he : T.IsCycleEdge e) :
      Transcendental (ZMod p)
        ((SLmap φG (M.ρ b.castSucc
          (word (T.edge e).1 * (word (T.edge e).2)⁻¹))).val.trace ^ 2) ∧
      IsSquare (traceDiscriminant (SLmap φG (M.ρ b.castSucc
        (word (T.edge e).1 * (word (T.edge e).2)⁻¹)))) ∧
      traceDiscriminant (SLmap φG (M.ρ b.castSucc
        (word (T.edge e).1 * (word (T.edge e).2)⁻¹))) ≠ 0 := by
    obtain ⟨c₀, k₁, k₂, hr1, hr2, hk_ne⟩ := T.isCycleEdge_spec he
    have hw1 : word (T.edge e).1 = (knotCycleMeridian b c₀) ^ k₁ := by
      rw [show word (T.edge e).1 = zonedFixedWord T b (T.edge e).1 from
        zonedFullWord_of_isFixed T b freeWord he.1, zonedFixedWord_cycle T b hr1]
    have hw2 : word (T.edge e).2 = (knotCycleMeridian b c₀) ^ k₂ := by
      rw [show word (T.edge e).2 = zonedFixedWord T b (T.edge e).2 from
        zonedFullWord_of_isFixed T b freeWord he.2, zonedFixedWord_cycle T b hr2]
    have hmat_eq : SLmap φG (M.ρ b.castSucc (word (T.edge e).1 * (word (T.edge e).2)⁻¹)) =
        (SLmap φG (M.ρ b.castSucc (knotCycleMeridian b c₀))) ^ (k₁ - k₂) := by
      rw [hw1, hw2, ← _root_.zpow_sub, map_zpow, map_zpow]
    rw [hmat_eq]
    let kIdx := knotMeridianIdx b c₀
    let ιG_loc : Aloc →+* G :=
      (algebraMap Cfield G).comp ((algebraMap U Cfield).comp ((algebraMap Cring U).comp σ))
    let zG : Gˣ := Units.map ιG_loc.toMonoidHom (eigLoc kIdx)
    have hM_eq : SLmap φG (M.ρ b.castSucc (knotCycleMeridian b c₀)) =
        SLmap ιG_loc (Mloc.sharedMeridian kIdx) := by
      rw [sharedMeridian_knotMeridianIdx Mloc b c₀, hMloc]; ext r s'; rfl
    have hzG : (SLmap φG (M.ρ b.castSucc (knotCycleMeridian b c₀))).val.charpoly.IsRoot
        (zG : G) := by
      rw [hM_eq, sl_val_map, Matrix.charpoly_map]; exact (hEigenLoc kIdx).map ιG_loc
    have htrans_M : Transcendental (ZMod p)
        ((SLmap φG (M.ρ b.castSucc (knotCycleMeridian b c₀))).val.trace ^ 2) := by
      have htrC_G : (SLmap φG (M.ρ b.castSucc (knotCycleMeridian b c₀))).val.trace ^ 2 =
          algebraMap Cfield G (algebraMap U Cfield (algebraMap Cring U
            (σ ((Mloc.sharedMeridian kIdx).val.trace ^ 2)))) := by
        rw [hM_eq]
        have h1 : (SLmap ιG_loc (Mloc.sharedMeridian kIdx)).val.trace =
            ιG_loc (Mloc.sharedMeridian kIdx).val.trace :=
          (AddMonoidHom.map_trace ιG_loc _).symm
        rw [h1, ← map_pow]; rfl
      rw [htrC_G]
      have : IsFractionRing U Cfield := hU_Cfield
      have hinjCG : Function.Injective
          ((algebraMap Cfield G).comp ((algebraMap U Cfield).comp (algebraMap Cring U))) :=
        (algebraMap Cfield G).injective.comp ((IsFractionRing.injective U Cfield).comp hU_inj)
      let algCG : Cring →ₐ[B₀] G :=
        (IsScalarTower.toAlgHom B₀ Cfield G).comp
          ((IsScalarTower.toAlgHom B₀ U Cfield).comp (IsScalarTower.toAlgHom B₀ Cring U))
      have htransB₀ :
          Transcendental B₀ (algCG (σ ((Mloc.sharedMeridian kIdx).val.trace ^ 2))) := by
        intro halg; apply hmerC kIdx
        obtain ⟨q, hq0, hq⟩ := halg
        refine ⟨q, hq0, hinjCG ?_⟩
        have h1 : algCG (Polynomial.aeval (σ ((Mloc.sharedMeridian kIdx).val.trace ^ 2)) q) =
            0 := by
          rw [← Polynomial.aeval_algHom_apply algCG
            (σ ((Mloc.sharedMeridian kIdx).val.trace ^ 2)) q]
          exact hq
        exact h1.trans (map_zero algCG).symm
      exact htransB₀.restrictScalars (algebraMap (ZMod p) B₀).injective
    exact cycle_edge_transcendental_and_square (p := p) _ zG hzG htrans_M (sub_ne_zero.mpr hk_ne)
  refine ⟨freeWord, fun P r hr e he => ?_⟩
  let cuff (t : Fin 3) : Bgrp.H b.castSucc :=
    word (T.edge (T.pants P t)).1 * (word (T.edge (T.pants P t)).2)⁻¹
  let : Algebra A ℂ := ιA.toAlgebra
  refine not_isAlgebraic_rat_prod_zpow_of_integral_rep_mod_prime (R := A) (K := ℂ) (F := G)
    (p := p) hιA (pin.ρ b.castSucc) (M.ρ b.castSucc)
    (fun g => (DFunLike.congr_fun (hρ b.castSucc) g).symm) φG cuff ?_ ?_ r hr e he
  · intro t
    by_cases hc : T.IsCycleEdge (T.pants P t)
    · exact (hcycle_props (T.pants P t) hc).1
    · exact transcendental_zmod_of_not_isSquare_discriminant (p := p) (B := B₀)
        (hnoncycle_nsq (T.pants P t) hc)
  · intro t₁ t₂ hne
    by_cases hc1 : T.IsCycleEdge (T.pants P t₁)
    · have hc2 : ¬ T.IsCycleEdge (T.pants P t₂) := fun h2 =>
        T.not_both_cycleEdge_of_triangle P hne ⟨hc1, h2⟩
      obtain ⟨_, hsq1, hne1⟩ := hcycle_props (T.pants P t₁) hc1
      exact not_isSquare_mul_of_isSquare_ne_zero hsq1 hne1 (hnoncycle_nsq (T.pants P t₂) hc2)
    · by_cases hc2 : T.IsCycleEdge (T.pants P t₂)
      · obtain ⟨_, hsq2, hne2⟩ := hcycle_props (T.pants P t₂) hc2
        rw [mul_comm]
        exact not_isSquare_mul_of_isSquare_ne_zero hsq2 hne2 (hnoncycle_nsq (T.pants P t₁) hc1)
      · exact hpair_nsq P hne hc1 hc2

/-- Abstract quotient-domain wrapper to localize away from the six-zone defect product and invoke
`exists_pin_slice_geometric_prescriptions_of_prime` cleanly without subalgebra TC diamonds. -/
private theorem exists_knotBar_word_of_quotient
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    {A Qring : Type} {p : ℕ} [Fact p.Prime] (hp_ge : 41 ≤ p)
    [CommRing A] [CommRing Qring] [IsDomain Qring]
    [Algebra (ZMod p) Qring] [Algebra.FiniteType (ZMod p) Qring]
    (ιA : A →+* ℂ) (hιA : Function.Injective ιA)
    (M : IntegralMatchedPin A (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hρ : ∀ b, (SLmap ιA).comp (M.ρ b) = pin.ρ b)
    (q : A →+* Qring)
    (eigenvalue : Fin 4 → Qringˣ)
    (hEigen : ∀ k : Fin 4, ((M.map q).sharedMeridian k).val.charpoly.IsRoot (eigenvalue k : Qring))
    (hmeridian : ∀ k : Fin 4, Transcendental (ZMod p) (((M.map q).sharedMeridian k).val.trace ^ 2))
    (u v : ∀ i : Fin 6, pinZoneGroup (satelliteBarGroups p₁ p₂ hp₁ hp₂) i)
    (htest : ∀ i : Fin 6,
      squareWordDefect ((M.map q).zoneRep i (u i)) ((M.map q).zoneRep i (v i)) ≠ 0)
    (b : Fin 2) (T : ZonedTriangulation) :
    ∃ freeWord : ∀ (v : Fin (T.genus + 1)) (hv : T.IsFree v),
        (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece b.castSucc
          (T.exists_interior_zone_of_isFree hv).choose,
      let word := zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord
      ∀ P : Fin (2 * T.genus - 2),
        CuffEigenvalueRatiosIndependent (fun t : Fin 3 =>
          pin.ρ b.castSucc
            (word (T.edge (T.pants P t)).1 * (word (T.edge (T.pants P t)).2)⁻¹)) := by
  let Mq := M.map q
  let s₀ : Qring := sixZoneDefectProduct Mq.zoneRep u v
  have hs₀ : s₀ ≠ 0 := sixZoneDefectProduct_ne_zero Mq.zoneRep u v htest
  let Aloc := Localization.Away s₀
  have : IsDomain Aloc := (isDomain_localizationAway hs₀).1
  have hAloc_inj : Function.Injective (algebraMap Qring Aloc) := (isDomain_localizationAway hs₀).2
  have : Algebra.FiniteType (ZMod p) Aloc := finiteType_localizationAway s₀
  let ιLoc : Qring →+* Aloc := algebraMap Qring Aloc
  let Mloc := Mq.map ιLoc
  let eigLoc (k : Fin 4) : Alocˣ := Units.map ιLoc.toMonoidHom (eigenvalue k)
  obtain ⟨zoneWord, shared, hZoneWord⟩ :=
    exists_zone_shared_words (satelliteBarGroups p₁ p₂ hp₁ hp₂)
  let traceLoc (i : Fin 6) : Aloc := (Mloc.sharedMeridian (shared i)).val.trace ^ 2
  have hmerLoc (k : Fin 4) : Transcendental (ZMod p) ((Mloc.sharedMeridian k).val.trace ^ 2) := by
    have htr : (Mloc.sharedMeridian k).val.trace ^ 2 =
        ιLoc ((Mq.sharedMeridian k).val.trace ^ 2) := by
      have h1 : (Mloc.sharedMeridian k).val.trace = ιLoc (Mq.sharedMeridian k).val.trace := by
        fin_cases k <;> exact Mq.map_trace ιLoc _ _
      rw [h1, map_pow]
    rw [htr]
    let algLoc : Qring →ₐ[ZMod p] Aloc := IsScalarTower.toAlgHom (ZMod p) Qring Aloc
    intro halg; apply hmeridian k
    obtain ⟨f, hf0, hf⟩ := halg
    refine ⟨f, hf0, hAloc_inj ?_⟩
    have h1 : Polynomial.aeval (algLoc ((Mq.sharedMeridian k).val.trace ^ 2)) f = 0 := hf
    rw [Polynomial.aeval_algHom_apply] at h1
    exact h1.trans (map_zero algLoc).symm
  have htraceLoc (i : Fin 6) : Transcendental (ZMod p) (traceLoc i) := hmerLoc (shared i)
  have hEigenLoc (k : Fin 4) : (Mloc.sharedMeridian k).val.charpoly.IsRoot (eigLoc k : Aloc) := by
    have hpoly : (Mloc.sharedMeridian k).val.charpoly =
        ((Mq.sharedMeridian k).val.charpoly).map ιLoc := by
      rw [← Matrix.charpoly_map]; fin_cases k <;> rfl
    rw [hpoly]; exact (hEigen k).map ιLoc
  have htestLoc (i : Fin 6) :
      IsUnit (squareWordDefect (Mloc.zoneRep i (u i)) (Mloc.zoneRep i (v i))) := by
    have hdef : squareWordDefect (Mloc.zoneRep i (u i)) (Mloc.zoneRep i (v i)) =
        ιLoc (squareWordDefect (Mq.zoneRep i (u i)) (Mq.zoneRep i (v i))) := by
      rw [ProjectiveLine.map_squareWordDefect]; rfl
    rw [hdef]
    exact isUnit_of_dvd_unit (map_dvd ιLoc (Finset.dvd_prod_of_mem
        (f := fun j => squareWordDefect (Mq.zoneRep j (u j)) (Mq.zoneRep j (v j)))
        (Finset.mem_univ i)))
      (IsLocalization.Away.algebraMap_isUnit s₀)
  obtain ⟨B₀, Cring, F, _, _, _, _, _, _, _, _, _, _, _, _, hF, hex, σ, s, hs, hmerC, hpresc⟩ :=
    exists_pin_slice_geometric_prescriptions_of_prime (p := p) hp_ge
      traceLoc htraceLoc Mloc.sharedMeridian hmerLoc eigLoc hEigenLoc
      Mloc.zoneRep zoneWord shared (hZoneWord Mloc) u v htestLoc
  have hMloc_eq : Mloc = M.map (ιLoc.comp q) := by
    cases M with
    | mk ρ_f => dsimp only [Mloc, Mq, IntegralMatchedPin.map]; congr 1
  exact exists_knotBar_word_of_slice pin hp_ge hF hex ιA hιA M hρ
    (ιLoc.comp q) Mloc hMloc_eq eigLoc hEigenLoc σ s hs hmerC hpresc b T

/-- **Main knot-bar free-vertex word & eigenvalue-ratio independence theorem**
(paper X, Proposition 3.4(2), lines 1481–1618):
given any complex satellite pin `pin` with a `GoodPrimePinReduction`, any knot bar `b : Fin 2`,
and any combinatorial `ZonedTriangulation` `T`, there exist constituent piece words `freeWord` at
all unreserved interior vertices whose assembled word `zonedFullWord T b freeWord` satisfies
`CuffEigenvalueRatiosIndependent` on every triangle face `P`. -/
theorem exists_knotBar_freeWord_independent
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (red : GoodPrimePinReduction pin)
    (b : Fin 2) (T : ZonedTriangulation) :
    ∃ freeWord : ∀ (v : Fin (T.genus + 1)) (hv : T.IsFree v),
        (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece b.castSucc
          (T.exists_interior_zone_of_isFree hv).choose,
      let word := zonedFullWord (p₁ := p₁) (p₂ := p₂) (hp₁ := hp₁) (hp₂ := hp₂) T b freeWord
      ∀ P : Fin (2 * T.genus - 2),
        CuffEigenvalueRatiosIndependent (fun t : Fin 3 =>
          pin.ρ b.castSucc
            (word (T.edge (T.pants P t)).1 * (word (T.edge (T.pants P t)).2)⁻¹)) := by
  have : Fact red.p.Prime := red.hp_prime
  have : Algebra.FiniteType ℤ red.domain := red.hft
  have : red.Q.IsPrime := red.hQ_prime
  let q := Ideal.Quotient.mk red.Q
  let : CharP (red.domain ⧸ red.Q) red.p := charP_quotient_of_prime_mem red.Q red.hpQ
  let : Algebra (ZMod red.p) (red.domain ⧸ red.Q) := ZMod.algebra (red.domain ⧸ red.Q) red.p
  have : Algebra.FiniteType (ZMod red.p) (red.domain ⧸ red.Q) := by
    have : Algebra.FiniteType ℤ (red.domain ⧸ red.Q) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ red.Q) Ideal.Quotient.mk_surjective
    exact Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ZMod red.p) (red.domain ⧸ red.Q)
  exact exists_knotBar_word_of_quotient pin (p := red.p) red.hp_ge red.domain.val
    Subtype.val_injective red.M red.hρ q red.eigenvalue red.hEigen red.hmeridian red.u red.v
    (fun i => by
      change squareWordDefect (SLmap q (red.M.zoneRep i (red.u i)))
        (SLmap q (red.M.zoneRep i (red.v i))) ≠ 0
      rw [← ProjectiveLine.map_squareWordDefect]
      exact red.htest i) b T

/-- Full vertex-word form of `exists_knotBar_freeWord_independent`, bundling `word 0 = 1`,
generator values, generation, narrowness, and `CuffEigenvalueRatiosIndependent`. -/
theorem exists_knotBar_word_independent
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (red : GoodPrimePinReduction pin)
    (b : Fin 2) (T : ZonedTriangulation) :
    ∃ word : Fin (T.genus + 1) → (satelliteBarGroups p₁ p₂ hp₁ hp₂).H b.castSucc,
      word 0 = 1 ∧
      (∀ j : BarGenerator, word (T.generatorVertex j) = knotBarGenerator p₁ p₂ b j) ∧
      Subgroup.closure (Set.range word) = ⊤ ∧
      (∀ e : Fin (3 * T.genus - 3), ∃ j : Fin 3,
        word (T.edge e).1 * (word (T.edge e).2)⁻¹ ∈
          ((satelliteBarGroups p₁ p₂ hp₁ hp₂).incl b.castSucc j).range) ∧
      ∀ P : Fin (2 * T.genus - 2),
        CuffEigenvalueRatiosIndependent (fun t : Fin 3 =>
          pin.ρ b.castSucc
            (word (T.edge (T.pants P t)).1 * (word (T.edge (T.pants P t)).2)⁻¹)) := by
  obtain ⟨freeWord, hind⟩ := exists_knotBar_freeWord_independent pin red b T
  exact ⟨zonedFullWord T b freeWord, zonedFullWord_zero T b freeWord,
    zonedFullWord_generator T b freeWord, zonedFullWord_generates T b freeWord,
    zonedFullWord_narrow T b freeWord, hind⟩

/-! ### 3. Canonical knot-bar marking word from meridian transcendence -/

/-- The four shared meridian squared traces of a complex satellite pin are transcendental over `ℚ`
(discharged unconditionally by `exists_two_prime_rigid_matchedPin_complex_indep`). -/
structure SatellitePinMeridianTranscendental
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)) : Prop where
  c_sq : Transcendental ℚ (pin.c ^ 2)
  gluing0_sq : Transcendental ℚ
    (tr (pin.ρ 0 ((satelliteBarGroups p₁ p₂ hp₁ hp₂).gluingMeridian 0)) ^ 2)
  C_sq : Transcendental ℚ (pin.C ^ 2)
  gluing1_sq : Transcendental ℚ
    (tr (pin.ρ 1 ((satelliteBarGroups p₁ p₂ hp₁ hp₂).gluingMeridian 1)) ^ 2)

/-- Canonical free-vertex constituent words on knot bar `b : Fin 2` for any `ZonedTriangulation`
`T` (paper X, Proposition 3.4(2), lines 1481–1618). -/
noncomputable def knotBarFreeWord
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin)
    (b : Fin 2) (T : ZonedTriangulation) :
    ∀ (v : Fin (T.genus + 1)) (hv : T.IsFree v),
      (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece b.castSucc
        (T.exists_interior_zone_of_isFree hv).choose :=
  (exists_knotBar_freeWord_independent pin
    (exists_good_prime_reduction_of_satellitePin pin
      hmer.c_sq hmer.gluing0_sq hmer.C_sq hmer.gluing1_sq).some b T).choose

/-- Canonical narrow, generating, eigenvalue-ratio-independent vertex word assignment on knot bar
`b : Fin 2` for any `ZonedTriangulation` `T` (paper X, Proposition 3.4(2), lines 1481–1618). -/
noncomputable def knotBarMarkingWord
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin)
    (b : Fin 2) (T : ZonedTriangulation) :
    Fin (T.genus + 1) → (satelliteBarGroups p₁ p₂ hp₁ hp₂).H b.castSucc :=
  zonedFullWord T b (knotBarFreeWord pin hmer b T)

theorem knotBarMarkingWord_zero
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin) (b : Fin 2) (T : ZonedTriangulation) :
    knotBarMarkingWord pin hmer b T 0 = 1 :=
  zonedFullWord_zero T b (knotBarFreeWord pin hmer b T)

theorem knotBarMarkingWord_generator
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin) (b : Fin 2) (T : ZonedTriangulation)
    (j : BarGenerator) :
    knotBarMarkingWord pin hmer b T (T.generatorVertex j) = knotBarGenerator p₁ p₂ b j :=
  zonedFullWord_generator T b (knotBarFreeWord pin hmer b T) j

theorem knotBarMarkingWord_generates
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin) (b : Fin 2) (T : ZonedTriangulation) :
    Subgroup.closure (Set.range (knotBarMarkingWord pin hmer b T)) = ⊤ :=
  zonedFullWord_generates T b (knotBarFreeWord pin hmer b T)

theorem knotBarMarkingWord_narrow
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin) (b : Fin 2) (T : ZonedTriangulation)
    (e : Fin (3 * T.genus - 3)) :
    ∃ j : Fin 3,
      knotBarMarkingWord pin hmer b T (T.edge e).1 *
        (knotBarMarkingWord pin hmer b T (T.edge e).2)⁻¹ ∈
          ((satelliteBarGroups p₁ p₂ hp₁ hp₂).incl b.castSucc j).range :=
  zonedFullWord_narrow T b (knotBarFreeWord pin hmer b T) e

theorem knotBarMarkingWord_independent
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hmer : SatellitePinMeridianTranscendental pin) (b : Fin 2) (T : ZonedTriangulation)
    (P : Fin (2 * T.genus - 2)) :
    CuffEigenvalueRatiosIndependent (fun t : Fin 3 =>
      pin.ρ b.castSucc
        (knotBarMarkingWord pin hmer b T (T.edge (T.pants P t)).1 *
          (knotBarMarkingWord pin hmer b T (T.edge (T.pants P t)).2)⁻¹)) :=
  (exists_knotBar_freeWord_independent pin
    (exists_good_prime_reduction_of_satellitePin pin
      hmer.c_sq hmer.gluing0_sq hmer.C_sq hmer.gluing1_sq).some b T).choose_spec P

end KnotBarMarkingConstruction

end ExoticS4.Characters
