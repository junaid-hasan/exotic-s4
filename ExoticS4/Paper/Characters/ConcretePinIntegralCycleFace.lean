module

public import ExoticS4.Paper.Characters.ConcretePinIntegralDescent
public import ExoticS4.Paper.Characters.UnconditionalCycleFace

/-!
# Integral matched pins, principal-open localization, and cycle-face tests

Connect the principal-open localization and integral matched-pin packaging of
`ConcretePinIntegralDescent` with the cycle-face trace prescriptions and two-test non-square
discriminant theorems of `UnconditionalCycleFace` (blueprint I.24; paper X,
lines 1397–1405, 1523–1603):

1. **Localization-away preservation of normality, fraction fields, and trace charts:**
   for a nonzero element `d` of an integrally closed integral domain `A` with fraction field `C`,
   `Localization.Away d` remains integrally closed (`isIntegrallyClosed_localizationAway`), carries
   a natural `Algebra (Localization.Away d) C` with `IsFractionRing (Localization.Away d) C` and
   `IsScalarTower B (Localization.Away d) C`, transfers every `PinTraceChart B s f` to
   `Localization.Away d`, and pulls back local units in `Localization.AtPrime` to `A`.
2. **Weakening `IsUnit (squareWordDefect ...)` to `≠ 0` in `UnconditionalCycleFace`:**
   `exists_unconditional_cycleFace_trace_prescriptions_of_nonzero_defects_functionField`,
   `exists_unconditional_cycleFace_trace_prescriptions_of_nonzero_defects`,
   `exists_unconditional_cycleFace_nonsquare_discriminants_of_nonzero_defects`, and
   `exists_unconditional_cycleFace_nonsquare_discriminants_meridians_of_nonzero_defects` weaken
   the unit hypothesis on `squareWordDefect` to nonvanishing in `A` while keeping any nonzero
   `openFactor : A` nonzero at every test evaluation.
3. **Direct specialization to `IntegralMatchedPin A B`:**
   `IntegralMatchedPin.exists_cycleFace_trace_prescriptions`,
   `IntegralMatchedPin.exists_cycleFace_nonsquare_discriminants`, and
   `IntegralMatchedPin.exists_cycleFace_nonsquare_discriminants_meridians` specialize these
   theorems directly to the six constituent zone representations (`M.zoneRep`) and four shared
   meridians (`M.sharedMeridian`) of an integral matched pin.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Matrix ProjectiveLine TauCeti
open scoped MatrixGroups Polynomial

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

/-! ### 1. Localization-away preservation of integral closure, fraction fields, and trace charts -/

section LocalizationAwayPreservation

private theorem powers_le_nonZeroDivisors {A : Type*} [CommRing A] [IsDomain A]
    {d : A} (hd : d ≠ 0) : Submonoid.powers d ≤ nonZeroDivisors A := by
  rintro x ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hd)

/-- Localizing an integrally closed integral domain `A` away from a nonzero element `d : A`
preserves integral closure (paper X, lines 1523–1536). -/
theorem isIntegrallyClosed_localizationAway {A : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] {d : A} (hd : d ≠ 0) :
    IsIntegrallyClosed (Localization.Away d) :=
  isIntegrallyClosed_of_isLocalization (Localization.Away d) (Submonoid.powers d)
    (powers_le_nonZeroDivisors hd)

/-- The canonical `Localization.Away d`-algebra structure on the fraction field `C` of an integral
domain `A` for any nonzero `d : A`, obtained by lifting `algebraMap A C` via
`IsLocalization.Away.lift`. -/
@[instance_reducible]
noncomputable def localizationAwayFractionAlgebra {A C : Type*} [CommRing A]
    [Field C] [Algebra A C] [IsFractionRing A C] {d : A} (hd : d ≠ 0) :
    Algebra (Localization.Away d) C :=
  (IsLocalization.Away.lift d (g := algebraMap A C)
    (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff (algebraMap A C) (IsFractionRing.injective A C)).mpr hd))).toAlgebra

/-- The fraction-field embedding `A → Localization.Away d → C` forms a scalar tower. -/
theorem isScalarTower_localizationAwayFraction {A C : Type*} [CommRing A]
    [Field C] [Algebra A C] [IsFractionRing A C] {d : A} (hd : d ≠ 0) :
    letI := localizationAwayFractionAlgebra (C := C) hd
    IsScalarTower A (Localization.Away d) C := by
  let : Algebra (Localization.Away d) C := localizationAwayFractionAlgebra (C := C) hd
  refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
  change algebraMap A C a =
    IsLocalization.Away.lift d (g := algebraMap A C) _ (algebraMap A (Localization.Away d) a)
  exact (IsLocalization.Away.lift_eq d _ a).symm

/-- For any base ring `B` with `IsScalarTower B A C`, the canonical algebra structure on
`C` over `Localization.Away d` satisfies `IsScalarTower B (Localization.Away d) C`. -/
theorem isScalarTower_base_localizationAwayFraction {B A C : Type*} [CommRing B] [CommRing A]
    [Field C] [Algebra B A] [Algebra B C] [Algebra A C] [IsScalarTower B A C]
    [IsFractionRing A C] {d : A} (hd : d ≠ 0) :
    letI := localizationAwayFractionAlgebra (C := C) hd
    IsScalarTower B (Localization.Away d) C := by
  let : Algebra (Localization.Away d) C := localizationAwayFractionAlgebra (C := C) hd
  have : IsScalarTower A (Localization.Away d) C := isScalarTower_localizationAwayFraction hd
  refine IsScalarTower.of_algebraMap_eq fun b ↦ ?_
  rw [IsScalarTower.algebraMap_apply B A C,
    IsScalarTower.algebraMap_apply B A (Localization.Away d),
    ← IsScalarTower.algebraMap_apply A (Localization.Away d) C]

/-- The fraction field `C` of an integral domain `A` remains the fraction field of
`Localization.Away d` for every nonzero `d : A`. -/
theorem isFractionRing_localizationAway {A C : Type*} [CommRing A]
    [Field C] [Algebra A C] [IsFractionRing A C] {d : A} (hd : d ≠ 0) :
    letI := localizationAwayFractionAlgebra (C := C) hd
    IsFractionRing (Localization.Away d) C := by
  have : IsDomain A := (IsFractionRing.injective A C).isDomain (algebraMap A C)
  let : Algebra (Localization.Away d) C := localizationAwayFractionAlgebra (C := C) hd
  have : IsScalarTower A (Localization.Away d) C := isScalarTower_localizationAwayFraction hd
  exact IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers d)
    (Localization.Away d) C (powers_le_nonZeroDivisors hd)

/-- Lift a `B`-algebra homomorphism `f : A →ₐ[B] E` inverting `s` to `Localization.Away s`. -/
noncomputable def liftAwayAlgHom {B A E : Type*} [CommRing B] [CommRing A] [Algebra B A]
    [CommRing E] [Algebra B E] (s : A) (f : A →ₐ[B] E) (hs : IsUnit (f s)) :
    Localization.Away s →ₐ[B] E where
  toRingHom := IsLocalization.Away.lift s (g := f.toRingHom) hs
  commutes' b := by
    change IsLocalization.Away.lift s (g := f.toRingHom) hs
      (algebraMap B (Localization.Away s) b) = algebraMap B E b
    rw [IsScalarTower.algebraMap_apply B A (Localization.Away s), IsLocalization.Away.lift_eq]
    exact f.commutes b

/-- Transfer a `PinTraceChart B s f` on an integral domain `A` to the principal open
`Localization.Away d` for any nonzero `d : A` (paper X, lines 1537–1545). -/
noncomputable def PinTraceChart.localizationAway {B A : Type*} [Field B] [CommRing A] [IsDomain A]
    [Algebra B A] {s f : A} (c : PinTraceChart B s f) {d : A} (hd : d ≠ 0) :
    PinTraceChart B (algebraMap A (Localization.Away d) s)
      (algebraMap A (Localization.Away d) f) := by
  let U := Localization.Away d
  let ι : A →ₐ[B] U := IsScalarTower.toAlgHom B A U
  have hι : Function.Injective ι := (isDomain_localizationAway hd).right
  let ringU : Subalgebra B U := c.ring.map ι
  let coordU : ringU :=
    ⟨ι c.coordinate, Subalgebra.mem_map.mpr ⟨c.coordinate, c.coordinate.property, rfl⟩⟩
  refine
    { ring := ringU
      coordinate := coordU
      coordinate_eq := congrArg ι c.coordinate_eq
      finite_free := ?_
      restrict_injective := ?_ }
  · let : Algebra B[X] c.ring :=
      (Polynomial.aeval c.coordinate : B[X] →ₐ[B] c.ring).toRingHom.toAlgebra
    let : Algebra B[X] ringU := (Polynomial.aeval coordU : B[X] →ₐ[B] ringU).toRingHom.toAlgebra
    have : Module.Finite B[X] c.ring := c.finite_free.left
    have : Module.Free B[X] c.ring := c.finite_free.right
    let φ : c.ring →ₐ[B] ringU :=
      { toFun := fun r ↦ ⟨ι (r : A), Subalgebra.mem_map.mpr ⟨(r : A), r.property, rfl⟩⟩
        map_one' := Subtype.ext (map_one ι)
        map_mul' := fun x y ↦ Subtype.ext (map_mul ι (x : A) (y : A))
        map_zero' := Subtype.ext (map_zero ι)
        map_add' := fun x y ↦ Subtype.ext (map_add ι (x : A) (y : A))
        commutes' := fun b ↦ Subtype.ext (ι.commutes b) }
    have hbij : Function.Bijective φ := by
      refine ⟨fun x y h ↦ Subtype.ext (hι (congrArg Subtype.val h)), ?_⟩
      rintro ⟨u, hu⟩
      obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hu
      exact ⟨⟨a, ha⟩, rfl⟩
    let e : c.ring ≃ₐ[B] ringU := AlgEquiv.ofBijective φ hbij
    have hcoord : e c.coordinate = coordU := rfl
    let eL : c.ring ≃ₗ[B[X]] ringU :=
      { e.toAddEquiv with
        map_smul' := fun p r ↦ by
          change e (Polynomial.aeval c.coordinate p * r) = Polynomial.aeval coordU p * e r
          have hae : e (Polynomial.aeval c.coordinate p) = Polynomial.aeval coordU p := by
            simpa [hcoord] using (Polynomial.aeval_algHom_apply e.toAlgHom c.coordinate p).symm
          rw [map_mul, hae] }
    exact ⟨Module.Finite.equiv eL, Module.Free.of_equiv eL⟩
  · intro E _ _ x y hxy
    let sU : U := algebraMap A U s
    let jU : U →ₐ[B] Localization.Away sU := IsScalarTower.toAlgHom B U (Localization.Away sU)
    let xA : A →ₐ[B] E := x.comp (jU.comp ι)
    let yA : A →ₐ[B] E := y.comp (jU.comp ι)
    have hxs : IsUnit (xA s) := (IsLocalization.Away.algebraMap_isUnit sU).map x.toRingHom
    have hys : IsUnit (yA s) := (IsLocalization.Away.algebraMap_isUnit sU).map y.toRingHom
    let xS : Localization.Away s →ₐ[B] E := liftAwayAlgHom s xA hxs
    let yS : Localization.Away s →ₐ[B] E := liftAwayAlgHom s yA hys
    have hxyS : xS.comp ((IsScalarTower.toAlgHom B A (Localization.Away s)).comp c.ring.val) =
        yS.comp ((IsScalarTower.toAlgHom B A (Localization.Away s)).comp c.ring.val) := by
      ext r
      change IsLocalization.Away.lift s (g := xA.toRingHom) hxs
          (algebraMap A (Localization.Away s) r) =
        IsLocalization.Away.lift s (g := yA.toRingHom) hys
          (algebraMap A (Localization.Away s) r)
      rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
      exact AlgHom.congr_fun hxy ⟨ι (r : A), Subalgebra.mem_map.mpr ⟨(r : A), r.property, rfl⟩⟩
    have hEqS : xS = yS := c.restrict_injective hxyS
    have hEqA : xA.toRingHom = yA.toRingHom := by
      ext a
      have h := AlgHom.congr_fun hEqS (algebraMap A (Localization.Away s) a)
      change IsLocalization.Away.lift s (g := xA.toRingHom) hxs
          (algebraMap A (Localization.Away s) a) =
        IsLocalization.Away.lift s (g := yA.toRingHom) hys
          (algebraMap A (Localization.Away s) a) at h
      rwa [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h
    have hEqU : (x.comp jU).toRingHom = (y.comp jU).toRingHom :=
      IsLocalization.ringHom_ext (Submonoid.powers d) hEqA
    exact AlgHom.toRingHom_injective (IsLocalization.ringHom_ext (Submonoid.powers sU) hEqU)

/-- Pull back a local unit at the prime kernel of an evaluation `evU : Localization.Away d →ₐ[B] E`
to the prime kernel of the restricted evaluation `evU.comp (algebraMap A _) : A →ₐ[B] E`. -/
theorem isUnit_atPrime_of_localizationAway {B A E : Type*} [CommRing B] [CommRing A]
    [Algebra B A] [Field E] [Algebra B E] {d : A}
    (evU : Localization.Away d →ₐ[B] E) {a : A}
    (hu :
      let qU := RingHom.ker evU.toRingHom
      letI : qU.IsPrime := RingHom.ker_isPrime evU.toRingHom
      IsUnit (algebraMap (Localization.Away d) (Localization.AtPrime qU)
        (algebraMap A (Localization.Away d) a))) :
    let ev := evU.comp (IsScalarTower.toAlgHom B A (Localization.Away d))
    let q := RingHom.ker ev.toRingHom
    letI : q.IsPrime := RingHom.ker_isPrime ev.toRingHom
    IsUnit (algebraMap A (Localization.AtPrime q) a) := by
  let qU := RingHom.ker evU.toRingHom
  have : qU.IsPrime := RingHom.ker_isPrime evU.toRingHom
  let ev := evU.comp (IsScalarTower.toAlgHom B A (Localization.Away d))
  let q := RingHom.ker ev.toRingHom
  have : q.IsPrime := RingHom.ker_isPrime ev.toRingHom
  let φ : Localization.AtPrime qU →+* E :=
    IsLocalization.lift (M := qU.primeCompl) (g := evU.toRingHom)
      (fun u ↦ isUnit_iff_ne_zero.mpr u.property)
  have hev : IsUnit (ev a) := by
    have hφ := hu.map φ
    have heq : φ (algebraMap (Localization.Away d) (Localization.AtPrime qU)
        (algebraMap A (Localization.Away d) a)) = ev a :=
      IsLocalization.lift_eq (M := qU.primeCompl) _ (algebraMap A (Localization.Away d) a)
    rwa [heq] at hφ
  exact IsLocalization.map_units (Localization.AtPrime q) (⟨a, hev.ne_zero⟩ : q.primeCompl)

end LocalizationAwayPreservation

/-! ### 2. Weakening `IsUnit (squareWordDefect ...)` to `≠ 0` in `UnconditionalCycleFace` -/

section NonzeroDefectCycleFace

private theorem map_trace_sq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : SL(2, R)) :
    (SpecialLinearGroup.map φ M).val.trace ^ 2 = φ (M.val.trace ^ 2) := by
  rw [map_pow]
  congr 1
  exact (AddMonoidHom.map_trace φ M.val).symm

private theorem map_traceDiscriminant {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : SL(2, R)) :
    traceDiscriminant (SpecialLinearGroup.map φ M) = φ (traceDiscriminant M) := by
  simp only [traceDiscriminant, SL2.tr, map_sub, map_pow, map_ofNat]
  congr 2
  exact (AddMonoidHom.map_trace φ M.val).symm

private theorem charpoly_isRoot_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : SL(2, R)) {z : R} (hz : M.val.charpoly.IsRoot z) :
    (SpecialLinearGroup.map φ M).val.charpoly.IsRoot (φ z) := by
  change (M.val.map φ).charpoly.IsRoot (φ z)
  rw [Matrix.charpoly_map]
  exact hz.map φ

private theorem transcendental_of_injective_algHom {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f)
    {a : A} (ha : Transcendental R a) : Transcendental R (f a) := by
  rintro ⟨p, hp, hpe⟩
  apply ha
  refine ⟨p, hp, hf ?_⟩
  rw [← Polynomial.aeval_algHom_apply, hpe, map_zero]

/-- I.24, paper X lines 1523–1577 and 1591–1594. Function-field cycle-face trace prescriptions
(given `hF`, `hex`, `chart`, `meridianChart`, `hEigen`, `hWord`, nonzero `squareWordDefect`, and
nonzero `openFactor`), weakening `IsUnit (squareWordDefect ...)` in
`exists_unconditional_cycleFace_trace_prescriptions_of_functionField` to nonvanishing
`squareWordDefect ... ≠ 0` by passing to
`U = Localization.Away (openFactor * sixZoneDefectProduct ρ u v)`. -/
theorem exists_unconditional_cycleFace_trace_prescriptions_of_nonzero_defects_functionField
    {B A F : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [IsIntegrallyClosed A]
    [Field F] [Algebra B F] [Algebra A F] [IsScalarTower B A F] [IsFractionRing A F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : A) (hs : s ≠ 0)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B s ((meridian k).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, squareWordDefect (ρ i (u i)) (ρ i (v i)) ≠ 0)
    (openFactor : A) (hopen : openFactor ≠ 0)
    (N minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      let U := Localization.Away (openFactor * sixZoneDefectProduct ρ u v)
      ∃ evU : ∀ j, U →ₐ[B] E j,
        let ev (j : Fin N) := (evU j).comp (IsScalarTower.toAlgHom B A U)
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        (∀ j, ev j openFactor ≠ 0) ∧
        (∀ j i, squareWordDefect (SpecialLinearGroup.map (ev j).toRingHom (ρ i (u i)))
          (SpecialLinearGroup.map (ev j).toRingHom (ρ i (v i))) ≠ 0) ∧
        ∀ (i : Fin 6) (k : Fin 4) (μ : Γ i),
          (ρ i μ).val.charpoly.IsRoot (eigenvalue k : A) →
          ∀ (s₀ t₀ : ∀ j, E j),
            ∃ w : Γ i, ∀ j,
              let ρj := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
              (SL2.tr (ρj w⁻¹) = s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = t₀ j) ∨
              (SL2.tr (ρj w⁻¹) = -s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = -t₀ j) := by
  have : IsDomain A := (IsFractionRing.injective A F).isDomain (algebraMap A F)
  let r : A := openFactor * sixZoneDefectProduct ρ u v
  have hr : r ≠ 0 := mul_ne_zero hopen (sixZoneDefectProduct_ne_zero ρ u v htest)
  let U := Localization.Away r
  obtain ⟨hUdom, hUinj⟩ := isDomain_localizationAway hr
  have : IsDomain U := hUdom
  have : Algebra.FiniteType B U := finiteType_localizationAway r
  have : IsIntegrallyClosed U := isIntegrallyClosed_localizationAway hr
  let : Algebra U F := localizationAwayFractionAlgebra (C := F) hr
  have : IsScalarTower A U F := isScalarTower_localizationAwayFraction hr
  have : IsScalarTower B U F := isScalarTower_base_localizationAwayFraction hr
  have : IsFractionRing U F := isFractionRing_localizationAway hr
  let ιAlg : A →ₐ[B] U := IsScalarTower.toAlgHom B A U
  let ι : A →+* U := algebraMap A U
  have hsU : ι s ≠ 0 := (map_ne_zero_iff ι hUinj).mpr hs
  let traceU (i : Fin 6) : U := ι (trace i)
  let eigenvalueU (k : Fin 4) : Uˣ := Units.map ι.toMonoidHom (eigenvalue k)
  let chartU (i : Fin 6) : PinTraceChart.{0, 0, 0} B (ι s) (traceU i) :=
    (chart i).localizationAway hr
  let meridianU (k : Fin 4) : SL(2, U) := SpecialLinearGroup.map ι (meridian k)
  let meridianChartU (k : Fin 4) :
      PinTraceChart.{0, 0, 0} B (ι s) ((meridianU k).val.trace ^ 2) := by
    rw [map_trace_sq ι (meridian k)]
    exact (meridianChart k).localizationAway hr
  let ρU (i : Fin 6) : Γ i →* SL(2, U) := (SpecialLinearGroup.map ι).comp (ρ i)
  have hWordU (i : Fin 6) : ρU i (word i) = meridianU (shared i) := by
    ext a b; simp [ρU, meridianU, hWord i]
  obtain ⟨hopenU, htestU⟩ := isUnit_open_and_defects_localizationAway ρ u v openFactor
  obtain ⟨d, hd, evU, hprim, hord, hpresc⟩ :=
    exists_unconditional_cycleFace_trace_prescriptions_of_functionField
      (B := B) (A := U) (F := F) hF hex (ι s) hsU traceU eigenvalueU chartU meridianU
      meridianChartU ρU word shared (fun k ↦ charpoly_isRoot_map ι (meridian k) (hEigen k))
      hWordU u v htestU N minDegree
  let ev (j : Fin N) := (evU j).comp ιAlg
  refine ⟨d, hd, evU, fun j i ↦ hprim j i, fun j k ↦ ?_, fun j ↦ ?_, fun j i ↦ ?_,
    fun i k μ hμ s₀ t₀ ↦ ?_⟩
  · have hu : Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) =
        Units.map (evU j).toRingHom.toMonoidHom (eigenvalueU k) := Units.ext rfl
    rw [hu]; exact hord j k
  · exact (hopenU.map (evU j).toRingHom).ne_zero
  · have hdef : squareWordDefect (SpecialLinearGroup.map (ev j).toRingHom (ρ i (u i)))
        (SpecialLinearGroup.map (ev j).toRingHom (ρ i (v i))) =
        (evU j).toRingHom (squareWordDefect (ρU i (u i)) (ρU i (v i))) := by
      rw [ProjectiveLine.map_squareWordDefect]; rfl
    rw [hdef]; exact ((htestU i).map (evU j).toRingHom).ne_zero
  · obtain ⟨w, hw⟩ := hpresc i k μ (charpoly_isRoot_map ι (ρ i μ) hμ) s₀ t₀
    refine ⟨w, fun j ↦ ?_⟩
    have hcomp : (SpecialLinearGroup.map (evU j).toRingHom).comp (ρU i) =
        (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i) := by
      ext g a b; rfl
    simpa only [hcomp] using hw j

/-- I.24, paper X lines 1523–1577 and 1591–1594. Finite-type `ZMod 41`-domain cycle-face trace
prescriptions (given transcendental traces `htrace`, `hmeridian`, `hEigen`, `hWord`, nonzero
`squareWordDefect`, and nonzero `openFactor`), weakening `IsUnit (squareWordDefect ...)` in
`exists_unconditional_cycleFace_trace_prescriptions_of_finiteType` to nonvanishing
`squareWordDefect ... ≠ 0`. -/
theorem exists_unconditional_cycleFace_trace_prescriptions_of_nonzero_defects
    {A : Type} [CommRing A] [IsDomain A] [Algebra (ZMod 41) A] [Algebra.FiniteType (ZMod 41) A]
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)]
    (trace : Fin 6 → A) (htrace : ∀ i, Transcendental (ZMod 41) (trace i))
    (meridian : Fin 4 → SL(2, A))
    (hmeridian : ∀ k, Transcendental (ZMod 41) ((meridian k).val.trace ^ 2))
    (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, squareWordDefect (ρ i (u i)) (ρ i (v i)) ≠ 0)
    (openFactor : A) (hopen : openFactor ≠ 0) :
    ∃ (B : Type) (_ : Field B) (_ : Finite B) (_ : CharP B 41),
      ∀ (N minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
        let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
        let U := Localization.Away (openFactor * sixZoneDefectProduct ρ u v)
        ∃ evU : ∀ j, U →ₐ[ZMod 41] E j,
          let ev (j : Fin N) := (evU j).comp (IsScalarTower.toAlgHom (ZMod 41) A U)
          (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
          (∀ j k, (Nat.card (E j)).sqrt + 1 <
            orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
          (∀ j, ev j openFactor ≠ 0) ∧
          (∀ j i, squareWordDefect (SpecialLinearGroup.map (ev j).toRingHom (ρ i (u i)))
            (SpecialLinearGroup.map (ev j).toRingHom (ρ i (v i))) ≠ 0) ∧
          ∀ (i : Fin 6) (k : Fin 4) (μ : Γ i),
            (ρ i μ).val.charpoly.IsRoot (eigenvalue k : A) →
            ∀ (s₀ t₀ : ∀ j, E j),
              ∃ w : Γ i, ∀ j,
                let ρj := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
                (SL2.tr (ρj w⁻¹) = s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = t₀ j) ∨
                (SL2.tr (ρj w⁻¹) = -s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = -t₀ j) := by
  let r : A := openFactor * sixZoneDefectProduct ρ u v
  have hr : r ≠ 0 := mul_ne_zero hopen (sixZoneDefectProduct_ne_zero ρ u v htest)
  let U := Localization.Away r
  obtain ⟨hUdom, hUinj⟩ := isDomain_localizationAway hr
  have : IsDomain U := hUdom
  have : Algebra.FiniteType (ZMod 41) U := finiteType_localizationAway r
  let ιAlg : A →ₐ[ZMod 41] U := IsScalarTower.toAlgHom (ZMod 41) A U
  let ι : A →+* U := algebraMap A U
  let traceU (i : Fin 6) : U := ι (trace i)
  have htraceU (i : Fin 6) : Transcendental (ZMod 41) (traceU i) :=
    transcendental_of_injective_algHom ιAlg hUinj (htrace i)
  let meridianU (k : Fin 4) : SL(2, U) := SpecialLinearGroup.map ι (meridian k)
  have hmeridianU (k : Fin 4) : Transcendental (ZMod 41) ((meridianU k).val.trace ^ 2) := by
    rw [map_trace_sq ι (meridian k)]
    exact transcendental_of_injective_algHom ιAlg hUinj (hmeridian k)
  let eigenvalueU (k : Fin 4) : Uˣ := Units.map ι.toMonoidHom (eigenvalue k)
  let ρU (i : Fin 6) : Γ i →* SL(2, U) := (SpecialLinearGroup.map ι).comp (ρ i)
  have hWordU (i : Fin 6) : ρU i (word i) = meridianU (shared i) := by
    ext a b; simp [ρU, meridianU, hWord i]
  obtain ⟨hopenU, htestU⟩ := isUnit_open_and_defects_localizationAway ρ u v openFactor
  obtain ⟨B, hBf, hBfin, hBchar, hpresc⟩ :=
    exists_unconditional_cycleFace_trace_prescriptions_of_finiteType (A := U)
      traceU htraceU meridianU hmeridianU eigenvalueU
      (fun k ↦ charpoly_isRoot_map ι (meridian k) (hEigen k)) ρU word shared hWordU u v htestU
  refine ⟨B, hBf, hBfin, hBchar, fun N minDegree ↦ ?_⟩
  obtain ⟨d, hd, evU, hprim, hord, hall⟩ := hpresc N minDegree
  let ev (j : Fin N) := (evU j).comp ιAlg
  refine ⟨d, hd, evU, fun j i ↦ hprim j i, fun j k ↦ ?_, fun j ↦ ?_, fun j i ↦ ?_,
    fun i k μ hμ s₀ t₀ ↦ ?_⟩
  · have hu : Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) =
        Units.map (evU j).toRingHom.toMonoidHom (eigenvalueU k) := Units.ext rfl
    rw [hu]; exact hord j k
  · exact (hopenU.map (evU j).toRingHom).ne_zero
  · have hdef : squareWordDefect (SpecialLinearGroup.map (ev j).toRingHom (ρ i (u i)))
        (SpecialLinearGroup.map (ev j).toRingHom (ρ i (v i))) =
        (evU j).toRingHom (squareWordDefect (ρU i (u i)) (ρU i (v i))) := by
      rw [ProjectiveLine.map_squareWordDefect]; rfl
    rw [hdef]; exact ((htestU i).map (evU j).toRingHom).ne_zero
  · obtain ⟨w, hw⟩ := hall i k μ (charpoly_isRoot_map ι (ρ i μ) hμ) s₀ t₀
    refine ⟨w, fun j ↦ ?_⟩
    have hcomp : (SpecialLinearGroup.map (evU j).toRingHom).comp (ρU i) =
        (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i) := by
      ext g a b; rfl
    simpa only [hcomp] using hw j

/-- I.24, paper X lines 1552–1603. Two-test non-square cycle-face discriminant theorem (given
`hF`, `hex`, `hgeom`, charts, `hEigen`, `hWord`, nonzero `squareWordDefect`, and nonzero
`openFactor`), weakening `IsUnit (squareWordDefect ...)` in
`exists_unconditional_cycleFace_nonsquare_discriminants` to nonvanishing
`squareWordDefect ... ≠ 0` in the integrally closed integral domain `A` via
`U = Localization.Away (openFactor * sixZoneDefectProduct ρ u v)`. -/
theorem exists_unconditional_cycleFace_nonsquare_discriminants_of_nonzero_defects
    {B A G : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [IsIntegrallyClosed A]
    [Field G] [Algebra B G] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G] {C : IntermediateField B G}
    [Algebra A C] [IsScalarTower B A C] [IsFractionRing A C]
    (hF : IsFunctionField B C) (hex : IsIntegrallyClosedIn B C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B) G = ⊤)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : A) (hs : s ≠ 0)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B s ((meridian k).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, squareWordDefect (ρ i (u i)) (ρ i (v i)) ≠ 0)
    (openFactor : A) (hopen : openFactor ≠ 0)
    (minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin 2) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      let U := Localization.Away (openFactor * sixZoneDefectProduct ρ u v)
      ∃ evU : ∀ j, U →ₐ[B] E j,
        let ev (j : Fin 2) := (evU j).comp (IsScalarTower.toAlgHom B A U)
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        (∀ j, ev j openFactor ≠ 0) ∧
        (∀ j i, squareWordDefect (SpecialLinearGroup.map (ev j).toRingHom (ρ i (u i)))
          (SpecialLinearGroup.map (ev j).toRingHom (ρ i (v i))) ≠ 0) ∧
        ∀ (i : Fin 6) (k : Fin 4) (μ : Γ i),
          (ρ i μ).val.charpoly.IsRoot (eigenvalue k : A) →
          ∃ w : Γ i,
            let σ (j : Fin 2) := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
            let d₁ := traceDiscriminant (ρ i w⁻¹)
            let d₂ := traceDiscriminant (ρ i (μ * w⁻¹))
            (∀ j,
              let q := RingHom.ker (ev j).toRingHom
              letI : q.IsPrime := RingHom.ker_isPrime (ev j).toRingHom
              IsUnit (algebraMap A (Localization.AtPrime q) d₁) ∧
                IsUnit (algebraMap A (Localization.AtPrime q) d₂)) ∧
            (∀ j,
              let qU := RingHom.ker (evU j).toRingHom
              letI : qU.IsPrime := RingHom.ker_isPrime (evU j).toRingHom
              IsUnit (algebraMap U (Localization.AtPrime qU) (algebraMap A U d₁)) ∧
                IsUnit (algebraMap U (Localization.AtPrime qU) (algebraMap A U d₂))) ∧
            (∀ j, (σ j w⁻¹).val.charpoly.Splits) ∧
            (σ 0 (μ * w⁻¹)).val.charpoly.Splits ∧ ¬ (σ 1 (μ * w⁻¹)).val.charpoly.Splits ∧
            IsSquare (ev 0 (d₁ * d₂)) ∧ ¬ IsSquare (ev 1 (d₁ * d₂)) ∧
            ¬ IsSquare ((algebraMap A C (d₁ * d₂) : C) : G) := by
  have : IsDomain A := (IsFractionRing.injective A C).isDomain (algebraMap A C)
  let r : A := openFactor * sixZoneDefectProduct ρ u v
  have hr : r ≠ 0 := mul_ne_zero hopen (sixZoneDefectProduct_ne_zero ρ u v htest)
  let U := Localization.Away r
  obtain ⟨hUdom, hUinj⟩ := isDomain_localizationAway hr
  have : IsDomain U := hUdom
  have : Algebra.FiniteType B U := finiteType_localizationAway r
  have : IsIntegrallyClosed U := isIntegrallyClosed_localizationAway hr
  let : Algebra U C := localizationAwayFractionAlgebra (C := C) hr
  have : IsScalarTower A U C := isScalarTower_localizationAwayFraction hr
  have : IsScalarTower B U C := isScalarTower_base_localizationAwayFraction hr
  have : IsFractionRing U C := isFractionRing_localizationAway hr
  let ιAlg : A →ₐ[B] U := IsScalarTower.toAlgHom B A U
  let ι : A →+* U := algebraMap A U
  have hsU : ι s ≠ 0 := (map_ne_zero_iff ι hUinj).mpr hs
  let traceU (i : Fin 6) : U := ι (trace i)
  let eigenvalueU (k : Fin 4) : Uˣ := Units.map ι.toMonoidHom (eigenvalue k)
  let chartU (i : Fin 6) : PinTraceChart.{0, 0, 0} B (ι s) (traceU i) :=
    (chart i).localizationAway hr
  let meridianU (k : Fin 4) : SL(2, U) := SpecialLinearGroup.map ι (meridian k)
  let meridianChartU (k : Fin 4) :
      PinTraceChart.{0, 0, 0} B (ι s) ((meridianU k).val.trace ^ 2) := by
    rw [map_trace_sq ι (meridian k)]
    exact (meridianChart k).localizationAway hr
  let ρU (i : Fin 6) : Γ i →* SL(2, U) := (SpecialLinearGroup.map ι).comp (ρ i)
  have hWordU (i : Fin 6) : ρU i (word i) = meridianU (shared i) := by
    ext a b; simp [ρU, meridianU, hWord i]
  obtain ⟨hopenU, htestU⟩ := isUnit_open_and_defects_localizationAway ρ u v openFactor
  obtain ⟨d, hd, evU, hprim, hord, hall⟩ :=
    exists_unconditional_cycleFace_nonsquare_discriminants
      (B := B) (A := U) (G := G) (C := C) hF hex hgeom (ι s) hsU traceU eigenvalueU chartU
      meridianU meridianChartU ρU word shared
      (fun k ↦ charpoly_isRoot_map ι (meridian k) (hEigen k)) hWordU u v htestU minDegree
  let ev (j : Fin 2) := (evU j).comp ιAlg
  refine ⟨d, hd, evU, fun j i ↦ hprim j i, fun j k ↦ ?_, fun j ↦ ?_, fun j i ↦ ?_,
    fun i k μ hμ ↦ ?_⟩
  · have hu : Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) =
        Units.map (evU j).toRingHom.toMonoidHom (eigenvalueU k) := Units.ext rfl
    rw [hu]; exact hord j k
  · exact (hopenU.map (evU j).toRingHom).ne_zero
  · have hdef : squareWordDefect (SpecialLinearGroup.map (ev j).toRingHom (ρ i (u i)))
        (SpecialLinearGroup.map (ev j).toRingHom (ρ i (v i))) =
        (evU j).toRingHom (squareWordDefect (ρU i (u i)) (ρU i (v i))) := by
      rw [ProjectiveLine.map_squareWordDefect]; rfl
    rw [hdef]; exact ((htestU i).map (evU j).toRingHom).ne_zero
  · obtain ⟨w, hunitU, hsplitW, hsplit0, hnsplit1, hsq0, hnsq1, hnsqG⟩ :=
      hall i k μ (charpoly_isRoot_map ι (ρ i μ) hμ)
    have hd₁ : traceDiscriminant (ρU i w⁻¹) = ι (traceDiscriminant (ρ i w⁻¹)) :=
      map_traceDiscriminant ι (ρ i w⁻¹)
    have hd₂ : traceDiscriminant (ρU i (μ * w⁻¹)) = ι (traceDiscriminant (ρ i (μ * w⁻¹))) :=
      map_traceDiscriminant ι (ρ i (μ * w⁻¹))
    have hcomp (j : Fin 2) : (SpecialLinearGroup.map (evU j).toRingHom).comp (ρU i) =
        (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i) := by
      ext g a b; rfl
    have hunitU' : ∀ j,
        let qU := RingHom.ker (evU j).toRingHom
        letI : qU.IsPrime := RingHom.ker_isPrime (evU j).toRingHom
        IsUnit (algebraMap U (Localization.AtPrime qU) (ι (traceDiscriminant (ρ i w⁻¹)))) ∧
          IsUnit (algebraMap U (Localization.AtPrime qU)
            (ι (traceDiscriminant (ρ i (μ * w⁻¹))))) := fun j ↦ by
      simpa only [hd₁, hd₂] using hunitU j
    refine ⟨w, fun j ↦ ⟨isUnit_atPrime_of_localizationAway (evU j) (hunitU' j).left,
        isUnit_atPrime_of_localizationAway (evU j) (hunitU' j).right⟩,
      hunitU', fun j ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hcomp j] using hsplitW j
    · simpa only [hcomp 0] using hsplit0
    · simpa only [hcomp 1] using hnsplit1
    · rw [hd₁, hd₂, ← map_mul] at hsq0; exact hsq0
    · rw [hd₁, hd₂, ← map_mul] at hnsq1; exact hnsq1
    · have hC : algebraMap U C (traceDiscriminant (ρU i w⁻¹) *
          traceDiscriminant (ρU i (μ * w⁻¹))) =
          algebraMap A C (traceDiscriminant (ρ i w⁻¹) *
            traceDiscriminant (ρ i (μ * w⁻¹))) := by
        rw [hd₁, hd₂, ← map_mul, ← IsScalarTower.algebraMap_apply A U C]
      rwa [hC] at hnsqG

/-- I.24, paper X lines 1552–1603. Simultaneous four-meridian two-test non-square cycle-face
discriminant theorem weakening `IsUnit (squareWordDefect ...)` to `≠ 0` in the integrally closed
integral domain `A` (with any nonzero `openFactor : A`). -/
theorem exists_unconditional_cycleFace_nonsquare_discriminants_meridians_of_nonzero_defects
    {B A G : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [IsIntegrallyClosed A]
    [Field G] [Algebra B G] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G] {C : IntermediateField B G}
    [Algebra A C] [IsScalarTower B A C] [IsFractionRing A C]
    (hF : IsFunctionField B C) (hex : IsIntegrallyClosedIn B C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B) G = ⊤)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : A) (hs : s ≠ 0)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B s ((meridian k).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, squareWordDefect (ρ i (u i)) (ρ i (v i)) ≠ 0)
    (openFactor : A) (hopen : openFactor ≠ 0)
    (zone : Fin 4 → Fin 6) (μ : ∀ m, Γ (zone m))
    (hμ : ∀ m, (ρ (zone m) (μ m)).val.charpoly.IsRoot (eigenvalue m : A))
    (minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin 2) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      let U := Localization.Away (openFactor * sixZoneDefectProduct ρ u v)
      ∃ (evU : ∀ j, U →ₐ[B] E j) (w : ∀ m : Fin 4, Γ (zone m)),
        let ev (j : Fin 2) := (evU j).comp (IsScalarTower.toAlgHom B A U)
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        (∀ j, ev j openFactor ≠ 0) ∧
        (∀ j i, squareWordDefect (SpecialLinearGroup.map (ev j).toRingHom (ρ i (u i)))
          (SpecialLinearGroup.map (ev j).toRingHom (ρ i (v i))) ≠ 0) ∧
        ∀ m : Fin 4,
          let σ (j : Fin 2) := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ (zone m))
          let d₁ := traceDiscriminant (ρ (zone m) (w m)⁻¹)
          let d₂ := traceDiscriminant (ρ (zone m) (μ m * (w m)⁻¹))
          (∀ j,
            let q := RingHom.ker (ev j).toRingHom
            letI : q.IsPrime := RingHom.ker_isPrime (ev j).toRingHom
            IsUnit (algebraMap A (Localization.AtPrime q) d₁) ∧
              IsUnit (algebraMap A (Localization.AtPrime q) d₂)) ∧
          (∀ j,
            let qU := RingHom.ker (evU j).toRingHom
            letI : qU.IsPrime := RingHom.ker_isPrime (evU j).toRingHom
            IsUnit (algebraMap U (Localization.AtPrime qU) (algebraMap A U d₁)) ∧
              IsUnit (algebraMap U (Localization.AtPrime qU) (algebraMap A U d₂))) ∧
          (∀ j, (σ j (w m)⁻¹).val.charpoly.Splits) ∧
          (σ 0 (μ m * (w m)⁻¹)).val.charpoly.Splits ∧
            ¬ (σ 1 (μ m * (w m)⁻¹)).val.charpoly.Splits ∧
          IsSquare (ev 0 (d₁ * d₂)) ∧ ¬ IsSquare (ev 1 (d₁ * d₂)) ∧
          ¬ IsSquare ((algebraMap A C (d₁ * d₂) : C) : G) := by
  obtain ⟨d, hd, evU, hprim, hord, hopenEv, hdefEv, hall⟩ :=
    exists_unconditional_cycleFace_nonsquare_discriminants_of_nonzero_defects
      hF hex hgeom s hs trace eigenvalue chart meridian meridianChart ρ word shared hEigen hWord
      u v htest openFactor hopen minDegree
  choose w hw using fun m : Fin 4 ↦ hall (zone m) m (μ m) (hμ m)
  exact ⟨d, hd, evU, w, hprim, hord, hopenEv, hdefEv, hw⟩

end NonzeroDefectCycleFace

end ExoticS4.Characters.Marking

/-! ### 3. Direct specialization to `IntegralMatchedPin A B` -/

namespace ExoticS4.Characters

open Matrix ProjectiveLine Marking TauCeti
open scoped MatrixGroups

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

section IntegralMatchedPinCycleFace

private theorem exists_pin_zone_shared_words (B : BarGroups) :
    ∃ (word : ∀ i : Fin 6, pinZoneGroup B i) (shared : Fin 6 → Fin 4),
      ∀ {R : Type} [CommRing R] (M : IntegralMatchedPin R B) (i : Fin 6),
        M.zoneRep i (word i) = M.sharedMeridian (shared i) := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := B.self_mem 0
  obtain ⟨⟨lJ₀, hlJ₀⟩, ⟨μT₀, hμT₀⟩⟩ := B.gluingMeridian_mem 0
  obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := B.self_mem 1
  obtain ⟨⟨lJ₁, hlJ₁⟩, ⟨μT₁, hμT₁⟩⟩ := B.gluingMeridian_mem 1
  let word : ∀ i : Fin 6, pinZoneGroup B i
    | ⟨0, _⟩ => a₀ * b₀
    | ⟨1, _⟩ => lJ₀
    | ⟨2, _⟩ => μT₀
    | ⟨3, _⟩ => a₁ * b₁
    | ⟨4, _⟩ => lJ₁
    | ⟨_ + 5, _⟩ => μT₁
  refine ⟨word, ![0, 1, 1, 2, 3, 3], fun {R} _ M i ↦ ?_⟩
  fin_cases i
  · change M.ρ 0 (B.incl 0 0 (a₀ * b₀)) = M.ρ 0 (B.selfA 0 * B.selfB 0)
    rw [map_mul, ha₀, hb₀]
  · exact congrArg (M.ρ 0) hlJ₀
  · exact congrArg (M.ρ 0) hμT₀
  · change M.ρ 1 (B.incl 1 0 (a₁ * b₁)) = M.ρ 1 (B.selfA 1 * B.selfB 1)
    rw [map_mul, ha₁, hb₁]
  · exact congrArg (M.ρ 1) hlJ₁
  · exact congrArg (M.ρ 1) hμT₁

/-- I.24, paper X lines 1523–1577 and 1591–1594. Cycle-face trace prescriptions specialized
directly to the six constituent zone representations (`M.zoneRep`) and four shared meridians
(`M.sharedMeridian`) of an `IntegralMatchedPin A B` over a finite-type `ZMod 41`-domain `A`,
requiring only nonvanishing of the six constituent `squareWordDefect`s and any nonzero
`openFactor : A`. -/
theorem IntegralMatchedPin.exists_cycleFace_trace_prescriptions
    {A : Type} [CommRing A] [IsDomain A] [Algebra (ZMod 41) A] [Algebra.FiniteType (ZMod 41) A]
    {B : BarGroups} (M : IntegralMatchedPin A B)
    (trace : Fin 6 → A) (htrace : ∀ i, Transcendental (ZMod 41) (trace i))
    (hmeridian : ∀ k, Transcendental (ZMod 41) ((M.sharedMeridian k).val.trace ^ 2))
    (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ k, (M.sharedMeridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (u v : ∀ i, pinZoneGroup B i)
    (htest : ∀ i, squareWordDefect (M.zoneRep i (u i)) (M.zoneRep i (v i)) ≠ 0)
    (openFactor : A) (hopen : openFactor ≠ 0) :
    ∃ (B₀ : Type) (_ : Field B₀) (_ : Finite B₀) (_ : CharP B₀ 41),
      ∀ (N minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
        let E (j : Fin N) := FiniteField.Extension B₀ 41 (2 * (d + j.val) + 1)
        let U := Localization.Away (openFactor * sixZoneDefectProduct M.zoneRep u v)
        ∃ evU : ∀ j, U →ₐ[ZMod 41] E j,
          let ev (j : Fin N) := (evU j).comp (IsScalarTower.toAlgHom (ZMod 41) A U)
          (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
          (∀ j k, (Nat.card (E j)).sqrt + 1 <
            orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
          (∀ j, ev j openFactor ≠ 0) ∧
          (∀ j i, squareWordDefect (SpecialLinearGroup.map (ev j).toRingHom (M.zoneRep i (u i)))
            (SpecialLinearGroup.map (ev j).toRingHom (M.zoneRep i (v i))) ≠ 0) ∧
          ∀ (i : Fin 6) (k : Fin 4) (μ : pinZoneGroup B i),
            (M.zoneRep i μ).val.charpoly.IsRoot (eigenvalue k : A) →
            ∀ (s₀ t₀ : ∀ j, E j),
              ∃ w : pinZoneGroup B i, ∀ j,
                let ρj := (SpecialLinearGroup.map (ev j).toRingHom).comp (M.zoneRep i)
                (SL2.tr (ρj w⁻¹) = s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = t₀ j) ∨
                (SL2.tr (ρj w⁻¹) = -s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = -t₀ j) := by
  obtain ⟨word, shared, hWord⟩ := exists_pin_zone_shared_words B
  exact exists_unconditional_cycleFace_trace_prescriptions_of_nonzero_defects
    trace htrace M.sharedMeridian hmeridian eigenvalue hEigen
    M.zoneRep word shared (hWord M) u v htest openFactor hopen

/-- I.24, paper X lines 1552–1603. Two-test non-square cycle-face discriminant theorem specialized
directly to the six constituent zone representations (`M.zoneRep`) and four shared meridians
(`M.sharedMeridian`) of an `IntegralMatchedPin A B` over a normal finite-type affine model `A` of
`C : IntermediateField B₀ G`, requiring only nonvanishing of the six constituent
`squareWordDefect`s and any nonzero `openFactor : A`. -/
theorem IntegralMatchedPin.exists_cycleFace_nonsquare_discriminants
    {B₀ A G : Type} [Field B₀] [Finite B₀] [CharP B₀ 41]
    [CommRing A] [Algebra B₀ A] [Algebra.FiniteType B₀ A] [IsIntegrallyClosed A]
    [Field G] [Algebra B₀ G] [Algebra (AlgebraicClosure B₀) G]
    [IsScalarTower B₀ (AlgebraicClosure B₀) G] {C : IntermediateField B₀ G}
    [Algebra A C] [IsScalarTower B₀ A C] [IsFractionRing A C]
    (hF : IsFunctionField B₀ C) (hex : IsIntegrallyClosedIn B₀ C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B₀) G = ⊤)
    {B : BarGroups} (M : IntegralMatchedPin A B)
    (s : A) (hs : s ≠ 0) (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B₀ s (trace i))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B₀ s ((M.sharedMeridian k).val.trace ^ 2))
    (hEigen : ∀ k, (M.sharedMeridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (u v : ∀ i, pinZoneGroup B i)
    (htest : ∀ i, squareWordDefect (M.zoneRep i (u i)) (M.zoneRep i (v i)) ≠ 0)
    (openFactor : A) (hopen : openFactor ≠ 0)
    (minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin 2) := FiniteField.Extension B₀ 41 (2 * (d + j.val) + 1)
      let U := Localization.Away (openFactor * sixZoneDefectProduct M.zoneRep u v)
      ∃ evU : ∀ j, U →ₐ[B₀] E j,
        let ev (j : Fin 2) := (evU j).comp (IsScalarTower.toAlgHom B₀ A U)
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        (∀ j, ev j openFactor ≠ 0) ∧
        (∀ j i, squareWordDefect (SpecialLinearGroup.map (ev j).toRingHom (M.zoneRep i (u i)))
          (SpecialLinearGroup.map (ev j).toRingHom (M.zoneRep i (v i))) ≠ 0) ∧
        ∀ (i : Fin 6) (k : Fin 4) (μ : pinZoneGroup B i),
          (M.zoneRep i μ).val.charpoly.IsRoot (eigenvalue k : A) →
          ∃ w : pinZoneGroup B i,
            let σ (j : Fin 2) := (SpecialLinearGroup.map (ev j).toRingHom).comp (M.zoneRep i)
            let d₁ := traceDiscriminant (M.zoneRep i w⁻¹)
            let d₂ := traceDiscriminant (M.zoneRep i (μ * w⁻¹))
            (∀ j,
              let q := RingHom.ker (ev j).toRingHom
              letI : q.IsPrime := RingHom.ker_isPrime (ev j).toRingHom
              IsUnit (algebraMap A (Localization.AtPrime q) d₁) ∧
                IsUnit (algebraMap A (Localization.AtPrime q) d₂)) ∧
            (∀ j,
              let qU := RingHom.ker (evU j).toRingHom
              letI : qU.IsPrime := RingHom.ker_isPrime (evU j).toRingHom
              IsUnit (algebraMap U (Localization.AtPrime qU) (algebraMap A U d₁)) ∧
                IsUnit (algebraMap U (Localization.AtPrime qU) (algebraMap A U d₂))) ∧
            (∀ j, (σ j w⁻¹).val.charpoly.Splits) ∧
            (σ 0 (μ * w⁻¹)).val.charpoly.Splits ∧ ¬ (σ 1 (μ * w⁻¹)).val.charpoly.Splits ∧
            IsSquare (ev 0 (d₁ * d₂)) ∧ ¬ IsSquare (ev 1 (d₁ * d₂)) ∧
            ¬ IsSquare ((algebraMap A C (d₁ * d₂) : C) : G) := by
  obtain ⟨word, shared, hWord⟩ := exists_pin_zone_shared_words B
  exact exists_unconditional_cycleFace_nonsquare_discriminants_of_nonzero_defects
    hF hex hgeom s hs trace eigenvalue chart M.sharedMeridian meridianChart
    M.zoneRep word shared hEigen (hWord M) u v htest openFactor hopen minDegree

/-- I.24, paper X lines 1552–1603. Simultaneous four-meridian non-square cycle-face discriminant
theorem specialized directly to an `IntegralMatchedPin A B`, choosing one zone word `w m` for each
of the four shared meridians `m : Fin 4` using a single pair of distinct odd-degree test fields. -/
theorem IntegralMatchedPin.exists_cycleFace_nonsquare_discriminants_meridians
    {B₀ A G : Type} [Field B₀] [Finite B₀] [CharP B₀ 41]
    [CommRing A] [Algebra B₀ A] [Algebra.FiniteType B₀ A] [IsIntegrallyClosed A]
    [Field G] [Algebra B₀ G] [Algebra (AlgebraicClosure B₀) G]
    [IsScalarTower B₀ (AlgebraicClosure B₀) G] {C : IntermediateField B₀ G}
    [Algebra A C] [IsScalarTower B₀ A C] [IsFractionRing A C]
    (hF : IsFunctionField B₀ C) (hex : IsIntegrallyClosedIn B₀ C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B₀) G = ⊤)
    {B : BarGroups} (M : IntegralMatchedPin A B)
    (s : A) (hs : s ≠ 0) (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B₀ s (trace i))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B₀ s ((M.sharedMeridian k).val.trace ^ 2))
    (hEigen : ∀ k, (M.sharedMeridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (u v : ∀ i, pinZoneGroup B i)
    (htest : ∀ i, squareWordDefect (M.zoneRep i (u i)) (M.zoneRep i (v i)) ≠ 0)
    (openFactor : A) (hopen : openFactor ≠ 0)
    (zone : Fin 4 → Fin 6) (μ : ∀ m, pinZoneGroup B (zone m))
    (hμ : ∀ m, (M.zoneRep (zone m) (μ m)).val.charpoly.IsRoot (eigenvalue m : A))
    (minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin 2) := FiniteField.Extension B₀ 41 (2 * (d + j.val) + 1)
      let U := Localization.Away (openFactor * sixZoneDefectProduct M.zoneRep u v)
      ∃ (evU : ∀ j, U →ₐ[B₀] E j) (w : ∀ m : Fin 4, pinZoneGroup B (zone m)),
        let ev (j : Fin 2) := (evU j).comp (IsScalarTower.toAlgHom B₀ A U)
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        (∀ j, ev j openFactor ≠ 0) ∧
        (∀ j i, squareWordDefect (SpecialLinearGroup.map (ev j).toRingHom (M.zoneRep i (u i)))
          (SpecialLinearGroup.map (ev j).toRingHom (M.zoneRep i (v i))) ≠ 0) ∧
        ∀ m : Fin 4,
          let σ (j : Fin 2) :=
            (SpecialLinearGroup.map (ev j).toRingHom).comp (M.zoneRep (zone m))
          let d₁ := traceDiscriminant (M.zoneRep (zone m) (w m)⁻¹)
          let d₂ := traceDiscriminant (M.zoneRep (zone m) (μ m * (w m)⁻¹))
          (∀ j,
            let q := RingHom.ker (ev j).toRingHom
            letI : q.IsPrime := RingHom.ker_isPrime (ev j).toRingHom
            IsUnit (algebraMap A (Localization.AtPrime q) d₁) ∧
              IsUnit (algebraMap A (Localization.AtPrime q) d₂)) ∧
          (∀ j,
            let qU := RingHom.ker (evU j).toRingHom
            letI : qU.IsPrime := RingHom.ker_isPrime (evU j).toRingHom
            IsUnit (algebraMap U (Localization.AtPrime qU) (algebraMap A U d₁)) ∧
              IsUnit (algebraMap U (Localization.AtPrime qU) (algebraMap A U d₂))) ∧
          (∀ j, (σ j (w m)⁻¹).val.charpoly.Splits) ∧
          (σ 0 (μ m * (w m)⁻¹)).val.charpoly.Splits ∧
            ¬ (σ 1 (μ m * (w m)⁻¹)).val.charpoly.Splits ∧
          IsSquare (ev 0 (d₁ * d₂)) ∧ ¬ IsSquare (ev 1 (d₁ * d₂)) ∧
          ¬ IsSquare ((algebraMap A C (d₁ * d₂) : C) : G) := by
  obtain ⟨word, shared, hWord⟩ := exists_pin_zone_shared_words B
  exact exists_unconditional_cycleFace_nonsquare_discriminants_meridians_of_nonzero_defects
    hF hex hgeom s hs trace eigenvalue chart M.sharedMeridian meridianChart
    M.zoneRep word shared hEigen (hWord M) u v htest openFactor hopen zone μ hμ minDegree

end IntegralMatchedPinCycleFace

end ExoticS4.Characters
