module

public import ExoticS4.Paper.MatchingFunctorGenerators
public import ExoticS4.Paper.RoundedDotReading
public import ExoticS4.Paper.OneCoreNormalization
public import ExoticS4.Paper.MeridionalCharge
public import ExoticS4.Paper.AnnularShadow
public import ExoticS4.Paper.AnnularComparisonAssembly
public import ExoticS4.Paper.Handles.MarkedDisk
public import ExoticS4.Lib.Annular.MeridionalSubdivision
public import ExoticS4.Lib.Annular.ReducedRecut
public import ExoticS4.Lib.Annular.DiskWebReduction
public import ExoticS4.Lib.Annular.ReflectedMeridian
public import ExoticS4.Lib.Annular.TwoWireTurnMovie

/-!
# Matching Generators, Rounded Dot Evaluation, One-Core Normalization & C9 Excision

Connects the generator-driven matching functor realization (`MatchingFunctorGenerators`), rounded
one-arc dot evaluation (`RoundedDotReading`), unique one-core scalar normalization
(`OneCoreNormalization`), integral meridional charge obstruction (`MeridionalCharge`), opposite
core shadow separation (`AnnularShadow`), marked-disk rational Hom exactness
(`Handles/MarkedDisk`), meridional subdivision & cyclic recut / turn-movie geometry
(`MeridionalSubdivision`, `ReducedRecut`, `DiskWebReduction`, `ReflectedMeridian`,
`TwoWireTurnMovie`) directly into `SignedPowerExcision`, `AnnularComparison`, and
`AnnularComparisonPlacement.exists_comparison` (Paper X §4 & §7 l.1742–1816, 3863–4012,
4342–4929; targeting `AnnularClosure.lean:39`).

## Structure

1. **Generator-driven `SignedPowerExcision` & rounded-dot monomorphism
   (`MatchingExcisionRealization`)**:
   - Proves diagonal quasi-isomorphism and degree-two vanishing bounds at arity `0`
     (`MatchingGenerators.ofZeroDisk`).
   - Proves `topDot = x`, diagonal quasi-isomorphism, and the balanced two-strand degree-two
     multiplicity bound at arity `1` (`MatchingGenerators.ofOneArcDot`).
   - Constructs the explicit one-arc Hochschild trace functional (`oneArcTraceFunctional`)
     witnessing `Gl2.Annular.oneArcTraceDot_ne_zero`, transports graded trace functionals across
     `ofOneArcDot` / model comparisons to detect `oneArcDot`, and discharges
     `AnnularComparisonPlacement.mono_of_roundedDot`.
   - Packages all-arity `MatchingGenerators` data into `MatchingExcisionRealization`, yielding
     `SignedPowerExcision.bound_of_matching_generators` and
     `Annular.adjoint_iso_of_matching_generators`.
2. **Unique one-core normalization & incompatible-winding vanishing
   (`MeridionalNormalizationPackage`)**:
   - Bundles `OneCoreNormalization`, `MeridionalCharge`, and `AnnularShadow`, constructing the
     uniquely normalized `AnnularComparison`, certifying scalar-line sewing and opposite-sign
     closures, proving `A.core [true] ≠ A.core [false]` and `noCoreFactorizationThroughDisk`, and
     linking integral boundary charges to incompatible-sector trace acyclicity.
   - Proves that for the comparison assembled from a `MarkedExcision` (`comparisonOn A exc`), the
     unique one-core normalization scalar is already `1`.
3. **Marked-disk rational Hom exactness & cyclic recut rotation (`MarkedDiskRecutPackage`)**:
   - Specializes `DefectProjection.markedHom_exact` to the unit label via
     `markedTriangle_trivial`, unifies meridional slab sewing and movie concatenation
     (`MeridionalSubdivision`), packages reduced cyclic recut involutivity and naturality
     (`ReducedRecut`) with boundary/permutation web generation (`DiskWebReduction`), and connects
     the split-circle oblique crossing / Fox 3-coloring obstruction (`ReflectedMeridian`) with the
     collared two-wire turn movie reduction and circuit obstruction (`TwoWireTurnMovie`).
4. **Conditional C9 reduction theorem**:
   - Packages conditional constructors feeding `SignedPowerExcision`, `AnnularComparison`, and
     `AnnularComparisonPlacement.exists_comparison` (including graded-realization, dg-adjunction,
     and Karoubi-projected radial comparison routes) toward `AnnularClosure.lean:39`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.MatchingGeneratorsExcisionBridge

open CategoryTheory DerivedCategory Pretriangulated Strict Equiv TauCeti
open Gl2 Gl2.Annular Gl2.Tangle Annular
open scoped unitInterval TensorProduct

/-! ## Section 1: Generator-driven `SignedPowerExcision` & rounded-dot monomorphism -/

section MatchingExcisionSection

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Pigments R} (hT : Transcendental k pig.teeVal)

/-- At arity `0`, `MatchingGenerators.ofZeroDisk` has `topDot a` equal to the disk identity on
`T.web a` (X l.4342–4343). -/
theorem zeroDisk_topDot_eq_id (T : Gl2DiskTheory k) (r₀ : Matching 0) (a : Matching 0) :
    (MatchingGenerators.ofZeroDisk (hT := hT) T r₀).topDot a = (T.disk 0).id (T.web a) := by
  classical
  have huniv :
      (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid
        ((Matching.toArc pig k r₀ a).perm⁻¹ * (Matching.toArc pig k r₀ a).perm)))) = ∅ := by
    ext C
    simp only [Finset.notMem_empty, iff_false]
    exact Fin.elim0 C.out.val
  change (MatchingGenerators.ofZeroDisk (hT := hT) T r₀).basisImage a a Finset.univ = _
  rw [huniv, MatchingGenerators.basisImage_empty]
  exact (MatchingGenerators.ofZeroDisk (hT := hT) T r₀).undot_self a

/-- At arity `0`, the top dot cohomology class of `MatchingGenerators.ofZeroDisk` is
nonzero in `End(T.web a)` (X l.4342–4343). -/
theorem zeroDisk_topDot_ne_zero (T : Gl2DiskTheory k) (r₀ : Matching 0) (a : Matching 0) :
    ((T.disk 0).Hom ((MatchingGenerators.ofZeroDisk (hT := hT) T r₀).obj a)
        ((MatchingGenerators.ofZeroDisk (hT := hT) T r₀).obj a)).cls
      ((MatchingGenerators.ofZeroDisk (hT := hT) T r₀).topDot a)
      ((MatchingGenerators.ofZeroDisk (hT := hT) T r₀).topDot_closed a) ≠ 0 := by
  have hrank : Module.finrank k (((T.disk 0).Hom (T.web a) (T.web a)).Hdeg 0 0) = 1 :=
    (T.hom_rank 0 a a 0).trans ((congrArg (arcRank 0 · 0) a.circleCount_self).trans (by decide))
  have hid : (T.disk 0).cohomologyCategory.id (T.web a) ≠ 0 :=
    MarkedMeridionalCut.id_ne_zero_of_rank (T.disk 0) (T.web a) hrank
  intro hzero
  apply hid
  exact (((T.disk 0).Hom (T.web a) (T.web a)).cls_congr _ _
    (zeroDisk_topDot_eq_id hT T r₀ a).symm).trans hzero

/-- At arity `0`, the dg matching functor induced by `MatchingGenerators.ofZeroDisk` is
quasi-isomorphic on diagonal Homs (X l.4342–4343, 4454–4464). -/
theorem zeroDisk_diagonal_quasiIso (T : Gl2DiskTheory k) (r₀ : Matching 0) (a : Matching 0) :
    ((MatchingGenerators.ofZeroDisk (hT := hT) T r₀).toDGFunctor.map a a).QuasiIso :=
  (MatchingGenerators.ofZeroDisk (hT := hT) T r₀).diagonal_quasiIso_of_topDot rfl a
    (zeroDisk_topDot_ne_zero hT T r₀ a)

include hT in
/-- Arity-`0` degree-two multiplicity bound on any `SignedPowerExcision`:
for any zero-pair cut index (such as `emptyCut`), `H^{0, 2}(Hom(core P, core Q))` is finite
dimensional with rank bounded by `TauCeti.halfCount 0 2` (X l.4342–4343, 4454–4464). -/
theorem zeroDisk_degreeTwo_bound {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k}
    {irrep : ℕ × ℤ → ModuleCat k} {op : SignedCutOperations T}
    {cut : GeometricLabelCut B.core B.pure irrep}
    (E : SignedPowerExcision op cut) {P Q : List Bool} (i : SignedCutIndex P Q)
    (hi : i.pairs = 0) (r₀ : Matching i.pairs) :
    Module.Finite k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ≤
        TauCeti.halfCount 0 2 := by
  cases i with
  | mk pairs hlen hw =>
    dsimp only at hi
    subst hi
    simpa only [Nat.mul_zero] using
      E.bound_of_matching_generators hT ⟨0, hlen, hw⟩ r₀
        (MatchingGenerators.ofZeroDisk (hT := hT) T r₀) rfl
        (fun a => zeroDisk_topDot_ne_zero hT T r₀ a)

/-- At arity `1`, `MatchingGenerators.ofOneArcDot` has `topDot Matching.oneArc` equal to the
supplied closed square-zero dot `x` (X l.4731–4734). -/
theorem oneArcDot_topDot_eq (T : Gl2DiskTheory k)
    (x : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).V)
    (hxDeg : x ∈ ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).deg 0 2)
    (hxClosed : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).d x = 0)
    (hxSq : (T.disk 1).compL _ _ _ x x = 0) :
    (MatchingGenerators.ofOneArcDot (hT := hT) T x hxDeg hxClosed hxSq).topDot
      Matching.oneArc = x := by
  classical
  let A := Matching.toArc pig k Matching.oneArc Matching.oneArc
  let c₀ : Quotient (Perm.SameCycle.setoid (A.perm⁻¹ * A.perm)) :=
    Quotient.mk _ ⟨(0 : Fin 2), Even.zero⟩
  have huniv :
      (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid (A.perm⁻¹ * A.perm)))) = {c₀} := by
    ext C
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    refine Quotient.inductionOn C fun p => ?_
    have hp : p = ⟨(0 : Fin 2), Even.zero⟩ := by
      rcases p with ⟨⟨v, hv⟩, hev⟩
      have hv0 : v = 0 := by
        interval_cases v
        · rfl
        · exfalso
          exact Nat.not_even_one hev
      subst hv0
      rfl
    rw [hp]
  let M := MatchingGenerators.ofOneArcDot (hT := hT) T x hxDeg hxClosed hxSq
  change M.basisImage Matching.oneArc Matching.oneArc Finset.univ = x
  rw [huniv, MatchingGenerators.basisImage, ← Finset.insert_empty,
    M.applyDots_insert (Finset.notMem_empty c₀), M.applyDots_empty]
  have hdot : M.dot Matching.oneArc c₀.out = x := rfl
  have hund : M.undot Matching.oneArc Matching.oneArc = (T.disk 1).id (T.web Matching.oneArc) :=
    M.undot_self Matching.oneArc
  rw [hdot, hund]
  exact (T.disk 1).compL_id (T.web Matching.oneArc) (T.web Matching.oneArc) x

/-- At arity `1`, if the closed square-zero dot `x` represents a nonzero class in
`H^{0, 2}(End(T.web Matching.oneArc))`, then `MatchingGenerators.ofOneArcDot` induces a diagonal
quasi-isomorphism on every matching `a : Matching 1` (X l.4454–4464, 4731–4734). -/
theorem oneArcDot_diagonal_quasiIso (T : Gl2DiskTheory k)
    (x : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).V)
    (hxDeg : x ∈ ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).deg 0 2)
    (hxClosed : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).d x = 0)
    (hxSq : (T.disk 1).compL _ _ _ x x = 0)
    (hxNe : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).cls x hxClosed ≠ 0)
    (a : Matching 1) :
    ((MatchingGenerators.ofOneArcDot (hT := hT) T x hxDeg hxClosed hxSq).toDGFunctor.map a
      a).QuasiIso := by
  cases MarkedMeridionalCut.eq_oneArc a
  refine (MatchingGenerators.ofOneArcDot (hT := hT) T x hxDeg hxClosed
    hxSq).diagonal_quasiIso_of_topDot rfl Matching.oneArc ?_
  intro hzero
  apply hxNe
  exact (((T.disk 1).Hom _ _).cls_congr _ _
    (oneArcDot_topDot_eq hT T x hxDeg hxClosed hxSq).symm).trans hzero

include hT in
/-- At arity `1`, a single closed square-zero nonzero `(0, 2)` dot on `T.web Matching.oneArc`
supplies the degree-two multiplicity bound on any pair-`1` signed cut index (such as
`balancedTwoCut` or `positiveCut`) (X l.4454–4464, 4731–4734). -/
theorem oneArcDot_degreeTwo_bound {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k}
    {irrep : ℕ × ℤ → ModuleCat k} {op : SignedCutOperations T}
    {cut : GeometricLabelCut B.core B.pure irrep}
    (E : SignedPowerExcision op cut) {P Q : List Bool} (i : SignedCutIndex P Q)
    (hi : i.pairs = 1)
    (x : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).V)
    (hxDeg : x ∈ ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).deg 0 2)
    (hxClosed : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).d x = 0)
    (hxSq : (T.disk 1).compL _ _ _ x x = 0)
    (hxNe : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).cls x hxClosed ≠ 0) :
    Module.Finite k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ≤
        TauCeti.halfCount 2 2 := by
  cases i with
  | mk pairs hlen hw =>
    dsimp only at hi
    subst hi
    refine E.bound_of_matching_generators hT ⟨1, hlen, hw⟩ Matching.oneArc
      (MatchingGenerators.ofOneArcDot (hT := hT) T x hxDeg hxClosed hxSq) rfl fun a => ?_
    cases MarkedMeridionalCut.eq_oneArc a
    intro hzero
    apply hxNe
    exact (((T.disk 1).Hom _ _).cls_congr _ _
      (oneArcDot_topDot_eq hT T x hxDeg hxClosed hxSq).symm).trans hzero

include hT in
/-- Specialization of `oneArcDot_degreeTwo_bound` to `balancedTwoCut` (`[true, false] → []`)
(X l.4454–4464, 4731–4734). -/
theorem balancedTwoCut_degreeTwo_bound {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k}
    {irrep : ℕ × ℤ → ModuleCat k} {op : SignedCutOperations T}
    {cut : GeometricLabelCut B.core B.pure irrep}
    (E : SignedPowerExcision op cut)
    (x : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).V)
    (hxDeg : x ∈ ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).deg 0 2)
    (hxClosed : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).d x = 0)
    (hxSq : (T.disk 1).compL _ _ _ x x = 0)
    (hxNe : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).cls x hxClosed ≠ 0) :
    Module.Finite k ((B.Ann.Hom (B.core [true, false]) (B.core [])).Hdeg 0 2) ∧
      Module.finrank k ((B.Ann.Hom (B.core [true, false]) (B.core [])).Hdeg 0 2) ≤
        TauCeti.halfCount 2 2 :=
  oneArcDot_degreeTwo_bound hT E balancedTwoCut rfl x hxDeg hxClosed hxSq hxNe

/-- Every nonzero cohomology class in `H^{0, 2}(End(G.gl2.web Matching.oneArc))` is a nonzero
scalar multiple of the canonical one-arc dot class `oneArcDot G` (X l.4731–4734). -/
theorem exists_scalar_oneArcDot (G : DerivedGluingTheory k)
    (x : ((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc) (G.gl2.web Matching.oneArc)).V)
    (hxDeg : x ∈ ((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
      (G.gl2.web Matching.oneArc)).deg 0 2)
    (hxClosed : ((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
      (G.gl2.web Matching.oneArc)).d x = 0)
    (hxNe : ((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
      (G.gl2.web Matching.oneArc)).cls x hxClosed ≠ 0) :
    ∃ c : k, c ≠ 0 ∧
      ((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
        (G.gl2.web Matching.oneArc)).cls x hxClosed = c • (oneArcDot G).val := by
  let H := ((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
    (G.gl2.web Matching.oneArc)).Hdeg 0 2
  have hrank : Module.finrank k ↥H = 1 :=
    (G.gl2.hom_rank 1 Matching.oneArc Matching.oneArc 2).trans
      ((congrArg (arcRank 1 · 2) Matching.oneArc.circleCount_self).trans (by decide))
  have hne : oneArcDot G ≠ 0 := fun h => oneArcDot_ne_zero G (congrArg Subtype.val h)
  let clsSub : ↥H :=
    ⟨((G.gl2.disk 1).Hom _ _).cls x hxClosed, ((G.gl2.disk 1).Hom _ _).cls_mem_Hdeg hxClosed hxDeg⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (oneArcDot G) hne).mp hrank clsSub
  have hcVal : ((G.gl2.disk 1).Hom _ _).cls x hxClosed = c • (oneArcDot G).val :=
    (congrArg Subtype.val hc).symm
  refine ⟨c, ?_, hcVal⟩
  intro hc0
  rw [hc0, zero_smul] at hcVal
  exact hxNe hcVal

/-- Explicit graded trace functional on `matchingDisk hT Matching.oneArc` witnessing
`Gl2.Annular.oneArcTraceDot_ne_zero` (X l.4731–4734). -/
def oneArcTraceRaw :
    ∀ a : (matchingDisk hT Matching.oneArc).Obj,
      ((matchingDisk hT Matching.oneArc).Hom a a).V →ₗ[k] k := by
  classical
  let A := Matching.toArc pig k Matching.oneArc Matching.oneArc
  let c₀ : Quotient (Perm.SameCycle.setoid (A.perm⁻¹ * A.perm)) :=
    Quotient.mk _ ⟨(0 : Fin 2), Even.zero⟩
  intro a
  rw [MarkedMeridionalCut.eq_oneArc a]
  exact (Arc₀.dotted₀Basis hT A A).coord {c₀}

/-- Commutativity of the explicit raw one-arc trace functional on `matchingDisk hT Matching.oneArc`
(X l.4731–4734). -/
theorem oneArcTraceRaw_comm (a b : (matchingDisk hT Matching.oneArc).Obj)
    {h₁ q₁ h₂ : ℤ} {f : ((matchingDisk hT Matching.oneArc).Hom b a).V}
    {x : ((matchingDisk hT Matching.oneArc).Hom a b).V}
    (hf : f ∈ ((matchingDisk hT Matching.oneArc).Hom b a).deg h₁ q₁) :
    oneArcTraceRaw hT a ((matchingDisk hT Matching.oneArc).compL a b a f x) =
      (Int.negOnePow (h₁ * h₂) : ℤ) •
        oneArcTraceRaw hT b ((matchingDisk hT Matching.oneArc).compL b a b x f) := by
  classical
  let D := matchingDisk hT Matching.oneArc
  let A := Matching.toArc pig k Matching.oneArc Matching.oneArc
  cases MarkedMeridionalCut.eq_oneArc a
  cases MarkedMeridionalCut.eq_oneArc b
  by_cases hh₁ : h₁ = 0
  · subst hh₁
    simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
    apply congrArg (oneArcTraceRaw hT Matching.oneArc)
    let B := Arc₀.dotted₀Basis hT A A
    have heq : (D.compL Matching.oneArc Matching.oneArc Matching.oneArc).flip =
        D.compL Matching.oneArc Matching.oneArc Matching.oneArc :=
      B.ext fun S => B.ext fun U => by
        simp only [B, Arc₀.dotted₀Basis, Module.Basis.mk_apply]
        change Arc₀.dotted₀ hT A A S ≫ Arc₀.dotted₀ hT A A U =
          Arc₀.dotted₀ hT A A U ≫ Arc₀.dotted₀ hT A A S
        rw [Arc₀.dotted₀_end_comp, Arc₀.dotted₀_end_comp]
        simp only [disjoint_comm, Finset.union_comm]
    exact LinearMap.congr_fun (LinearMap.congr_fun heq x) f
  · have hbot : (D.Hom Matching.oneArc Matching.oneArc).deg h₁ q₁ = ⊥ := by
      change (if h₁ = 0 then Arc₀.homDeg hT A A q₁ else ⊥) = ⊥
      simp [hh₁]
    rw [hbot, Submodule.mem_bot] at hf
    subst hf
    simp only [map_zero, LinearMap.zero_apply, smul_zero]

/-- The descended Hochschild cocenter functional on `matchingDisk hT Matching.oneArc`
(X l.4731–4734). -/
def oneArcTraceFunctional :
    (Trace.complex (Bimodule.diagonal (matchingDisk hT Matching.oneArc))).H →ₗ[k] k :=
  Trace.descendTraceFunctional (oneArcTraceRaw hT)
    (fun a _ => map_zero (oneArcTraceRaw hT a))
    (fun a b {_ _ _ _ _ _} hf _ => oneArcTraceRaw_comm hT a b hf)

/-- The descended functional `oneArcTraceFunctional` evaluates to `1` on the cocenter image of the
single-sheet dot `Arc₀.dot₀`, witnessing `oneArcTraceDot_ne_zero` explicitly (X l.4731–4734). -/
theorem oneArcTraceFunctional_dot_eq_one :
    let D := matchingDisk hT Matching.oneArc
    let A := Matching.toArc pig k Matching.oneArc Matching.oneArc
    let dot : (D.Hom Matching.oneArc Matching.oneArc).V :=
      Arc₀.dot₀ A ⟨(0 : Fin 2), Even.zero⟩
    oneArcTraceFunctional hT
      ((Trace.insertZeroHom (Bimodule.diagonal D) Matching.oneArc).mapH
        ((D.Hom Matching.oneArc Matching.oneArc).cls dot rfl)) = 1 := by
  classical
  intro D A dot
  let c₀ : Quotient (Perm.SameCycle.setoid (A.perm⁻¹ * A.perm)) :=
    Quotient.mk _ ⟨(0 : Fin 2), Even.zero⟩
  rw [oneArcTraceFunctional, Trace.descendTraceFunctional_insertZero]
  have hdot : dot = Arc₀.dotted₀Basis hT A A {c₀} := by
    rw [show Arc₀.dotted₀Basis hT A A {c₀} = Arc₀.dotted₀ hT A A {c₀} by
      simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply]]
    simpa only [dotted_empty_id hT A, Category.id_comp, Finset.notMem_empty, ite_false,
      Finset.insert_empty] using Arc₀.dotted₀_comp_dot₀ hT A A ∅ ⟨(0 : Fin 2), Even.zero⟩
  change (Arc₀.dotted₀Basis hT A A).coord {c₀} dot = 1
  rw [hdot]
  change (Arc₀.dotted₀Basis hT A A).repr (Arc₀.dotted₀Basis hT A A {c₀}) {c₀} = 1
  rw [Module.Basis.repr_self, Finsupp.single_eq_same]

/-- Any graded trace functional `tr` on `G.gl2.disk 1` that does not vanish on a closed `(0, 2)`
endomorphism `x` of `G.gl2.web Matching.oneArc` simultaneously certifies `cls x hxClosed ≠ 0` and
descends to a Hochschild cocenter functional detecting `oneArcDot G` (X l.4731–4745). -/
theorem detects_oneArcDot_of_gradedTrace (G : DerivedGluingTheory k)
    (tr : ∀ c : (G.gl2.disk 1).Obj, ((G.gl2.disk 1).Hom c c).V →ₗ[k] k)
    (tr_d : ∀ c y, tr c (((G.gl2.disk 1).Hom c c).d y) = 0)
    (tr_comm : ∀ a b {h₁ q₁ h₂ q₂ : ℤ} {f : ((G.gl2.disk 1).Hom b a).V}
      {y : ((G.gl2.disk 1).Hom a b).V},
      f ∈ ((G.gl2.disk 1).Hom b a).deg h₁ q₁ → y ∈ ((G.gl2.disk 1).Hom a b).deg h₂ q₂ →
        tr a ((G.gl2.disk 1).compL a b a f y) =
          (Int.negOnePow (h₁ * h₂) : ℤ) • tr b ((G.gl2.disk 1).compL b a b y f))
    (x : ((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc) (G.gl2.web Matching.oneArc)).V)
    (hxDeg : x ∈ ((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
      (G.gl2.web Matching.oneArc)).deg 0 2)
    (hxClosed : ((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
      (G.gl2.web Matching.oneArc)).d x = 0)
    (hxTrace : tr (G.gl2.web Matching.oneArc) x ≠ 0) :
    ((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
        (G.gl2.web Matching.oneArc)).cls x hxClosed ≠ 0 ∧
      Trace.descendTraceFunctional tr tr_d tr_comm
        ((Trace.insertZeroHom (Bimodule.diagonal (G.gl2.disk 1))
          (G.gl2.web Matching.oneArc)).mapH (oneArcDot G).val) ≠ 0 := by
  have hxNe : ((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
      (G.gl2.web Matching.oneArc)).cls x hxClosed ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := (((G.gl2.disk 1).Hom _ _).cls_eq_zero_iff_exists x hxClosed).mp h0
    exact hxTrace (hz ▸ tr_d (G.gl2.web Matching.oneArc) z)
  obtain ⟨c, hcNe, hcEq⟩ := exists_scalar_oneArcDot G x hxDeg hxClosed hxNe
  refine ⟨hxNe, fun hzero => ?_⟩
  have heval := Trace.descendTraceFunctional_insertZero tr tr_d tr_comm
    (G.gl2.web Matching.oneArc) x hxClosed
  rw [hcEq, map_smul, map_smul, hzero, smul_zero] at heval
  exact hxTrace heval.symm

/-- Pulling back `oneArcTraceRaw` along a dg functor `F : G.gl2.disk 1 → matchingDisk hT oneArc`
produces a graded trace functional on `G.gl2.disk 1` (X l.4731–4734). -/
def pullbackOneArcTrace (G : DerivedGluingTheory k)
    (F : DGCat.DGFunctor (G.gl2.disk 1) (matchingDisk hT Matching.oneArc)) :
    ∀ c : (G.gl2.disk 1).Obj, ((G.gl2.disk 1).Hom c c).V →ₗ[k] k :=
  fun c => (oneArcTraceRaw hT (F.obj c)).comp (F.map c c).f

/-- The pulled-back trace functional `pullbackOneArcTrace` annihilates internal differentials
(X l.4731–4734). -/
theorem pullbackOneArcTrace_d (G : DerivedGluingTheory k)
    (F : DGCat.DGFunctor (G.gl2.disk 1) (matchingDisk hT Matching.oneArc))
    (c : (G.gl2.disk 1).Obj) (y : ((G.gl2.disk 1).Hom c c).V) :
    pullbackOneArcTrace hT G F c (((G.gl2.disk 1).Hom c c).d y) = 0 := by
  change oneArcTraceRaw hT (F.obj c) ((F.map c c).f (((G.gl2.disk 1).Hom c c).d y)) = 0
  rw [(F.map c c).comm_apply y]
  exact map_zero (oneArcTraceRaw hT (F.obj c))

/-- The pulled-back trace functional `pullbackOneArcTrace` satisfies graded cyclicity
(X l.4731–4734). -/
theorem pullbackOneArcTrace_comm (G : DerivedGluingTheory k)
    (F : DGCat.DGFunctor (G.gl2.disk 1) (matchingDisk hT Matching.oneArc))
    (a b : (G.gl2.disk 1).Obj) {h₁ q₁ h₂ : ℤ}
    {f : ((G.gl2.disk 1).Hom b a).V} {y : ((G.gl2.disk 1).Hom a b).V}
    (hf : f ∈ ((G.gl2.disk 1).Hom b a).deg h₁ q₁) :
    pullbackOneArcTrace hT G F a ((G.gl2.disk 1).compL a b a f y) =
      (Int.negOnePow (h₁ * h₂) : ℤ) •
        pullbackOneArcTrace hT G F b ((G.gl2.disk 1).compL b a b y f) := by
  have h1 : (F.map a a).f ((G.gl2.disk 1).compL a b a f y) =
      (matchingDisk hT Matching.oneArc).compL (F.obj a) (F.obj b) (F.obj a)
        ((F.map b a).f f) ((F.map a b).f y) :=
    F.map_comp a b a y f
  have h2 : (F.map b b).f ((G.gl2.disk 1).compL b a b y f) =
      (matchingDisk hT Matching.oneArc).compL (F.obj b) (F.obj a) (F.obj b)
        ((F.map a b).f y) ((F.map b a).f f) :=
    F.map_comp b a b f y
  change oneArcTraceRaw hT (F.obj a) ((F.map a a).f ((G.gl2.disk 1).compL a b a f y)) =
    (Int.negOnePow (h₁ * h₂) : ℤ) •
      oneArcTraceRaw hT (F.obj b) ((F.map b b).f ((G.gl2.disk 1).compL b a b y f))
  rw [h1, h2]
  exact oneArcTraceRaw_comm hT (F.obj a) (F.obj b) ((F.map b a).deg_le h₁ q₁ hf)

/-- Rounded-dot monomorphism directly from a graded trace functional detecting a closed `(0, 2)`
dot `x` on `p.disk.gl2.disk 1` (X l.4454–4464, 4721–4745). -/
theorem mono_of_roundedDot_of_gradedTrace (p : AnnularComparisonPlacement k)
    {M : DerivedCategory p.defect.coordinates.Rep} [M.IsGE 2]
    {j : p.defect.defect ⟶ M} {boundary : M ⟶ p.defect.coordinates.unit⟦(1 : ℤ)⟧}
    (triangle : Triangle.mk p.defect.defectUnit j boundary ∈ distTriang _)
    (V : p.defect.coordinates.Rep) (finite : Module.Finite k V)
    {scalar adj : p.defect.coordinates.Rep} [Simple adj] (split : V ≅ scalar ⊞ adj)
    (empty : Subsingleton (scalar ⟶ (homologyFunctor _ 2).obj M))
    (real : p.defect.L.obj (p.defect.coordinates.finiteSingle V finite 2) ≅
      p.base.Ann.bidegShiftedRepresentable (p.base.core [true, false]) 0 (-2))
    (classical_zero : ∀ g : (p.defect.coordinates.finiteSingle V finite 2).obj ⟶
      p.defect.coordinates.unit,
      p.defect.unitComparison (p.defect.coordinates.finiteSingle V finite 2) g =
        (p.twoStrandArrowEquiv V finite real).symm 0)
    (tr : ∀ c : (p.disk.gl2.disk 1).Obj, ((p.disk.gl2.disk 1).Hom c c).V →ₗ[k] k)
    (tr_d : ∀ c y, tr c (((p.disk.gl2.disk 1).Hom c c).d y) = 0)
    (tr_comm : ∀ a b {h₁ q₁ h₂ q₂ : ℤ} {f : ((p.disk.gl2.disk 1).Hom b a).V}
      {y : ((p.disk.gl2.disk 1).Hom a b).V},
      f ∈ ((p.disk.gl2.disk 1).Hom b a).deg h₁ q₁ →
      y ∈ ((p.disk.gl2.disk 1).Hom a b).deg h₂ q₂ →
        tr a ((p.disk.gl2.disk 1).compL a b a f y) =
          (Int.negOnePow (h₁ * h₂) : ℤ) • tr b ((p.disk.gl2.disk 1).compL b a b y f))
    (x : ((p.disk.gl2.disk 1).Hom (p.disk.gl2.web Matching.oneArc)
      (p.disk.gl2.web Matching.oneArc)).V)
    (hxDeg : x ∈ ((p.disk.gl2.disk 1).Hom (p.disk.gl2.web Matching.oneArc)
      (p.disk.gl2.web Matching.oneArc)).deg 0 2)
    (hxClosed : ((p.disk.gl2.disk 1).Hom (p.disk.gl2.web Matching.oneArc)
      (p.disk.gl2.web Matching.oneArc)).d x = 0)
    (hxTrace : tr (p.disk.gl2.web Matching.oneArc) x ≠ 0) :
    let dot := p.defect.markedCoefficient j V finite
      (p.placeRoundedDot V finite real p.roundedDotCut.signed)
    let inc := Limits.biprod.inr ≫ split.inv ≫ dot
    Mono inc ∧ split.hom ≫ Limits.biprod.snd ≫ inc = dot :=
  p.mono_of_roundedDot triangle V finite split empty real classical_zero
    (Trace.descendTraceFunctional tr tr_d tr_comm)
    (detects_oneArcDot_of_gradedTrace p.disk tr tr_d tr_comm x hxDeg hxClosed hxTrace).2

/-- Rounded-dot monomorphism from a dg comparison functor
`F : p.disk.gl2.disk 1 → matchingDisk hT Matching.oneArc` sending a closed `(0, 2)` dot `x` to a
nonzero scalar multiple of `Arc₀.dot₀` (X l.4454–4464, 4721–4745). -/
theorem mono_of_roundedDot_of_modelFunctor (p : AnnularComparisonPlacement k)
    {M : DerivedCategory p.defect.coordinates.Rep} [M.IsGE 2]
    {j : p.defect.defect ⟶ M} {boundary : M ⟶ p.defect.coordinates.unit⟦(1 : ℤ)⟧}
    (triangle : Triangle.mk p.defect.defectUnit j boundary ∈ distTriang _)
    (V : p.defect.coordinates.Rep) (finite : Module.Finite k V)
    {scalar adj : p.defect.coordinates.Rep} [Simple adj] (split : V ≅ scalar ⊞ adj)
    (empty : Subsingleton (scalar ⟶ (homologyFunctor _ 2).obj M))
    (real : p.defect.L.obj (p.defect.coordinates.finiteSingle V finite 2) ≅
      p.base.Ann.bidegShiftedRepresentable (p.base.core [true, false]) 0 (-2))
    (classical_zero : ∀ g : (p.defect.coordinates.finiteSingle V finite 2).obj ⟶
      p.defect.coordinates.unit,
      p.defect.unitComparison (p.defect.coordinates.finiteSingle V finite 2) g =
        (p.twoStrandArrowEquiv V finite real).symm 0)
    (F : DGCat.DGFunctor (p.disk.gl2.disk 1) (matchingDisk hT Matching.oneArc))
    (x : ((p.disk.gl2.disk 1).Hom (p.disk.gl2.web Matching.oneArc)
      (p.disk.gl2.web Matching.oneArc)).V)
    (hxDeg : x ∈ ((p.disk.gl2.disk 1).Hom (p.disk.gl2.web Matching.oneArc)
      (p.disk.gl2.web Matching.oneArc)).deg 0 2)
    (hxClosed : ((p.disk.gl2.disk 1).Hom (p.disk.gl2.web Matching.oneArc)
      (p.disk.gl2.web Matching.oneArc)).d x = 0)
    (hxModel : oneArcTraceRaw hT (F.obj (p.disk.gl2.web Matching.oneArc))
      ((F.map (p.disk.gl2.web Matching.oneArc) (p.disk.gl2.web Matching.oneArc)).f x) ≠ 0) :
    let dot := p.defect.markedCoefficient j V finite
      (p.placeRoundedDot V finite real p.roundedDotCut.signed)
    let inc := Limits.biprod.inr ≫ split.inv ≫ dot
    Mono inc ∧ split.hom ≫ Limits.biprod.snd ≫ inc = dot :=
  mono_of_roundedDot_of_gradedTrace p triangle V finite split empty real classical_zero
    (pullbackOneArcTrace hT p.disk F)
    (pullbackOneArcTrace_d hT p.disk F)
    (fun a b {_ _ _ _ _ _} hf _ => pullbackOneArcTrace_comm hT p.disk F a b hf)
    x hxDeg hxClosed hxModel

/-- Packaged all-arity generator-driven matching realization on a `SignedPowerExcision`, combining
`MatchingFunctorGenerators` (`toDGFunctor`, `diagonal_quasiIso_of_topDot`,
`bound_of_matching_generators`, `adjoint_iso_of_matching_generators`) into one reusable interface
(X l.4454–4467, 4721–4745). -/
structure MatchingExcisionRealization
    {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
    {op : SignedCutOperations T} {cut : GeometricLabelCut B.core B.pure irrep}
    (E : SignedPowerExcision op cut) where
  /-- Balanced signed boundary words indexed by half-arity `e`. -/
  feet : ℕ → List Bool
  /-- Compatible signed cut index from `feet e` to the empty word. -/
  idx : ∀ e, SignedCutIndex (feet e) []
  /-- Half-arity compatibility `(idx e).pairs = e`. -/
  arity : ∀ e, (idx e).pairs = e
  /-- Reference matching at each half-arity. -/
  ref : ∀ e, Matching (idx e).pairs
  /-- Generator presentation of the dg matching functor at each arity. -/
  gens : ∀ e, MatchingGenerators hT (ref e) (T.disk (idx e).pairs)
  /-- Object agreement with the disk matching webs. -/
  webs : ∀ e, (gens e).obj = T.web (m := (idx e).pairs)
  /-- Top-dot cohomology nonvanishing on every matching at every arity. -/
  topDot : ∀ e a,
    ((T.disk (idx e).pairs).Hom ((gens e).obj a) ((gens e).obj a)).cls
      ((gens e).topDot a) ((gens e).topDot_closed a) ≠ 0

namespace MatchingExcisionRealization

variable {hT} {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations T} {cut : GeometricLabelCut B.core B.pure irrep}
  {E : SignedPowerExcision op cut} (R : MatchingExcisionRealization hT E)

/-- Diagonal quasi-isomorphism at every arity `e` and matching `a` (X l.4454–4464). -/
theorem diagonal_quasiIso (e : ℕ) (a : Matching (R.idx e).pairs) :
    ((R.gens e).toDGFunctor.map a a).QuasiIso :=
  (R.gens e).diagonal_quasiIso_of_topDot (R.webs e) a (R.topDot e a)

/-- All-arity degree-two multiplicity bound for `B.Ann` at `R.feet e` (X l.4454–4464). -/
theorem degreeTwo_bound (e : ℕ) :
    Module.Finite k ((B.Ann.Hom (B.core (R.feet e)) (B.core [])).Hdeg 0 2) ∧
      Module.finrank k ((B.Ann.Hom (B.core (R.feet e)) (B.core [])).Hdeg 0 2) ≤
        TauCeti.halfCount (2 * e) 2 := by
  have h := E.bound_of_matching_generators hT (R.idx e) (R.ref e) (R.gens e) (R.webs e) (R.topDot e)
  rw [R.arity e] at h
  exact h

/-- Constant-`PGL₂` adjoint exhaustion directly from `MatchingExcisionRealization`
(X l.4454–4467, 4721–4745). -/
theorem adjoint_isIso
    {Adj N : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (ι : Adj ⟶ N) [Mono ι]
    (power : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (separates : (ObjectProperty.ofObj power).IsSeparating)
    (homIso : ∀ e, (power e ⟶ N) ≃ₗ[k] (B.Ann.Hom (B.core (R.feet e)) (B.core [])).Hdeg 0 2)
    (tensorRule : ∀ e, TauCeti.halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ Adj)) :
    IsIso ι :=
  Annular.adjoint_iso_of_matching_generators hT E ι power separates R.feet R.idx R.arity R.ref
    R.gens R.webs R.topDot homIso tensorRule

end MatchingExcisionRealization

/-- Combined one-arc dot, graded trace, and all-arity generator package on an
`AnnularComparisonPlacement`, simultaneously producing the rounded-dot monomorphism, the arity-`0`
and arity-`1` diagonal quasi-isomorphisms, and the all-arity adjoint exhaustion
(X l.4454–4467, 4721–4745). -/
structure RoundedDotGeneratorBundle (p : AnnularComparisonPlacement k) where
  /-- All-arity generator realization on `p.excision.toSignedPowerExcision`. -/
  realization : MatchingExcisionRealization hT p.excision.toSignedPowerExcision
  /-- Closed square-zero `(0, 2)` dot on the one-arc disk web. -/
  dot : ((p.disk.gl2.disk 1).Hom (p.disk.gl2.web Matching.oneArc)
    (p.disk.gl2.web Matching.oneArc)).V
  /-- Bidegree `(0, 2)` membership of `dot`. -/
  dotDeg : dot ∈ ((p.disk.gl2.disk 1).Hom (p.disk.gl2.web Matching.oneArc)
    (p.disk.gl2.web Matching.oneArc)).deg 0 2
  /-- Closedness of `dot`. -/
  dotClosed : ((p.disk.gl2.disk 1).Hom (p.disk.gl2.web Matching.oneArc)
    (p.disk.gl2.web Matching.oneArc)).d dot = 0
  /-- Square-zero relation on `dot`. -/
  dotSq : (p.disk.gl2.disk 1).compL _ _ _ dot dot = 0
  /-- Graded trace functional on `p.disk.gl2.disk 1`. -/
  tr : ∀ c : (p.disk.gl2.disk 1).Obj, ((p.disk.gl2.disk 1).Hom c c).V →ₗ[k] k
  /-- Vanishing of `tr` on internal differentials. -/
  trD : ∀ c y, tr c (((p.disk.gl2.disk 1).Hom c c).d y) = 0
  /-- Graded cyclicity of `tr`. -/
  trComm : ∀ a b {h₁ q₁ h₂ q₂ : ℤ} {f : ((p.disk.gl2.disk 1).Hom b a).V}
    {y : ((p.disk.gl2.disk 1).Hom a b).V},
    f ∈ ((p.disk.gl2.disk 1).Hom b a).deg h₁ q₁ →
    y ∈ ((p.disk.gl2.disk 1).Hom a b).deg h₂ q₂ →
      tr a ((p.disk.gl2.disk 1).compL a b a f y) =
        (Int.negOnePow (h₁ * h₂) : ℤ) • tr b ((p.disk.gl2.disk 1).compL b a b y f)
  /-- Nonvanishing of `tr` on `dot`. -/
  dotTraceNe : tr (p.disk.gl2.web Matching.oneArc) dot ≠ 0

namespace RoundedDotGeneratorBundle

variable {hT} {p : AnnularComparisonPlacement k} (B : RoundedDotGeneratorBundle hT p)

include B

/-- The one-arc generator presentation induced by `B.dot` is diagonally quasi-isomorphic on every
`a : Matching 1` (X l.4454–4464, 4731–4734). -/
theorem oneArc_diagonal_quasiIso (a : Matching 1) :
    ((MatchingGenerators.ofOneArcDot (hT := hT) p.disk.gl2 B.dot B.dotDeg B.dotClosed
      B.dotSq).toDGFunctor.map a a).QuasiIso :=
  oneArcDot_diagonal_quasiIso hT p.disk.gl2 B.dot B.dotDeg B.dotClosed B.dotSq
    (detects_oneArcDot_of_gradedTrace p.disk B.tr B.trD B.trComm B.dot B.dotDeg B.dotClosed
      B.dotTraceNe).1 a

/-- Balanced two-strand degree-two multiplicity bound directly from `B.dot` (X l.4454–4464). -/
theorem balancedTwoCut_bound :
    Module.Finite k ((p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).Hdeg 0 2) ∧
      Module.finrank k ((p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).Hdeg 0 2) ≤
        TauCeti.halfCount 2 2 :=
  balancedTwoCut_degreeTwo_bound hT p.excision.toSignedPowerExcision B.dot B.dotDeg B.dotClosed
    B.dotSq (detects_oneArcDot_of_gradedTrace p.disk B.tr B.trD B.trComm B.dot B.dotDeg
      B.dotClosed B.dotTraceNe).1

/-- Monic adjoint inclusion of the rounded one-arc dot cut `p.roundedDotCut` together with the
ordinary evaluation formula and `Hdeg 0 2` membership (X l.4454–4464, 4721–4745). -/
theorem roundedDot_mono
    {M : DerivedCategory p.defect.coordinates.Rep} [M.IsGE 2]
    {j : p.defect.defect ⟶ M} {boundary : M ⟶ p.defect.coordinates.unit⟦(1 : ℤ)⟧}
    (triangle : Triangle.mk p.defect.defectUnit j boundary ∈ distTriang _)
    (V : p.defect.coordinates.Rep) (finite : Module.Finite k V)
    {scalar adj : p.defect.coordinates.Rep} [Simple adj] (split : V ≅ scalar ⊞ adj)
    (empty : Subsingleton (scalar ⟶ (homologyFunctor _ 2).obj M))
    (real : p.defect.L.obj (p.defect.coordinates.finiteSingle V finite 2) ≅
      p.base.Ann.bidegShiftedRepresentable (p.base.core [true, false]) 0 (-2))
    (classical_zero : ∀ g : (p.defect.coordinates.finiteSingle V finite 2).obj ⟶
      p.defect.coordinates.unit,
      p.defect.unitComparison (p.defect.coordinates.finiteSingle V finite 2) g =
        (p.twoStrandArrowEquiv V finite real).symm 0) :
    let dot := p.defect.markedCoefficient j V finite
      (p.placeRoundedDot V finite real p.roundedDotCut.signed)
    let inc := Limits.biprod.inr ≫ split.inv ≫ dot
    (Mono inc ∧ split.hom ≫ Limits.biprod.snd ≫ inc = dot) ∧
      p.roundedDotCut.ordinary ∈
        (p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).Hdeg 0 2 :=
  ⟨mono_of_roundedDot_of_gradedTrace p triangle V finite split empty real classical_zero
      B.tr B.trD B.trComm B.dot B.dotDeg B.dotClosed B.dotTraceNe,
    p.roundedDotCut_mem_Hdeg⟩

end RoundedDotGeneratorBundle

end MatchingExcisionSection

/-! ## Section 2: Unique one-core normalization & incompatible-winding vanishing -/

section MeridionalNormalizationSection

variable {k : Type} [Field k]

/-- Assembled one-core normalization, incompatible-winding charge, and annular shadow separation
package for a geometric gluing theory and annular comparison (X l.1744–1765, 3863–3866;
F l.263–266, 1294–1302). -/
structure MeridionalNormalizationPackage (k : Type) [Field k] where
  /-- The marked disk and lasagna theory. -/
  gluing : DerivedGluingTheory k
  /-- The target annular theory. -/
  annular : AnnularTheory k
  /-- The raw annular comparison. -/
  comparison : AnnularComparison gluing.gl2 annular
  /-- Geometric bend marking on the rounded disk movies. -/
  bendMarking : MarkedMeridionalCut.GeometricBendMarking gluing
  /-- Stationary one-core cylinder and its two disjoint disk charts. -/
  stationary : MarkedMeridionalCut.StationaryCore bendMarking

namespace MeridionalNormalizationPackage

variable (N : MeridionalNormalizationPackage k)

/-- Existence and uniqueness of the positive-core scalar change calibrating the stationary filling
to the annular identity (X l.1752–1765). -/
theorem unique_scalar :
    ∃! c : kˣ,
      MarkedMeridionalCut.closeBall N.gluing (MarkedMeridionalCut.scalePositive N.comparison c)
        (P := [true]) (Q := [true]) rfl rfl Matching.oneArc (Skein.mk N.stationary.ball) =
        N.annular.Ann.cohomologyCategory.id (N.annular.core [true]) :=
  N.stationary.unique_normalization N.comparison

/-- The unique unit scalar normalizing `N.comparison` on the positive core (X l.1752–1765). -/
def scalar : kˣ :=
  (N.unique_scalar).choose

/-- The uniquely normalized `AnnularComparison` obtained from `N.comparison` by rescaling only the
positive-core pair (X l.1752–1765). -/
def normalizedComparison : AnnularComparison N.gluing.gl2 N.annular :=
  MarkedMeridionalCut.scalePositive N.comparison N.scalar

/-- Uniqueness of `N.scalar`: any unit rescaling that sends the stationary filling to the annular
identity equals `N.scalar` (X l.1752–1765). -/
theorem scalar_unique (c : kˣ)
    (hc : MarkedMeridionalCut.closeBall N.gluing
      (MarkedMeridionalCut.scalePositive N.comparison c)
      (P := [true]) (Q := [true]) rfl rfl Matching.oneArc (Skein.mk N.stationary.ball) =
        N.annular.Ann.cohomologyCategory.id (N.annular.core [true])) :
    c = N.scalar :=
  (N.unique_scalar).choose_spec.2 c hc

/-- The normalized comparison closes the stationary filling to the annular identity
(X l.1752–1765). -/
theorem normalized_closes_identity :
    MarkedMeridionalCut.closeBall N.gluing N.normalizedComparison
      (P := [true]) (Q := [true]) rfl rfl Matching.oneArc (Skein.mk N.stationary.ball) =
      N.annular.Ann.cohomologyCategory.id (N.annular.core [true]) :=
  (N.unique_scalar).choose_spec.1

/-- The normalized comparison closes the independently sewn double insertion to the annular
identity and preserves composition on the entire one-core scalar line (X l.1758–1765,
F l.1299–1302). -/
theorem normalized_scalar_sewing :
    let u := Skein.mk N.stationary.ball
    let f := MarkedMeridionalCut.closeBall N.gluing N.normalizedComparison
      (P := [true]) (Q := [true]) rfl rfl Matching.oneArc
    let H := ((N.gluing.gl2.disk 1).Hom (N.gluing.gl2.web Matching.oneArc)
      (N.gluing.gl2.web Matching.oneArc)).Hdeg 0 0
    f u = N.annular.Ann.cohomologyCategory.id (N.annular.core [true]) ∧
      f (N.stationary.sew u u) = N.annular.Ann.cohomologyCategory.id (N.annular.core [true]) ∧
      ∀ x y, MarkedMeridionalCut.unbend N.gluing Matching.oneArc Matching.oneArc x ∈ H →
        MarkedMeridionalCut.unbend N.gluing Matching.oneArc Matching.oneArc y ∈ H →
        f (N.stationary.sew y x) =
          N.annular.Ann.cohomologyCategory.compL _ _ _ (f y) (f x) := by
  obtain ⟨c, hc, hd, hsew⟩ := N.stationary.exists_normalized_scalar_sewing N.comparison
  have hceq : c = N.scalar := N.scalar_unique c hc
  subst hceq
  exact ⟨hc, hd, hsew⟩

/-- In characteristic zero, raw C9 admits opposite-sign closures of the same stationary filling
(F l.263–266, X l.1752–1760). -/
theorem opposite_closures [CharZero k] :
    ∃ Cpos Cneg : AnnularComparison N.gluing.gl2 N.annular,
      let u := Skein.mk N.stationary.ball
      let e := N.annular.Ann.cohomologyCategory.id (N.annular.core [true])
      MarkedMeridionalCut.closeBall N.gluing Cpos
        (P := [true]) (Q := [true]) rfl rfl Matching.oneArc u = e ∧
      MarkedMeridionalCut.closeBall N.gluing Cneg
        (P := [true]) (Q := [true]) rfl rfl Matching.oneArc u = -e ∧
      -e ≠ e :=
  N.stationary.opposite_closures N.comparison

/-- Positive and negative single cores are distinct in `N.annular` (X l.1765, 1786–1795). -/
theorem oppositeCores_ne : N.annular.core [true] ≠ N.annular.core [false] :=
  N.normalizedComparison.oppositeCores_ne

/-- Incompatible winding forces vanishing Hom cohomology between opposite single cores
(X l.1765, 3863–3866). -/
theorem oppositeCores_hom_subsingleton :
    Subsingleton (N.annular.Ann.Hom (N.annular.core [true]) (N.annular.core [false])).H ∧
      Subsingleton (N.annular.Ann.Hom (N.annular.core [false]) (N.annular.core [true])).H :=
  ⟨N.normalizedComparison.incompatible [true] [false] (by decide),
    N.normalizedComparison.incompatible [false] [true] (by decide)⟩

/-- No assignment through the reduced planar foam shadow can factor `N.annular.core`, so the
marked meridional cut is indispensable (X l.1752–1765, 3863–3866). -/
theorem no_core_factorization_through_disk
    {R : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)] (P : Pigments R)
    (readDisk : FoamCat₀ P k Empty → N.annular.Ann.Obj) :
    ¬ ∀ W : List Bool, N.annular.core W =
      readDisk ((FoamCat₀.reduce P k Empty).obj ((Annular.core W).diskShadow (P := P))) :=
  N.normalizedComparison.noCoreFactorizationThroughDisk P readDisk

/-- Construct `MeridionalNormalizationPackage` directly from a `MarkedExcision` on `A`
(X l.1752–1765). -/
def ofMarkedExcision {G : DerivedGluingTheory k} {A : AnnularTheory k}
    {irrep : ℕ × ℤ → ModuleCat k} {place : SignedCutPlacement G}
    {ops : SignedCutOperations G.gl2} {cut : GeometricLabelCut A.core A.pure irrep}
    (exc : SignedPowerExcision.MarkedExcision (B := A.toAnnularCoreGeometry) G place ops cut) :
    MeridionalNormalizationPackage k where
  gluing := G
  annular := A
  comparison := SignedPowerExcision.comparisonOn A exc
  bendMarking := place.bendMarking
  stationary := place.stationaryCore

/-- For the comparison already assembled from a `MarkedExcision`, the unique positive-core
normalization scalar is `1` (X l.1752–1765, F l.1299–1302). -/
theorem ofMarkedExcision_scalar_eq_one {G : DerivedGluingTheory k} {A : AnnularTheory k}
    {irrep : ℕ × ℤ → ModuleCat k} {place : SignedCutPlacement G}
    {ops : SignedCutOperations G.gl2} {cut : GeometricLabelCut A.core A.pure irrep}
    (exc : SignedPowerExcision.MarkedExcision (B := A.toAnnularCoreGeometry) G place ops cut) :
    (ofMarkedExcision exc).scalar = 1 := by
  symm
  refine (ofMarkedExcision exc).scalar_unique 1 ?_
  rw [MarkedMeridionalCut.close_scalePositive]
  simp only [Units.val_one, one_smul]
  exact (SignedPowerExcision.comparisonOn_scalar A exc).1

end MeridionalNormalizationPackage

section IntegralChargeSection

open OAI.AlgebraicTopology.SingularChains

variable {X : Type*} [TopologicalSpace X]

/-- Any placed finite weighted web whose vertex incidence matches `charges Q q - charges P p`
forces equal core windings `coreWinding P = coreWinding Q` (X l.1744–1747, F l.1201–1204). -/
theorem weighted_web_forces_equal_winding {V E : Type*} [Fintype E] (pos : V → X)
    (src dst : E → V) (edge : ∀ t, Path (pos (src t)) (pos (dst t))) (weight : E → ℤ)
    {P Q : List Bool} (p : Fin P.length → V) (q : Fin Q.length → V)
    (incidence : ∀ v, (∑ t, (Finsupp.single (dst t) (weight t) -
      Finsupp.single (src t) (weight t) : V →₀ ℤ)) v =
        (MarkedMeridionalCut.charges Q q - MarkedMeridionalCut.charges P p) v) :
    coreWinding P = coreWinding Q :=
  MarkedMeridionalCut.winding_of_boundary
    (MarkedMeridionalCut.boundary_weighted_web pos src dst edge weight p q incidence)

/-- The integral cut chain `coreChain P p` realizes the collar-side boundary difference with
augmentation equal to `coreWinding P` on each side (X l.1744–1756). -/
theorem coreChain_boundary_and_winding (P : List Bool) (p : Fin P.length → X) :
    Chains.boundary ℤ 0 (MarkedMeridionalCut.coreChain P p) =
      MarkedMeridionalCut.feet P (fun i => ((1 : unitInterval), p i)) -
        MarkedMeridionalCut.feet P (fun i => ((0 : unitInterval), p i)) ∧
      Chains.augmentation ℤ (MarkedMeridionalCut.feet P p) = coreWinding P :=
  ⟨MarkedMeridionalCut.boundary_coreChain P p, MarkedMeridionalCut.augmentation_feet P p⟩

/-- Integral charge obstruction in incompatible winding sectors: in a path-connected slab, an
integral 1-chain spanning `feet Q q - feet P p` exists iff `coreWinding P = coreWinding Q`; when
windings differ, every geometric generator family has acyclic Hochschild trace and forces
`Subsingleton (A.Ann.Hom (A.core P) (A.core Q)).H` for any cohomology-surjective placement
(X l.1744–1765, F l.245–246, 263–266). -/
theorem incompatible_charge_and_trace [PathConnectedSpace X] {D : DGCat k}
    {P Q : List Bool} (p : Fin P.length → X) (q : Fin Q.length → X)
    {ι : Type*} (web : ι → D.Obj) (gen : D.Generates (Set.range web))
    (chain : ι → Chains ℤ X 1)
    (ends : ∀ i, Chains.boundary ℤ 0 (chain i) =
      MarkedMeridionalCut.feet Q q - MarkedMeridionalCut.feet P p)
    (hw : coreWinding P ≠ coreWinding Q) (B : Bimodule D D) (A : AnnularTheory k)
    (place : GComplex.Hom (Trace.complex B) (A.Ann.Hom (A.core P) (A.core Q)))
    (covers : Function.Surjective place.mapH) :
    (¬ ∃ z : Chains ℤ X 1, Chains.boundary ℤ 0 z =
        MarkedMeridionalCut.feet Q q - MarkedMeridionalCut.feet P p) ∧
      (Trace.complex B).Acyclic ∧
      Subsingleton (A.Ann.Hom (A.core P) (A.core Q)).H :=
  ⟨fun h => hw ((MarkedMeridionalCut.exists_boundary_iff P Q p q).mp h),
    MarkedMeridionalCut.incompatible_trace p q web gen chain ends hw B,
    MarkedMeridionalCut.incompatible_annular p q web gen chain ends hw B A place covers⟩

end IntegralChargeSection

end MeridionalNormalizationSection

/-! ## Section 3: Marked-disk rational Hom exactness & cyclic recut rotation -/

section MarkedDiskRecutSection

section RationalHomExactness

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj}
  {D : DefectRealization C one} (P : DefectProjection D)

/-- Rational Hom exactness specialized to the unit label via the adjunction-unit cofiber triangle
(X l.5026–5033, 5191–5200). -/
theorem markedHom_exact_trivial {X : D.coordinates.Compact}
    {E : DerivedCategory D.coordinates.Rep} {j : D.defect ⟶ E}
    {boundary : E ⟶ D.coordinates.unit⟦(1 : ℤ)⟧}
    (hT : Triangle.mk D.defectUnit j boundary ∈ distTriang _)
    (f : D.L.obj X ⟶ D.L.obj ⟨D.coordinates.unit, D.unit_compact⟩) :
    P.compare.hom.app (Opposite.op X, ⟨D.coordinates.unit, D.unit_compact⟩) f ≫
        (P.tensorUnitIso.hom ≫ j) = 0 ↔
      ∃ a : X ⟶ ⟨D.coordinates.unit, D.unit_compact⟩, D.L.map a = f :=
  P.markedHom_exact (P.markedTriangle_trivial j boundary hT) f

/-- Compatibility of the marked-disk projection unit with classical morphisms and the unit
comparison (X l.5026–5033, 5195–5200). -/
theorem projectedHom_and_unit_compat {X Y : D.coordinates.Compact} (f : X.obj ⟶ Y.obj) :
    P.projectedHom.app (Opposite.op X, Y) f = f ≫ P.unitAt Y ∧
      P.unitAt X ≫ P.tensorWithDefect.map f = f ≫ P.unitAt Y ∧
      P.unitAt ⟨D.coordinates.unit, D.unit_compact⟩ ≫ P.tensorUnitIso.hom = D.defectUnit :=
  ⟨P.projectedHom_eq f, P.unitAt_natural f, P.unitAt_trivial⟩

end RationalHomExactness

section SubdivisionAndRecut

/-- On any meridional subdivision `S : Subdivision n`, slab movies sew uniquely and respect
time concatenation, while constant slab framings uniquely determine both the positive core
normal and the opposite two-core cylinder (F l.263–266, 574–576; X l.1748–1760). -/
theorem subdivision_sew_and_framing {n : ℕ} (S : MeridionalCut.Subdivision n)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X]
    {f₀ f₁ f₂ : C(Circle × X, Y)}
    (F : f₀.Homotopy f₁) (G : f₁.Homotopy f₂)
    (p q : MeridionalCut.Disk) :
    (∀ (fl : ∀ i, (f₀.comp (S.chart i)).Homotopy (f₁.comp (S.chart i)))
        (bank : Fin (n + 2) → X → C(I, Y)),
        (∀ i (s : S.interval i) x t, s.val = S.mark i.castSucc →
          fl i (t, s, x) = bank i.castSucc x t) →
        (∀ i (s : S.interval i) x t, s.val = S.mark i.succ →
          fl i (t, s, x) = bank i.succ x t) →
        bank 0 = bank (Fin.last _) →
        ∃! H : f₀.Homotopy f₁, ∀ i, H.compContinuousMap (S.chart i) = fl i) ∧
      (∀ i, (F.trans G).compContinuousMap (S.chart i) =
        (F.compContinuousMap (S.chart i)).trans (G.compContinuousMap (S.chart i))) ∧
      (∀ w : MeridionalCut.SolidTorus,
        MeridionalCut.Subdivision.positiveNormal p w = 0 ↔
          w ∈ Set.range (MeridionalCut.sewArc (MeridionalCut.coreInterval p true))) ∧
      (∀ N : I × MeridionalCut.SolidTorus → E2,
        (∀ i t (s : S.interval i) z, N (t, S.chart i (s, z)) =
          Movie.normalComplex.symm ((z : ℂ) - p)) →
        N = fun w => MeridionalCut.Subdivision.positiveNormal p w.2) ∧
      (∀ N : I × MeridionalCut.SolidTorus → E2,
        (∀ i t (s : S.interval i) z, N (t, S.chart i (s, z)) =
          Movie.normalComplex.symm (MeridionalCut.pairEquation p q z)) →
        N = (MeridionalCut.coreCylinder p q).f) :=
  ⟨fun fl bank hl hr hret => S.existsUnique_sew_movies fl bank hl hr hret,
    fun i => S.stack_movies F G i,
    fun w => MeridionalCut.Subdivision.positiveNormal_zero p w,
    fun N hN => S.positiveNormal_unique p N hN,
    fun N hN => S.coreCylinder_unique p q N hN⟩

variable {R k A B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- Opposite-side reduced cyclic recuts are strictly involutive on reduced placements
(X l.1757–1760, F l.1196–1200). -/
theorem reducedRotate_involutive
    (X : FoamCat₀ P k (A ⊕ B)) (Y : FoamCat₀ P k (B ⊕ A)) :
    (CyclicRecut.reducedRotate X Y).hom ≫ (CyclicRecut.reducedRotate Y X).hom =
      𝟙 (CyclicRecut.reducedPlacement X Y) := by
  rw [CyclicRecut.reducedRotate_hom_reverse Y X]
  exact (CyclicRecut.reducedRotate Y X).inv_hom_id

/-- Moving the cut to the opposite side conjugates `reducedPlacementMap g f` into
`reducedPlacementMap f g` (X l.1757–1760, F l.262–266, 1196–1200). -/
theorem reducedRotate_conjugates_placement
    {X X' : FoamCat₀ P k (A ⊕ B)} {Y Y' : FoamCat₀ P k (B ⊕ A)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (CyclicRecut.reducedRotate X Y).hom ≫ CyclicRecut.reducedPlacementMap g f ≫
        (CyclicRecut.reducedRotate X' Y').inv =
      CyclicRecut.reducedPlacementMap f g := by
  rw [← Category.assoc, CyclicRecut.reducedRotate_natural f g, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Finite generation of a presented signed disk diagram complex by both
boundary webs and explicit boundary-permutation webs (X l.1748–1764, F l.1211–1212). -/
theorem diagram_boundary_and_permutation_generation [Fintype B] [DecidableEq B]
    (D : Diagram P k B) :
    Cx.FiniteWebCones FoamCat.BoundaryWeb D.complex ∧
      Cx.FiniteWebCones (fun X => ∃ perm q, X = FoamCat.permutationWeb perm q) D.complex :=
  ⟨FoamCat.diagram_mem_boundaryWeb D, FoamCat.diagram_mem_permutationWeb D⟩

/-- Split-circle oblique crossing geometry, framing rotation, bidegree shifts, and Fox 3-coloring
trefoil obstruction from `ReflectedMeridian` (F l.3757–3769, X l.4584–4597, 4685–4702). -/
theorem reflectedMeridian_splitHoop_summary (ε : ℝ) (hε : 0 < ε) :
    Function.Injective (fun p : ℝ × ℝ => ReflectedMeridian.diagram ε (0, p)) ∧
      (ReflectedMeridian.crossingDet ε 0 1 = -1 ∧
        ReflectedMeridian.crossingDet ε 0 (-1) = 1) ∧
      (ReflectedMeridian.doubledClosedShift false = (0, 0) ∧
        ReflectedMeridian.doubledClosedShift true = (0, 4)) ∧
      (Nat.card { f : Fin 3 → ZMod 3 // ReflectedMeridian.IsTrefoil3Coloring f } = 9 ∧
        Nat.card (ZMod 3) = 3) ∧
      (∃ f : Fin 3 → ZMod 3, ReflectedMeridian.IsTrefoil3Coloring f ∧ f 0 ≠ f 1) :=
  ⟨ReflectedMeridian.diskDiagram_injective (ne_of_gt hε),
    ReflectedMeridian.opposite_crossings ε,
    ReflectedMeridian.doubledClosedShift_values,
    ReflectedMeridian.trefoil_3coloring_card,
    ReflectedMeridian.trefoil_has_nontrivial_3coloring⟩

/-- Collared two-wire turn-movie crossing signs, homotopy reduction at the moving foot, and the
contrasting full-twist circuit obstruction (F l.817–825, 1272–1283, 1539–1545). -/
theorem twoWireTurn_reduction_and_obstruction [Nontrivial R] :
    (deriv (fun u => TwoWireTurnMovie.horizontal 0 (TwoWireTurnMovie.clock u)) (1 / 4) *
        TwoWireTurnMovie.depth 0 (TwoWireTurnMovie.clock (1 / 4)) = 1 / 2 ∧
      deriv (fun u => TwoWireTurnMovie.horizontal 0 (TwoWireTurnMovie.clock u)) (3 / 4) *
        TwoWireTurnMovie.depth 0 (TwoWireTurnMovie.clock (3 / 4)) = -1 / 2) ∧
      (∀ (p q : Path ((0, 0) : I × I) (1, 1)) (i : Fin 3),
        Circle.angleChange
            (TwoWireCorner.phase (p.map TwoWireTurnMovie.corner.continuous) i) =
          Circle.angleChange
            (TwoWireCorner.phase (q.map TwoWireTurnMovie.corner.continuous) i)) ∧
      (let e := (TwoWireTurnMovie.markSecond (P := P) (k := k)).mapHEquiv
          (X := TwoWireTurnMovie.readBigon TwoWireTurnMovie.secondSign)
          (Y := ReidemeisterDiagram.r2Strands) TwoWireTurnMovie.remove
        let S := Cx.mapNatTrans (RadialClosure.closedSlideNat (P := P) (k := k) (B := Unit))
        Cx.Homotopic (((Cx.map (RadialClosure.subdivideFoot true ⋙
            RadialClosure.close)).map e.hom ≫ S.app _) ≫
          (Cx.map (RadialClosure.subdivideFoot false ⋙
            RadialClosure.close)).map e.inv) (S.app _)) ∧
      (∀ (X : FoamCat P k Bool) (t : I) (ht : (t : ℝ) = 3 / 4),
        ¬ Nonempty (Cx.HEquiv (TwoWireTurnMovie.readBigon (P := P) (k := k)
          ⟨deriv (fun r : ℝ => Real.cos (2 * Real.pi * r)) t *
            (TwoWireCorner.points (TwoWireCorner.circuit t)).2.im, by
              rw [TwoWireCorner.circuit_crossing_sign t
                ((TwoWireCorner.circuit_crossings t).mpr (Or.inr ht))]
              positivity⟩).complex (Cx.single X 0))) :=
  ⟨TwoWireTurnMovie.collared_signs,
    fun p q i => TwoWireTurnMovie.route_angles p q i,
    TwoWireTurnMovie.moving_foot_reduction,
    fun X t ht => TwoWireTurnMovie.circuit_obstruction X t ht⟩

end SubdivisionAndRecut

/-- Unified marked-disk rational Hom exactness, meridional subdivision, reduced cyclic recut,
boundary-web generation, reflected-meridian geometry, and two-wire turn-movie package
(X l.1748–1764, 4406–4418, 4685–4702, 5026–5044; F l.262–266, 817–825, 1196–1212, 1272–1283). -/
structure MarkedDiskRecutPackage {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)]
    [Algebra k R] (P : Pigments R) (C : DGCat k) (one : C.Obj) (D : DefectRealization C one)
    (n : ℕ) (A B : Type) [Fintype B] [DecidableEq B] where
  /-- Rational Hom defect projection on `D`. -/
  projection : DefectProjection D
  /-- Longitudinal meridional subdivision with `n` interior marks. -/
  subdivision : MeridionalCut.Subdivision n
  /-- First reduced seamed foam object for cyclic recut. -/
  leftObj : FoamCat₀ P k (A ⊕ B)
  /-- Complementary reduced seamed foam object for cyclic recut. -/
  rightObj : FoamCat₀ P k (B ⊕ A)
  /-- Presented signed disk diagram on boundary `B`. -/
  diagram : Diagram P k B

namespace MarkedDiskRecutPackage

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {P : Pigments R} {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
  {n : ℕ} {A B : Type} [Fintype B] [DecidableEq B]
  (M : MarkedDiskRecutPackage P C one D n A B)

/-- Exactness of the marked-disk Hom comparison at the unit label (X l.5026–5033). -/
theorem unit_exact {X : D.coordinates.Compact}
    {E : DerivedCategory D.coordinates.Rep} {j : D.defect ⟶ E}
    {boundary : E ⟶ D.coordinates.unit⟦(1 : ℤ)⟧}
    (hT : Triangle.mk D.defectUnit j boundary ∈ distTriang _)
    (f : D.L.obj X ⟶ D.L.obj ⟨D.coordinates.unit, D.unit_compact⟩) :
    M.projection.compare.hom.app (Opposite.op X, ⟨D.coordinates.unit, D.unit_compact⟩) f ≫
        (M.projection.tensorUnitIso.hom ≫ j) = 0 ↔
      ∃ a : X ⟶ ⟨D.coordinates.unit, D.unit_compact⟩, D.L.map a = f :=
  markedHom_exact_trivial M.projection hT f

/-- Opposite-side cyclic recut isomorphism is involutive on `(M.leftObj, M.rightObj)`
(X l.1757–1760). -/
theorem recut_involutive :
    (CyclicRecut.reducedRotate M.leftObj M.rightObj).hom ≫
      (CyclicRecut.reducedRotate M.rightObj M.leftObj).hom =
      𝟙 (CyclicRecut.reducedPlacement M.leftObj M.rightObj) :=
  reducedRotate_involutive M.leftObj M.rightObj

/-- The presented disk diagram `M.diagram` is finitely generated by boundary-permutation webs
(X l.1748–1764, F l.1211–1212). -/
theorem diagram_generated :
    Cx.FiniteWebCones FoamCat.BoundaryWeb M.diagram.complex ∧
      Cx.FiniteWebCones (fun X => ∃ perm q, X = FoamCat.permutationWeb perm q) M.diagram.complex :=
  diagram_boundary_and_permutation_generation M.diagram

/-- Default canonical `MarkedDiskRecutPackage` using the uniform `n`-cut subdivision
`Subdivision.uniform n` (F l.263–266). -/
def ofUniform (projection : DefectProjection D)
    (leftObj : FoamCat₀ P k (A ⊕ B)) (rightObj : FoamCat₀ P k (B ⊕ A))
    (diagram : Diagram P k B) : MarkedDiskRecutPackage P C one D n A B where
  projection := projection
  subdivision := MeridionalCut.Subdivision.uniform n
  leftObj := leftObj
  rightObj := rightObj
  diagram := diagram

end MarkedDiskRecutPackage

end MarkedDiskRecutSection

/-! ## Section 4: Conditional C9 reduction theorem -/

section C9ReductionSection

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Pigments R} (hT : Transcendental k pig.teeVal)

/-- Conditional C9 excision inputs packaging an `AnnularComparisonPlacement` with all-arity
matching generators and a rounded-dot trace detector, ready to discharge
`AnnularComparisonPlacement.exists_comparison` (Paper X §4 & §7, targeting
`AnnularClosure.lean:39`). -/
structure C9ExcisionBridgeData.{u, v} (k R : Type) [Field k] [CommRing R] [Invertible (2 : R)]
    [Algebra k R] {pig : Pigments R} (hT : Transcendental k pig.teeVal) where
  /-- Underlying geometric annular comparison placement. -/
  placement : AnnularComparisonPlacement.{u, v} k
  /-- Vanishing of Hom from realized degree-two rotation-character lifts to the annular unit. -/
  characterVanish : placement.CharacterLiftsVanish 2
  /-- Rounded-dot and all-arity matching-generator realization on `placement`. -/
  generators : RoundedDotGeneratorBundle hT placement

/-- Build `C9ExcisionBridgeData` from `GradedRealizationCompat` (intertwining cohomological shift
and weight-`1` rotation twist with bigraded annular shifts) (X l.4325–4353, 4923–4929). -/
def C9ExcisionBridgeData.ofGradedRealization
    (p : AnnularComparisonPlacement.{u, v} k)
    (G : Annular.GradedRealizationCompat p.defect)
    (gen : RoundedDotGeneratorBundle hT p) :
    C9ExcisionBridgeData.{u, v} k R hT where
  placement := p
  characterVanish := p.characterLiftsVanish_of_gradedRealization G (by decide)
  generators := gen

/-- Build `C9ExcisionBridgeData` from a dg realization functor `F : C₀ → p.base.Ann` whose
derived induction realizes the degree-two rotation-character lifts (X l.4330–4343, 4923–4929). -/
def C9ExcisionBridgeData.ofDGAdjunction
    (p : AnnularComparisonPlacement.{u, v} k) {C₀ : DGCat k}
    (F : DGCat.DGFunctor C₀ p.base.Ann) {u₀ : C₀.Obj} (hu : F.obj u₀ = p.base.core [])
    (factor : ∀ q : ℤ, Nonempty (p.defect.L.obj (p.defect.coordinates.vacuumLift 2 q) ≅
      F.derivedInduceRight.obj
        (C₀.bidegShiftedRepresentable u₀ (-(2 - 2 * q)) (-(2 * q)))))
    (gen : RoundedDotGeneratorBundle hT p) :
    C9ExcisionBridgeData.{u, v} k R hT where
  placement := p
  characterVanish := p.characterLiftsVanish_of_dgAdjunction F hu (by decide) factor
  generators := gen

/-- Build `C9ExcisionBridgeData` from Karoubi-projected radial foam comparison maps on the
realized degree-two rotation-character lifts, avoiding the unprojected obstruction
`AnnularComparisonPlacement.no_oneArc_end_embedding` (X l.4685–4695, 4923–4929). -/
def C9ExcisionBridgeData.ofProjectedRadial
    (p : AnnularComparisonPlacement.{u, v} k)
    (comp : ∀ q, Nonempty (AnnularProjectedRadialComparison p 2 q))
    (gen : RoundedDotGeneratorBundle hT p) :
    C9ExcisionBridgeData.{u, v} k R hT where
  placement := p
  characterVanish := p.characterLiftsVanish_of_projectedRadialComparison (by decide) comp
  generators := gen

/-- Construct the concrete `AnnularTheory k` associated to a `C9ExcisionBridgeData` package
(X l.3883–3896, 4923–4929). -/
def C9ExcisionBridgeData.annularTheory [CharZero k]
    (B : C9ExcisionBridgeData.{u, v} k R hT) : AnnularTheory k where
  toAnnularCoreGeometry := B.placement.base
  heart := (PlacedHeartData.ordinaryHeart (B := B.placement.base) B.placement.heartPlacement).heart
  heartLabels :=
    (PlacedHeartData.ordinaryHeart (B := B.placement.base) B.placement.heartPlacement).labels
  reconstruction := B.placement.reconstruction
  radialWire := Annular.radialWireOfScalar B.placement.reconstruction 1
  realization := B.placement.defect
  projection := B.placement.projection
  radialBoundary := B.placement.boundary
  thm_7_1_invariants :=
    B.placement.boundary.invariants_of_vacuum_two
      (VacuumLiftTests.ofCharacters B.placement.defect 2
        (B.placement.defect.generate_of_rotationCycles 2
          (B.placement.defect.hasRotationCycles 2))
        B.characterVanish).vanishes

/-- The calibrated `AnnularComparison` assembled on `B.annularTheory` directly from
`B.placement.excision` (X l.1752–1765, 3883–3896). -/
def C9ExcisionBridgeData.annularComparison [CharZero k]
    (B : C9ExcisionBridgeData.{u, v} k R hT) :
    AnnularComparison B.placement.disk.gl2 B.annularTheory :=
  SignedPowerExcision.comparisonOn B.annularTheory B.placement.excision

/-- The `MeridionalNormalizationPackage` automatically produced on `B.annularTheory` with its
calibrated `MarkedExcision` comparison (X l.1752–1765). -/
def C9ExcisionBridgeData.normalizationPackage [CharZero k]
    (B : C9ExcisionBridgeData.{u, v} k R hT) :
    MeridionalNormalizationPackage k :=
  MeridionalNormalizationPackage.ofMarkedExcision (A := B.annularTheory) B.placement.excision

/-- Conditional C9 reduction theorem: given `B : C9ExcisionBridgeData k R hT` over a
characteristic-zero field, simultaneously establishes:
1. C9 existence `∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison
   G.gl2 A)` via `AnnularComparisonPlacement.exists_comparison` (targeting
   `AnnularClosure.lean:39`);
2. unique one-core normalization scalar `1`, opposite-core distinction `core [true] ≠ core [false]`,
   and no factorization through the reduced planar disk;
3. the empty-annulus scalar quasi-isomorphism and all-arity generator-driven degree-two
   multiplicity bounds;
4. the arity-`1` rounded-dot degree-two bound and diagonal quasi-isomorphism on `T.disk 1`
(Paper X §4 & §7 l.1742–1816, 3863–4012, 4342–4929). -/
theorem C9ExcisionBridgeData.exists_c9_comparison [CharZero k]
    (B : C9ExcisionBridgeData.{u, v} k R hT) :
    (∃ (G : DerivedGluingTheory k) (A : AnnularTheory k),
        Nonempty (AnnularComparison G.gl2 A)) ∧
      B.normalizationPackage.scalar = 1 ∧
      B.annularTheory.core [true] ≠ B.annularTheory.core [false] ∧
      (∀ readDisk : FoamCat₀ pig k Empty → B.annularTheory.Ann.Obj,
        ¬ ∀ W : List Bool, B.annularTheory.core W =
          readDisk ((FoamCat₀.reduce pig k Empty).obj ((Annular.core W).diskShadow (P := pig)))) ∧
      (Gl2.Annular.emptyScalarMap
        (B.placement.base.Ann.Hom (B.placement.base.core []) (B.placement.base.core []))
        (B.placement.base.Ann.id _) (B.placement.base.Ann.id_deg _)
        (B.placement.base.Ann.id_closed _)).QuasiIso ∧
      (∀ e : ℕ,
        Module.Finite k ((B.placement.base.Ann.Hom
          (B.placement.base.core (B.generators.realization.feet e))
          (B.placement.base.core [])).Hdeg 0 2) ∧
        Module.finrank k ((B.placement.base.Ann.Hom
          (B.placement.base.core (B.generators.realization.feet e))
          (B.placement.base.core [])).Hdeg 0 2) ≤ TauCeti.halfCount (2 * e) 2) ∧
      (∀ a : Matching 1,
        ((MatchingGenerators.ofOneArcDot (hT := hT) B.placement.disk.gl2 B.generators.dot
          B.generators.dotDeg B.generators.dotClosed B.generators.dotSq).toDGFunctor.map a
          a).QuasiIso) :=
  ⟨B.placement.exists_comparison B.characterVanish,
    MeridionalNormalizationPackage.ofMarkedExcision_scalar_eq_one
      (A := B.annularTheory) B.placement.excision,
    B.normalizationPackage.oppositeCores_ne,
    fun readDisk => B.normalizationPackage.no_core_factorization_through_disk pig readDisk,
    B.placement.excision.emptyIdentity,
    fun e => B.generators.realization.degreeTwo_bound e,
    fun a => B.generators.oneArc_diagonal_quasiIso a⟩

/-- Conditional C9 existence and all-degree `VacuumSectionComparison` given
`GradedRealizationCompat` and `RoundedDotGeneratorBundle` (X l.4325–4353, 4923–4929). -/
theorem exists_c9_and_vacuumSections_of_gradedRealization [CharZero k]
    (p : AnnularComparisonPlacement.{u, v} k)
    (G : Annular.GradedRealizationCompat p.defect)
    (gen : RoundedDotGeneratorBundle hT p) :
    (∃ (G₀ : DerivedGluingTheory k) (A : AnnularTheory k),
        Nonempty (AnnularComparison G₀.gl2 A)) ∧
      Nonempty (Annular.VacuumSectionComparison p.defect) ∧
      (∀ e : ℕ,
        Module.Finite k ((p.base.Ann.Hom
          (p.base.core (gen.realization.feet e)) (p.base.core [])).Hdeg 0 2) ∧
        Module.finrank k ((p.base.Ann.Hom
          (p.base.core (gen.realization.feet e)) (p.base.core [])).Hdeg 0 2) ≤
            TauCeti.halfCount (2 * e) 2) :=
  ⟨(C9ExcisionBridgeData.ofGradedRealization hT p G gen).exists_c9_comparison.1,
    ⟨p.vacuumSectionComparisonOfGradedRealization G⟩,
    fun e => gen.realization.degreeTwo_bound e⟩

end C9ReductionSection

end ExoticS4.MatchingGeneratorsExcisionBridge
