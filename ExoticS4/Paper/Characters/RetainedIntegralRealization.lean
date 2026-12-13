module

public import ExoticS4.Paper.DetectionComparison
public import ExoticS4.Paper.Characters.PeripheralSpecialization
public import ExoticS4.Paper.Characters.PresentedSatelliteDensity
public import ExoticS4.Paper.Characters.SatelliteRealization
public import ExoticS4.Lib.Algebra.IntegralMeridian
public import TauCeti.GroupTheory.Coprod.Finiteness
public import TauCeti.GroupTheory.PresentedGroup
import all ExoticS4.Paper.Characters.PeripheralSpecialization
import all ExoticS4.Paper.Characters.SatelliteRealization

/-! # One coefficient domain for the retained bar representations
(X l.1195–1207, 1397–1405, 1624–1629). -/

@[expose] public section

open Matrix
namespace ExoticS4.Characters

open KnotBar.Satellite
open private lift_matrix from ExoticS4.Paper.Characters.PeripheralSpecialization

local notation "SL" R => SpecialLinearGroup (Fin 2) R
local notation "SLmap" => SpecialLinearGroup.map (n := Fin 2)

variable {K : Type} [Field K]

private theorem descend_generators {B : BarGroups} (A : Subalgebra ℤ K)
    (ρ : ∀ i, B.H i →* SL K) (G : ∀ i, Set (B.H i)) (hG : ∀ i, Subgroup.closure (G i) = ⊤)
    (h : ∀ i g, g ∈ G i → ∀ a b, (ρ i g).val a b ∈ A) :
    ∃ R : ∀ i, B.H i →* SL A, ∀ i, (SLmap A.val.toRingHom).comp (R i) = ρ i := by
  let inc := SLmap A.val.toRingHom
  have hinj : Function.Injective inc := fun g h eq => Subtype.ext <| Matrix.ext fun a b =>
    Subtype.ext (congrArg (fun M : SL K => M.val a b) eq)
  have full (i) : ⊤ ≤ inc.range.comap (ρ i) :=
    (hG i) ▸ (Subgroup.closure_le _).mpr (fun g hg => lift_matrix A (ρ i g) (h i g hg))
  let R (i) := (MonoidHom.ofInjective hinj).symm.toMonoidHom.comp
    ((ρ i).codRestrict inc.range fun g => full i (Subgroup.mem_top g))
  exact ⟨R, fun i => MonoidHom.ext fun g => MonoidHom.apply_ofInjective_symm hinj _⟩

/-- At a prescribed place, integrality of the matrices on a set of group
generators is sufficient and necessary for descent of the *given* pin. The
same ring and the same matrices then compute all seven retained constituent
restrictions (X l.1195–1207, 1397–1405). -/
theorem retained_pin_integral_iff [CharZero K] {p q : ℕ} {S : KnotBarSphere p q}
    (pin : MatchedPinData K S.bars) (A : Subalgebra ℤ K)
    (G : ∀ i, Set (S.bars.H i)) (hG : ∀ i, Subgroup.closure (G i) = ⊤) :
    (∃ R : ∀ i, S.bars.H i →* SL A,
      ∀ i, (SLmap A.val.toRingHom).comp (R i) = pin.ρ i) ↔
      ∀ i g, g ∈ G i → ∀ a b, (pin.ρ i g).val a b ∈ A := by
  constructor
  · rintro ⟨R, hR⟩ i g _ a b
    rw [← hR i]
    exact ((R i g).val a b).property
  · exact descend_generators A pin.ρ G hG

/-- Adjoin the entries of generators of all three images simultaneously.
Every whole-bar representation then descends uniquely to its matrices in that
one finitely generated subalgebra, including every mixed word (X l.1397–1405). -/
theorem exists_common_bar_coefficient_domain {B : BarGroups}
    (fg : ∀ i, Group.FG (B.H i)) (ρ : ∀ i, B.H i →* SL K) :
    ∃ (A : Subalgebra ℤ K), Algebra.FiniteType ℤ A ∧
      ∃ R : ∀ i, B.H i →* SL A, ∀ i, (SLmap A.val.toRingHom).comp (R i) = ρ i := by
  classical
  choose gens hgen hfin using fun i => Group.fg_iff.mp (fg i)
  let entries (i : Fin 3) := ⋃ g ∈ gens i, Set.range (fun q : Fin 2 × Fin 2 => (ρ i g).val q.1 q.2)
  let A := Algebra.adjoin ℤ (⋃ i, entries i)
  refine ⟨A, Algebra.FiniteType.adjoin_of_finite (Set.finite_iUnion fun i =>
    (hfin i).biUnion fun _ _ => Set.finite_range _), descend_generators A ρ gens hgen ?_⟩
  exact fun i g hg a b => Algebra.subset_adjoin
    (Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem g
      (Set.mem_iUnion_of_mem hg ⟨(a, b), rfl⟩)))

/-- The finite-generation input holds on the groups of the retained sphere
as soon as its marked satellite presentation has been identified (X l.857–888,
956–961, 1195–1207). -/
theorem retained_bar_fg {p q : ℕ} {S : KnotBarSphere p q} (M : SphereGroupMarking S) (i : Fin 3) :
    Group.FG (S.bars.H i) := by
  let B := satelliteBarGroups p q M.odd₁ M.odd₂
  have : Group.FG (B.H i) := by
    fin_cases i
    · change Group.FG (SatelliteBarGroup p)
      infer_instance
    · change Group.FG (SatelliteBarGroup q)
      infer_instance
    · exact inferInstanceAs (Group.FG (FreeGroup (Fin 2)))
  exact Group.fg_of_surjective (f := (M.bars.group i).toMonoidHom) (M.bars.group i).surjective

section Integral

variable {O : Type} [CommRing O]

/-- Integral input for a single knot side and the first matrix of its free pair.
The meridian relation determines the second matrix over the same ring
(X l.857–888, 1195–1198, 1397–1405). -/
structure SatelliteMatrices (p : ℕ) (O : Type) [CommRing O] where
  /-- The representation on the full satellite knot group. -/
  knot : SatelliteKnotGroup p →* SL O
  /-- The matrix assigned to the first marked free meridian. -/
  first : SL O

namespace SatelliteMatrices

variable {p : ℕ} (D : SatelliteMatrices p O)

/-- Attach the free pair over the chosen ring, including a valuation ring.
The second matrix is forced by the positive meridian relation (X l.867). -/
noncomputable def wholeBar : SatelliteBarGroup p →* SL O := by
  let second := D.first⁻¹ * D.knot (satelliteMeridian p)
  let pair := FreeGroup.lift ![D.first, second]
  let f := Monoid.Coprod.lift pair D.knot
  apply QuotientGroup.lift _ f
  apply Subgroup.normalClosure_le_normal
  apply Set.singleton_subset_iff.mpr
  change f (Monoid.Coprod.inl (FreeGroup.of 0 * FreeGroup.of 1) *
    (Monoid.Coprod.inr (satelliteMeridian p))⁻¹) = 1
  simp [f, pair, second]

@[simp] theorem wholeBar_knot (x : SatelliteKnotGroup p) :
    D.wholeBar (satelliteKnotIncl p x) = D.knot x := by
  simp [wholeBar, satelliteKnotIncl]

@[simp] theorem wholeBar_first : D.wholeBar (satelliteSelfA p) = D.first := by
  simp [wholeBar, satelliteSelfA]

@[simp] theorem wholeBar_second : D.wholeBar (satelliteSelfB p) =
    D.first⁻¹ * D.knot (satelliteMeridian p) := by simp [wholeBar, satelliteSelfB]

open SatelliteRealization
open private eq_changeBasis_of_intertwines from ExoticS4.Paper.Characters.SatelliteRealization

/-- Attach a prescribed integral free pair by its ordinary product trace at
a good place. The conjugating matrix is invertible over the selected local
ring, so the same conjugation works in the fraction and residue fields
(X l.1195–1198, 1397–1405). -/
theorem exists_of_matched_pair [IsLocalRing O] (σ : SatelliteKnotGroup p →* SL O)
    (τ : FreeGroup (Fin 2) →* SL O)
    (hm : SL2.tr (σ (satelliteMeridian p)) = SL2.tr (τ (FreeGroup.of 0 * FreeGroup.of 1)))
    (hreg : IsUnit (SL2.tr (σ (satelliteMeridian p)) ^ 2 - 4)) :
    ∃ (D : SatelliteMatrices p O) (C : (Matrix (Fin 2) (Fin 2) O)ˣ), D.knot = σ ∧
      D.wholeBar.comp (satelliteFreeIncl p) = (changeBasis C).comp τ := by
  obtain ⟨C, hC⟩ := PeripheralTrace.exists_integral_meridian_intertwiner
    (σ (satelliteMeridian p)) (τ (FreeGroup.of 0 * FreeGroup.of 1)) hm hreg
  let τ' := (changeBasis C).comp τ
  have he : σ (satelliteMeridian p) = τ' (FreeGroup.of 0) * τ' (FreeGroup.of 1) :=
    (eq_changeBasis_of_intertwines _ _ _ hC).trans (map_mul τ' _ _)
  let D : SatelliteMatrices p O := ⟨σ, τ' (FreeGroup.of 0)⟩
  refine ⟨D, C, rfl, ?_⟩
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · exact D.wholeBar_first
  · change D.wholeBar (satelliteSelfB p) = τ' (FreeGroup.of 1)
    rw [D.wholeBar_second]
    change (τ' (FreeGroup.of 0))⁻¹ * σ (satelliteMeridian p) = _
    rw [he, inv_mul_cancel_left]

/-- Starting from the three integral vertex representations, match both
peripheral gluings in the chosen local ring. The link is kept pointwise. The
companion and free pair each undergo one integral change of basis valid on
all words and in both fibers (X l.956–961, 1195–1207, 1394–1403). -/
theorem exists_of_vertex_matrices [IsLocalRing O] (L : LinkGroup →* SL O)
    (V : TorusKnotGroup p →* SL O) (τ : FreeGroup (Fin 2) →* SL O)
    (hm : SL2.tr (L LinkGroup.lJ) = SL2.tr (V (companionMeridian p)))
    (hl : SL2.tr (L LinkGroup.mJ) = SL2.tr (V (companionLongitude p)))
    (hp : SL2.tr (L (LinkGroup.lJ * LinkGroup.mJ)) =
      SL2.tr (V (companionMeridian p * companionLongitude p)))
    (hr : IsUnit (SL2.tr (L LinkGroup.lJ) ^ 2 - 4))
    (hmD : SL2.tr (L LinkGroup.mD) = SL2.tr (τ (FreeGroup.of 0 * FreeGroup.of 1)))
    (hrD : IsUnit (SL2.tr (L LinkGroup.mD) ^ 2 - 4)) :
    ∃ (D : SatelliteMatrices p O) (C T : (Matrix (Fin 2) (Fin 2) O)ˣ),
      D.knot.comp (satelliteLinkHom p) = L ∧
      D.knot.comp (satelliteCompanionHom p) = (changeBasis C).comp V ∧
      D.wholeBar.comp (satelliteFreeIncl p) = (changeBasis T).comp τ := by
  obtain ⟨σ, C, hL, hV⟩ := exists_integral_satellite_rep LinkGroup.mJ LinkGroup.lJ
    (companionMeridian p) (companionLongitude p) LinkGroup.commute_mJ_lJ
    (commute_companionMeridian_longitude p).symm L V hm hl hp hr
  have hμ : σ (satelliteMeridian p) = L LinkGroup.mD := hL _
  obtain ⟨D, T, hσ, hτ⟩ := exists_of_matched_pair σ τ (hμ.symm ▸ hmD) (hμ.symm ▸ hrD)
  exact ⟨D, C, T, hσ ▸ MonoidHom.ext hL, hσ ▸ MonoidHom.ext hV, hτ⟩

end SatelliteMatrices

variable {p q : ℕ} {S : KnotBarSphere p q} (M : SphereGroupMarking S)
  (D : SatelliteMatrices p O) (E : SatelliteMatrices q O) (T : FreeGroup (Fin 2) →* SL O)

/-- Integral matrices on the concrete satellite and free presentations. -/
noncomputable def presentationMatrices : ∀ i, (satelliteBarGroups p q M.odd₁ M.odd₂).H i →* SL O
  | ⟨0, _⟩ => D.wholeBar
  | ⟨1, _⟩ => E.wholeBar
  | ⟨_ + 2, _⟩ => T

/-- A single ring-valued matrix realization on the three retained groups
(X l.1195–1207, 1397–1405, 1624–1629). -/
noncomputable def retainedMatrices (i : Fin 3) : S.bars.H i →* SL O :=
  (presentationMatrices M D E T i).comp (M.bars.group i).symm.toMonoidHom

/-- Specialization and restriction commute on every marked constituent word.
Both field fibers therefore use the same chosen integral matrices (X l.1200–1207). -/
theorem retainedMatrices_piece {L : Type} [CommRing L] (φ : O →+* L) (i j : Fin 3)
    (g : (satelliteBarGroups p q M.odd₁ M.odd₂).piece i j) :
    SLmap φ (retainedMatrices M D E T i (S.bars.incl i j (M.bars.piece i j g))) =
      SLmap φ (presentationMatrices M D E T i
        ((satelliteBarGroups p q M.odd₁ M.odd₂).incl i j g)) := by
  rw [← M.bars.incl_eq]
  simp [retainedMatrices]

/-- The four link and companion density witnesses at any specialization
are restrictions of the single retained realization, with the marked source
groups, for every polynomial test (X l.1199–1207). -/
theorem retainedMatrices_satellite_density {L : Type} [Field L] (φ : O →+* L)
    (hL : ConstituentDense ((SLmap φ).comp (D.knot.comp (satelliteLinkHom p))))
    (hT : ConstituentDense ((SLmap φ).comp (D.knot.comp (satelliteCompanionHom p))))
    (hL' : ConstituentDense ((SLmap φ).comp (E.knot.comp (satelliteLinkHom q))))
    (hT' : ConstituentDense ((SLmap φ).comp (E.knot.comp (satelliteCompanionHom q)))) :
    ∀ i : Fin 2, ∀ j : Fin 2, ConstituentDense
      ((SLmap φ).comp ((retainedMatrices M D E T i.castSucc).comp (S.bars.incl i.castSucc j.succ))) := by
  intro i j P hp
  have test (g : (satelliteBarGroups p q M.odd₁ M.odd₂).piece i.castSucc j.succ) :=
    hp (M.bars.piece i.castSucc j.succ g)
  simp only [MonoidHom.comp_apply, retainedMatrices_piece] at test
  fin_cases i <;> fin_cases j
  · apply hL P
    intro g
    have hg := test g
    change MvPolynomial.eval (fun ij => (SLmap φ (D.wholeBar (satelliteKnotIncl p
      (satelliteLinkHom p g)))).val ij.1 ij.2) P = 0 at hg
    rwa [SatelliteMatrices.wholeBar_knot] at hg
  · apply hT P
    intro g
    have hg := test g
    change MvPolynomial.eval (fun ij => (SLmap φ (D.wholeBar (satelliteKnotIncl p
      (satelliteCompanionHom p g)))).val ij.1 ij.2) P = 0 at hg
    rwa [SatelliteMatrices.wholeBar_knot] at hg
  · apply hL' P
    intro g
    have hg := test g
    change MvPolynomial.eval (fun ij => (SLmap φ (E.wholeBar (satelliteKnotIncl q
      (satelliteLinkHom q g)))).val ij.1 ij.2) P = 0 at hg
    rwa [SatelliteMatrices.wholeBar_knot] at hg
  · apply hT' P
    intro g
    have hg := test g
    change MvPolynomial.eval (fun ij => (SLmap φ (E.wholeBar (satelliteKnotIncl q
      (satelliteCompanionHom q g)))).val ij.1 ij.2) P = 0 at hg
    rwa [SatelliteMatrices.wholeBar_knot] at hg

section FiberTests

open SL2
variable {F L : Type} [Field F] [Field L] [IsAlgClosed L] [Algebra F L]

/-- Check the link generators and companion meridian/axis directly in one
specialization of the integral knot matrices (X l.1199–1207). -/
structure SatelliteMatrices.FiberTests {n : ℕ} (D : SatelliteMatrices n O)
    (φ : O →+* L) (F : Type) [Field F] [Algebra F L] (z : L) : Prop where
  /-- Squared trace of the first marked link generator. -/
  link_trans : Transcendental F (tr (SLmap φ (D.knot (satelliteLinkHom n LinkGroup.u))) ^ 2)
  /-- Trace of the second link generator. -/
  link_nonzero : tr (SLmap φ (D.knot (satelliteLinkHom n LinkGroup.v))) ≠ 0
  /-- The generator commutator detects link irreducibility. -/
  link_comm : let ρ := (SLmap φ).comp (D.knot.comp (satelliteLinkHom n))
    tr (ρ LinkGroup.u * ρ LinkGroup.v * (ρ LinkGroup.u)⁻¹ * (ρ LinkGroup.v)⁻¹) ≠ 2
  /-- Squared trace on the actual companion meridian. -/
  companion_trans : Transcendental F (tr (SLmap φ (D.knot
    (satelliteCompanionHom n (companionMeridian n)))) ^ 2)
  /-- The cyclotomic axis trace. -/
  companion_axis : tr (SLmap φ (D.knot (satelliteCompanionHom n (PresentedGroup.of 1)))) =
    z + z⁻¹
  /-- The axis and half turn have no common eigenline. -/
  companion_irr : let ρ := (SLmap φ).comp (D.knot.comp (satelliteCompanionHom n))
    ¬ IsReduciblePair (ρ (PresentedGroup.of 1)).val (ρ (PresentedGroup.of 0)).val

private theorem SatelliteMatrices.FiberTests.dense {n : ℕ} {D : SatelliteMatrices n O}
    {φ : O →+* L} {z : L} (h : D.FiberTests φ F z) (hn : Odd n)
    (hz : z ^ n = -1) (h2 : (2 : L) ≠ 0) :
    ConstituentDense ((SLmap φ).comp (D.knot.comp (satelliteLinkHom n))) ∧
      ConstituentDense ((SLmap φ).comp (D.knot.comp (satelliteCompanionHom n))) := by
  exact ⟨ConstituentDense.of_pair _ LinkGroup.u LinkGroup.v
    (not_isReduciblePair_of_trace_commutator h.link_comm) h.link_trans h.link_nonzero,
    companion_constituentDense hn hz h2 _ h.companion_trans h.companion_axis h.companion_irr⟩

/-- Concrete matrix tests in the selected fiber imply density on all four
retained satellite constituents. Apply to the fraction and residue maps of
the same ring to get both characteristics (X l.1195–1207, 1397–1405). -/
theorem retainedMatrices_dense_of_tests (φ : O →+* L) {z w : L}
    (hz : z ^ p = -1) (hw : w ^ q = -1) (h2 : (2 : L) ≠ 0)
    (hD : D.FiberTests φ F z) (hE : E.FiberTests φ F w) :
    ∀ i : Fin 2, ∀ j : Fin 2, ConstituentDense
      ((SLmap φ).comp ((retainedMatrices M D E T i.castSucc).comp (S.bars.incl i.castSucc j.succ))) := by
  obtain ⟨hL, hT⟩ := hD.dense M.odd₁ hz h2
  obtain ⟨hL', hT'⟩ := hE.dense M.odd₂ hw h2
  exact retainedMatrices_satellite_density M D E T φ hL hT hL' hT'

end FiberTests

end Integral

end ExoticS4.Characters
