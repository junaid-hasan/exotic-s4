module

public import Mathlib.GroupTheory.PresentedGroup
public import ExoticS4.Topology.Pi1.Triviality

/-!
# The presentation (2.4)–(2.5) and the parity argument

`BundleGroup` is the group presented by the relations (2.4)–(2.5) of the paper; `BundleRel`
is exactly the condition for a homomorphism out of it. We also certify the parity argument of
Lemma 2.1: a word with even `x`-coefficient in `H₁(O)` maps into `L`.
See `ExoticS4.Topology.Pi1` for the summary of what is certified and what is assumed.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace ExoticS4.Pi1

/-- Generators `p, q, y, b = x₄, x₅` of the bundle group. -/
inductive OGen
  | p | q | y | b | x₅
  deriving DecidableEq

open FreeGroup

/-- The relators (2.4)–(2.5), with `x₇ = x₅ (q y)` eliminated. -/
def OGen.rels : Set (FreeGroup OGen) :=
  {(of .b)⁻¹ * of .q * of .b * (of .p)⁻¹,
   (of .b)⁻¹ * of .p * of .b * (of .p * of .q * (of .p)⁻¹)⁻¹,
   of .b * of .y * (of .y * of .b)⁻¹,
   of .x₅ * (of .q * of .y) * ((of .q ^ 2)⁻¹)⁻¹,
   of .x₅ * (of .q * of .y) * of .y * (of .y * (of .x₅ * (of .q * of .y)))⁻¹,
   of .x₅ * of .p * (of .p * of .x₅)⁻¹}

/-- The group presented by (2.4)–(2.5). -/
abbrev BundleGroup : Type := PresentedGroup OGen.rels

variable {G : Type*} [Group G]

/-- The assignment of generators determined by five elements of a group. -/
def OGen.assign (p q y b x₅ : G) : OGen → G
  | .p => p | .q => q | .y => y | .b => b | .x₅ => x₅

/-- `BundleRel` says exactly that the relators (2.4)–(2.5) hold. -/
theorem bundleRel_iff (p q y b x₅ : G) :
    BundleRel p q y b x₅ ↔
      ∀ r ∈ OGen.rels, FreeGroup.lift (OGen.assign p q y b x₅) r = 1 := by
  simp only [OGen.rels, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    _root_.map_mul, _root_.map_inv, map_pow, FreeGroup.lift_apply_of, mul_inv_eq_one,
    OGen.assign]
  exact ⟨fun h => ⟨h.braid_q, h.braid_p, h.comm_b_y, h.corner, h.fiber_in, h.fiber_out⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- The homomorphism from the presented group determined by a solution of the relations. -/
def BundleRel.lift {p q y b x₅ : G} (h : BundleRel p q y b x₅) : BundleGroup →* G :=
  PresentedGroup.toGroup ((bundleRel_iff p q y b x₅).1 h)

/-- The generators of the presented group satisfy the relations. -/
theorem bundleGroup_rel :
    BundleRel (PresentedGroup.of .p : BundleGroup) (PresentedGroup.of .q)
      (PresentedGroup.of .y) (PresentedGroup.of .b) (PresentedGroup.of .x₅) := by
  rw [bundleRel_iff]
  intro r hr
  have : FreeGroup.lift (OGen.assign (PresentedGroup.of .p : BundleGroup) (PresentedGroup.of .q)
      (PresentedGroup.of .y) (PresentedGroup.of .b) (PresentedGroup.of .x₅))
      = PresentedGroup.mk OGen.rels := by
    ext g; cases g <;> rfl
  rw [this]
  exact PresentedGroup.one_of_mem hr

/-- The parity of the `x`-coefficient in `H₁(O; ℤ) = ℤ⟨x, y, b⟩`, as a sign: `p, q ↦ x`,
and `x₅ ↦ -3x - y`. -/
def xParity : FreeGroup OGen →* ℤˣ :=
  FreeGroup.lift (OGen.assign (-1) (-1) 1 1 (-1))

/-- The generators of seam 4 (its fiber `x₄` and leg sections `x₁, x₂, x₆`) have even
`x`-coefficient in Table 1. -/
theorem seam4_even : ∀ i ∈ ({4, 1, 2, 6} : Finset (Fin 12)), Even (table1 i).1 := by
  decide

/-- **"An even word belongs to `L`."** Once `p² = q²`, any word in the generators whose
`x`-coefficient is even maps into `L = ⟨q p⁻¹, b, y, p²⟩`. -/
theorem BundleRel.even_mem_subL {p q y b x₅ : G} (h : BundleRel p q y b x₅)
    (hsq : p ^ 2 = q ^ 2) (w : FreeGroup OGen) (hw : xParity w = 1) :
    FreeGroup.lift (OGen.assign p q y b x₅) w ∈ subL p q y b := by
  have hω : q * p⁻¹ ∈ subL p q y b := Subgroup.subset_closure (by simp)
  have hy : y ∈ subL p q y b := Subgroup.subset_closure (by simp)
  have hpp : p ^ 2 ∈ subL p q y b := Subgroup.subset_closure (by simp)
  have hb : b ∈ subL p q y b := Subgroup.subset_closure (by simp)
  have key := graded_mem (N := subL p q y b) (g := p) hpp (h.conj_p_subL hsq)
    (FreeGroup.lift (OGen.assign p q y b x₅)) xParity (S := Set.range FreeGroup.of) (by
      rintro _ ⟨g, rfl⟩
      cases g
      · right; simp [xParity, OGen.assign]
      · right; simpa [xParity, OGen.assign] using hω
      · left; simpa [xParity, OGen.assign] using hy
      · left; simpa [xParity, OGen.assign] using hb
      · right
        refine ⟨by simp [xParity, OGen.assign], ?_⟩
        simp only [FreeGroup.lift_apply_of, OGen.assign]
        have e : x₅ * p⁻¹ = y⁻¹ * ((q ^ 2)⁻¹ * (q ^ 2)⁻¹) * (q * p⁻¹) := by
          rw [h.x₅_eq]; grp
        rw [e, ← hsq]
        exact mul_mem (mul_mem (inv_mem hy) (mul_mem (inv_mem hpp) (inv_mem hpp))) hω)
    w (by rw [FreeGroup.closure_range_of]; trivial)
  rcases key with ⟨-, hL⟩ | ⟨e, -⟩
  · exact hL
  · rw [hw] at e; exact absurd e (by decide)

/-- If the image of a seam lies in `L` (for instance because its generators are even words),
any two of its transports by the same element commute. This is how the paper obtains that the
self-transport at seam 5 fixes `x₅` and `z`. -/
theorem BundleRel.commute_transport {p q y b x₅ : G} (h : BundleRel p q y b x₅)
    (hsq : p ^ 2 = q ^ 2) (hbp : Commute b (p ^ 2)) {u a c : G}
    (ha : a ∈ subL p q y b) (hc : c ∈ subL p q y b) :
    Commute (u * a * u⁻¹) (u * c * u⁻¹) :=
  commute_conj (h.comm_subL hsq hbp ha hc) u

end ExoticS4.Pi1
