/-
Chase–Harrison–Rosenberg Galois ring extensions, Galois coordinates, concrete examples,
and unconditional trace surjectivity over arbitrary commutative rings.
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Tactic.Ring

/-!
# Chase–Harrison–Rosenberg Galois Ring Extensions

Foundational definitions for Chase–Harrison–Rosenberg (CHR) Galois descent for a finite group `G`
acting by `R`-algebra automorphisms on a commutative `R`-algebra `S` over an arbitrary commutative
ring `R` (supporting Galois descent in Paper X, e.g. l.1487, l.1604, l.1887–1888):

1. **CHR Galois ring extensions (`IsGaloisRingExt G R S`)**: `galoisMap`, `galoisTensorEquiv`,
   CHR coordinates `GaloisCoords`, and the biconditional `isGaloisRingExt_iff_exists_coords`, plus
   concrete `TrivialTorsor` and `QuadExt` witnesses.
2. **Galois trace, projectivity, finiteness, and trace surjectivity**: `galoisTraceR`, explicit
   dual basis (`galois_finite`, `galois_projective`), unconditional `galois_trace_surjective`,
   and `galoisRetract`.
-/

@[expose] public noncomputable section

namespace ExoticS4.GaloisTorsorDescent

open scoped TensorProduct
open TensorProduct

/-! ### Section 1: Group action automorphisms and the CHR Galois map -/

section GaloisMap

variable (G R S : Type*) [Group G] [CommRing R] [CommRing S] [Algebra R S]
  [MulSemiringAction G S] [SMulCommClass G R S]

/-- `G` fixes the image of `algebraMap R S`. -/
theorem smul_algebraMap (g : G) (r : R) :
    g • algebraMap R S r = algebraMap R S r := by
  rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

/-- The `R`-algebra endomorphism of `S` given by the action of `g : G`. -/
def actionAlgHom (g : G) : S →ₐ[R] S where
  toFun s := g • s
  map_one' := smul_one g
  map_mul' s₁ s₂ := smul_mul' g s₁ s₂
  map_zero' := smul_zero g
  map_add' s₁ s₂ := smul_add g s₁ s₂
  commutes' r := smul_algebraMap G R S g r

@[simp]
theorem actionAlgHom_apply (g : G) (s : S) : actionAlgHom G R S g s = g • s :=
  rfl

/-- The `R`-algebra automorphism of `S` given by the action of `g : G`. -/
def actionAlgEquiv (g : G) : S ≃ₐ[R] S :=
  AlgEquiv.ofAlgHom (actionAlgHom G R S g) (actionAlgHom G R S g⁻¹)
    (by ext s; simp)
    (by ext s; simp)

@[simp]
theorem actionAlgEquiv_apply (g : G) (s : S) : actionAlgEquiv G R S g s = g • s :=
  rfl

@[simp]
theorem actionAlgEquiv_symm_apply (g : G) (s : S) :
    (actionAlgEquiv G R S g).symm s = g⁻¹ • s :=
  rfl

/-- The subalgebra of `G`-fixed elements of `S`. -/
def fixedSubalgebra : Subalgebra R S where
  carrier := { s : S | ∀ g : G, g • s = s }
  mul_mem' {a b} ha hb g := by rw [smul_mul', ha g, hb g]
  one_mem' g := smul_one g
  add_mem' {a b} ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero g
  algebraMap_mem' r g := smul_algebraMap G R S g r

@[simp]
theorem mem_fixedSubalgebra {s : S} :
    s ∈ fixedSubalgebra G R S ↔ ∀ g : G, g • s = s :=
  Iff.rfl

/-- The canonical Chase–Harrison–Rosenberg Galois map `S ⊗[R] S →ₐ[R] (G → S)`,
sending `s₁ ⊗ₜ s₂` to `fun g => s₁ * (g • s₂)`. -/
def galoisMap : S ⊗[R] S →ₐ[R] (G → S) :=
  Algebra.TensorProduct.lift
    (AlgHom.pi (fun _ : G => AlgHom.id R S))
    (AlgHom.pi (fun g : G => actionAlgHom G R S g))
    (fun _ _ => Commute.all _ _)

@[simp]
theorem galoisMap_tmul (s₁ s₂ : S) (g : G) :
    galoisMap G R S (s₁ ⊗ₜ[R] s₂) g = s₁ * (g • s₂) :=
  rfl

/-- A Chase–Harrison–Rosenberg (CHR) Galois extension of commutative rings:
`algebraMap R S` identifies `R` with the fixed subring `S^G`, and the canonical
Galois map `S ⊗[R] S →ₐ[R] (G → S)` is bijective. -/
class IsGaloisRingExt (G R S : Type*) [Group G] [Fintype G] [DecidableEq G]
    [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] : Prop where
  algebraMap_injective : Function.Injective (algebraMap R S)
  fixedPoints_eq_range : ∀ s : S, (∀ g : G, g • s = s) ↔ s ∈ Set.range (algebraMap R S)
  galoisMap_bijective : Function.Bijective (galoisMap G R S)

/-- Convenience constructor for `IsGaloisRingExt` requiring only the forward implication
`(∀ g, g • s = s) → s ∈ Set.range (algebraMap R S)`. -/
theorem IsGaloisRingExt.mk' [Fintype G] [DecidableEq G]
    (hinj : Function.Injective (algebraMap R S))
    (hfix : ∀ s : S, (∀ g : G, g • s = s) → s ∈ Set.range (algebraMap R S))
    (hbij : Function.Bijective (galoisMap G R S)) :
    IsGaloisRingExt G R S where
  algebraMap_injective := hinj
  fixedPoints_eq_range s :=
    ⟨hfix s, by rintro ⟨r, rfl⟩ g; exact smul_algebraMap G R S g r⟩
  galoisMap_bijective := hbij

/-- The CHR Galois `R`-algebra isomorphism `S ⊗[R] S ≃ₐ[R] (G → S)`. -/
def galoisTensorEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] :
    S ⊗[R] S ≃ₐ[R] (G → S) :=
  AlgEquiv.ofBijective (galoisMap G R S) IsGaloisRingExt.galoisMap_bijective

@[simp]
theorem galoisTensorEquiv_tmul [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    (s₁ s₂ : S) (g : G) :
    galoisTensorEquiv G R S (s₁ ⊗ₜ[R] s₂) g = s₁ * (g • s₂) :=
  rfl

/-- For a CHR Galois ring extension, `R` is canonically isomorphic as an `R`-algebra
to the fixed subalgebra `S^G`. -/
def fixedSubalgebraEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] :
    R ≃ₐ[R] fixedSubalgebra G R S :=
  AlgEquiv.ofBijective (Algebra.ofId R (fixedSubalgebra G R S))
    ⟨fun _ _ h => IsGaloisRingExt.algebraMap_injective (G := G) (S := S)
        (congrArg Subtype.val h),
     fun ⟨s, hs⟩ => by
       obtain ⟨r, hr⟩ := (IsGaloisRingExt.fixedPoints_eq_range (G := G) (R := R) s).mp hs
       exact ⟨r, Subtype.ext hr⟩⟩

@[simp]
theorem fixedSubalgebraEquiv_apply [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (r : R) :
    (fixedSubalgebraEquiv G R S r : S) = algebraMap R S r :=
  rfl

/-- Bijection `R ≃ MulAction.fixedPoints G S` induced by `algebraMap R S`. -/
def fixedPointsEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] :
    R ≃ MulAction.fixedPoints G S where
  toFun r := ⟨algebraMap R S r, fun g => smul_algebraMap G R S g r⟩
  invFun s := (fixedSubalgebraEquiv G R S).symm ⟨s.val, s.property⟩
  left_inv r := by
    apply IsGaloisRingExt.algebraMap_injective (G := G) (S := S)
    exact congrArg Subtype.val ((fixedSubalgebraEquiv G R S).apply_symm_apply
      ⟨algebraMap R S r, fun g => smul_algebraMap G R S g r⟩)
  right_inv s := by
    ext
    exact congrArg Subtype.val ((fixedSubalgebraEquiv G R S).apply_symm_apply ⟨s.val, s.property⟩)

end GaloisMap

/-! ### Section 2: Chase–Harrison–Rosenberg Galois coordinates -/

section GaloisCoords

/-- Chase–Harrison–Rosenberg (CHR) Galois coordinates for a group action of `G` on `S`:
finite sequences `x, y : Fin n → S` satisfying `∑ i, x i * (g • y i) = δ_{g, 1}`. -/
structure GaloisCoords (G S : Type*) [Group G] [DecidableEq G]
    [CommRing S] [MulSemiringAction G S] where
  /-- Number of coordinate pairs. -/
  n : ℕ
  /-- Left coordinates. -/
  x : Fin n → S
  /-- Right coordinates. -/
  y : Fin n → S
  /-- The CHR Kronecker delta relation `∑ i, x i * (g • y i) = δ_{g, 1}`. -/
  sum_mul_smul : ∀ g : G, ∑ i : Fin n, x i * (g • y i) = if g = 1 then 1 else 0

namespace GaloisCoords

variable {G S : Type*} [Group G] [DecidableEq G] [CommRing S] [MulSemiringAction G S]

/-- Swapped form of the CHR relation: `∑ i, (g • x i) * y i = δ_{g, 1}`. -/
theorem sum_smul_mul (c : GaloisCoords G S) (g : G) :
    ∑ i : Fin c.n, (g • c.x i) * c.y i = if g = 1 then 1 else 0 := by
  have h1 : ∑ i : Fin c.n, (g • c.x i) * c.y i =
      g • ∑ i : Fin c.n, c.x i * (g⁻¹ • c.y i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul', smul_inv_smul]
  rw [h1, c.sum_mul_smul g⁻¹]
  by_cases hg : g = 1
  · subst hg; simp
  · have hginv : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
    simp [hg, hginv]

/-- Generalized shifted form: `∑ i, (g • x i) * (h • y i) = δ_{g, h}`. -/
theorem sum_smul_mul_smul (c : GaloisCoords G S) (g h : G) :
    ∑ i : Fin c.n, (g • c.x i) * (h • c.y i) = if g = h then 1 else 0 := by
  have h1 : ∑ i : Fin c.n, (g • c.x i) * (h • c.y i) =
      g • ∑ i : Fin c.n, c.x i * ((g⁻¹ * h) • c.y i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul', ← mul_smul, mul_inv_cancel_left]
  rw [h1, c.sum_mul_smul (g⁻¹ * h)]
  by_cases hgh : g = h
  · subst hgh; simp
  · have hne : g⁻¹ * h ≠ 1 := by
      intro heq
      exact hgh (eq_of_inv_mul_eq_one heq)
    simp [hgh, hne]

end GaloisCoords

variable (G R S : Type*) [Group G]
  [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]

/-- The explicit section `(G → S) → S ⊗[R] S` constructed from CHR Galois coordinates `c`,
sending `f ↦ ∑ g, ∑ i, (f g * (g • x i)) ⊗ₜ y i`. -/
def galoisMapInvOfCoords [Fintype G] [DecidableEq G] (c : GaloisCoords G S) (f : G → S) :
    S ⊗[R] S :=
  ∑ g : G, ∑ i : Fin c.n, (f g * (g • c.x i)) ⊗ₜ[R] c.y i

theorem galoisMap_comp_invOfCoords [Fintype G] [DecidableEq G] (c : GaloisCoords G S) (f : G → S) :
    galoisMap G R S (galoisMapInvOfCoords G R S c f) = f := by
  ext h
  simp only [galoisMapInvOfCoords, map_sum, Finset.sum_apply, galoisMap_tmul]
  calc
    ∑ g : G, ∑ i : Fin c.n, f g * (g • c.x i) * (h • c.y i)
        = ∑ g : G, f g * ∑ i : Fin c.n, (g • c.x i) * (h • c.y i) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    _ = ∑ g : G, f g * (if g = h then 1 else 0) := by
          refine Finset.sum_congr rfl fun g _ => by rw [c.sum_smul_mul_smul]
    _ = f h := by simp

theorem galoisMapInvOfCoords_comp_galoisMap [Fintype G] [DecidableEq G]
    (hfix : ∀ s : S, (∀ g : G, g • s = s) → s ∈ Set.range (algebraMap R S))
    (c : GaloisCoords G S) (u : S ⊗[R] S) :
    galoisMapInvOfCoords G R S c (galoisMap G R S u) = u := by
  have hadd : ∀ u₁ u₂ : S ⊗[R] S,
      galoisMapInvOfCoords G R S c (galoisMap G R S (u₁ + u₂)) =
      galoisMapInvOfCoords G R S c (galoisMap G R S u₁) +
      galoisMapInvOfCoords G R S c (galoisMap G R S u₂) := by
    intro u₁ u₂
    simp only [map_add, galoisMapInvOfCoords, Pi.add_apply, add_mul, add_tmul,
      Finset.sum_add_distrib]
  induction u with
  | add u₁ u₂ ih₁ ih₂ =>
    rw [hadd, ih₁, ih₂]
  | tmul a b =>
    simp only [galoisMapInvOfCoords, galoisMap_tmul]
    rw [Finset.sum_comm]
    have hstep : ∀ i : Fin c.n,
        ∑ g : G, (a * (g • b) * (g • c.x i)) ⊗ₜ[R] c.y i =
        a ⊗ₜ[R] ((∑ g : G, g • (b * c.x i)) * c.y i) := by
      intro i
      have hinv : ∀ h : G, h • (∑ g : G, g • (b * c.x i)) = ∑ g : G, g • (b * c.x i) := by
        intro h
        rw [Finset.smul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
        simp [mul_smul]
      obtain ⟨r, hr⟩ := hfix (∑ g : G, g • (b * c.x i)) hinv
      calc
        ∑ g : G, (a * (g • b) * (g • c.x i)) ⊗ₜ[R] c.y i
            = (∑ g : G, a * (g • (b * c.x i))) ⊗ₜ[R] c.y i := by
              rw [← TensorProduct.sum_tmul]
              congr 1
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [smul_mul', mul_assoc]
        _ = (a * ∑ g : G, g • (b * c.x i)) ⊗ₜ[R] c.y i := by rw [← Finset.mul_sum]
        _ = (r • a) ⊗ₜ[R] c.y i := by
              rw [← hr, Algebra.smul_def, mul_comm]
        _ = a ⊗ₜ[R] (r • c.y i) := TensorProduct.smul_tmul r a (c.y i)
        _ = a ⊗ₜ[R] ((∑ g : G, g • (b * c.x i)) * c.y i) := by
              rw [Algebra.smul_def, hr]
    simp_rw [hstep, ← TensorProduct.tmul_sum]
    congr 1
    calc
      ∑ i : Fin c.n, (∑ g : G, g • (b * c.x i)) * c.y i
          = ∑ i : Fin c.n, ∑ g : G, (g • b) * ((g • c.x i) * c.y i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [smul_mul', mul_assoc]
      _ = ∑ g : G, (g • b) * ∑ i : Fin c.n, (g • c.x i) * c.y i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ g : G, (g • b) * (if g = 1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun g _ => by rw [c.sum_smul_mul]
      _ = b := by simp

/-- The CHR Galois map is surjective if and only if CHR Galois coordinates exist. -/
theorem galoisMap_surjective_iff_exists_coords [Finite G] [DecidableEq G] :
    Function.Surjective (galoisMap G R S) ↔ Nonempty (GaloisCoords G S) := by
  let _ : Fintype G := Fintype.ofFinite G
  constructor
  · intro hsurj
    obtain ⟨u, hu⟩ := hsurj (Pi.single (1 : G) (1 : S))
    obtain ⟨n, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq u
    refine ⟨⟨n, x, y, fun g => ?_⟩⟩
    have hg := congrFun hu g
    simpa [map_sum, Finset.sum_apply, Pi.single_apply] using hg
  · rintro ⟨c⟩ f
    exact ⟨galoisMapInvOfCoords G R S c f, galoisMap_comp_invOfCoords G R S c f⟩

/-- Under the fixed-ring condition, the CHR Galois map is bijective if and only if
CHR Galois coordinates exist. -/
theorem galoisMap_bijective_iff_exists_coords [Finite G] [DecidableEq G]
    (hfix : ∀ s : S, (∀ g : G, g • s = s) → s ∈ Set.range (algebraMap R S)) :
    Function.Bijective (galoisMap G R S) ↔ Nonempty (GaloisCoords G S) := by
  let _ : Fintype G := Fintype.ofFinite G
  constructor
  · intro hbij
    exact (galoisMap_surjective_iff_exists_coords G R S).mp hbij.2
  · rintro ⟨c⟩
    refine ⟨?_, (galoisMap_surjective_iff_exists_coords G R S).mpr ⟨c⟩⟩
    intro u₁ u₂ h
    have h₁ := galoisMapInvOfCoords_comp_galoisMap G R S hfix c u₁
    have h₂ := galoisMapInvOfCoords_comp_galoisMap G R S hfix c u₂
    rw [← h₁, ← h₂, h]

/-- Full coordinate characterization of `IsGaloisRingExt G R S`. -/
theorem isGaloisRingExt_iff_exists_coords [Fintype G] [DecidableEq G] :
    IsGaloisRingExt G R S ↔
      Function.Injective (algebraMap R S) ∧
      (∀ s : S, (∀ g : G, g • s = s) → s ∈ Set.range (algebraMap R S)) ∧
      Nonempty (GaloisCoords G S) := by
  constructor
  · intro h
    refine ⟨h.algebraMap_injective, fun s hs => (h.fixedPoints_eq_range s).mp hs, ?_⟩
    exact (galoisMap_surjective_iff_exists_coords G R S).mp h.galoisMap_bijective.2
  · rintro ⟨hinj, hfix, hcoords⟩
    exact IsGaloisRingExt.mk' G R S hinj hfix
      ((galoisMap_bijective_iff_exists_coords G R S hfix).mpr hcoords)

/-- Extract CHR Galois coordinates from any `IsGaloisRingExt G R S`. -/
theorem GaloisCoords.ofIsGaloisRingExt [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] :
    Nonempty (GaloisCoords G S) :=
  (galoisMap_surjective_iff_exists_coords G R S).mp
    (IsGaloisRingExt.galoisMap_bijective (G := G) (R := R) (S := S)).2

end GaloisCoords

/-! ### Section 3: Concrete examples of CHR Galois ring extensions -/

section Examples

/-! #### Example 1: The trivial (split) `G`-torsor `G → R` -/

/-- Wrapper for `G → R` equipped with the left-translation `G`-action
`(g • f).toFun h = f.toFun (g⁻¹ * h)`, avoiding instance conflicts with `Pi.mulAction`. -/
@[ext]
structure TrivialTorsor (G R : Type*) where
  /-- Underlying function `G → R`. -/
  toFun : G → R

namespace TrivialTorsor

variable {G R : Type*}

/-- Equivalence between `TrivialTorsor G R` and `G → R`. -/
def equivFun : TrivialTorsor G R ≃ (G → R) where
  toFun := toFun
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance [CommRing R] : CommRing (TrivialTorsor G R) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add f g := ⟨f.toFun + g.toFun⟩
  neg f := ⟨-f.toFun⟩
  sub f g := ⟨f.toFun - g.toFun⟩
  mul f g := ⟨f.toFun * g.toFun⟩
  nsmul n f := ⟨n • f.toFun⟩
  zsmul n f := ⟨n • f.toFun⟩
  npow n f := ⟨f.toFun ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc a b c := by ext h; exact add_assoc _ _ _
  zero_add a := by ext h; exact zero_add _
  add_zero a := by ext h; exact add_zero _
  nsmul_zero a := by ext h; exact zero_nsmul _
  nsmul_succ n a := by ext h; exact succ_nsmul _ _
  neg_add_cancel a := by ext h; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext h; exact sub_eq_add_neg _ _
  zsmul_zero' a := by ext h; exact zero_zsmul _
  zsmul_succ' n a := by ext h; exact SubNegMonoid.zsmul_succ' n (a.toFun h)
  zsmul_neg' n a := by ext h; exact SubNegMonoid.zsmul_neg' n (a.toFun h)
  add_comm a b := by ext h; exact add_comm _ _
  left_distrib a b c := by ext h; exact left_distrib _ _ _
  right_distrib a b c := by ext h; exact right_distrib _ _ _
  zero_mul a := by ext h; exact zero_mul _
  mul_zero a := by ext h; exact mul_zero _
  mul_assoc a b c := by ext h; exact mul_assoc _ _ _
  one_mul a := by ext h; exact one_mul _
  mul_one a := by ext h; exact mul_one _
  npow_zero a := by ext h; exact pow_zero _
  npow_succ n a := by ext h; exact pow_succ _ _
  mul_comm a b := by ext h; exact mul_comm _ _
  natCast_zero := by ext h; exact Nat.cast_zero
  natCast_succ n := by ext h; exact Nat.cast_succ n
  intCast_ofNat n := by ext h; exact Int.cast_natCast n
  intCast_negSucc n := by ext h; exact Int.cast_negSucc n

@[simp] theorem zero_toFun [CommRing R] (h : G) : (0 : TrivialTorsor G R).toFun h = 0 := rfl
@[simp] theorem one_toFun [CommRing R] (h : G) : (1 : TrivialTorsor G R).toFun h = 1 := rfl
@[simp] theorem add_toFun [CommRing R] (f g : TrivialTorsor G R) (h : G) :
    (f + g).toFun h = f.toFun h + g.toFun h := rfl
@[simp] theorem mul_toFun [CommRing R] (f g : TrivialTorsor G R) (h : G) :
    (f * g).toFun h = f.toFun h * g.toFun h := rfl

theorem sum_toFun [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → TrivialTorsor G R) (h : G) :
    (∑ i ∈ s, f i).toFun h = ∑ i ∈ s, (f i).toFun h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance [CommRing R] : Algebra R (TrivialTorsor G R) where
  smul r f := ⟨fun h => r * f.toFun h⟩
  algebraMap :=
    { toFun := fun r => ⟨fun _ => r⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  commutes' r f := by ext h; exact mul_comm r (f.toFun h)
  smul_def' r f := rfl

@[simp]
theorem algebraMap_toFun [CommRing R] (r : R) (h : G) :
    (algebraMap R (TrivialTorsor G R) r).toFun h = r :=
  rfl

/-- The left-translation action `(g • f).toFun h = f.toFun (g⁻¹ * h)` on `TrivialTorsor G R`. -/
instance [Group G] [CommRing R] : MulSemiringAction G (TrivialTorsor G R) where
  smul g f := ⟨fun h => f.toFun (g⁻¹ * h)⟩
  one_smul f := by ext h; exact congrArg f.toFun (by simp)
  mul_smul g₁ g₂ f := by ext h; exact congrArg f.toFun (by simp [mul_assoc])
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

@[simp]
theorem smul_toFun [Group G] [CommRing R] (g : G) (f : TrivialTorsor G R) (h : G) :
    (g • f).toFun h = f.toFun (g⁻¹ * h) :=
  rfl

instance [Group G] [CommRing R] : SMulCommClass G R (TrivialTorsor G R) where
  smul_comm _ _ _ := rfl

instance [Group G] [CommRing R] : SMulCommClass R G (TrivialTorsor G R) where
  smul_comm _ _ _ := rfl

/-- The split `G`-torsor `TrivialTorsor G R` is a CHR Galois ring extension of `R`
for any finite group `G` and any commutative ring `R`. -/
theorem isGaloisRingExt_trivialTorsor (G R : Type*) [Group G] [Fintype G] [DecidableEq G]
    [CommRing R] :
    IsGaloisRingExt G R (TrivialTorsor G R) := by
  rw [isGaloisRingExt_iff_exists_coords]
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ r₂ h
    exact congrArg (fun f => f.toFun 1) h
  · intro f hf
    refine ⟨f.toFun 1, ?_⟩
    ext h
    have hh := congrArg (fun u => u.toFun h) (hf h)
    simpa [smul_toFun] using hh
  · let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    refine ⟨⟨Fintype.card G,
      fun i => ⟨Pi.single (e.symm i) (1 : R)⟩,
      fun i => ⟨Pi.single (e.symm i) (1 : R)⟩,
      fun g => ?_⟩⟩
    ext h
    rw [sum_toFun]
    have hif : (if g = 1 then (1 : TrivialTorsor G R) else 0).toFun h =
        if g = 1 then (1 : R) else 0 := by
      split_ifs <;> rfl
    rw [hif]
    simp only [mul_toFun, smul_toFun]
    rw [Fintype.sum_equiv e.symm _ (fun k : G =>
      (Pi.single k (1 : R) : G → R) h * (Pi.single k (1 : R) : G → R) (g⁻¹ * h))
      (fun _ => rfl)]
    rw [Finset.sum_eq_single h]
    · simp only [Pi.single_eq_same, one_mul, Pi.single_apply]
      by_cases hg : g = 1
      · subst hg; simp
      · have hne : g⁻¹ * h ≠ h := by
          intro heq
          have : g⁻¹ = 1 := mul_right_cancel (heq.trans (one_mul h).symm)
          exact hg (inv_eq_one.mp this)
        simp [hg, hne]
    · intro k _ hk
      simp [Pi.single_eq_of_ne (Ne.symm hk)]
    · intro hmem
      exact absurd (Finset.mem_univ h) hmem

end TrivialTorsor

/-! #### Example 2: Quadratic root extension `R[X] / (X^2 - u)` -/

open Polynomial in
/-- The quadratic root extension `R[X] ⧸ Ideal.span {X^2 - C (u : R)}`,
defined via `AdjoinRoot`. -/
abbrev QuadExt (R : Type*) [CommRing R] (u : Rˣ) : Type _ :=
  AdjoinRoot (X ^ 2 - C (u : R))

namespace QuadExt

open Polynomial

/-- The Galois group `C₂ = Multiplicative (ZMod 2)` of a quadratic root extension. -/
abbrev QuadGroup : Type := Multiplicative (ZMod 2)

/-- The sign character `QuadGroup → ℤ` sending `1 ↦ 1` and the nontrivial element to `-1`. -/
def signVal (g : QuadGroup) : ℤ :=
  if g = 1 then 1 else -1

theorem signVal_one : signVal 1 = 1 := rfl

theorem signVal_mul (g₁ g₂ : QuadGroup) :
    signVal (g₁ * g₂) = signVal g₁ * signVal g₂ := by
  decide +revert

theorem signVal_sq (g : QuadGroup) : signVal g ^ 2 = 1 := by
  decide +revert

/-- The nontrivial generator of `QuadGroup = Multiplicative (ZMod 2)`. -/
def conjGen : QuadGroup := Multiplicative.ofAdd (1 : ZMod 2)

theorem conjGen_ne_one : conjGen ≠ 1 := by decide

theorem signVal_conjGen : signVal conjGen = -1 := by decide

theorem quadGroup_eq_one_or_conjGen (g : QuadGroup) : g = 1 ∨ g = conjGen := by
  decide +revert

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- The polynomial `X^2 - C (u : R)` is monic over any commutative ring `R`. -/
theorem quadPoly_monic : (X ^ 2 - C (u : R) : R[X]).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2)
    calc
      (C (u : R) : R[X]).degree ≤ 0 := Polynomial.degree_C_le
      _ < (2 : WithBot ℕ) := by decide
      _ = (X ^ 2 : R[X]).degree := by rw [Polynomial.degree_X_pow]; rfl

theorem quadPoly_natDegree [Nontrivial R] : (X ^ 2 - C (u : R) : R[X]).natDegree = 2 := by
  have hlt : (C (u : R) : R[X]).natDegree < (X ^ 2 : R[X]).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    omega
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- The distinguished square root `θ = AdjoinRoot.root (X^2 - C u)` in `QuadExt R u`. -/
def root : QuadExt R u :=
  AdjoinRoot.root (X ^ 2 - C (u : R))

theorem root_sq : root u ^ 2 = algebraMap R (QuadExt R u) (u : R) := by
  have h : Polynomial.aeval (root u) (X ^ 2 - C (u : R)) = 0 :=
    (AdjoinRoot.aeval_eq (X ^ 2 - C (u : R))).trans (AdjoinRoot.mk_self)
  simp only [map_sub, map_pow, aeval_X, aeval_C] at h
  exact sub_eq_zero.mp h

/-- The `R`-algebra endomorphism of `QuadExt R u` sending `θ ↦ (signVal g) • θ`. -/
def signAlgHom (g : QuadGroup) : QuadExt R u →ₐ[R] QuadExt R u :=
  AdjoinRoot.liftAlgHom (X ^ 2 - C (u : R)) (Algebra.ofId R (QuadExt R u))
    (signVal g • root u) <| by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hsq : (signVal g • root u) ^ 2 = root u ^ 2 := by
      rcases quadGroup_eq_one_or_conjGen g with rfl | rfl
      · simp [signVal_one]
      · simp [signVal_conjGen]
    rw [hsq, root_sq]
    exact sub_self _

@[simp]
theorem signAlgHom_root (g : QuadGroup) :
    signAlgHom u g (root u) = signVal g • root u :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem signAlgHom_one : signAlgHom u 1 = AlgHom.id R (QuadExt R u) := by
  apply AdjoinRoot.algHom_ext
  change signAlgHom u 1 (root u) = root u
  rw [signAlgHom_root, signVal_one, one_zsmul]

theorem signAlgHom_mul (g₁ g₂ : QuadGroup) :
    signAlgHom u (g₁ * g₂) = (signAlgHom u g₁).comp (signAlgHom u g₂) := by
  apply AdjoinRoot.algHom_ext
  change signAlgHom u (g₁ * g₂) (root u) = signAlgHom u g₁ (signAlgHom u g₂ (root u))
  rw [signAlgHom_root, signAlgHom_root, map_zsmul, signAlgHom_root, signVal_mul]
  rcases quadGroup_eq_one_or_conjGen g₁ with rfl | rfl <;>
    rcases quadGroup_eq_one_or_conjGen g₂ with rfl | rfl <;>
    simp [signVal_one, signVal_conjGen]

/-- The `QuadGroup`-action on `QuadExt R u` by `R`-algebra automorphisms sending `θ ↦ ±θ`. -/
instance mulSemiringAction : MulSemiringAction QuadGroup (QuadExt R u) where
  smul g s := signAlgHom u g s
  one_smul s := by
    change signAlgHom u 1 s = s
    rw [signAlgHom_one]; rfl
  mul_smul g₁ g₂ s := by
    change signAlgHom u (g₁ * g₂) s = signAlgHom u g₁ (signAlgHom u g₂ s)
    rw [signAlgHom_mul]; rfl
  smul_zero g := map_zero (signAlgHom u g)
  smul_add g s₁ s₂ := map_add (signAlgHom u g) s₁ s₂
  smul_one g := map_one (signAlgHom u g)
  smul_mul g s₁ s₂ := map_mul (signAlgHom u g) s₁ s₂

instance smulCommClass : SMulCommClass QuadGroup R (QuadExt R u) where
  smul_comm g r s := map_smul (signAlgHom u g) r s

instance smulCommClass_symm : SMulCommClass R QuadGroup (QuadExt R u) :=
  SMulCommClass.symm QuadGroup R (QuadExt R u)

@[simp]
theorem smul_root (g : QuadGroup) : g • root u = signVal g • root u :=
  signAlgHom_root u g

/-- Explicit `R`-basis `{1, θ}` of `QuadExt R u` over any nontrivial commutative ring `R`. -/
def quadBasis [Nontrivial R] : Module.Basis (Fin 2) R (QuadExt R u) :=
  (AdjoinRoot.powerBasis' (quadPoly_monic u)).basis.reindex
    (finCongr (quadPoly_natDegree u))

theorem quadBasis_zero [Nontrivial R] : quadBasis u 0 = 1 := by
  simp only [quadBasis, Module.Basis.coe_reindex, Function.comp_apply,
    PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  exact pow_zero _

theorem quadBasis_one [Nontrivial R] : quadBasis u 1 = root u := by
  simp only [quadBasis, Module.Basis.coe_reindex, Function.comp_apply,
    PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, root]
  exact pow_one _

theorem eq_add_mul_root [Nontrivial R] (s : QuadExt R u) :
    ∃ a b : R, s = algebraMap R (QuadExt R u) a + algebraMap R (QuadExt R u) b * root u := by
  let c := (quadBasis u).repr s
  refine ⟨c 0, c 1, ?_⟩
  have hsum := ((quadBasis u).sum_repr s).symm
  rw [Fin.sum_univ_two, quadBasis_zero, quadBasis_one] at hsum
  simpa [c, Algebra.smul_def] using hsum

theorem coeff_eq_zero_of_add_mul_root_eq_zero [Nontrivial R] {a b : R}
    (h : algebraMap R (QuadExt R u) a + algebraMap R (QuadExt R u) b * root u = 0) :
    a = 0 ∧ b = 0 := by
  have hlin : a • quadBasis u 0 + b • quadBasis u 1 = 0 := by
    simpa [quadBasis_zero, quadBasis_one, Algebra.smul_def] using h
  have hrepr := congrArg (quadBasis u).repr hlin
  simp only [map_add, map_smul, map_zero, Module.Basis.repr_self] at hrepr
  constructor
  · have h0 := congrArg (fun f : Fin 2 →₀ R => f 0) hrepr
    simpa using h0
  · have h1 := congrArg (fun f : Fin 2 →₀ R => f 1) hrepr
    simpa using h1

/-- Explicit CHR Galois coordinates for `QuadExt R u` when `IsUnit (2 : R)`:
`x₀ = 1/2, y₀ = 1`, `x₁ = (2u)⁻¹ θ, y₁ = θ`. -/
def quadGaloisCoords (h2 : IsUnit (2 : R)) : GaloisCoords QuadGroup (QuadExt R u) where
  n := 2
  x := ![algebraMap R (QuadExt R u) ((h2.unit⁻¹ : Rˣ) : R),
         algebraMap R (QuadExt R u) (((h2.unit⁻¹ * u⁻¹ : Rˣ) : R)) * root u]
  y := ![1, root u]
  sum_mul_smul g := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_one, smul_root]
    have h2inv : algebraMap R (QuadExt R u) ((h2.unit⁻¹ : Rˣ) : R) * 2 = 1 := by
      have : ((h2.unit⁻¹ : Rˣ) : R) * 2 = 1 := by
        simp
      rw [← map_ofNat (algebraMap R (QuadExt R u)) 2, ← map_mul, this, map_one]
    have huinv : algebraMap R (QuadExt R u) (((h2.unit⁻¹ * u⁻¹ : Rˣ) : R)) *
        (root u * root u) = algebraMap R (QuadExt R u) ((h2.unit⁻¹ : Rˣ) : R) := by
      rw [← sq, root_sq, ← map_mul]
      congr 1
      simp [Units.val_mul, mul_assoc]
    rcases quadGroup_eq_one_or_conjGen g with rfl | rfl
    · simp only [signVal_one, one_zsmul, ↓reduceIte, mul_one, mul_assoc]
      rw [huinv, ← mul_two]
      exact h2inv
    · simp only [signVal_conjGen, neg_smul, one_zsmul, mul_neg, mul_one,
        conjGen_ne_one, ↓reduceIte, mul_assoc]
      rw [huinv, add_neg_cancel]

/-- For ANY commutative ring `R` with `IsUnit (2 : R)` and any unit `u : Rˣ`,
the quadratic extension `QuadExt R u = R[X] ⧸ (X^2 - u)` with `Multiplicative (ZMod 2)`
acting by `X ↦ ±X` is a CHR Galois ring extension of `R`. -/
theorem isGaloisRingExt_quadRoot (h2 : IsUnit (2 : R)) :
    IsGaloisRingExt QuadGroup R (QuadExt R u) := by
  rw [isGaloisRingExt_iff_exists_coords]
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (QuadExt R u) := by
      refine subsingleton_of_zero_eq_one ?_
      rw [← map_zero (algebraMap R (QuadExt R u)), ← map_one (algebraMap R (QuadExt R u))]
      congr 1
      exact Subsingleton.elim _ _
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,
           fun _ _ => ⟨0, Subsingleton.elim _ _⟩,
           ⟨quadGaloisCoords u h2⟩⟩
  · refine ⟨?_, ?_, ⟨quadGaloisCoords u h2⟩⟩
    · intro r₁ r₂ h
      have hsub : algebraMap R (QuadExt R u) (r₁ - r₂) +
          algebraMap R (QuadExt R u) 0 * root u = 0 := by
        rw [map_sub, map_zero, zero_mul, add_zero, sub_eq_zero]
        exact h
      exact sub_eq_zero.mp (coeff_eq_zero_of_add_mul_root_eq_zero u hsub).left
    · intro s hs
      obtain ⟨a, b, rfl⟩ := eq_add_mul_root u s
      have hneg := hs conjGen
      simp only [smul_add, smul_mul', smul_algebraMap, smul_root, signVal_conjGen,
        neg_smul, one_zsmul, mul_neg] at hneg
      have h2b : algebraMap R (QuadExt R u) 0 +
          algebraMap R (QuadExt R u) (2 * b) * root u = 0 := by
        have hdiff : (algebraMap R (QuadExt R u) a + algebraMap R (QuadExt R u) b * root u) -
            (algebraMap R (QuadExt R u) a + -(algebraMap R (QuadExt R u) b * root u)) = 0 :=
          sub_eq_zero.mpr hneg.symm
        rw [map_zero, zero_add, map_mul, map_ofNat]
        have : (2 : QuadExt R u) * algebraMap R (QuadExt R u) b * root u =
            (algebraMap R (QuadExt R u) a + algebraMap R (QuadExt R u) b * root u) -
            (algebraMap R (QuadExt R u) a + -(algebraMap R (QuadExt R u) b * root u)) := by ring
        rw [this, hdiff]
      have hb0 : 2 * b = 0 := (coeff_eq_zero_of_add_mul_root_eq_zero u h2b).right
      have hb : b = 0 := h2.mul_right_eq_zero.mp hb0
      exact ⟨a, by simp [hb]⟩

end QuadExt

end Examples

/-! ### Section 4: Galois trace, projectivity, finiteness, and trace surjectivity -/

section TraceAndProjectivity

variable (G R S : Type*) [Group G] [Fintype G]
  [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]

/-- The Galois trace `s ↦ ∑ g : G, g • s` as an `R`-linear endomorphism of `S`. -/
def galoisTrace : S →ₗ[R] S where
  toFun s := ∑ g : G, g • s
  map_add' s₁ s₂ := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' r s := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => smul_comm g r s

@[simp]
theorem galoisTrace_apply (s : S) : galoisTrace G R S s = ∑ g : G, g • s :=
  rfl

/-- The Galois trace of any element of `S` is `G`-invariant. -/
theorem galoisTrace_smul (g : G) (s : S) :
    g • galoisTrace G R S s = galoisTrace G R S s := by
  simp only [galoisTrace_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  simp [mul_smul]

variable [DecidableEq G]

/-- The Galois trace `galoisTraceR : S →ₗ[R] R` landing in the base ring `R`,
uniquely characterized by `algebraMap R S (galoisTraceR s) = ∑ g : G, g • s`. -/
def galoisTraceR [IsGaloisRingExt G R S] : S →ₗ[R] R :=
  let toFixed : S →ₗ[R] fixedSubalgebra G R S :=
    { toFun := fun s => ⟨galoisTrace G R S s, fun g => galoisTrace_smul G R S g s⟩
      map_add' := fun s₁ s₂ => Subtype.ext (map_add (galoisTrace G R S) s₁ s₂)
      map_smul' := fun r s => Subtype.ext (map_smul (galoisTrace G R S) r s) }
  ((fixedSubalgebraEquiv G R S).symm.toLinearMap).comp toFixed

@[simp]
theorem algebraMap_galoisTraceR [IsGaloisRingExt G R S] (s : S) :
    algebraMap R S (galoisTraceR G R S s) = ∑ g : G, g • s :=
  congrArg Subtype.val ((fixedSubalgebraEquiv G R S).apply_symm_apply
    ⟨galoisTrace G R S s, fun g => galoisTrace_smul G R S g s⟩)

theorem galoisTraceR_smul_G [IsGaloisRingExt G R S] (g : G) (s : S) :
    galoisTraceR G R S (g • s) = galoisTraceR G R S s := by
  apply IsGaloisRingExt.algebraMap_injective (G := G) (S := S)
  simp only [algebraMap_galoisTraceR]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
  simp [mul_smul]

/-- Explicit finite dual basis identity for `S` over `R` from any CHR Galois coordinates `c`:
`∑ i, galoisTraceR (s * x i) • y i = s`. -/
theorem galoisTraceR_dual_basis [IsGaloisRingExt G R S] (c : GaloisCoords G S) (s : S) :
    ∑ i : Fin c.n, (galoisTraceR G R S (s * c.x i)) • c.y i = s := by
  calc
    ∑ i : Fin c.n, (galoisTraceR G R S (s * c.x i)) • c.y i
        = ∑ i : Fin c.n, (∑ g : G, g • (s * c.x i)) * c.y i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def, algebraMap_galoisTraceR]
    _ = ∑ i : Fin c.n, ∑ g : G, (g • s) * ((g • c.x i) * c.y i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [smul_mul', mul_assoc]
    _ = ∑ g : G, (g • s) * ∑ i : Fin c.n, (g • c.x i) * c.y i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ g : G, (g • s) * (if g = 1 then 1 else 0) := by
          refine Finset.sum_congr rfl fun g _ => by rw [c.sum_smul_mul]
    _ = s := by simp

/-- Every CHR Galois ring extension `S` is finitely generated as an `R`-module. -/
theorem galois_finite [IsGaloisRingExt G R S] : Module.Finite R S := by
  obtain ⟨c⟩ := GaloisCoords.ofIsGaloisRingExt G R S
  let ψ : (Fin c.n → R) →ₗ[R] S :=
    { toFun := fun v => ∑ i : Fin c.n, v i • c.y i
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => mul_smul r (v i) (c.y i) }
  refine Module.Finite.of_surjective ψ fun s => ?_
  exact ⟨fun i => galoisTraceR G R S (s * c.x i), galoisTraceR_dual_basis G R S c s⟩

/-- Every CHR Galois ring extension `S` is a projective `R`-module (direct summand of `R^n`). -/
theorem galois_projective [IsGaloisRingExt G R S] : Module.Projective R S := by
  obtain ⟨c⟩ := GaloisCoords.ofIsGaloisRingExt G R S
  let φ : S →ₗ[R] (Fin c.n → R) :=
    LinearMap.pi fun i => (galoisTraceR G R S).comp (LinearMap.mulRight R (c.x i))
  let ψ : (Fin c.n → R) →ₗ[R] S :=
    { toFun := fun v => ∑ i : Fin c.n, v i • c.y i
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => mul_smul r (v i) (c.y i) }
  refine Module.Projective.of_split φ ψ ?_
  ext s
  exact galoisTraceR_dual_basis G R S c s

/-- **Chase–Harrison–Rosenberg trace surjectivity**: for any CHR Galois ring extension `S / R`
over an arbitrary commutative ring `R`, there exists `t : S` with `galoisTraceR G R S t = 1`. -/
theorem exists_galoisTrace_eq_one [IsGaloisRingExt G R S] :
    ∃ t : S, galoisTraceR G R S t = 1 := by
  let I : Ideal R := LinearMap.range (galoisTraceR G R S)
  suffices hI : I = ⊤ by
    have h1 : (1 : R) ∈ I := by rw [hI]; trivial
    exact h1
  by_contra hne
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
  obtain ⟨c⟩ := GaloisCoords.ofIsGaloisRingExt G R S
  have : Module.Finite R S := galois_finite G R S
  have hle : (⊤ : Submodule R S) ≤ m • (⊤ : Submodule R S) := by
    intro s _
    rw [← galoisTraceR_dual_basis G R S c s]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hmem : galoisTraceR G R S (s * c.x i) ∈ m := hIm ⟨s * c.x i, rfl⟩
    exact Submodule.smul_mem_smul hmem Submodule.mem_top
  obtain ⟨r, hr, hkill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m (⊤ : Submodule R S)
      Module.Finite.fg_top hle
  have hr0 : r = 0 := by
    apply IsGaloisRingExt.algebraMap_injective (G := G) (S := S)
    rw [Algebra.algebraMap_eq_smul_one, map_zero]
    exact hkill 1 Submodule.mem_top
  rw [hr0, zero_sub] at hr
  have h1m : (1 : R) ∈ m := by simpa using m.neg_mem hr
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)

/-- The Galois trace `galoisTraceR G R S : S →ₗ[R] R` is surjective. -/
theorem galois_trace_surjective [IsGaloisRingExt G R S] :
    Function.Surjective (galoisTraceR G R S) := by
  obtain ⟨t, ht⟩ := exists_galoisTrace_eq_one G R S
  intro r
  exact ⟨r • t, by rw [map_smul, ht, smul_eq_mul, mul_one]⟩

/-- Combined statement: a CHR Galois ring extension is finite projective over `R`
with surjective Galois trace. -/
theorem galois_projective_and_trace_surjective [IsGaloisRingExt G R S] :
    Module.Projective R S ∧ Module.Finite R S ∧ Function.Surjective (galoisTraceR G R S) :=
  ⟨galois_projective G R S, galois_finite G R S, galois_trace_surjective G R S⟩

/-- A chosen trace-one element `t ∈ S` with `galoisTraceR G R S t = 1`. -/
def traceOneElem [IsGaloisRingExt G R S] : S :=
  (exists_galoisTrace_eq_one G R S).choose

@[simp]
theorem galoisTraceR_traceOneElem [IsGaloisRingExt G R S] :
    galoisTraceR G R S (traceOneElem G R S) = 1 :=
  (exists_galoisTrace_eq_one G R S).choose_spec

@[simp]
theorem sum_smul_traceOneElem [IsGaloisRingExt G R S] :
    ∑ g : G, g • traceOneElem G R S = 1 := by
  rw [← algebraMap_galoisTraceR G R S, galoisTraceR_traceOneElem, map_one]

/-- An `R`-linear retraction `S →ₗ[R] R` of `algebraMap R S`, given by `s ↦ tr(t * s)`. -/
def galoisRetract [IsGaloisRingExt G R S] : S →ₗ[R] R :=
  (galoisTraceR G R S).comp (LinearMap.mulLeft R (traceOneElem G R S))

theorem galoisRetract_apply [IsGaloisRingExt G R S] (s : S) :
    galoisRetract G R S s = galoisTraceR G R S (traceOneElem G R S * s) :=
  rfl

@[simp]
theorem galoisRetract_one [IsGaloisRingExt G R S] :
    galoisRetract G R S 1 = 1 := by
  simp [galoisRetract_apply]

@[simp]
theorem galoisRetract_algebraMap [IsGaloisRingExt G R S] (r : R) :
    galoisRetract G R S (algebraMap R S r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, galoisRetract_one, smul_eq_mul, mul_one]

end TraceAndProjectivity

end ExoticS4.GaloisTorsorDescent
