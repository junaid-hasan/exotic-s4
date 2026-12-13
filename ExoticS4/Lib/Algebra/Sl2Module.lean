/-
The matrix Lie algebra `sl₂(K)`, `Sl2Module K V`, `Sl2Hom`, `Sl2Submodule`, and equivalence with
Lie algebra representations `sl (Fin 2) K →ₗ⁅K⁆ Module.End K V`.
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Artinian.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# `sl₂(K)` Modules, Morphisms, and Submodules

Foundational definitions for the finite-dimensional `sl₂` cohomology and splitting library
supporting Paper X §8.3 (l.5097) and §8.6 (l.5622):

* Standard `sl₂` basis `(sl2E, sl2F, sl2H)` in `Sl2 K := LieAlgebra.SpecialLinear.sl (Fin 2) K`,
  with `IsSl2Triple` witness and coordinate decomposition.
* `Sl2Module K V` (triple `E, F, H : Module.End K V` satisfying `[H, E] = 2E`, `[H, F] = -2F`,
  `[E, F] = H`), canonical equivalence `Sl2Module.equivLieHom` with Lie algebra representations
  `Sl2 K →ₗ⁅K⁆ Module.End K V`, plus trivial, adjoint, internal Hom, submodule, quotient, and
  invariant constructions.
-/

@[expose] public noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ExoticS4.Sl2WhiteheadLevi

/-! ### Section 1: The matrix Lie algebra `sl₂(K)` and standard basis -/

/-- The special linear Lie algebra `sl₂(K)` of traceless `2 × 2` matrices over `K`. -/
abbrev Sl2 (K : Type*) [CommRing K] := LieAlgebra.SpecialLinear.sl (Fin 2) K

section Sl2Basis

variable {K : Type*} [CommRing K]

/-- The upper-triangular generator `E = !![0, 1; 0, 0]` of `sl₂(K)`. -/
def sl2E : Sl2 K :=
  ⟨!![0, 1; 0, 0], LinearMap.mem_ker.mpr (by simp [Matrix.trace_fin_two])⟩

/-- The lower-triangular generator `F = !![0, 0; 1, 0]` of `sl₂(K)`. -/
def sl2F : Sl2 K :=
  ⟨!![0, 0; 1, 0], LinearMap.mem_ker.mpr (by simp [Matrix.trace_fin_two])⟩

/-- The Cartan generator `H = !![1, 0; 0, -1]` of `sl₂(K)`. -/
def sl2H : Sl2 K :=
  ⟨!![1, 0; 0, -1], LinearMap.mem_ker.mpr (by simp [Matrix.trace_fin_two])⟩

@[simp]
lemma sl2E_val : (sl2E (K := K)).val = !![0, 1; 0, 0] := rfl

@[simp]
lemma sl2F_val : (sl2F (K := K)).val = !![0, 0; 1, 0] := rfl

@[simp]
lemma sl2H_val : (sl2H (K := K)).val = !![1, 0; 0, -1] := rfl

lemma sl2_bracket_H_E : ⁅(sl2H (K := K)), (sl2E (K := K))⁆ = (2 : K) • (sl2E (K := K)) := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_smul]

lemma sl2_bracket_H_F : ⁅(sl2H (K := K)), (sl2F (K := K))⁆ = -((2 : K) • (sl2F (K := K))) := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_smul, sub_eq_add_neg]

lemma sl2_bracket_E_F : ⁅(sl2E (K := K)), (sl2F (K := K))⁆ = (sl2H (K := K)) := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma sl2_bracket_E_H : ⁅(sl2E (K := K)), (sl2H (K := K))⁆ = -((2 : K) • (sl2E (K := K))) := by
  rw [← lie_skew, sl2_bracket_H_E]

lemma sl2_bracket_F_H : ⁅(sl2F (K := K)), (sl2H (K := K))⁆ = (2 : K) • (sl2F (K := K)) := by
  rw [← lie_skew, sl2_bracket_H_F, neg_neg]

lemma sl2_bracket_F_E : ⁅(sl2F (K := K)), (sl2E (K := K))⁆ = -(sl2H (K := K)) := by
  rw [← lie_skew, sl2_bracket_E_F]

/-- `(sl2H, sl2E, sl2F)` is an `IsSl2Triple` in `Sl2 K` whenever `K` is nontrivial. -/
lemma isSl2Triple_sl2 [Nontrivial K] : IsSl2Triple (sl2H (K := K)) sl2E sl2F where
  h_ne_zero := by
    intro h
    have h00 := congr_arg (fun x : Sl2 K => x.val 0 0) h
    simp at h00
  lie_e_f := sl2_bracket_E_F
  lie_h_e_nsmul := by rw [sl2_bracket_H_E, two_smul, two_smul]
  lie_h_f_nsmul := by rw [sl2_bracket_H_F, two_smul, two_smul]

/-- Coordinate decomposition of any element of `sl₂(K)` in the `(E, F, H)` basis. -/
lemma sl2_decomp (x : Sl2 K) :
    x = (x.val 0 1) • sl2E + (x.val 1 0) • sl2F + (x.val 0 0) • sl2H := by
  have htr : x.val 0 0 + x.val 1 1 = 0 := by
    simpa [Matrix.trace_fin_two] using LinearMap.mem_ker.mp x.property
  have h11 : x.val 1 1 = -(x.val 0 0) := eq_neg_of_add_eq_zero_right htr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11]

/-- Coordinate extraction linear functional for the `E`-component on `sl₂(K)`. -/
def sl2CoordE : Sl2 K →ₗ[K] K where
  toFun x := x.val 0 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate extraction linear functional for the `F`-component on `sl₂(K)`. -/
def sl2CoordF : Sl2 K →ₗ[K] K where
  toFun x := x.val 1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate extraction linear functional for the `H`-component on `sl₂(K)`. -/
def sl2CoordH : Sl2 K →ₗ[K] K where
  toFun x := x.val 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Construct a `K`-linear map out of `sl₂(K)` by specifying its values on `(sl2E, sl2F, sl2H)`. -/
def sl2LinearMap {V : Type*} [AddCommGroup V] [Module K V] (vE vF vH : V) : Sl2 K →ₗ[K] V :=
  sl2CoordE.smulRight vE + sl2CoordF.smulRight vF + sl2CoordH.smulRight vH

@[simp]
lemma sl2LinearMap_apply {V : Type*} [AddCommGroup V] [Module K V] (vE vF vH : V) (x : Sl2 K) :
    sl2LinearMap vE vF vH x = (x.val 0 1) • vE + (x.val 1 0) • vF + (x.val 0 0) • vH := rfl

lemma sl2LinearMap_E {V : Type*} [AddCommGroup V] [Module K V] (vE vF vH : V) :
    sl2LinearMap vE vF vH (sl2E (K := K)) = vE := by simp

lemma sl2LinearMap_F {V : Type*} [AddCommGroup V] [Module K V] (vE vF vH : V) :
    sl2LinearMap vE vF vH (sl2F (K := K)) = vF := by simp

lemma sl2LinearMap_H {V : Type*} [AddCommGroup V] [Module K V] (vE vF vH : V) :
    sl2LinearMap vE vF vH (sl2H (K := K)) = vH := by simp

/-- Two `K`-linear maps out of `sl₂(K)` are equal iff they agree on `sl2E`, `sl2F`, `sl2H`. -/
lemma sl2LinearMap_ext {V : Type*} [AddCommGroup V] [Module K V] {f g : Sl2 K →ₗ[K] V}
    (hE : f sl2E = g sl2E) (hF : f sl2F = g sl2F) (hH : f sl2H = g sl2H) : f = g := by
  ext x
  rw [sl2_decomp x]
  simp [map_add, map_smul, hE, hF, hH]

end Sl2Basis

/-! ### Section 2: `Sl2Module`, `Sl2Hom`, `Sl2Submodule`, and equivalence with `sl (Fin 2) K` -/

/-- A representation of `sl₂(K)` on a `K`-module `V`, given by three endomorphisms `E, F, H`
satisfying `[H, E] = 2E`, `[H, F] = -2F`, and `[E, F] = H`. -/
structure Sl2Module (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] where
  /-- Raising operator `E`. -/
  E : Module.End K V
  /-- Lowering operator `F`. -/
  F : Module.End K V
  /-- Cartan operator `H`. -/
  H : Module.End K V
  /-- Commutation relation `H * E - E * H = 2 • E`. -/
  comm_H_E : H * E - E * H = (2 : K) • E
  /-- Commutation relation `H * F - F * H = -(2 • F)`. -/
  comm_H_F : H * F - F * H = -((2 : K) • F)
  /-- Commutation relation `E * F - F * E = H`. -/
  comm_E_F : E * F - F * E = H

namespace Sl2Module

section Basic

variable {K V W U : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]

@[ext]
lemma ext {M₁ M₂ : Sl2Module K V} (hE : M₁.E = M₂.E) (hF : M₁.F = M₂.F) (hH : M₁.H = M₂.H) :
    M₁ = M₂ := by
  cases M₁; cases M₂; simp only [mk.injEq]; exact ⟨hE, hF, hH⟩

lemma HE_eq (M : Sl2Module K V) : M.H * M.E = M.E * M.H + (2 : K) • M.E := by
  have := M.comm_H_E
  exact eq_add_of_sub_eq' this

lemma HF_eq (M : Sl2Module K V) : M.H * M.F = M.F * M.H - (2 : K) • M.F := by
  have := M.comm_H_F
  rw [sub_eq_iff_eq_add] at this
  rw [this, sub_eq_add_neg, add_comm]

lemma EF_eq (M : Sl2Module K V) : M.E * M.F = M.F * M.E + M.H :=
  eq_add_of_sub_eq' M.comm_E_F

lemma FE_eq (M : Sl2Module K V) : M.F * M.E = M.E * M.F - M.H := by
  rw [M.EF_eq, add_sub_cancel_right]

lemma HE_apply (M : Sl2Module K V) (v : V) :
    M.H (M.E v) = M.E (M.H v) + (2 : K) • M.E v := by
  have h := congr_arg (fun f : Module.End K V => f v) M.HE_eq
  simpa [mul_apply_eq_comp] using h

lemma EH_apply (M : Sl2Module K V) (v : V) :
    M.E (M.H v) = M.H (M.E v) - (2 : K) • M.E v := by
  rw [M.HE_apply, add_sub_cancel_right]

lemma HF_apply (M : Sl2Module K V) (v : V) :
    M.H (M.F v) = M.F (M.H v) - (2 : K) • M.F v := by
  have h := congr_arg (fun f : Module.End K V => f v) M.HF_eq
  simpa [mul_apply_eq_comp] using h

lemma FH_apply (M : Sl2Module K V) (v : V) :
    M.F (M.H v) = M.H (M.F v) + (2 : K) • M.F v := by
  rw [M.HF_apply, sub_add_cancel]

lemma EF_apply (M : Sl2Module K V) (v : V) :
    M.E (M.F v) = M.F (M.E v) + M.H v := by
  have h := congr_arg (fun f : Module.End K V => f v) M.EF_eq
  simpa [mul_apply_eq_comp] using h

lemma FE_apply (M : Sl2Module K V) (v : V) :
    M.F (M.E v) = M.E (M.F v) - M.H v := by
  rw [M.EF_apply, add_sub_cancel_right]

/-- The Cartan-involution twin `Sl2Module` obtained by swapping `E ↔ F` and `H ↦ -H`. -/
def symm (M : Sl2Module K V) : Sl2Module K V where
  E := M.F
  F := M.E
  H := -M.H
  comm_H_E := by
    have h := M.comm_H_F
    calc (-M.H) * M.F - M.F * (-M.H) = -(M.H * M.F - M.F * M.H) := by
          simp [neg_mul, mul_neg, sub_eq_add_neg, add_comm]
      _ = (2 : K) • M.F := by rw [h, neg_neg]
  comm_H_F := by
    have h := M.comm_H_E
    calc (-M.H) * M.E - M.E * (-M.H) = -(M.H * M.E - M.E * M.H) := by
          simp [neg_mul, mul_neg, sub_eq_add_neg, add_comm]
      _ = -((2 : K) • M.E) := by rw [h]
  comm_E_F := by
    calc M.F * M.E - M.E * M.F = -(M.E * M.F - M.F * M.E) := by abel
      _ = -M.H := by rw [M.comm_E_F]

/-- The `K`-linear action map `Sl2 K →ₗ[K] Module.End K V` attached to an `Sl2Module K V`. -/
def act (M : Sl2Module K V) : Sl2 K →ₗ[K] Module.End K V :=
  sl2LinearMap M.E M.F M.H

@[simp] lemma act_E (M : Sl2Module K V) : M.act sl2E = M.E := by simp [act]
@[simp] lemma act_F (M : Sl2Module K V) : M.act sl2F = M.F := by simp [act]
@[simp] lemma act_H (M : Sl2Module K V) : M.act sl2H = M.H := by simp [act]

lemma act_lie (M : Sl2Module K V) (x y : Sl2 K) :
    M.act ⁅x, y⁆ = M.act x * M.act y - M.act y * M.act x := by
  have hEF : M.act ⁅(sl2E (K := K)), sl2F⁆ = M.E * M.F - M.F * M.E := by
    rw [sl2_bracket_E_F, act_H, M.comm_E_F]
  have hFE : M.act ⁅(sl2F (K := K)), sl2E⁆ = M.F * M.E - M.E * M.F := by
    rw [sl2_bracket_F_E, map_neg, act_H, ← M.comm_E_F]; abel
  have hHE : M.act ⁅(sl2H (K := K)), sl2E⁆ = M.H * M.E - M.E * M.H := by
    rw [sl2_bracket_H_E, map_smul, act_E, M.comm_H_E]
  have hEH : M.act ⁅(sl2E (K := K)), sl2H⁆ = M.E * M.H - M.H * M.E := by
    rw [sl2_bracket_E_H, map_neg, map_smul, act_E, ← M.comm_H_E]; abel
  have hHF : M.act ⁅(sl2H (K := K)), sl2F⁆ = M.H * M.F - M.F * M.H := by
    rw [sl2_bracket_H_F, map_neg, map_smul, act_F, M.comm_H_F]
  have hFH : M.act ⁅(sl2F (K := K)), sl2H⁆ = M.F * M.H - M.H * M.F := by
    rw [sl2_bracket_F_H, map_smul, act_F]
    have := M.comm_H_F
    calc (2 : K) • M.F = -(M.H * M.F - M.F * M.H) := by rw [this, neg_neg]
      _ = M.F * M.H - M.H * M.F := by abel
  rw [sl2_decomp x, sl2_decomp y]
  simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul,
    mul_add, add_mul, smul_mul_assoc, mul_smul_comm, lie_self, map_zero,
    act_E, act_F, act_H, hEF, hFE, hHE, hEH, hHF, hFH, smul_zero, smul_sub, smul_add,
    smul_smul]
  have hmul : ∀ a b : K, a * b = b * a := mul_comm
  simp only [hmul (x.val 0 1) (y.val 1 0), hmul (x.val 0 1) (y.val 0 0),
    hmul (x.val 1 0) (y.val 0 0), hmul (x.val 0 1) (y.val 0 1),
    hmul (x.val 1 0) (y.val 1 0), hmul (x.val 0 0) (y.val 0 0),
    hmul (x.val 1 0) (y.val 0 1), hmul (x.val 0 0) (y.val 0 1),
    hmul (x.val 0 0) (y.val 1 0)]
  abel

/-- The Lie algebra representation `Sl2 K →ₗ⁅K⁆ Module.End K V` attached to an `Sl2Module K V`. -/
def toLieHom (M : Sl2Module K V) : Sl2 K →ₗ⁅K⁆ Module.End K V where
  toLinearMap := M.act
  map_lie' {x y} := M.act_lie x y

@[simp]
lemma toLieHom_apply (M : Sl2Module K V) (x : Sl2 K) : M.toLieHom x = M.act x := rfl

/-- Construct an `Sl2Module K V` from any Lie algebra representation
`ρ : Sl2 K →ₗ⁅K⁆ Module.End K V`. -/
def ofLieHom (ρ : Sl2 K →ₗ⁅K⁆ Module.End K V) : Sl2Module K V where
  E := ρ sl2E
  F := ρ sl2F
  H := ρ sl2H
  comm_H_E := by
    have h := ρ.map_lie sl2H sl2E
    rw [sl2_bracket_H_E, map_smul] at h
    exact h.symm
  comm_H_F := by
    have h := ρ.map_lie sl2H sl2F
    rw [sl2_bracket_H_F, map_neg, map_smul] at h
    exact h.symm
  comm_E_F := by
    have h := ρ.map_lie sl2E sl2F
    rw [sl2_bracket_E_F] at h
    exact h.symm

/-- Construct an `Sl2Module K V` from any Mathlib `LieModule K (Sl2 K) V`. -/
def ofLieModule [LieRingModule (Sl2 K) V] [LieModule K (Sl2 K) V] : Sl2Module K V :=
  ofLieHom (LieModule.toEnd K (Sl2 K) V)

/-- Canonical bijection between `Sl2Module K V` structures and Lie algebra representations
`Sl2 K →ₗ⁅K⁆ Module.End K V`. -/
def equivLieHom : Sl2Module K V ≃ (Sl2 K →ₗ⁅K⁆ Module.End K V) where
  toFun := toLieHom
  invFun := ofLieHom
  left_inv M := Sl2Module.ext (by simp [ofLieHom]) (by simp [ofLieHom]) (by simp [ofLieHom])
  right_inv ρ := by
    apply LieHom.ext
    intro x
    change (ofLieHom ρ).act x = ρ x
    rw [sl2_decomp x]
    simp [map_add, map_smul, ofLieHom]

lemma act_lie_apply (M : Sl2Module K V) (x y : Sl2 K) (v : V) :
    M.act ⁅x, y⁆ v = M.act x (M.act y v) - M.act y (M.act x v) := by
  have h := congr_arg (fun f : Module.End K V => f v) (M.act_lie x y)
  simpa [mul_apply_eq_comp] using h

/-- The trivial `Sl2Module K V` where `E = F = H = 0`. -/
def trivial (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] : Sl2Module K V where
  E := 0
  F := 0
  H := 0
  comm_H_E := by simp
  comm_H_F := by simp
  comm_E_F := by simp

@[simp]
lemma trivial_act (x : Sl2 K) : (trivial K V).act x = 0 := by
  rw [sl2_decomp x]; simp [trivial]

/-- The 3-dimensional adjoint `Sl2Module K (Sl2 K)` via `LieAlgebra.ad`. -/
def adjoint (K : Type*) [CommRing K] : Sl2Module K (Sl2 K) :=
  ofLieHom (LieAlgebra.ad K (Sl2 K))

/-- Internal Hom `Sl2Module` on `V →ₗ[K] W`: `(X · f)(v) = N.X (f v) - f (M.X v)`. -/
def hom (M : Sl2Module K V) (N : Sl2Module K W) : Sl2Module K (V →ₗ[K] W) where
  E :=
    { toFun := fun f => N.E.comp f - f.comp M.E
      map_add' := fun f g => by ext v; simp [sub_eq_add_neg]; abel
      map_smul' := fun c f => by ext v; simp [smul_sub] }
  F :=
    { toFun := fun f => N.F.comp f - f.comp M.F
      map_add' := fun f g => by ext v; simp [sub_eq_add_neg]; abel
      map_smul' := fun c f => by ext v; simp [smul_sub] }
  H :=
    { toFun := fun f => N.H.comp f - f.comp M.H
      map_add' := fun f g => by ext v; simp [sub_eq_add_neg]; abel
      map_smul' := fun c f => by ext v; simp [smul_sub] }
  comm_H_E := by
    ext f v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, map_sub]
    rw [N.HE_apply, M.HE_apply, map_add, map_smul]
    simp only [smul_sub]
    abel
  comm_H_F := by
    ext f v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply,
      LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, map_sub]
    rw [N.HF_apply, M.HF_apply, map_sub, map_smul]
    simp only [smul_sub]
    abel
  comm_E_F := by
    ext f v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, map_sub]
    rw [N.EF_apply, M.EF_apply, map_add]
    abel

lemma hom_act_apply (M : Sl2Module K V) (N : Sl2Module K W) (x : Sl2 K) (f : V →ₗ[K] W) (v : V) :
    (M.hom N).act x f v = N.act x (f v) - f (M.act x v) := by
  rw [sl2_decomp x]
  simp only [map_add, map_smul, act_E, act_F, act_H, LinearMap.add_apply, LinearMap.smul_apply]
  change (x.val 0 1) • (N.E (f v) - f (M.E v)) + (x.val 1 0) • (N.F (f v) - f (M.F v)) +
    (x.val 0 0) • (N.H (f v) - f (M.H v)) = _
  simp only [smul_sub]
  abel

end Basic

end Sl2Module

/-! ### Morphisms (`Sl2Hom`) and Submodules (`Sl2Submodule`) -/

/-- A morphism of `sl₂`-modules: a `K`-linear map intertwining `E`, `F`, and `H`. -/
structure Sl2Hom {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (M : Sl2Module K V) (N : Sl2Module K W) where
  /-- Underlying `K`-linear map. -/
  toLinearMap : V →ₗ[K] W
  /-- Intertwining with `E`. -/
  map_E : ∀ v, toLinearMap (M.E v) = N.E (toLinearMap v)
  /-- Intertwining with `F`. -/
  map_F : ∀ v, toLinearMap (M.F v) = N.F (toLinearMap v)
  /-- Intertwining with `H`. -/
  map_H : ∀ v, toLinearMap (M.H v) = N.H (toLinearMap v)

namespace Sl2Hom

variable {K V W U : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]

instance {M : Sl2Module K V} {N : Sl2Module K W} : CoeFun (Sl2Hom M N) (fun _ => V → W) :=
  ⟨fun f => f.toLinearMap⟩

@[ext]
lemma ext {M : Sl2Module K V} {N : Sl2Module K W} {f g : Sl2Hom M N}
    (h : ∀ v, f v = g v) : f = g := by
  cases f; cases g; simp only [mk.injEq]; ext v; exact h v

lemma map_act {M : Sl2Module K V} {N : Sl2Module K W} (f : Sl2Hom M N) (x : Sl2 K) (v : V) :
    f (M.act x v) = N.act x (f v) := by
  rw [sl2_decomp x]
  simp only [map_add, map_smul, Sl2Module.act_E, Sl2Module.act_F, Sl2Module.act_H,
    LinearMap.add_apply, LinearMap.smul_apply]
  change (x.val 0 1) • f (M.E v) + (x.val 1 0) • f (M.F v) + (x.val 0 0) • f (M.H v) =
    (x.val 0 1) • N.E (f v) + (x.val 1 0) • N.F (f v) + (x.val 0 0) • N.H (f v)
  rw [f.map_E, f.map_F, f.map_H]

/-- Identity `Sl2Hom`. -/
def id (M : Sl2Module K V) : Sl2Hom M M where
  toLinearMap := LinearMap.id
  map_E _ := rfl
  map_F _ := rfl
  map_H _ := rfl

/-- Composition of `Sl2Hom`s. -/
def comp {M : Sl2Module K V} {N : Sl2Module K W} {P : Sl2Module K U}
    (g : Sl2Hom N P) (f : Sl2Hom M N) : Sl2Hom M P where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_E v := by simp [f.map_E, g.map_E]
  map_F v := by simp [f.map_F, g.map_F]
  map_H v := by simp [f.map_H, g.map_H]

end Sl2Hom

/-- An `sl₂`-submodule: a `K`-submodule preserved by `E`, `F`, and `H`. -/
structure Sl2Submodule {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (M : Sl2Module K V) where
  /-- Underlying `K`-submodule. -/
  toSubmodule : Submodule K V
  /-- Closure under `E`. -/
  map_E_mem : ∀ ⦃v⦄, v ∈ toSubmodule → M.E v ∈ toSubmodule
  /-- Closure under `F`. -/
  map_F_mem : ∀ ⦃v⦄, v ∈ toSubmodule → M.F v ∈ toSubmodule
  /-- Closure under `H`. -/
  map_H_mem : ∀ ⦃v⦄, v ∈ toSubmodule → M.H v ∈ toSubmodule

namespace Sl2Submodule

variable {K V W : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

instance {M : Sl2Module K V} : SetLike (Sl2Submodule M) V where
  coe S := S.toSubmodule
  coe_injective S₁ S₂ h := by
    cases S₁; cases S₂; congr; exact SetLike.coe_injective h

@[ext]
lemma ext {M : Sl2Module K V} {S₁ S₂ : Sl2Submodule M} (h : S₁.toSubmodule = S₂.toSubmodule) :
    S₁ = S₂ := by
  cases S₁; cases S₂; congr

lemma mem_iff {M : Sl2Module K V} {S : Sl2Submodule M} {v : V} :
    v ∈ S ↔ v ∈ S.toSubmodule := Iff.rfl

lemma map_act_mem {M : Sl2Module K V} (S : Sl2Submodule M) (x : Sl2 K) {v : V} (hv : v ∈ S) :
    M.act x v ∈ S := by
  rw [sl2_decomp x]
  simp only [map_add, map_smul, Sl2Module.act_E, Sl2Module.act_F, Sl2Module.act_H,
    LinearMap.add_apply, LinearMap.smul_apply]
  exact S.toSubmodule.add_mem
    (S.toSubmodule.add_mem (S.toSubmodule.smul_mem _ (S.map_E_mem hv))
      (S.toSubmodule.smul_mem _ (S.map_F_mem hv)))
    (S.toSubmodule.smul_mem _ (S.map_H_mem hv))

/-- Induced `Sl2Module` structure on an `Sl2Submodule`. -/
def toSl2Module {M : Sl2Module K V} (S : Sl2Submodule M) : Sl2Module K S.toSubmodule where
  E := M.E.restrict S.map_E_mem
  F := M.F.restrict S.map_F_mem
  H := M.H.restrict S.map_H_mem
  comm_H_E := by
    ext ⟨v, hv⟩
    simpa [mul_apply_eq_comp] using congr_arg (fun f : Module.End K V => f v) M.comm_H_E
  comm_H_F := by
    ext ⟨v, hv⟩
    simpa [mul_apply_eq_comp] using congr_arg (fun f : Module.End K V => f v) M.comm_H_F
  comm_E_F := by
    ext ⟨v, hv⟩
    simpa [mul_apply_eq_comp] using congr_arg (fun f : Module.End K V => f v) M.comm_E_F

/-- Canonical `Sl2Hom` inclusion of an `Sl2Submodule` into the ambient module. -/
def subtype {M : Sl2Module K V} (S : Sl2Submodule M) : Sl2Hom S.toSl2Module M where
  toLinearMap := S.toSubmodule.subtype
  map_E _ := rfl
  map_F _ := rfl
  map_H _ := rfl

lemma toSl2Module_act_coe {M : Sl2Module K V} (S : Sl2Submodule M) (x : Sl2 K)
    (v : S.toSubmodule) : ((S.toSl2Module.act x v) : V) = M.act x v.val := by
  exact S.subtype.map_act x v

/-- Induced `Sl2Module` structure on the quotient `V ⧸ S.toSubmodule`. -/
def quotientModule {M : Sl2Module K V} (S : Sl2Submodule M) :
    Sl2Module K (V ⧸ S.toSubmodule) where
  E := Submodule.mapQ S.toSubmodule S.toSubmodule M.E (fun _ hv => S.map_E_mem hv)
  F := Submodule.mapQ S.toSubmodule S.toSubmodule M.F (fun _ hv => S.map_F_mem hv)
  H := Submodule.mapQ S.toSubmodule S.toSubmodule M.H (fun _ hv => S.map_H_mem hv)
  comm_H_E := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on S.toSubmodule q fun v => ?_
    have h := congr_arg (fun f : Module.End K V => S.toSubmodule.mkQ (f v)) M.comm_H_E
    simpa [mul_apply_eq_comp] using h
  comm_H_F := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on S.toSubmodule q fun v => ?_
    have h := congr_arg (fun f : Module.End K V => S.toSubmodule.mkQ (f v)) M.comm_H_F
    simpa [mul_apply_eq_comp] using h
  comm_E_F := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on S.toSubmodule q fun v => ?_
    have h := congr_arg (fun f : Module.End K V => S.toSubmodule.mkQ (f v)) M.comm_E_F
    simpa [mul_apply_eq_comp] using h

/-- Canonical quotient projection `Sl2Hom M S.quotientModule`. -/
def mkQ {M : Sl2Module K V} (S : Sl2Submodule M) : Sl2Hom M S.quotientModule where
  toLinearMap := S.toSubmodule.mkQ
  map_E _ := rfl
  map_F _ := rfl
  map_H _ := rfl

/-- Zero `Sl2Submodule`. -/
def bot (M : Sl2Module K V) : Sl2Submodule M where
  toSubmodule := ⊥
  map_E_mem := by rintro v rfl; simp
  map_F_mem := by rintro v rfl; simp
  map_H_mem := by rintro v rfl; simp

/-- Top `Sl2Submodule`. -/
def top (M : Sl2Module K V) : Sl2Submodule M where
  toSubmodule := ⊤
  map_E_mem _ _ := trivial
  map_F_mem _ _ := trivial
  map_H_mem _ _ := trivial

/-- Intersection of two `Sl2Submodule`s. -/
def inf {M : Sl2Module K V} (S₁ S₂ : Sl2Submodule M) : Sl2Submodule M where
  toSubmodule := S₁.toSubmodule ⊓ S₂.toSubmodule
  map_E_mem _ h := ⟨S₁.map_E_mem h.1, S₂.map_E_mem h.2⟩
  map_F_mem _ h := ⟨S₁.map_F_mem h.1, S₂.map_F_mem h.2⟩
  map_H_mem _ h := ⟨S₁.map_H_mem h.1, S₂.map_H_mem h.2⟩

/-- Sum (supremum) of two `Sl2Submodule`s. -/
def sup {M : Sl2Module K V} (S₁ S₂ : Sl2Submodule M) : Sl2Submodule M where
  toSubmodule := S₁.toSubmodule ⊔ S₂.toSubmodule
  map_E_mem := by
    intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (S₁.map_E_mem hv₁) (S₂.map_E_mem hv₂)
  map_F_mem := by
    intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (S₁.map_F_mem hv₁) (S₂.map_F_mem hv₂)
  map_H_mem := by
    intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (S₁.map_H_mem hv₁) (S₂.map_H_mem hv₂)

/-- Kernel of an `Sl2Hom` as an `Sl2Submodule`. -/
def ker {M : Sl2Module K V} {N : Sl2Module K W} (f : Sl2Hom M N) : Sl2Submodule M where
  toSubmodule := LinearMap.ker f.toLinearMap
  map_E_mem v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    change f (M.E v) = 0
    rw [f.map_E, hv, map_zero]
  map_F_mem v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    change f (M.F v) = 0
    rw [f.map_F, hv, map_zero]
  map_H_mem v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    change f (M.H v) = 0
    rw [f.map_H, hv, map_zero]

/-- Range of an `Sl2Hom` as an `Sl2Submodule`. -/
def range {M : Sl2Module K V} {N : Sl2Module K W} (f : Sl2Hom M N) : Sl2Submodule N where
  toSubmodule := LinearMap.range f.toLinearMap
  map_E_mem := by rintro _ ⟨v, rfl⟩; exact ⟨M.E v, f.map_E v⟩
  map_F_mem := by rintro _ ⟨v, rfl⟩; exact ⟨M.F v, f.map_F v⟩
  map_H_mem := by rintro _ ⟨v, rfl⟩; exact ⟨M.H v, f.map_H v⟩

end Sl2Submodule

namespace Sl2Module

variable {K V W : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/-- The `sl₂`-invariant subspace `ker E ⊓ ker F ⊓ ker H`. -/
def invariants (M : Sl2Module K V) : Sl2Submodule M where
  toSubmodule := LinearMap.ker M.E ⊓ LinearMap.ker M.F ⊓ LinearMap.ker M.H
  map_E_mem v hv := by
    have hE : M.E v = 0 := hv.1.1
    rw [hE]
    exact ⟨⟨map_zero _, map_zero _⟩, map_zero _⟩
  map_F_mem v hv := by
    have hF : M.F v = 0 := hv.1.2
    rw [hF]
    exact ⟨⟨map_zero _, map_zero _⟩, map_zero _⟩
  map_H_mem v hv := by
    have hH : M.H v = 0 := hv.2
    rw [hH]
    exact ⟨⟨map_zero _, map_zero _⟩, map_zero _⟩

lemma mem_invariants_iff (M : Sl2Module K V) {v : V} :
    v ∈ M.invariants ↔ M.E v = 0 ∧ M.F v = 0 ∧ M.H v = 0 := by
  change (v ∈ LinearMap.ker M.E ∧ v ∈ LinearMap.ker M.F) ∧ v ∈ LinearMap.ker M.H ↔ _
  simp [and_assoc]

lemma mem_invariants_iff_forall_act (M : Sl2Module K V) {v : V} :
    v ∈ M.invariants ↔ ∀ x : Sl2 K, M.act x v = 0 := by
  rw [mem_invariants_iff]
  constructor
  · rintro ⟨hE, hF, hH⟩ x
    rw [sl2_decomp x]
    simp [map_add, map_smul, hE, hF, hH]
  · intro h
    exact ⟨by simpa using h sl2E, by simpa using h sl2F, by simpa using h sl2H⟩

lemma invariants_toSl2Module_act (M : Sl2Module K V) (x : Sl2 K) (v : M.invariants.toSubmodule) :
    M.invariants.toSl2Module.act x v = 0 := by
  apply Subtype.ext
  rw [Sl2Submodule.toSl2Module_act_coe]
  exact (M.mem_invariants_iff_forall_act.mp v.property) x


end Sl2Module

end ExoticS4.Sl2WhiteheadLevi
