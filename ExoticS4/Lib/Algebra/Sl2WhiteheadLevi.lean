/-
Cartier–Levi splitting for abelian extensions of `sl₂`, Malcev–Harish-Chandra uniqueness, and
first-jet representation rigidity over any field of characteristic zero.
-/
module

public import ExoticS4.Lib.Algebra.Sl2WhiteheadWeyl
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cartier–Levi Splitting and First-Jet Rigidity for `sl₂`

Continuing `ExoticS4.Lib.Algebra.Sl2WhiteheadWeyl` (Paper X §8.3, l.5097; §8.6, l.5622):

* **Cartier–Levi Splitting & Malcev–Harish-Chandra Uniqueness
  (`levi_splitting_abelian_extension`, `levi_section_unique_up_to_exp_ad`)**:
  any Lie algebra extension `0 → A → g → sl₂ → 0` with finite-dimensional abelian kernel `A`
  admits a Lie algebra section `s : Sl2 K →ₗ⁅K⁆ g`, unique up to conjugation by `expAd π b`.
* **First-Jet Representation Rigidity (`firstJet_section_conjugate_to_const`)**:
  any first-order dual-numbers deformation `ρ_ε(x) = ρ₀(x) + ε δ(x)` of a finite-dimensional
  `sl₂`-representation `ρ₀` is conjugate by `1 + ε A` (`A ∈ End K V`) to the constant
  representation `ρ₀`.
-/

@[expose] public noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ExoticS4.Sl2WhiteheadLevi

/-! ### Section 7: Cartier–Levi Splitting & Malcev–Harish-Chandra Uniqueness -/

section ExpAd

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]

/-- For an abelian ideal `ker π` of `g`, `exp(ad_b) : y ↦ y + ⁅b, y⁆` is a Lie algebra
automorphism of `g`. -/
def expAd (π : g →ₗ⁅K⁆ Sl2 K) (hAb : ∀ a ∈ π.ker, ∀ b ∈ π.ker, ⁅a, b⁆ = 0)
    (b : π.ker) : g ≃ₗ⁅K⁆ g where
  toFun y := y + ⁅b.val, y⁆
  map_add' y₁ y₂ := by rw [lie_add]; abel
  map_smul' c y := by simp [lie_smul]
  map_lie' {y₁ y₂} := by
    have hmem : ∀ z : g, ⁅b.val, z⁆ ∈ π.ker := fun z => by
      rw [← lie_skew]
      exact π.ker.neg_mem (π.ker.lie_mem b.property)
    have h12 : ⁅⁅b.val, y₁⁆, ⁅b.val, y₂⁆⁆ = 0 := hAb _ (hmem y₁) _ (hmem y₂)
    rw [add_lie, lie_add, lie_add, h12, add_zero, leibniz_lie]
    abel
  invFun y := y + ⁅-b.val, y⁆
  left_inv y := by
    dsimp only
    have h1 : ⁅b.val, y⁆ ∈ π.ker := by
      rw [← lie_skew]
      exact π.ker.neg_mem (π.ker.lie_mem b.property)
    have h2 : ⁅b.val, ⁅b.val, y⁆⁆ = 0 := hAb _ b.property _ h1
    rw [neg_lie, lie_add, h2, add_zero, add_neg_cancel_right]
  right_inv y := by
    dsimp only
    have h1 : ⁅b.val, y⁆ ∈ π.ker := by
      rw [← lie_skew]
      exact π.ker.neg_mem (π.ker.lie_mem b.property)
    have h2 : ⁅b.val, ⁅b.val, y⁆⁆ = 0 := hAb _ b.property _ h1
    rw [neg_lie, lie_add, lie_neg, h2, neg_zero, add_zero, neg_add_cancel_right]

@[simp]
lemma expAd_apply (π : g →ₗ⁅K⁆ Sl2 K) (hAb : ∀ a ∈ π.ker, ∀ b ∈ π.ker, ⁅a, b⁆ = 0)
    (b : π.ker) (y : g) : expAd π hAb b y = y + ⁅b.val, y⁆ := rfl

lemma map_expAd (π : g →ₗ⁅K⁆ Sl2 K) (hAb : ∀ a ∈ π.ker, ∀ b ∈ π.ker, ⁅a, b⁆ = 0)
    (b : π.ker) (y : g) : π (expAd π hAb b y) = π y := by
  have hb : π b.val = 0 := b.property
  simp [expAd_apply, map_add, hb]

end ExpAd

section LeviSplitting

variable {K g : Type*} [Field K] [CharZero K]
variable [LieRing g] [LieAlgebra K g]

/-- **Cartier–Levi Splitting for abelian extensions of `sl₂`**: any surjective Lie algebra
homomorphism `π : g →ₗ⁅K⁆ Sl2 K` with finite-dimensional abelian kernel admits a Lie algebra
section `s : Sl2 K →ₗ⁅K⁆ g` (`π ∘ s = id`). -/
theorem levi_splitting_abelian_extension
    (π : g →ₗ⁅K⁆ Sl2 K) (hsurj : Function.Surjective π)
    (hAb : ∀ a ∈ π.ker, ∀ b ∈ π.ker, ⁅a, b⁆ = 0)
    [FiniteDimensional K π.ker] :
    ∃ s : Sl2 K →ₗ⁅K⁆ g, ∀ x : Sl2 K, π (s x) = x := by
  obtain ⟨e₀, he₀⟩ := hsurj sl2E
  obtain ⟨f₀, hf₀⟩ := hsurj sl2F
  obtain ⟨h₀, hh₀⟩ := hsurj sl2H
  let s₀ : Sl2 K →ₗ[K] g := sl2LinearMap e₀ f₀ h₀
  have hs₀_sec : ∀ x : Sl2 K, π (s₀ x) = x := by
    intro x
    rw [sl2_decomp x]
    simp only [s₀, map_add, map_smul, sl2LinearMap_E, sl2LinearMap_F, sl2LinearMap_H,
      he₀, hf₀, hh₀]
  have hcurv_mem : ∀ x y : Sl2 K, ⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆ ∈ π.ker := by
    intro x y
    change π (⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆) = 0
    rw [map_sub, LieHom.map_lie, hs₀_sec, hs₀_sec, hs₀_sec, sub_self]
  let adOp (z : g) : Module.End K π.ker :=
    { toFun := fun a => ⟨⁅z, a.val⁆, π.ker.lie_mem a.property⟩
      map_add' := fun a b => Subtype.ext (lie_add z a.val b.val)
      map_smul' := fun c a => Subtype.ext (lie_smul c z a.val) }
  have had_comm : ∀ x y : Sl2 K, adOp (s₀ x) * adOp (s₀ y) - adOp (s₀ y) * adOp (s₀ x) =
      adOp (s₀ ⁅x, y⁆) := by
    intro x y
    ext a
    change ⁅s₀ x, ⁅s₀ y, a.val⁆⁆ - ⁅s₀ y, ⁅s₀ x, a.val⁆⁆ = ⁅s₀ ⁅x, y⁆, a.val⁆
    rw [← lie_lie (s₀ x) (s₀ y) a.val]
    have hdiff : ⁅⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆, a.val⁆ = 0 := hAb _ (hcurv_mem x y) _ a.property
    rw [sub_lie] at hdiff
    exact sub_eq_zero.mp hdiff
  let Amod : Sl2Module K π.ker :=
    { E := adOp e₀
      F := adOp f₀
      H := adOp h₀
      comm_H_E := by
        have h := had_comm sl2H sl2E
        rw [sl2_bracket_H_E, map_smul] at h
        ext a
        simpa [s₀, adOp, smul_lie] using congr_arg (fun T : Module.End K π.ker => (T a).val) h
      comm_H_F := by
        have h := had_comm sl2H sl2F
        rw [sl2_bracket_H_F, map_neg, map_smul] at h
        ext a
        simpa [s₀, adOp, neg_lie, smul_lie] using
          congr_arg (fun T : Module.End K π.ker => (T a).val) h
      comm_E_F := by
        have h := had_comm sl2E sl2F
        rw [sl2_bracket_E_F] at h
        simpa [s₀, adOp] using h }
  have hAmod_act : ∀ (x : Sl2 K) (a : π.ker), (Amod.act x a).val = ⁅s₀ x, a.val⁆ := by
    intro x a
    rw [sl2_decomp x]
    simp only [map_add, map_smul, Sl2Module.act_E, Sl2Module.act_F, Sl2Module.act_H,
      LinearMap.add_apply, LinearMap.smul_apply, s₀, sl2LinearMap_E, sl2LinearMap_F,
      sl2LinearMap_H, add_lie, smul_lie]
    rfl
  let ω : Sl2TwoCochain K π.ker :=
    { toBilin :=
        { toFun := fun x =>
            { toFun := fun y => ⟨⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆, hcurv_mem x y⟩
              map_add' := fun y₁ y₂ => Subtype.ext (by simp [lie_add, map_add]; abel)
              map_smul' := fun c y => Subtype.ext (by simp [lie_smul, map_smul, smul_sub]) }
          map_add' := fun x₁ x₂ => by ext y; simp [add_lie, map_add]; abel
          map_smul' := fun c x => by ext y; simp [smul_lie, map_smul, smul_sub] }
      alt := fun x => Subtype.ext (by simp) }
  have hω : ω ∈ Z2 Amod := by
    intro x y z
    apply Subtype.ext
    simp only [LieSubmodule.coe_add, LieSubmodule.coe_sub, ZeroMemClass.coe_zero, hAmod_act]
    change ⁅s₀ x, ⁅s₀ y, s₀ z⁆ - s₀ ⁅y, z⁆⁆ + ⁅s₀ y, ⁅s₀ z, s₀ x⁆ - s₀ ⁅z, x⁆⁆ +
      ⁅s₀ z, ⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆⁆ -
      (⁅s₀ ⁅x, y⁆, s₀ z⁆ - s₀ ⁅⁅x, y⁆, z⁆) -
      (⁅s₀ ⁅y, z⁆, s₀ x⁆ - s₀ ⁅⁅y, z⁆, x⁆) -
      (⁅s₀ ⁅z, x⁆, s₀ y⁆ - s₀ ⁅⁅z, x⁆, y⁆) = 0
    simp only [lie_sub]
    rw [← lie_skew (s₀ ⁅x, y⁆) (s₀ z), ← lie_skew (s₀ ⁅y, z⁆) (s₀ x),
      ← lie_skew (s₀ ⁅z, x⁆) (s₀ y)]
    have hjac_g : ⁅s₀ x, ⁅s₀ y, s₀ z⁆⁆ + ⁅s₀ y, ⁅s₀ z, s₀ x⁆⁆ + ⁅s₀ z, ⁅s₀ x, s₀ y⁆⁆ = 0 :=
      lie_jacobi (s₀ x) (s₀ y) (s₀ z)
    have hjac_sl : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      have h := lie_jacobi x y z
      rw [← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y, ← lie_skew ⁅x, y⁆ z]
      have h2 : -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) = 0 := by rw [h, neg_zero]
      convert h2 using 1; abel
    have hs0_jac : s₀ ⁅⁅x, y⁆, z⁆ + s₀ ⁅⁅y, z⁆, x⁆ + s₀ ⁅⁅z, x⁆, y⁆ = 0 := by
      rw [← map_add, ← map_add, hjac_sl, map_zero]
    calc
      ⁅s₀ x, ⁅s₀ y, s₀ z⁆⁆ - ⁅s₀ x, s₀ ⁅y, z⁆⁆ +
        (⁅s₀ y, ⁅s₀ z, s₀ x⁆⁆ - ⁅s₀ y, s₀ ⁅z, x⁆⁆) +
        (⁅s₀ z, ⁅s₀ x, s₀ y⁆⁆ - ⁅s₀ z, s₀ ⁅x, y⁆⁆) -
        (-(⁅s₀ z, s₀ ⁅x, y⁆⁆) - s₀ ⁅⁅x, y⁆, z⁆) -
        (-(⁅s₀ x, s₀ ⁅y, z⁆⁆) - s₀ ⁅⁅y, z⁆, x⁆) -
        (-(⁅s₀ y, s₀ ⁅z, x⁆⁆) - s₀ ⁅⁅z, x⁆, y⁆)
        = (⁅s₀ x, ⁅s₀ y, s₀ z⁆⁆ + ⁅s₀ y, ⁅s₀ z, s₀ x⁆⁆ + ⁅s₀ z, ⁅s₀ x, s₀ y⁆⁆) +
          (s₀ ⁅⁅x, y⁆, z⁆ + s₀ ⁅⁅y, z⁆, x⁆ + s₀ ⁅⁅z, x⁆, y⁆) := by abel
      _ = 0 := by rw [hjac_g, hs0_jac, add_zero]
  obtain ⟨f, hf⟩ := exists_coboundary_of_isTwoCocycle Amod hω
  let sLin : Sl2 K →ₗ[K] g := s₀ - π.ker.toSubmodule.subtype.comp f
  refine ⟨⟨sLin, fun {x y} => ?_⟩, fun x => ?_⟩
  · have hxy := congr_arg Subtype.val (congr_arg (fun c : Sl2TwoCochain K π.ker => c x y) hf)
    simp only [d1_apply, LieSubmodule.coe_sub, hAmod_act] at hxy
    change ⁅s₀ x, (f y).val⁆ - ⁅s₀ y, (f x).val⁆ - (f ⁅x, y⁆).val = ⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆ at hxy
    change s₀ ⁅x, y⁆ - (f ⁅x, y⁆).val = ⁅s₀ x - (f x).val, s₀ y - (f y).val⁆
    rw [sub_lie, lie_sub, lie_sub, hAb _ (f x).property _ (f y).property, sub_zero,
      ← lie_skew (f x).val (s₀ y)]
    calc s₀ ⁅x, y⁆ - (f ⁅x, y⁆).val
        = ⁅s₀ x, s₀ y⁆ - ⁅s₀ x, (f y).val⁆ - -(⁅s₀ y, (f x).val⁆) +
            ((⁅s₀ x, (f y).val⁆ - ⁅s₀ y, (f x).val⁆ - (f ⁅x, y⁆).val) -
              (⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆)) := by abel
      _ = ⁅s₀ x, s₀ y⁆ - ⁅s₀ x, (f y).val⁆ - -(⁅s₀ y, (f x).val⁆) := by rw [hxy, sub_self, add_zero]
  · change π (s₀ x - (f x).val) = x
    have hf0 : π (f x).val = 0 := (f x).property
    rw [map_sub, hs₀_sec, hf0, sub_zero]

/-- **Malcev–Harish-Chandra Uniqueness for abelian extensions of `sl₂`**: any two Lie algebra
sections `s₁, s₂ : Sl2 K →ₗ⁅K⁆ g` of `π : g →ₗ⁅K⁆ Sl2 K` are conjugate by `expAd π hAb b`
for some `b ∈ π.ker`. -/
theorem levi_section_unique_up_to_exp_ad
    (π : g →ₗ⁅K⁆ Sl2 K)
    (hAb : ∀ a ∈ π.ker, ∀ b ∈ π.ker, ⁅a, b⁆ = 0)
    [FiniteDimensional K π.ker]
    (s₁ s₂ : Sl2 K →ₗ⁅K⁆ g)
    (hs₁ : ∀ x, π (s₁ x) = x) (hs₂ : ∀ x, π (s₂ x) = x) :
    ∃ b : π.ker, ∀ x : Sl2 K, expAd π hAb b (s₁ x) = s₂ x := by
  let adOp (z : g) : Module.End K π.ker :=
    { toFun := fun a => ⟨⁅z, a.val⁆, π.ker.lie_mem a.property⟩
      map_add' := fun a b => Subtype.ext (lie_add z a.val b.val)
      map_smul' := fun c a => Subtype.ext (lie_smul c z a.val) }
  have had_comm : ∀ x y : Sl2 K, adOp (s₁ x) * adOp (s₁ y) - adOp (s₁ y) * adOp (s₁ x) =
      adOp (s₁ ⁅x, y⁆) := by
    intro x y
    ext a
    change ⁅s₁ x, ⁅s₁ y, a.val⁆⁆ - ⁅s₁ y, ⁅s₁ x, a.val⁆⁆ = ⁅s₁ ⁅x, y⁆, a.val⁆
    rw [LieHom.map_lie, ← lie_lie (s₁ x) (s₁ y) a.val]
  let Amod : Sl2Module K π.ker :=
    { E := adOp (s₁ sl2E)
      F := adOp (s₁ sl2F)
      H := adOp (s₁ sl2H)
      comm_H_E := by
        have h := had_comm sl2H sl2E
        rw [sl2_bracket_H_E, map_smul] at h
        ext a
        simpa [adOp, smul_lie] using congr_arg (fun T : Module.End K π.ker => (T a).val) h
      comm_H_F := by
        have h := had_comm sl2H sl2F
        rw [sl2_bracket_H_F, map_neg, map_smul] at h
        ext a
        simpa [adOp, neg_lie, smul_lie] using
          congr_arg (fun T : Module.End K π.ker => (T a).val) h
      comm_E_F := by
        have h := had_comm sl2E sl2F
        rw [sl2_bracket_E_F] at h
        simpa [adOp] using h }
  have hAmod_act : ∀ (x : Sl2 K) (a : π.ker), (Amod.act x a).val = ⁅s₁ x, a.val⁆ := by
    intro x a
    rw [sl2_decomp x]
    simp only [map_add, map_smul, Sl2Module.act_E, Sl2Module.act_F, Sl2Module.act_H,
      LinearMap.add_apply, LinearMap.smul_apply, add_lie, smul_lie]
    rfl
  have hdiff_mem : ∀ x : Sl2 K, s₂ x - s₁ x ∈ π.ker := by
    intro x
    change π (s₂ x - s₁ x) = 0
    rw [map_sub, hs₁, hs₂, sub_self]
  let d : Sl2 K →ₗ[K] π.ker :=
    { toFun := fun x => ⟨s₂ x - s₁ x, hdiff_mem x⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun c x => Subtype.ext (by simp [map_smul, smul_sub]) }
  have hd : d ∈ Z1 Amod := by
    intro x y
    apply Subtype.ext
    simp only [LieSubmodule.coe_sub, hAmod_act]
    change s₂ ⁅x, y⁆ - s₁ ⁅x, y⁆ = ⁅s₁ x, s₂ y - s₁ y⁆ - ⁅s₁ y, s₂ x - s₁ x⁆
    rw [LieHom.map_lie, LieHom.map_lie]
    have h0 : ⁅s₂ x - s₁ x, s₂ y - s₁ y⁆ = 0 := hAb _ (hdiff_mem x) _ (hdiff_mem y)
    have hs2 : s₂ x = s₁ x + (s₂ x - s₁ x) := (add_sub_cancel _ _).symm
    have hs2y : s₂ y = s₁ y + (s₂ y - s₁ y) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hs2, hs2y]
    rw [add_lie, lie_add, lie_add, h0, add_zero, ← lie_skew (s₁ y) (s₂ x - s₁ x)]
    abel
  obtain ⟨a, ha⟩ := exists_coboundary_of_isOneCocycle Amod hd
  refine ⟨-a, fun x => ?_⟩
  have hx := congr_arg Subtype.val (ha x)
  rw [hAmod_act] at hx
  change s₂ x - s₁ x = ⁅s₁ x, a.val⁆ at hx
  rw [expAd_apply, LieSubmodule.coe_neg, neg_lie, ← lie_skew a.val (s₁ x), neg_neg, ← hx]
  abel

end LeviSplitting

/-! ### Section 8: First-Jet Representation Rigidity (Paper X §8.3 / §8.6) -/

/-- First-order dual-numbers endomorphism ring `End(V)[ε]/(ε²)`, represented as pairs `(a, b)`
with multiplication `(a, b) * (c, d) = (a * c, a * d + b * c)`. -/
@[ext]
structure DualEnd (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] where
  /-- Constant (order-0) endomorphism. -/
  fst : Module.End K V
  /-- Infinitesimal (order-1, `ε`-coefficient) endomorphism. -/
  snd : Module.End K V

namespace DualEnd

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Multiplication in `End(V)[ε]/(ε²)`: `(a + ε b)(c + ε d) = a c + ε (a d + b c)`. -/
def mul (x y : DualEnd K V) : DualEnd K V :=
  ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩

/-- The dual-numbers unit `1 + ε A`. -/
def oneAddEps (A : Module.End K V) : DualEnd K V := ⟨1, A⟩

/-- The inverse unit `1 - ε A` of `1 + ε A`. -/
def oneSubEps (A : Module.End K V) : DualEnd K V := ⟨1, -A⟩

lemma mul_oneAddEps_oneSubEps (A : Module.End K V) :
    mul (oneAddEps A) (oneSubEps A) = ⟨1, 0⟩ := by
  ext <;> simp [mul, oneAddEps, oneSubEps]

lemma mul_oneSubEps_oneAddEps (A : Module.End K V) :
    mul (oneSubEps A) (oneAddEps A) = ⟨1, 0⟩ := by
  ext <;> simp [mul, oneAddEps, oneSubEps]

lemma conj_const (A B : Module.End K V) :
    mul (mul (oneAddEps A) ⟨B, 0⟩) (oneSubEps A) = ⟨B, A * B - B * A⟩ := by
  ext <;> simp [mul, oneAddEps, oneSubEps, sub_eq_add_neg, add_comm]

end DualEnd

section FirstJetRigidity

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **First-Jet Representation Rigidity (Paper X §8.3 / §8.6)**: any first-order dual-numbers
deformation `ρ_ε(x) = ρ₀(x) + ε δ(x)` of a finite-dimensional `sl₂`-representation `ρ₀` over
`[Field K] [CharZero K]` is conjugate by `1 + ε A` (`A ∈ End K V`) to the constant
representation `ρ₀`. -/
theorem firstJet_section_conjugate_to_const [FiniteDimensional K V]
    (ρ₀ : Sl2 K →ₗ⁅K⁆ Module.End K V)
    (δ : Sl2 K →ₗ[K] Module.End K V)
    (hdef : ∀ x y : Sl2 K,
      δ ⁅x, y⁆ = (ρ₀ x * δ y - δ y * ρ₀ x) + (δ x * ρ₀ y - ρ₀ y * δ x)) :
    ∃ A : Module.End K V,
      (∀ x : Sl2 K, δ x = A * ρ₀ x - ρ₀ x * A) ∧
      (∀ x : Sl2 K,
        DualEnd.mul (DualEnd.mul (DualEnd.oneAddEps A) ⟨ρ₀ x, 0⟩) (DualEnd.oneSubEps A) =
          ⟨ρ₀ x, δ x⟩) := by
  let M := Sl2Module.ofLieHom ρ₀
  let EndM := M.hom M
  have hM_act : ∀ x : Sl2 K, M.act x = ρ₀ x := by
    intro x
    exact congr_arg (fun f : Sl2 K →ₗ⁅K⁆ Module.End K V => f x)
      (Sl2Module.equivLieHom.right_inv ρ₀)
  have hEndM_act : ∀ (x : Sl2 K) (T : Module.End K V), EndM.act x T = ρ₀ x * T - T * ρ₀ x := by
    intro x T
    ext v
    rw [Sl2Module.hom_act_apply, hM_act]
    rfl
  have hδ : δ ∈ Z1 EndM := by
    intro x y
    rw [hdef x y, hEndM_act, hEndM_act]
    abel
  obtain ⟨B, hB⟩ := exists_coboundary_of_isOneCocycle EndM hδ
  refine ⟨-B, fun x => ?_, fun x => ?_⟩
  · have hx := hB x
    rw [hEndM_act] at hx
    rw [hx]
    simp [neg_mul, mul_neg, sub_eq_add_neg, add_comm]
  · rw [DualEnd.conj_const]
    ext
    · rfl
    · have hx := hB x
      rw [hEndM_act] at hx
      rw [hx]
      simp [neg_mul, mul_neg, sub_eq_add_neg, add_comm]

end FirstJetRigidity

end ExoticS4.Sl2WhiteheadLevi
