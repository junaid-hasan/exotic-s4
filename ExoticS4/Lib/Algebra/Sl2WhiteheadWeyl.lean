/-
Whitehead's first lemma, Weyl's complete reducibility theorem, and Whitehead's second lemma for
finite-dimensional `sl₂`-modules over any field of characteristic zero.
-/
module

public import ExoticS4.Lib.Algebra.Sl2CasimirSplitting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Whitehead's First and Second Lemmas and Weyl's Complete Reducibility for `sl₂`

Continuing `ExoticS4.Lib.Algebra.Sl2CasimirSplitting` (Paper X §8.3, l.5097; §8.6, l.5622):

* **Whitehead's First Lemma (`whitehead_first_lemma`)**: `Subsingleton (H1 M)` for every
  finite-dimensional `Sl2Module K V` over `[Field K] [CharZero K]`.
* **Weyl's Complete Reducibility Theorem (`weyl_complete_reducibility`, `shortExact_splits`)**:
  every `Sl2Submodule` admits an `sl₂`-equivariant complement, and every short exact sequence
  splits `sl₂`-equivariantly.
* **Whitehead's Second Lemma (`whitehead_second_lemma`)**: `Subsingleton (H2 M)` for every
  finite-dimensional `Sl2Module K V` over `[Field K] [CharZero K]`.
-/

@[expose] public noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ExoticS4.Sl2WhiteheadLevi

/-! ### Section 4: Whitehead's First Lemma (`H¹(sl₂, V) = 0`) -/

section WhiteheadFirst

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Predicate for a 1-cocycle `d : Sl2 K →ₗ[K] V` with respect to `M : Sl2Module K V`. -/
def IsOneCocycle (M : Sl2Module K V) (d : Sl2 K →ₗ[K] V) : Prop :=
  ∀ x y : Sl2 K, d ⁅x, y⁆ = M.act x (d y) - M.act y (d x)

/-- The `K`-submodule of 1-cocycles `Z¹(sl₂, M)`. -/
def Z1 (M : Sl2Module K V) : Submodule K (Sl2 K →ₗ[K] V) where
  carrier := {d | IsOneCocycle M d}
  add_mem' := by
    intro d₁ d₂ h₁ h₂ x y
    simp only [LinearMap.add_apply, map_add, h₁ x y, h₂ x y]
    abel
  zero_mem' := by intro x y; simp
  smul_mem' := by
    intro c d h x y
    simp only [LinearMap.smul_apply, map_smul, h x y, smul_sub]

/-- The 0-coboundary differential `d⁰ : V →ₗ[K] (Sl2 K →ₗ[K] V)`. -/
def d0 (M : Sl2Module K V) : V →ₗ[K] (Sl2 K →ₗ[K] V) where
  toFun v :=
    { toFun := fun x => M.act x v
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun c x => by simp [map_smul] }
  map_add' v w := by ext x; simp
  map_smul' c v := by ext x; simp

@[simp]
lemma d0_apply (M : Sl2Module K V) (v : V) (x : Sl2 K) : d0 M v x = M.act x v := rfl

/-- The `K`-submodule of 1-coboundaries `B¹(sl₂, M)`. -/
def B1 (M : Sl2Module K V) : Submodule K (Sl2 K →ₗ[K] V) :=
  LinearMap.range (d0 M)

lemma B1_le_Z1 (M : Sl2Module K V) : B1 M ≤ Z1 M := by
  rintro _ ⟨v, rfl⟩ x y
  exact M.act_lie_apply x y v

/-- The first Lie algebra cohomology `H¹(sl₂, M) := Z¹(sl₂, M) ⧸ B¹(sl₂, M)`. -/
abbrev H1 (M : Sl2Module K V) :=
  Z1 M ⧸ (B1 M).comap (Z1 M).subtype

/-- **1-cocycle Casimir coboundary identity**: for any 1-cocycle `d ∈ Z1 M`,
`M.casimirOp (d x) = M.act x (2 • E (d F) + 2 • F (d E) + H (d H))`. -/
theorem casimir_cocycle1_identity (M : Sl2Module K V) {d : Sl2 K →ₗ[K] V} (hd : d ∈ Z1 M)
    (x : Sl2 K) :
    M.casimirOp (d x) =
      M.act x ((2 : K) • M.E (d sl2F) + (2 : K) • M.F (d sl2E) + M.H (d sl2H)) := by
  set w := (2 : K) • M.E (d sl2F) + (2 : K) • M.F (d sl2E) + M.H (d sl2H)
  have hHE_d : M.E (d sl2H) = M.H (d sl2E) - (2 : K) • d sl2E := by
    have h := hd sl2H sl2E
    rw [sl2_bracket_H_E, map_smul, M.act_H, M.act_E] at h
    calc M.E (d sl2H) = M.H (d sl2E) - (M.H (d sl2E) - M.E (d sl2H)) := by abel
      _ = M.H (d sl2E) - (2 : K) • d sl2E := by rw [← h]
  have hHF_d : M.F (d sl2H) = M.H (d sl2F) + (2 : K) • d sl2F := by
    have h := hd sl2H sl2F
    rw [sl2_bracket_H_F, map_neg, map_smul, M.act_H, M.act_F] at h
    have h' : M.H (d sl2F) - M.F (d sl2H) = -((2 : K) • d sl2F) := h.symm
    calc M.F (d sl2H) = M.H (d sl2F) - (M.H (d sl2F) - M.F (d sl2H)) := by abel
      _ = M.H (d sl2F) + (2 : K) • d sl2F := by rw [h', sub_neg_eq_add]
  have hEF_d : d sl2H = M.E (d sl2F) - M.F (d sl2E) := by
    have h := hd sl2E sl2F
    rwa [sl2_bracket_E_F, M.act_E, M.act_F] at h
  have h_H : M.casimirOp (d sl2H) = M.H w := by
    rw [M.casimirOp_apply]
    simp only [w, map_add, map_smul]
    rw [M.HE_apply (d sl2F), M.HF_apply (d sl2E)]
    have h1 : M.H (d sl2F) = M.F (d sl2H) - (2 : K) • d sl2F := by rw [hHF_d]; abel
    have h2 : M.H (d sl2E) = M.E (d sl2H) + (2 : K) • d sl2E := by rw [hHE_d]; abel
    rw [h1, h2]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
    abel
  have h_E : M.casimirOp (d sl2E) = M.E w := by
    rw [M.casimirOp_apply_EF]
    simp only [w, map_add, map_smul]
    have hEF' : M.E (d sl2F) = d sl2H + M.F (d sl2E) := by rw [hEF_d]; abel
    rw [hEF', map_add, M.EH_apply (d sl2H), hHE_d]
    simp only [map_sub, map_smul, smul_add, smul_sub]
    have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
    rw [h4, add_smul]
    abel
  have h_F : M.casimirOp (d sl2F) = M.F w := by
    rw [M.casimirOp_apply_FE]
    simp only [w, map_add, map_smul]
    have hFE' : M.F (d sl2E) = M.E (d sl2F) - d sl2H := by rw [hEF_d]; abel
    rw [hFE', map_sub, M.FH_apply (d sl2H), hHF_d]
    simp only [map_add, map_smul, smul_add, smul_sub]
    have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
    rw [h4, add_smul]
    abel
  rw [sl2_decomp x]
  simp only [map_add, map_smul, Sl2Module.act_E, Sl2Module.act_F, Sl2Module.act_H,
    LinearMap.add_apply, LinearMap.smul_apply, h_E, h_F, h_H]

/-- Pushforward of a 1-cocycle along an `Sl2Hom`. -/
lemma isOneCocycle_comp {W : Type*} [AddCommGroup W] [Module K W]
    {M : Sl2Module K V} {N : Sl2Module K W} (f : Sl2Hom M N)
    {d : Sl2 K →ₗ[K] V} (hd : d ∈ Z1 M) :
    f.toLinearMap.comp d ∈ Z1 N := by
  intro x y
  simp only [LinearMap.comp_apply, hd x y, map_sub]
  rw [f.map_act, f.map_act]

end WhiteheadFirst

section WhiteheadFirstField

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Every 1-cocycle into a finite-dimensional `Sl2Module` over `[Field K] [CharZero K]` is a
1-coboundary. -/
theorem exists_coboundary_of_isOneCocycle [FiniteDimensional K V] (M : Sl2Module K V)
    {d : Sl2 K →ₗ[K] V} (hd : d ∈ Z1 M) :
    ∃ v : V, ∀ x : Sl2 K, d x = M.act x v := by
  let d₀ := M.projInvariants.toLinearMap.comp d
  let d₁ := M.projCasimirRange.toLinearMap.comp d
  have hd₀ : d₀ ∈ Z1 M.invariants.toSl2Module := isOneCocycle_comp M.projInvariants hd
  have hd₁ : d₁ ∈ Z1 M.casimirRange.toSl2Module := isOneCocycle_comp M.projCasimirRange hd
  have hd₀_zero : d₀ = 0 := by
    have hbr : ∀ x y : Sl2 K, d₀ ⁅x, y⁆ = 0 := by
      intro x y
      rw [hd₀ x y, M.invariants_toSl2Module_act, M.invariants_toSl2Module_act, sub_self]
    apply sl2LinearMap_ext
    · have h := hbr sl2H sl2E
      rw [sl2_bracket_H_E, map_smul] at h
      exact (smul_eq_zero.mp h).resolve_left two_ne_zero
    · have h := hbr sl2H sl2F
      rw [sl2_bracket_H_F, map_neg, map_smul, neg_eq_zero] at h
      exact (smul_eq_zero.mp h).resolve_left two_ne_zero
    · have h := hbr sl2E sl2F
      rwa [sl2_bracket_E_F] at h
  let w₁ : M.casimirRange.toSubmodule :=
    (2 : K) • M.casimirRange.toSl2Module.E (d₁ sl2F) +
    (2 : K) • M.casimirRange.toSl2Module.F (d₁ sl2E) +
    M.casimirRange.toSl2Module.H (d₁ sl2H)
  let v₁ : M.casimirRange.toSubmodule := M.casimirRangeInv w₁
  refine ⟨v₁.val, fun x => ?_⟩
  have hsplit := M.projInvariants_add_projCasimirRange (d x)
  have h0 : (M.projInvariants (d x)).val = 0 := by
    have : d₀ x = 0 := by rw [hd₀_zero]; rfl
    exact congr_arg Subtype.val this
  rw [h0, zero_add] at hsplit
  have hC := casimir_cocycle1_identity M.casimirRange.toSl2Module hd₁ x
  have hd₁_eq : d₁ x = M.casimirRange.toSl2Module.act x v₁ := by
    calc d₁ x = M.casimirRangeInv (M.casimirRange.toSl2Module.casimirOp (d₁ x)) :=
          (M.casimirRangeInv_casimirOp (d₁ x)).symm
      _ = M.casimirRangeInv (M.casimirRange.toSl2Module.act x w₁) := by rw [hC]
      _ = M.casimirRange.toSl2Module.act x v₁ := M.casimirRangeInv.map_act x w₁
  rw [← hsplit]
  change (d₁ x).val = M.act x v₁.val
  rw [hd₁_eq, Sl2Submodule.toSl2Module_act_coe]

/-- **Whitehead's First Lemma**: `H¹(sl₂, M) = 0` for every finite-dimensional `Sl2Module K V`
over a field `K` of characteristic zero. -/
theorem whitehead_first_lemma [FiniteDimensional K V] (M : Sl2Module K V) :
    Subsingleton (H1 M) := by
  refine Submodule.Quotient.subsingleton_iff.mpr ?_
  rw [eq_top_iff]
  rintro ⟨d, hd⟩ _
  rw [Submodule.mem_comap]
  obtain ⟨v, hv⟩ := exists_coboundary_of_isOneCocycle M hd
  exact ⟨v, LinearMap.ext fun x => (hv x).symm⟩

end WhiteheadFirstField

/-! ### Section 5: Weyl's Complete Reducibility Theorem & Short Exact Sequence Splitting -/

section WeylCompleteReducibility

variable {K V W U : Type*} [Field K] [CharZero K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]

/-- **Weyl's Complete Reducibility Theorem (retraction form)**: every `Sl2Submodule` of a
finite-dimensional `Sl2Module` over `[Field K] [CharZero K]` admits an `sl₂`-equivariant
retraction. -/
theorem exists_sl2_retraction [FiniteDimensional K V] (M : Sl2Module K V) (S : Sl2Submodule M) :
    ∃ r : Sl2Hom M S.toSl2Module, ∀ v : S.toSubmodule, r v.val = v := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S.toSubmodule
  let r₀ : V →ₗ[K] S.toSubmodule := S.toSubmodule.projectionOnto T hT
  have hr₀_id : ∀ v : S.toSubmodule, r₀ v.val = v := Submodule.projectionOnto_apply_left hT
  let Hmod := M.hom S.toSl2Module
  let Asub : Sl2Submodule Hmod :=
    { toSubmodule :=
        { carrier := {f : V →ₗ[K] S.toSubmodule | ∀ v : S.toSubmodule, f v.val = 0}
          add_mem' := fun hf hg v => by simp [hf v, hg v]
          zero_mem' := fun v => rfl
          smul_mem' := fun c f hf v => by simp [hf v] }
      map_E_mem := fun f hf v => by
        change S.toSl2Module.E (f v.val) - f (M.E v.val) = 0
        have hEv : M.E v.val = (S.toSl2Module.E v).val := rfl
        rw [hf v, map_zero, hEv, hf (S.toSl2Module.E v), sub_self]
      map_F_mem := fun f hf v => by
        change S.toSl2Module.F (f v.val) - f (M.F v.val) = 0
        have hFv : M.F v.val = (S.toSl2Module.F v).val := rfl
        rw [hf v, map_zero, hFv, hf (S.toSl2Module.F v), sub_self]
      map_H_mem := fun f hf v => by
        change S.toSl2Module.H (f v.val) - f (M.H v.val) = 0
        have hHv : M.H v.val = (S.toSl2Module.H v).val := rfl
        rw [hf v, map_zero, hHv, hf (S.toSl2Module.H v), sub_self] }
  have hd_mem : ∀ x : Sl2 K, Hmod.act x r₀ ∈ Asub.toSubmodule := by
    intro x v
    rw [Sl2Module.hom_act_apply]
    have hact : M.act x v.val = (S.toSl2Module.act x v).val := (S.toSl2Module_act_coe x v).symm
    rw [hr₀_id v, hact, hr₀_id (S.toSl2Module.act x v), sub_self]
  let d : Sl2 K →ₗ[K] Asub.toSubmodule :=
    { toFun := fun x => ⟨Hmod.act x r₀, hd_mem x⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add])
      map_smul' := fun c x => Subtype.ext (by simp [map_smul]) }
  have hd : d ∈ Z1 Asub.toSl2Module := by
    intro x y
    apply Subtype.ext
    rw [Submodule.coe_sub, Sl2Submodule.toSl2Module_act_coe, Sl2Submodule.toSl2Module_act_coe]
    exact Hmod.act_lie_apply x y r₀
  obtain ⟨⟨g, hg⟩, hdg⟩ := exists_coboundary_of_isOneCocycle Asub.toSl2Module hd
  let rLin : V →ₗ[K] S.toSubmodule := r₀ - g
  have hr_comm : ∀ x : Sl2 K, Hmod.act x rLin = 0 := by
    intro x
    rw [map_sub]
    have h := congr_arg Subtype.val (hdg x)
    rw [Sl2Submodule.toSl2Module_act_coe] at h
    exact sub_eq_zero.mpr h
  refine ⟨⟨rLin, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    have h := congr_arg (fun f : V →ₗ[K] S.toSubmodule => f v) (hr_comm sl2E)
    rw [Sl2Module.hom_act_apply, Sl2Module.act_E, Sl2Module.act_E, LinearMap.zero_apply] at h
    exact (sub_eq_zero.mp h).symm
  · intro v
    have h := congr_arg (fun f : V →ₗ[K] S.toSubmodule => f v) (hr_comm sl2F)
    rw [Sl2Module.hom_act_apply, Sl2Module.act_F, Sl2Module.act_F, LinearMap.zero_apply] at h
    exact (sub_eq_zero.mp h).symm
  · intro v
    have h := congr_arg (fun f : V →ₗ[K] S.toSubmodule => f v) (hr_comm sl2H)
    rw [Sl2Module.hom_act_apply, Sl2Module.act_H, Sl2Module.act_H, LinearMap.zero_apply] at h
    exact (sub_eq_zero.mp h).symm
  · intro v
    change r₀ v.val - g v.val = v
    rw [hr₀_id v, hg v, sub_zero]

/-- **Weyl's Complete Reducibility Theorem**: every `Sl2Submodule` `S` of a finite-dimensional
`Sl2Module` over `[Field K] [CharZero K]` admits a complementary `Sl2Submodule` `S'` with
`S ⊓ S' = ⊥` and `S ⊔ S' = ⊤`. -/
theorem weyl_complete_reducibility [FiniteDimensional K V] (M : Sl2Module K V)
    (S : Sl2Submodule M) :
    ∃ S' : Sl2Submodule M,
      S.inf S' = Sl2Submodule.bot M ∧ S.sup S' = Sl2Submodule.top M := by
  obtain ⟨r, hr⟩ := exists_sl2_retraction M S
  refine ⟨Sl2Submodule.ker r, ?_, ?_⟩
  · apply Sl2Submodule.ext
    change S.toSubmodule ⊓ LinearMap.ker r.toLinearMap = ⊥
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvS, hvKer⟩
    have hvKer' : r v = 0 := hvKer
    have hrv : r v = ⟨v, hvS⟩ := hr ⟨v, hvS⟩
    have : (⟨v, hvS⟩ : S.toSubmodule) = 0 := hrv.symm.trans hvKer'
    exact congr_arg Subtype.val this
  · apply Sl2Submodule.ext
    change S.toSubmodule ⊔ LinearMap.ker r.toLinearMap = ⊤
    rw [eq_top_iff]
    intro v _
    have hsub : v - (r v).val ∈ LinearMap.ker r.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub]
      change r v - r (r v).val = 0
      rw [hr (r v), sub_self]
    have hdecomp : (r v).val + (v - (r v).val) = v := add_sub_cancel _ _
    rw [← hdecomp]
    exact Submodule.add_mem_sup (r v).property hsub

/-- **Splitting of short exact sequences**: every short exact sequence `0 → U → V → W → 0` of
finite-dimensional `Sl2Module`s over `[Field K] [CharZero K]` admits both an `sl₂`-equivariant
retraction `r : V → U` (`r ∘ i = id`) and an `sl₂`-equivariant section `s : W → V`
(`p ∘ s = id`). -/
theorem shortExact_splits [FiniteDimensional K V]
    {MU : Sl2Module K U} {MV : Sl2Module K V} {MW : Sl2Module K W}
    (i : Sl2Hom MU MV) (p : Sl2Hom MV MW)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.ker p.toLinearMap = LinearMap.range i.toLinearMap) :
    (∃ r : Sl2Hom MV MU, r.comp i = Sl2Hom.id MU) ∧
    (∃ s : Sl2Hom MW MV, p.comp s = Sl2Hom.id MW) := by
  let S : Sl2Submodule MV := Sl2Submodule.range i
  obtain ⟨rS, hrS⟩ := exists_sl2_retraction MV S
  let iEquiv : U ≃ₗ[K] S.toSubmodule := LinearEquiv.ofInjective i.toLinearMap hi
  have hiEquiv_symm_E : ∀ s : S.toSubmodule,
      iEquiv.symm (S.toSl2Module.E s) = MU.E (iEquiv.symm s) := by
    intro s
    apply hi
    have h1 : i (iEquiv.symm (S.toSl2Module.E s)) = (S.toSl2Module.E s).val :=
      congr_arg Subtype.val (iEquiv.apply_symm_apply (S.toSl2Module.E s))
    have h2 : i (iEquiv.symm s) = s.val := congr_arg Subtype.val (iEquiv.apply_symm_apply s)
    rw [h1, i.map_E, h2]; rfl
  have hiEquiv_symm_F : ∀ s : S.toSubmodule,
      iEquiv.symm (S.toSl2Module.F s) = MU.F (iEquiv.symm s) := by
    intro s
    apply hi
    have h1 : i (iEquiv.symm (S.toSl2Module.F s)) = (S.toSl2Module.F s).val :=
      congr_arg Subtype.val (iEquiv.apply_symm_apply (S.toSl2Module.F s))
    have h2 : i (iEquiv.symm s) = s.val := congr_arg Subtype.val (iEquiv.apply_symm_apply s)
    rw [h1, i.map_F, h2]; rfl
  have hiEquiv_symm_H : ∀ s : S.toSubmodule,
      iEquiv.symm (S.toSl2Module.H s) = MU.H (iEquiv.symm s) := by
    intro s
    apply hi
    have h1 : i (iEquiv.symm (S.toSl2Module.H s)) = (S.toSl2Module.H s).val :=
      congr_arg Subtype.val (iEquiv.apply_symm_apply (S.toSl2Module.H s))
    have h2 : i (iEquiv.symm s) = s.val := congr_arg Subtype.val (iEquiv.apply_symm_apply s)
    rw [h1, i.map_H, h2]; rfl
  let r : Sl2Hom MV MU :=
    { toLinearMap := iEquiv.symm.toLinearMap.comp rS.toLinearMap
      map_E := fun v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        change iEquiv.symm (rS (MV.E v)) = MU.E (iEquiv.symm (rS v))
        rw [rS.map_E, hiEquiv_symm_E]
      map_F := fun v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        change iEquiv.symm (rS (MV.F v)) = MU.F (iEquiv.symm (rS v))
        rw [rS.map_F, hiEquiv_symm_F]
      map_H := fun v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        change iEquiv.symm (rS (MV.H v)) = MU.H (iEquiv.symm (rS v))
        rw [rS.map_H, hiEquiv_symm_H] }
  have hr_comp : r.comp i = Sl2Hom.id MU := by
    ext u
    change iEquiv.symm (rS (i u)) = u
    have hiu : rS (i u) = iEquiv u := hrS (iEquiv u)
    rw [hiu, iEquiv.symm_apply_apply]
  let S' : Sl2Submodule MV := Sl2Submodule.ker rS
  let pRes : Sl2Hom S'.toSl2Module MW := p.comp S'.subtype
  have hpRes_bij : Function.Bijective pRes.toLinearMap := by
    constructor
    · intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      apply Subtype.ext
      have hker : v₁ - v₂ ∈ LinearMap.ker p.toLinearMap := by
        rw [LinearMap.mem_ker, map_sub]; exact sub_eq_zero.mpr heq
      rw [hexact] at hker
      have hr_sub : rS (v₁ - v₂) = 0 := by
        have h1 : rS.toLinearMap v₁ = 0 := hv₁
        have h2 : rS.toLinearMap v₂ = 0 := hv₂
        change rS.toLinearMap (v₁ - v₂) = 0
        rw [map_sub, h1, h2, sub_self]
      have hrv : rS (v₁ - v₂) = ⟨v₁ - v₂, hker⟩ := hrS ⟨v₁ - v₂, hker⟩
      have h0 : v₁ - v₂ = 0 := congr_arg Subtype.val (hrv.symm.trans hr_sub)
      exact sub_eq_zero.mp h0
    · intro w
      obtain ⟨v, rfl⟩ := hp w
      have hv_mem : v - (rS v).val ∈ S'.toSubmodule := by
        change rS.toLinearMap (v - (rS v).val) = 0
        rw [map_sub]
        change rS v - rS (rS v).val = 0
        rw [hrS (rS v), sub_self]
      refine ⟨⟨v - (rS v).val, hv_mem⟩, ?_⟩
      change p (v - (rS v).val) = p v
      have hp0 : p (rS v).val = 0 := by
        have hmem : (rS v).val ∈ LinearMap.ker p.toLinearMap := by
          rw [hexact]; exact (rS v).property
        exact hmem
      rw [p.toLinearMap.map_sub, hp0, sub_zero]
  let pEquiv : S'.toSubmodule ≃ₗ[K] W := LinearEquiv.ofBijective pRes.toLinearMap hpRes_bij
  let s : Sl2Hom MW MV :=
    { toLinearMap := S'.toSubmodule.subtype.comp pEquiv.symm.toLinearMap
      map_E := fun w => by
        have h1 : pEquiv.symm (MW.E w) = S'.toSl2Module.E (pEquiv.symm w) := by
          apply pEquiv.injective
          change pRes (pEquiv.symm (MW.E w)) = pRes (S'.toSl2Module.E (pEquiv.symm w))
          rw [pRes.map_E]
          exact (pEquiv.apply_symm_apply _).trans (congr_arg _ (pEquiv.apply_symm_apply w).symm)
        exact congr_arg Subtype.val h1
      map_F := fun w => by
        have h1 : pEquiv.symm (MW.F w) = S'.toSl2Module.F (pEquiv.symm w) := by
          apply pEquiv.injective
          change pRes (pEquiv.symm (MW.F w)) = pRes (S'.toSl2Module.F (pEquiv.symm w))
          rw [pRes.map_F]
          exact (pEquiv.apply_symm_apply _).trans (congr_arg _ (pEquiv.apply_symm_apply w).symm)
        exact congr_arg Subtype.val h1
      map_H := fun w => by
        have h1 : pEquiv.symm (MW.H w) = S'.toSl2Module.H (pEquiv.symm w) := by
          apply pEquiv.injective
          change pRes (pEquiv.symm (MW.H w)) = pRes (S'.toSl2Module.H (pEquiv.symm w))
          rw [pRes.map_H]
          exact (pEquiv.apply_symm_apply _).trans (congr_arg _ (pEquiv.apply_symm_apply w).symm)
        exact congr_arg Subtype.val h1 }
  have hp_comp : p.comp s = Sl2Hom.id MW := by
    ext w
    exact pEquiv.apply_symm_apply w
  exact ⟨⟨r, hr_comp⟩, ⟨s, hp_comp⟩⟩

end WeylCompleteReducibility

/-! ### Section 6: Whitehead's Second Lemma (`H²(sl₂, V) = 0`) -/

/-- Alternating `K`-bilinear 2-cochain on `sl₂(K)` with values in `V`. -/
structure Sl2TwoCochain (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] where
  /-- Underlying `K`-bilinear map `Sl2 K →ₗ[K] Sl2 K →ₗ[K] V`. -/
  toBilin : Sl2 K →ₗ[K] Sl2 K →ₗ[K] V
  /-- Alternating condition `ω x x = 0`. -/
  alt : ∀ x : Sl2 K, toBilin x x = 0

namespace Sl2TwoCochain

variable {K V W : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

instance : CoeFun (Sl2TwoCochain K V) (fun _ => Sl2 K → Sl2 K → V) :=
  ⟨fun ω x y => ω.toBilin x y⟩

@[ext]
lemma ext {ω₁ ω₂ : Sl2TwoCochain K V} (h : ∀ x y, ω₁ x y = ω₂ x y) : ω₁ = ω₂ := by
  cases ω₁; cases ω₂; congr; ext x y; exact h x y

@[simp]
lemma self_apply (ω : Sl2TwoCochain K V) (x : Sl2 K) : ω x x = 0 := ω.alt x

lemma skew (ω : Sl2TwoCochain K V) (x y : Sl2 K) : ω y x = -(ω x y) := by
  have h := ω.alt (x + y)
  simp only [map_add, LinearMap.add_apply, ω.alt x, ω.alt y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

instance : AddCommGroup (Sl2TwoCochain K V) where
  add ω₁ ω₂ := ⟨ω₁.toBilin + ω₂.toBilin, fun x => by simp [ω₁.alt, ω₂.alt]⟩
  zero := ⟨0, fun _ => rfl⟩
  neg ω := ⟨-ω.toBilin, fun x => by simp [ω.alt]⟩
  sub ω₁ ω₂ := ⟨ω₁.toBilin - ω₂.toBilin, fun x => by simp [ω₁.alt, ω₂.alt]⟩
  nsmul n ω := ⟨n • ω.toBilin, fun x => by simp [ω.alt]⟩
  zsmul n ω := ⟨n • ω.toBilin, fun x => by simp [ω.alt]⟩
  add_assoc _ _ _ := ext fun _ _ => add_assoc _ _ _
  zero_add _ := ext fun _ _ => zero_add _
  add_zero _ := ext fun _ _ => add_zero _
  nsmul_zero _ := ext fun _ _ => zero_nsmul _
  nsmul_succ _ _ := ext fun _ _ => succ_nsmul _ _
  zsmul_zero' _ := ext fun _ _ => zero_zsmul _
  zsmul_succ' n ω := ext fun x y => by
    change ((n + 1 : ℕ) : ℤ) • ω x y = (n : ℤ) • ω x y + ω x y
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n ω := ext fun x y => by
    change Int.negSucc n • ω x y = -(((n + 1 : ℕ) : ℤ) • ω x y)
    rw [negSucc_zsmul, natCast_zsmul]
  sub_eq_add_neg _ _ := ext fun _ _ => sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ _ => neg_add_cancel _
  add_comm _ _ := ext fun _ _ => add_comm _ _

instance : Module K (Sl2TwoCochain K V) where
  smul c ω := ⟨c • ω.toBilin, fun x => by simp [ω.alt]⟩
  one_smul _ := ext fun _ _ => one_smul _ _
  mul_smul _ _ _ := ext fun _ _ => mul_smul _ _ _
  smul_zero _ := ext fun _ _ => smul_zero _
  smul_add _ _ _ := ext fun _ _ => smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ => add_smul _ _ _
  zero_smul ω := ext fun x y => zero_smul K (ω x y)

@[simp] lemma zero_apply (x y : Sl2 K) : (0 : Sl2TwoCochain K V) x y = 0 := rfl
@[simp] lemma add_apply (ω₁ ω₂ : Sl2TwoCochain K V) (x y : Sl2 K) :
    (ω₁ + ω₂) x y = ω₁ x y + ω₂ x y := rfl
@[simp] lemma smul_apply (c : K) (ω : Sl2TwoCochain K V) (x y : Sl2 K) :
    (c • ω) x y = c • ω x y := rfl

/-- Two alternating 2-cochains on `sl₂(K)` are equal iff they agree on `(E, F)`, `(H, E)`,
and `(H, F)`. -/
lemma ext_basis {ω₁ ω₂ : Sl2TwoCochain K V}
    (hEF : ω₁ sl2E sl2F = ω₂ sl2E sl2F)
    (hHE : ω₁ sl2H sl2E = ω₂ sl2H sl2E)
    (hHF : ω₁ sl2H sl2F = ω₂ sl2H sl2F) : ω₁ = ω₂ := by
  have hFE : ω₁ sl2F sl2E = ω₂ sl2F sl2E := by rw [ω₁.skew, ω₂.skew, hEF]
  have hEH : ω₁ sl2E sl2H = ω₂ sl2E sl2H := by rw [ω₁.skew, ω₂.skew, hHE]
  have hFH : ω₁ sl2F sl2H = ω₂ sl2F sl2H := by rw [ω₁.skew, ω₂.skew, hHF]
  ext x y
  rw [sl2_decomp x, sl2_decomp y]
  change ω₁.toBilin _ _ = ω₂.toBilin _ _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  simp only [ω₁.alt, ω₂.alt, hEF, hFE, hHE, hEH, hHF, hFH]

/-- Post-composition of a 2-cochain by a `K`-linear map. -/
def map (f : V →ₗ[K] W) (ω : Sl2TwoCochain K V) : Sl2TwoCochain K W where
  toBilin :=
    { toFun := fun x => f.comp (ω.toBilin x)
      map_add' := fun x y => by ext z; simp
      map_smul' := fun c x => by ext z; simp }
  alt x := by simp [ω.alt]

@[simp]
lemma map_apply (f : V →ₗ[K] W) (ω : Sl2TwoCochain K V) (x y : Sl2 K) :
    ω.map f x y = f (ω x y) := rfl

end Sl2TwoCochain

section WhiteheadSecond

variable {K V W : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/-- Predicate for a Chevalley–Eilenberg 2-cocycle `ω : Sl2TwoCochain K V`. -/
def IsTwoCocycle (M : Sl2Module K V) (ω : Sl2TwoCochain K V) : Prop :=
  ∀ x y z : Sl2 K,
    M.act x (ω y z) + M.act y (ω z x) + M.act z (ω x y) -
      ω ⁅x, y⁆ z - ω ⁅y, z⁆ x - ω ⁅z, x⁆ y = 0

/-- The `K`-submodule of 2-cocycles `Z²(sl₂, M)`. -/
def Z2 (M : Sl2Module K V) : Submodule K (Sl2TwoCochain K V) where
  carrier := {ω | IsTwoCocycle M ω}
  add_mem' := by
    intro ω₁ ω₂ h₁ h₂ x y z
    simp only [Sl2TwoCochain.add_apply, map_add]
    have := congr_arg₂ (· + ·) (h₁ x y z) (h₂ x y z)
    rw [add_zero] at this
    rw [← this]; abel
  zero_mem' := by intro x y z; simp
  smul_mem' := by
    intro c ω h x y z
    simp only [Sl2TwoCochain.smul_apply, map_smul]
    have := congr_arg (c • ·) (h x y z)
    simp only [smul_zero, smul_sub, smul_add] at this
    exact this

/-- The Chevalley–Eilenberg 1-coboundary differential
`d¹ : (Sl2 K →ₗ[K] V) →ₗ[K] Sl2TwoCochain K V`. -/
def d1 (M : Sl2Module K V) : (Sl2 K →ₗ[K] V) →ₗ[K] Sl2TwoCochain K V where
  toFun f :=
    { toBilin :=
        { toFun := fun x =>
            { toFun := fun y => M.act x (f y) - M.act y (f x) - f ⁅x, y⁆
              map_add' := fun y₁ y₂ => by simp [map_add, lie_add]; abel
              map_smul' := fun c y => by simp [map_smul, lie_smul, smul_sub] }
          map_add' := fun x₁ x₂ => by ext y; simp [map_add, add_lie]; abel
          map_smul' := fun c x => by ext y; simp [map_smul, smul_lie, smul_sub] }
      alt := fun x => by simp }
  map_add' f g := by
    ext x y
    change M.act x (f y + g y) - M.act y (f x + g x) - (f ⁅x, y⁆ + g ⁅x, y⁆) =
      (M.act x (f y) - M.act y (f x) - f ⁅x, y⁆) + (M.act x (g y) - M.act y (g x) - g ⁅x, y⁆)
    simp only [map_add]
    abel
  map_smul' c f := by
    ext x y
    change M.act x (c • f y) - M.act y (c • f x) - c • f ⁅x, y⁆ =
      c • (M.act x (f y) - M.act y (f x) - f ⁅x, y⁆)
    simp only [map_smul, smul_sub]

@[simp]
lemma d1_apply (M : Sl2Module K V) (f : Sl2 K →ₗ[K] V) (x y : Sl2 K) :
    d1 M f x y = M.act x (f y) - M.act y (f x) - f ⁅x, y⁆ := rfl

/-- The `K`-submodule of 2-coboundaries `B²(sl₂, M)`. -/
def B2 (M : Sl2Module K V) : Submodule K (Sl2TwoCochain K V) :=
  LinearMap.range (d1 M)

lemma B2_le_Z2 (M : Sl2Module K V) : B2 M ≤ Z2 M := by
  rintro _ ⟨f, rfl⟩ x y z
  simp only [d1_apply, map_sub]
  have hxy := M.act_lie_apply x y (f z)
  have hyz := M.act_lie_apply y z (f x)
  have hzx := M.act_lie_apply z x (f y)
  have hjac : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
    have h1 := lie_jacobi x y z
    rw [← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y, ← lie_skew ⁅x, y⁆ z]
    have h2 : -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) = 0 := by rw [h1, neg_zero]
    convert h2 using 1
    abel
  have hfjac : f ⁅⁅x, y⁆, z⁆ + f ⁅⁅y, z⁆, x⁆ + f ⁅⁅z, x⁆, y⁆ = 0 := by
    rw [← map_add, ← map_add, hjac, map_zero]
  rw [hxy, hyz, hzx]
  calc
    M.act x (M.act y (f z)) - M.act x (M.act z (f y)) - M.act x (f ⁅y, z⁆) +
      (M.act y (M.act z (f x)) - M.act y (M.act x (f z)) - M.act y (f ⁅z, x⁆)) +
      (M.act z (M.act x (f y)) - M.act z (M.act y (f x)) - M.act z (f ⁅x, y⁆)) -
      (M.act x (M.act y (f z)) - M.act y (M.act x (f z)) - M.act z (f ⁅x, y⁆) - f ⁅⁅x, y⁆, z⁆) -
      (M.act y (M.act z (f x)) - M.act z (M.act y (f x)) - M.act x (f ⁅y, z⁆) - f ⁅⁅y, z⁆, x⁆) -
      (M.act z (M.act x (f y)) - M.act x (M.act z (f y)) - M.act y (f ⁅z, x⁆) - f ⁅⁅z, x⁆, y⁆)
      = f ⁅⁅x, y⁆, z⁆ + f ⁅⁅y, z⁆, x⁆ + f ⁅⁅z, x⁆, y⁆ := by abel
    _ = 0 := hfjac

/-- The second Lie algebra cohomology `H²(sl₂, M) := Z²(sl₂, M) ⧸ B²(sl₂, M)`. -/
abbrev H2 (M : Sl2Module K V) :=
  Z2 M ⧸ (B2 M).comap (Z2 M).subtype

/-- Pushforward of a 2-cocycle along an `Sl2Hom`. -/
lemma isTwoCocycle_map {M : Sl2Module K V} {N : Sl2Module K W} (f : Sl2Hom M N)
    {ω : Sl2TwoCochain K V} (hω : ω ∈ Z2 M) :
    ω.map f.toLinearMap ∈ Z2 N := by
  intro x y z
  simp only [Sl2TwoCochain.map_apply]
  rw [← f.map_act, ← f.map_act, ← f.map_act]
  have h := congr_arg f.toLinearMap (hω x y z)
  simp only [map_sub, map_add, map_zero] at h
  exact h

/-- Specialization of the 2-cocycle condition at `(E, F, H)` for `sl₂`:
`H · ω(E, F) = E · ω(H, F) - F · ω(H, E)`. -/
lemma twoCocycle_EFH (M : Sl2Module K V) {ω : Sl2TwoCochain K V} (hω : ω ∈ Z2 M) :
    M.H (ω sl2E sl2F) = M.E (ω sl2H sl2F) - M.F (ω sl2H sl2E) := by
  have h := hω sl2E sl2F sl2H
  rw [M.act_E, M.act_F, M.act_H, sl2_bracket_E_F, sl2_bracket_F_H, sl2_bracket_H_E] at h
  have h1 : ω sl2H sl2H = 0 := ω.alt sl2H
  have h2 : ω ((2 : K) • sl2F) sl2E = -((2 : K) • ω sl2E sl2F) := by
    change ω.toBilin ((2 : K) • sl2F) sl2E = _
    rw [map_smul, LinearMap.smul_apply]
    change (2 : K) • ω sl2F sl2E = _
    rw [ω.skew, smul_neg]
  have h3 : ω ((2 : K) • sl2E) sl2F = (2 : K) • ω sl2E sl2F := by
    change ω.toBilin ((2 : K) • sl2E) sl2F = _
    rw [map_smul, LinearMap.smul_apply]
  have h4 : ω sl2F sl2H = -(ω sl2H sl2F) := ω.skew sl2H sl2F
  rw [h1, h2, h3, h4, map_neg] at h
  have h5 : -(M.E (ω sl2H sl2F)) + M.F (ω sl2H sl2E) + M.H (ω sl2E sl2F) = 0 := by
    convert h using 1; abel
  calc M.H (ω sl2E sl2F)
      = (-(M.E (ω sl2H sl2F)) + M.F (ω sl2H sl2E) + M.H (ω sl2E sl2F)) +
          (M.E (ω sl2H sl2F) - M.F (ω sl2H sl2E)) := by abel
    _ = M.E (ω sl2H sl2F) - M.F (ω sl2H sl2E) := by rw [h5, zero_add]

/-- The Casimir contraction 1-cochain `β(x) = 2 • E(ω F x) + 2 • F(ω E x) + H(ω H x)`. -/
def casimirContract (M : Sl2Module K V) (ω : Sl2TwoCochain K V) : Sl2 K →ₗ[K] V :=
  (2 : K) • M.E.comp (ω.toBilin sl2F) +
  (2 : K) • M.F.comp (ω.toBilin sl2E) +
  M.H.comp (ω.toBilin sl2H)

lemma casimirContract_apply (M : Sl2Module K V) (ω : Sl2TwoCochain K V) (x : Sl2 K) :
    casimirContract M ω x =
      (2 : K) • M.E (ω sl2F x) + (2 : K) • M.F (ω sl2E x) + M.H (ω sl2H x) := rfl

/-- **2-cocycle Casimir coboundary identity**: for any 2-cocycle `ω ∈ Z2 M`,
`ω.map M.casimirOp = d1 M (casimirContract M ω)`. -/
theorem casimir_cocycle2_identity (M : Sl2Module K V) {ω : Sl2TwoCochain K V} (hω : ω ∈ Z2 M) :
    ω.map M.casimirOp = d1 M (casimirContract M ω) := by
  have hEFH := twoCocycle_EFH M hω
  have hβE : casimirContract M ω sl2E = -((2 : K) • M.E (ω sl2E sl2F)) + M.H (ω sl2H sl2E) := by
    rw [casimirContract_apply, ω.self_apply sl2E, map_zero, smul_zero, add_zero, ω.skew sl2E sl2F,
      map_neg, smul_neg]
  have hβF : casimirContract M ω sl2F = (2 : K) • M.F (ω sl2E sl2F) + M.H (ω sl2H sl2F) := by
    rw [casimirContract_apply, ω.self_apply sl2F, map_zero, smul_zero, zero_add]
  have hβH : casimirContract M ω sl2H =
      -((2 : K) • M.E (ω sl2H sl2F)) - (2 : K) • M.F (ω sl2H sl2E) := by
    rw [casimirContract_apply, ω.self_apply sl2H, map_zero, add_zero, ω.skew sl2H sl2F,
      ω.skew sl2H sl2E, map_neg, map_neg, smul_neg, smul_neg, sub_eq_add_neg]
  apply Sl2TwoCochain.ext_basis
  · simp only [Sl2TwoCochain.map_apply, d1_apply, M.act_E, M.act_F, sl2_bracket_E_F]
    rw [M.casimirOp_apply, hβF, hβE, hβH]
    simp only [map_add, map_neg, map_smul]
    rw [M.EH_apply (ω sl2H sl2F), M.FH_apply (ω sl2H sl2E), hEFH, map_sub]
    abel
  · simp only [Sl2TwoCochain.map_apply, d1_apply, M.act_H, M.act_E, sl2_bracket_H_E, map_smul]
    rw [M.casimirOp_apply_EF, hβE, hβH]
    simp only [map_add, map_sub, map_neg, map_smul, smul_add, smul_neg]
    rw [M.HE_apply (ω sl2E sl2F), hEFH]
    simp only [map_sub, smul_add, smul_sub]
    have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
    rw [h4, add_smul]
    abel
  · simp only [Sl2TwoCochain.map_apply, d1_apply, M.act_H, M.act_F, sl2_bracket_H_F,
      map_neg, map_smul]
    rw [M.casimirOp_apply_FE, hβF, hβH]
    simp only [map_add, map_sub, map_neg, map_smul, smul_add]
    rw [M.HF_apply (ω sl2E sl2F), hEFH]
    simp only [map_sub, smul_sub]
    have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
    rw [h4, add_smul]
    abel

end WhiteheadSecond

section WhiteheadSecondField

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Every alternating 2-cochain into an `sl₂`-module with trivial action is a 2-coboundary. -/
lemma exists_coboundary_of_trivial_twoCochain (M : Sl2Module K V)
    (htriv : ∀ x : Sl2 K, M.act x = 0) (ω : Sl2TwoCochain K V) :
    ∃ f : Sl2 K →ₗ[K] V, d1 M f = ω := by
  let f : Sl2 K →ₗ[K] V :=
    sl2LinearMap (-(2 : K)⁻¹ • ω sl2H sl2E) ((2 : K)⁻¹ • ω sl2H sl2F) (-(ω sl2E sl2F))
  refine ⟨f, ?_⟩
  apply Sl2TwoCochain.ext_basis
  · simp only [d1_apply, htriv, LinearMap.zero_apply, sub_zero, zero_sub, sl2_bracket_E_F]
    simp [f]
  · simp only [d1_apply, htriv, LinearMap.zero_apply, sub_zero, zero_sub, sl2_bracket_H_E,
      map_smul]
    simp only [f, sl2LinearMap_E, neg_smul, smul_neg, neg_neg, smul_smul]
    rw [mul_inv_cancel₀ two_ne_zero, one_smul]
  · simp only [d1_apply, htriv, LinearMap.zero_apply, sub_zero, zero_sub, sl2_bracket_H_F,
      map_neg, map_smul]
    simp only [f, sl2LinearMap_F, neg_neg, smul_smul]
    rw [mul_inv_cancel₀ two_ne_zero, one_smul]

/-- Every 2-cocycle into a finite-dimensional `Sl2Module` over `[Field K] [CharZero K]` is a
2-coboundary. -/
theorem exists_coboundary_of_isTwoCocycle [FiniteDimensional K V] (M : Sl2Module K V)
    {ω : Sl2TwoCochain K V} (hω : ω ∈ Z2 M) :
    ∃ f : Sl2 K →ₗ[K] V, d1 M f = ω := by
  let ω₀ := ω.map M.projInvariants.toLinearMap
  let ω₁ := ω.map M.projCasimirRange.toLinearMap
  have hω₁ : ω₁ ∈ Z2 M.casimirRange.toSl2Module := isTwoCocycle_map M.projCasimirRange hω
  have htriv₀ : ∀ x : Sl2 K, M.invariants.toSl2Module.act x = 0 := by
    intro x
    apply LinearMap.ext
    intro v
    exact M.invariants_toSl2Module_act x v
  obtain ⟨f₀, hf₀⟩ := exists_coboundary_of_trivial_twoCochain M.invariants.toSl2Module htriv₀ ω₀
  let f₁ : Sl2 K →ₗ[K] M.casimirRange.toSubmodule :=
    M.casimirRangeInv.toLinearMap.comp (casimirContract M.casimirRange.toSl2Module ω₁)
  have hf₁ : d1 M.casimirRange.toSl2Module f₁ = ω₁ := by
    have hC := casimir_cocycle2_identity M.casimirRange.toSl2Module hω₁
    apply Sl2TwoCochain.ext
    intro x y
    have hxy := congr_arg (fun c : Sl2TwoCochain K M.casimirRange.toSubmodule =>
      M.casimirRangeInv (c x y)) hC
    simp only [Sl2TwoCochain.map_apply, d1_apply] at hxy
    rw [M.casimirRangeInv_casimirOp] at hxy
    change M.casimirRange.toSl2Module.act x (f₁ y) - M.casimirRange.toSl2Module.act y (f₁ x) -
      f₁ ⁅x, y⁆ = ω₁.toBilin x y
    rw [hxy, M.casimirRangeInv.toLinearMap.map_sub, M.casimirRangeInv.toLinearMap.map_sub,
      M.casimirRangeInv.map_act, M.casimirRangeInv.map_act]
    rfl
  let f : Sl2 K →ₗ[K] V :=
    M.invariants.subtype.toLinearMap.comp f₀ + M.casimirRange.subtype.toLinearMap.comp f₁
  refine ⟨f, ?_⟩
  ext x y
  have h0 : (d1 M.invariants.toSl2Module f₀ x y).val = (M.projInvariants (ω x y)).val :=
    congr_arg Subtype.val (congr_arg (fun c : Sl2TwoCochain K M.invariants.toSubmodule =>
      c x y) hf₀)
  have h1 : (d1 M.casimirRange.toSl2Module f₁ x y).val = (M.projCasimirRange (ω x y)).val :=
    congr_arg Subtype.val (congr_arg (fun c : Sl2TwoCochain K M.casimirRange.toSubmodule =>
      c x y) hf₁)
  have hsplit := M.projInvariants_add_projCasimirRange (ω x y)
  change d1 M f x y = ω x y
  rw [d1_apply, ← hsplit, ← h0, ← h1]
  simp only [d1_apply, f, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    Sl2Submodule.subtype, Submodule.coe_subtype, Submodule.coe_sub,
    Sl2Submodule.toSl2Module_act_coe]
  abel

/-- **Whitehead's Second Lemma**: `H²(sl₂, M) = 0` for every finite-dimensional `Sl2Module K V`
over a field `K` of characteristic zero. -/
theorem whitehead_second_lemma [FiniteDimensional K V] (M : Sl2Module K V) :
    Subsingleton (H2 M) := by
  refine Submodule.Quotient.subsingleton_iff.mpr ?_
  rw [eq_top_iff]
  rintro ⟨ω, hω⟩ _
  rw [Submodule.mem_comap]
  exact exists_coboundary_of_isTwoCocycle M hω

end WhiteheadSecondField

end ExoticS4.Sl2WhiteheadLevi
