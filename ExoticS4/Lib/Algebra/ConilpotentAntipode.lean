/-
Automatic antipode for conilpotent / connected-filtered bialgebras, universal Hopf algebra
identities, and the affine group functor `Spec H` (Paper X §7.5, l.4746–4920;
Paper F Lem. 6.5, l.3895–4026).
-/
module

public import ExoticS4.Lib.Algebra.TakeuchiConvolution

/-!
# Automatic Antipode and the Affine Group Functor

Continuing `ExoticS4.Lib.Algebra.TakeuchiConvolution` (Paper X §7.5, l.4746–4920; Paper F
Lemma 6.5, l.3895–4026):

1. **Automatic antipode and Hopf algebra structure** (`takeuchiAntipode`,
   `conilpotentHopfAlgebra`, `antipode_unique`, `bialgHom_comp_antipode`,
   `antipode_mul_anti`, `comul_antipode_anti`, `antipode_primitive`,
   `antipode_sq_eq_id_of_comm_or_cocomm`):
   * Every connected-filtered (equivalently, conilpotent) bialgebra `H` automatically admits a
     `HopfAlgebra k H` structure via `takeuchiAntipode F`.
   * For any Hopf algebra, the antipode is unique, commutes with all bialgebra homomorphisms, is
     an anti-algebra and anti-coalgebra map, negates primitives, and is involutive (`S ∘ S = id`)
     whenever `H` is commutative or cocommutative.
2. **Affine group functor** (`hopfAlgHomConvGroup`, `algHomConvGroup`, `algHomConvMap`,
   `bialgHomConvPullback`):
   * For any commutative Hopf algebra (in particular any commutative connected-filtered bialgebra)
     `H` and any commutative `k`-algebra `A`, `WithConv (H →ₐ[k] A)` forms a `Group` under
     convolution, functorially in both `A` and `H`.
-/

@[expose] public noncomputable section

namespace ExoticS4.ConilpotentAntipode

open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
open ExoticS4.ConilpotentCoalgebra

universe u v w

/-! ### Section 3: Automatic antipode and universal Hopf algebra identities -/

section AutomaticAntipode

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Bialgebra k H]

/-- The canonical Takeuchi antipode `S = ∑_{n ≥ 0} (-1)^n (id - η ∘ ε)^{* n}` on any
connected-filtered bialgebra `H`. -/
def takeuchiAntipode (F : ConnectedFiltration k H) : H →ₗ[k] H :=
  neumannSeries F (augProjEnd k H) augProjEnd_one

/-- Explicit pointwise Takeuchi alternating sum formula for `takeuchiAntipode F` on `F.fil d`. -/
theorem takeuchiAntipode_apply_of_mem_fil (F : ConnectedFiltration k H) {d : ℕ} {x : H}
    (hx : x ∈ F.fil d) :
    takeuchiAntipode F x =
      ∑ n ∈ Finset.range (d + 1), (-1 : k) ^ n • convPow (augProjEnd k H) n x :=
  neumannSeries_apply_of_mem_fil F augProjEnd_one hx

/-- Left convolution-inverse identity for `takeuchiAntipode`. -/
theorem takeuchiAntipode_convMul_id (F : ConnectedFiltration k H) :
    WithConv.toConv (takeuchiAntipode F) * WithConv.toConv (LinearMap.id : H →ₗ[k] H) = 1 := by
  have hid : (1 : ConvHom k H H) + WithConv.toConv (augProjEnd k H) =
      WithConv.toConv (LinearMap.id : H →ₗ[k] H) := by
    apply WithConv.ext
    rw [augProjEnd_eq_id_sub_convOne]
    change convOne + (LinearMap.id - convOne) = LinearMap.id
    abel
  rw [← hid]
  exact neumannSeries_convMul_one_add F augProjEnd_one

/-- Right convolution-inverse identity for `takeuchiAntipode`. -/
theorem id_convMul_takeuchiAntipode (F : ConnectedFiltration k H) :
    WithConv.toConv (LinearMap.id : H →ₗ[k] H) * WithConv.toConv (takeuchiAntipode F) = 1 := by
  have hid : (1 : ConvHom k H H) + WithConv.toConv (augProjEnd k H) =
      WithConv.toConv (LinearMap.id : H →ₗ[k] H) := by
    apply WithConv.ext
    rw [augProjEnd_eq_id_sub_convOne]
    change convOne + (LinearMap.id - convOne) = LinearMap.id
    abel
  rw [← hid]
  exact one_add_convMul_neumannSeries F augProjEnd_one

/-- `takeuchiAntipode F` agrees with `convInv F LinearMap.id isUnit_one`. -/
theorem takeuchiAntipode_eq_convInv (F : ConnectedFiltration k H) :
    takeuchiAntipode F = convInv F (LinearMap.id : H →ₗ[k] H) isUnit_one :=
  WithConv.toConv_injective <|
    left_inv_eq_right_inv (takeuchiAntipode_convMul_id F)
      (convMul_convInv F (LinearMap.id : H →ₗ[k] H) isUnit_one)

/-- **Automatic Hopf algebra theorem**: every connected-filtered bialgebra over a commutative ring
automatically carries a `HopfAlgebra` structure with antipode `takeuchiAntipode F`. -/
@[instance_reducible]
def conilpotentHopfAlgebra (F : ConnectedFiltration k H) : HopfAlgebra k H :=
  HopfAlgebra.ofConvInverse (takeuchiAntipode F)
    (takeuchiAntipode_convMul_id F)
    (id_convMul_takeuchiAntipode F)

/-- Every conilpotent bialgebra automatically carries a `HopfAlgebra` structure. -/
@[instance_reducible]
def IsConilpotent.hopfAlgebra (hH : IsConilpotent k H) : HopfAlgebra k H :=
  conilpotentHopfAlgebra hH.connectedFiltration

end AutomaticAntipode

section UniversalHopfIdentities

variable {k : Type u} [CommSemiring k]

/-- **Uniqueness of antipode**: any left convolution inverse of `id` equals any right convolution
inverse of `id` in `ConvHom k H H`. -/
theorem antipode_unique {H : Type v} [Semiring H] [Bialgebra k H] {S₁ S₂ : H →ₗ[k] H}
    (h₁ : WithConv.toConv S₁ * WithConv.toConv (LinearMap.id : H →ₗ[k] H) = 1)
    (h₂ : WithConv.toConv (LinearMap.id : H →ₗ[k] H) * WithConv.toConv S₂ = 1) :
    S₁ = S₂ :=
  WithConv.toConv_injective (left_inv_eq_right_inv h₁ h₂)

/-- On any Hopf algebra carrying a connected filtration, its antipode necessarily equals
`takeuchiAntipode F`. -/
theorem antipode_eq_takeuchiAntipode {k' H' : Type*} [CommRing k'] [Ring H'] [HopfAlgebra k' H']
    (F : ConnectedFiltration k' H') :
    HopfAlgebra.antipode k' (A := H') = takeuchiAntipode F :=
  antipode_unique LinearMap.antipode_mul_id (id_convMul_takeuchiAntipode F)

/-- Every bialgebra homomorphism between Hopf algebras automatically commutes with the antipode. -/
theorem bialgHom_comp_antipode {H H' : Type*} [Semiring H] [Semiring H']
    [HopfAlgebra k H] [HopfAlgebra k H'] (f : H →ₐc[k] H') :
    f.toLinearMap.comp (HopfAlgebra.antipode k) =
      (HopfAlgebra.antipode k).comp f.toLinearMap := by
  apply WithConv.toConv_injective
  have hleft :
      WithConv.toConv ((HopfAlgebra.antipode k).comp f.toLinearMap) *
        WithConv.toConv f.toLinearMap = 1 := by
    have h := congr_arg (f.toCoalgHom.convPrecomp (A := H'))
      (LinearMap.antipode_mul_id (R := k) (C := H'))
    rw [map_mul, map_one] at h
    change WithConv.toConv ((HopfAlgebra.antipode k).comp f.toLinearMap) *
      WithConv.toConv ((LinearMap.id : H' →ₗ[k] H').comp f.toLinearMap) = 1 at h
    rwa [LinearMap.id_comp] at h
  have hright :
      WithConv.toConv f.toLinearMap *
        WithConv.toConv (f.toLinearMap.comp (HopfAlgebra.antipode k)) = 1 := by
    have h := congr_arg (f.toAlgHom.convPostcomp (C := H))
      (LinearMap.id_mul_antipode (R := k) (C := H))
    rw [map_mul, map_one] at h
    change WithConv.toConv (f.toLinearMap.comp (LinearMap.id : H →ₗ[k] H)) *
      WithConv.toConv (f.toLinearMap.comp (HopfAlgebra.antipode k)) = 1 at h
    rwa [LinearMap.comp_id] at h
  exact (left_inv_eq_right_inv hleft hright).symm

/-- Pointwise form of `bialgHom_comp_antipode`: `f (S x) = S (f x)`. -/
theorem bialgHom_antipode {H H' : Type*} [Semiring H] [Semiring H']
    [HopfAlgebra k H] [HopfAlgebra k H'] (f : H →ₐc[k] H') (x : H) :
    f (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (f x) :=
  LinearMap.congr_fun (bialgHom_comp_antipode f) x

variable {H : Type v} [Semiring H] [HopfAlgebra k H]

/-- The antipode fixes `1`. -/
theorem antipode_one : HopfAlgebra.antipode k (1 : H) = 1 :=
  HopfAlgebra.antipode_one

/-- The antipode preserves the counit: `ε ∘ S = ε`. -/
theorem counit_antipode :
    (Coalgebra.counit (R := k) (A := H)).comp (HopfAlgebra.antipode k) =
      Coalgebra.counit (R := k) (A := H) :=
  HopfAlgebra.counit_comp_antipode

/-- Anti-multiplicativity of the antipode: `S (x * y) = S y * S x`. -/
theorem antipode_mul_anti (x y : H) :
    HopfAlgebra.antipode k (x * y) = HopfAlgebra.antipode k y * HopfAlgebra.antipode k x :=
  HopfAlgebra.antipode_mul_antidistrib x y

/-- Anti-comultiplicativity of the antipode (linear-map form):
`Δ ∘ S = swap ∘ (S ⊗ S) ∘ Δ`. -/
theorem comul_comp_antipode :
    (Coalgebra.comul (R := k) (A := H)).comp (HopfAlgebra.antipode k) =
      (TensorProduct.comm k H H).toLinearMap.comp
        ((TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)).comp
          (Coalgebra.comul (R := k) (A := H))) := by
  let S : H →ₗ[k] H := HopfAlgebra.antipode k
  let Δ : H →ₗ[k] H ⊗[k] H := Coalgebra.comul (R := k)
  let F : H →ₗ[k] H ⊗[k] H := Δ.comp S
  let G : H →ₗ[k] H ⊗[k] H :=
    (TensorProduct.comm k H H).toLinearMap.comp ((TensorProduct.map S S).comp Δ)
  have hright : WithConv.toConv Δ * WithConv.toConv F = 1 :=
    LinearMap.comul_right_inv
  have hleft : WithConv.toConv G * WithConv.toConv Δ = 1 := by
    apply WithConv.ext
    change (LinearMap.mul' k (H ⊗[k] H)).comp ((TensorProduct.map G Δ).comp Δ) =
      (Algebra.linearMap k (H ⊗[k] H)).comp Coalgebra.counit
    let Φ : (H ⊗[k] H) ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      (LinearMap.mul' k (H ⊗[k] H)).comp
        (TensorProduct.map
          ((TensorProduct.comm k H H).toLinearMap.comp (TensorProduct.map S S))
          LinearMap.id)
    have hGD :
        (LinearMap.mul' k (H ⊗[k] H)).comp ((TensorProduct.map G Δ).comp Δ) =
        Φ.comp ((TensorProduct.map Δ Δ).comp Δ) := by
      have hmap :
          TensorProduct.map G Δ =
          (TensorProduct.map
            ((TensorProduct.comm k H H).toLinearMap.comp (TensorProduct.map S S))
            LinearMap.id).comp (TensorProduct.map Δ Δ) := by
        rw [← TensorProduct.map_comp, LinearMap.id_comp]
        rfl
      rw [hmap]
      simp only [LinearMap.comp_assoc, Φ]
    let α : H ⊗[k] (H ⊗[k] (H ⊗[k] H)) →ₗ[k] (H ⊗[k] H) ⊗[k] (H ⊗[k] H) :=
      (TensorProduct.assoc k H H (H ⊗[k] H)).symm.toLinearMap
    let ψ : H ⊗[k] ((H ⊗[k] H) ⊗[k] H) →ₗ[k] (H ⊗[k] H) ⊗[k] (H ⊗[k] H) :=
      α.comp ((TensorProduct.assoc k H H H).toLinearMap.lTensor H)
    have hcoassoc4 :
        (TensorProduct.map Δ Δ).comp Δ =
        ψ.comp ((((Δ.rTensor H).comp Δ).lTensor H).comp Δ) := by
      have h1 :
          (TensorProduct.map Δ Δ).comp Δ =
          (Δ.lTensor (H ⊗[k] H)).comp ((Δ.rTensor H).comp Δ) := by
        rw [← LinearMap.comp_assoc, LinearMap.lTensor_def, LinearMap.rTensor_def,
          ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
      have h2 :
          (Δ.rTensor H).comp Δ =
          (TensorProduct.assoc k H H H).symm.toLinearMap.comp ((Δ.lTensor H).comp Δ) := by
        have hc := congr_arg ((TensorProduct.assoc k H H H).symm.toLinearMap.comp)
          (Coalgebra.coassoc (R := k) (A := H))
        simpa [← LinearMap.comp_assoc] using hc
      have hnat :
          (Δ.lTensor (H ⊗[k] H)).comp (TensorProduct.assoc k H H H).symm.toLinearMap =
          α.comp ((Δ.lTensor H).lTensor H) := by
        apply TensorProduct.ext'
        intro a u
        induction u with
        | tmul b c =>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul, α]
        | add u₁ u₂ hu₁ hu₂ =>
          simp [tmul_add, map_add, hu₁, hu₂]
      calc
        (TensorProduct.map Δ Δ).comp Δ
            = (Δ.lTensor (H ⊗[k] H)).comp ((Δ.rTensor H).comp Δ) := h1
        _ = ((Δ.lTensor (H ⊗[k] H)).comp (TensorProduct.assoc k H H H).symm.toLinearMap).comp
              ((Δ.lTensor H).comp Δ) := by
            rw [h2, LinearMap.comp_assoc]
        _ = α.comp ((((Δ.lTensor H).comp Δ).lTensor H).comp Δ) := by
            rw [hnat, LinearMap.comp_assoc]
            congr 1
            rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
        _ = α.comp (((((TensorProduct.assoc k H H H).toLinearMap.comp
              ((Δ.rTensor H).comp Δ))).lTensor H).comp Δ) := by
            rw [← Coalgebra.coassoc]
        _ = ψ.comp ((((Δ.rTensor H).comp Δ).lTensor H).comp Δ) := by
            simp only [LinearMap.lTensor_comp, LinearMap.comp_assoc, ψ]
    let μS : H ⊗[k] H →ₗ[k] H := (LinearMap.mul' k H).comp (S.rTensor H)
    let θ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      (TensorProduct.map LinearMap.id μS).comp
        ((TensorProduct.assoc k H H H).toLinearMap.comp
          (((TensorProduct.comm k H H).toLinearMap.rTensor H).comp
            (TensorProduct.assoc k H H H).symm.toLinearMap))
    have hΦψ :
        Φ.comp ψ = θ.comp ((μS.rTensor H).lTensor H) := by
      apply TensorProduct.ext'
      intro a u
      induction u with
      | tmul bc d =>
        induction bc with
        | tmul b c =>
          simp [Φ, ψ, α, θ, μS]
        | add x y hx hy =>
          simp [add_tmul, tmul_add, map_add, hx, hy]
      | add u₁ u₂ hu₁ hu₂ =>
        simp [tmul_add, map_add, hu₁, hu₂]
    have hmid :
        (μS.rTensor H).comp ((Δ.rTensor H).comp Δ) = TensorProduct.mk k H H 1 := by
      calc
        (μS.rTensor H).comp ((Δ.rTensor H).comp Δ)
            = ((μS.comp Δ).rTensor H).comp Δ := by
              rw [← LinearMap.comp_assoc, ← LinearMap.rTensor_comp]
        _ = (((Algebra.linearMap k H).comp Coalgebra.counit).rTensor H).comp Δ := by
              rw [show μS.comp Δ = (Algebra.linearMap k H).comp Coalgebra.counit from
                HopfAlgebra.mul_antipode_rTensor_comul]
        _ = ((Algebra.linearMap k H).rTensor H).comp
              (((Coalgebra.counit (R := k) (A := H)).rTensor H).comp Δ) := by
              rw [LinearMap.rTensor_comp, LinearMap.comp_assoc]
        _ = ((Algebra.linearMap k H).rTensor H).comp (TensorProduct.lid k H).symm.toLinearMap := by
              have hc :
                  ((Coalgebra.counit (R := k) (A := H)).rTensor H).comp Δ =
                    (TensorProduct.lid k H).symm.toLinearMap := by
                ext x
                exact (TensorProduct.lid k H).injective (by simp [Δ])
              rw [hc]
        _ = TensorProduct.mk k H H 1 := by
              ext x
              simp
    have hθmk :
        θ.comp ((TensorProduct.mk k H H 1).lTensor H) =
          (TensorProduct.mk k H H 1).comp μS := by
      apply TensorProduct.ext'
      intro a d
      simp [θ, μS]
    have hmkη :
        (TensorProduct.mk k H H 1).comp (Algebra.linearMap k H) =
          Algebra.linearMap k (H ⊗[k] H) := by
      ext
      simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
    have hL :
        ((μS.rTensor H).lTensor H).comp (((Δ.rTensor H).comp Δ).lTensor H) =
          (TensorProduct.mk k H H 1).lTensor H := by
      rw [← LinearMap.lTensor_comp, hmid]
    calc
      (LinearMap.mul' k (H ⊗[k] H)).comp ((TensorProduct.map G Δ).comp Δ)
          = (Φ.comp ψ).comp ((((Δ.rTensor H).comp Δ).lTensor H).comp Δ) := by
            rw [hGD, hcoassoc4, ← LinearMap.comp_assoc]
      _ = θ.comp (((μS.rTensor H).lTensor H).comp
            ((((Δ.rTensor H).comp Δ).lTensor H).comp Δ)) := by
            rw [hΦψ, LinearMap.comp_assoc]
      _ = θ.comp ((((μS.rTensor H).lTensor H).comp
            (((Δ.rTensor H).comp Δ).lTensor H)).comp Δ) := rfl
      _ = (θ.comp ((TensorProduct.mk k H H 1).lTensor H)).comp Δ := by
            rw [hL, ← LinearMap.comp_assoc]
      _ = (TensorProduct.mk k H H 1).comp (μS.comp Δ) := by
            rw [hθmk, LinearMap.comp_assoc]
      _ = (Algebra.linearMap k (H ⊗[k] H)).comp Coalgebra.counit := by
            rw [show μS.comp Δ = (Algebra.linearMap k H).comp Coalgebra.counit from
              HopfAlgebra.mul_antipode_rTensor_comul, ← LinearMap.comp_assoc, hmkη]
  exact WithConv.toConv_injective (left_inv_eq_right_inv hleft hright).symm

/-- Anti-comultiplicativity of the antipode (pointwise form):
`Δ (S x) = (swap ∘ (S ⊗ S)) (Δ x)`. -/
theorem comul_antipode_anti (x : H) :
    Coalgebra.comul (R := k) (HopfAlgebra.antipode k x) =
      TensorProduct.comm k H H
        (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
          (Coalgebra.comul (R := k) x)) :=
  LinearMap.congr_fun comul_comp_antipode x

/-- On a ring Hopf algebra, the antipode negates every primitive element: `S x = -x`. -/
theorem antipode_primitive {k' H' : Type*} [CommRing k'] [Ring H'] [HopfAlgebra k' H']
    {x : H'} (hx : x ∈ primitives k' H') :
    HopfAlgebra.antipode k' x = -x :=
  Bialgebra.IsPrimitiveElem.antipode_eq_neg hx

/-- Primitives are preserved by the antipode. -/
theorem antipode_mem_primitives {k' H' : Type*} [CommRing k'] [Ring H'] [HopfAlgebra k' H']
    {x : H'} (hx : x ∈ primitives k' H') :
    HopfAlgebra.antipode k' x ∈ primitives k' H' :=
  Bialgebra.IsPrimitiveElem.antipode hx

/-- If `H` is commutative, then the antipode is an involution: `S ∘ S = id`. -/
theorem antipode_comp_antipode_of_mul_comm (hcomm : ∀ x y : H, x * y = y * x) :
    (HopfAlgebra.antipode k (A := H)).comp (HopfAlgebra.antipode k) = LinearMap.id := by
  let S : H →ₗ[k] H := HopfAlgebra.antipode k
  have hmulS :
      (LinearMap.mul' k H).comp (TensorProduct.map S S) = S.comp (LinearMap.mul' k H) := by
    apply TensorProduct.ext'
    intro a b
    simp [S, antipode_mul_anti, hcomm]
  have hSη : S.comp (Algebra.linearMap k H) = Algebra.linearMap k H := by
    ext
    simp [S]
  have hleft : WithConv.toConv (S.comp S) * WithConv.toConv S = 1 := by
    apply WithConv.ext
    change (LinearMap.mul' k H).comp ((TensorProduct.map (S.comp S) S).comp Coalgebra.comul) =
      (Algebra.linearMap k H).comp Coalgebra.counit
    have hfac :
        TensorProduct.map (S.comp S) S =
        (TensorProduct.map S S).comp (S.rTensor H) := by
      rw [LinearMap.rTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]
    rw [hfac, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hmulS, LinearMap.comp_assoc,
      LinearMap.comp_assoc, HopfAlgebra.mul_antipode_rTensor_comul, ← LinearMap.comp_assoc, hSη]
  exact WithConv.toConv_injective (left_inv_eq_right_inv hleft LinearMap.antipode_mul_id)

/-- If `H` is cocommutative, then the antipode is an involution: `S ∘ S = id`. -/
theorem antipode_comp_antipode_of_cocomm [Coalgebra.IsCocomm k H] :
    (HopfAlgebra.antipode k (A := H)).comp (HopfAlgebra.antipode k) = LinearMap.id := by
  let S : H →ₗ[k] H := HopfAlgebra.antipode k
  have hΔS :
      (Coalgebra.comul (R := k) (A := H)).comp S =
      (TensorProduct.map S S).comp Coalgebra.comul := by
    rw [comul_comp_antipode]
    have hcomm :
        (TensorProduct.comm k H H).toLinearMap.comp (TensorProduct.map S S) =
        (TensorProduct.map S S).comp (TensorProduct.comm k H H).toLinearMap := by
      apply TensorProduct.ext'
      intro a b
      rfl
    rw [← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc, Coalgebra.IsCocomm.comm_comp_comul]
  have hright : WithConv.toConv S * WithConv.toConv (S.comp S) = 1 := by
    apply WithConv.ext
    change (LinearMap.mul' k H).comp ((TensorProduct.map S (S.comp S)).comp Coalgebra.comul) =
      (Algebra.linearMap k H).comp Coalgebra.counit
    have hfac :
        TensorProduct.map S (S.comp S) =
        (S.lTensor H).comp (TensorProduct.map S S) := by
      rw [LinearMap.lTensor_def, ← TensorProduct.map_comp, LinearMap.id_comp]
    calc
      (LinearMap.mul' k H).comp ((TensorProduct.map S (S.comp S)).comp Coalgebra.comul)
          = (LinearMap.mul' k H).comp ((S.lTensor H).comp ((Coalgebra.comul.comp S))) := by
            rw [hfac, LinearMap.comp_assoc, hΔS]
      _ = ((LinearMap.mul' k H).comp ((S.lTensor H).comp Coalgebra.comul)).comp S := by
            simp only [LinearMap.comp_assoc]
      _ = (Algebra.linearMap k H).comp Coalgebra.counit := by
            rw [HopfAlgebra.mul_antipode_lTensor_comul, LinearMap.comp_assoc,
              HopfAlgebra.counit_comp_antipode]
  exact WithConv.toConv_injective (left_inv_eq_right_inv LinearMap.id_mul_antipode hright).symm

/-- **Involutive antipode theorem**: if a Hopf algebra `H` is either commutative or cocommutative,
then `S ∘ S = id`. -/
theorem antipode_sq_eq_id_of_comm_or_cocomm
    (h : (∀ x y : H, x * y = y * x) ∨ Coalgebra.IsCocomm k H) :
    (HopfAlgebra.antipode k (A := H)).comp (HopfAlgebra.antipode k) = LinearMap.id := by
  rcases h with hcomm | hcocomm
  · exact antipode_comp_antipode_of_mul_comm hcomm
  · exact antipode_comp_antipode_of_cocomm

/-- Pointwise form of `antipode_sq_eq_id_of_comm_or_cocomm`: `S (S x) = x`. -/
theorem antipode_antipode_of_comm_or_cocomm
    (h : (∀ x y : H, x * y = y * x) ∨ Coalgebra.IsCocomm k H) (x : H) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = x :=
  LinearMap.congr_fun (antipode_sq_eq_id_of_comm_or_cocomm h) x

end UniversalHopfIdentities

/-! ### Section 4: Affine group functor `Spec H` -/

section AffineGroupFunctor

/-- For any commutative Hopf algebra `H` and any commutative `k`-algebra `A`, the algebra
homomorphisms `WithConv (H →ₐ[k] A)` form a `Group` under convolution, with unit
`Algebra.ofId k A ∘ counitAlgHom k H` and inverse `φ ↦ φ ∘ S`. -/
@[instance_reducible]
def hopfAlgHomConvGroup {k H A : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]
    [CommSemiring A] [Algebra k A] : Group (WithConv (H →ₐ[k] A)) where
  inv φ := WithConv.toConv (φ.ofConv.comp (HopfAlgebra.antipodeAlgHom k H))
  inv_mul_cancel φ := by
    have hmul :
        (Algebra.TensorProduct.lmul' k (S := A)).comp
          (Algebra.TensorProduct.map φ.ofConv φ.ofConv) =
        φ.ofConv.comp (Algebra.TensorProduct.lmul' k (S := H)) := by
      ext <;> simp
    trans WithConv.toConv
      (((Algebra.TensorProduct.lmul' k (S := A)).comp
          (Algebra.TensorProduct.map φ.ofConv φ.ofConv)).comp
        ((Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom k H) (AlgHom.id k H)).comp
          (Bialgebra.comulAlgHom k H)))
    · rw [AlgHom.comp_assoc,
        ← AlgHom.comp_assoc (Algebra.TensorProduct.map φ.ofConv φ.ofConv),
        ← Algebra.TensorProduct.map_comp]
      rfl
    rw [hmul, AlgHom.comp_assoc, WithConv.ext_iff, ← AlgHom.toLinearMap_injective.eq_iff]
    change φ.ofConv.toLinearMap.comp
        (WithConv.toConv (HopfAlgebra.antipode k (A := H)) *
          WithConv.toConv LinearMap.id).ofConv =
      (1 : WithConv (H →ₗ[k] A)).ofConv
    rw [LinearMap.antipode_mul_id]
    ext x
    simp

/-- For a commutative cocommutative Hopf algebra `H` and any commutative `k`-algebra `A`,
`WithConv (H →ₐ[k] A)` forms a `CommGroup` under convolution. -/
@[instance_reducible]
def hopfAlgHomConvCommGroup {k H A : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] [CommSemiring A] [Algebra k A] :
    CommGroup (WithConv (H →ₐ[k] A)) :=
  { hopfAlgHomConvGroup (k := k) (H := H) (A := A) with
    mul_comm := mul_comm }

/-- **Affine group scheme structure (`Spec H`) for connected-filtered bialgebras**: for any
commutative connected-filtered bialgebra `H` and any commutative `k`-algebra `A`,
`WithConv (H →ₐ[k] A)` forms a `Group` under convolution multiplication, with inverse given by
precomposition with `takeuchiAntipode F`. -/
@[instance_reducible]
def algHomConvGroup {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
    [CommSemiring A] [Algebra k A] (F : ConnectedFiltration k H) :
    Group (WithConv (H →ₐ[k] A)) :=
  letI : HopfAlgebra k H := conilpotentHopfAlgebra F
  hopfAlgHomConvGroup

/-- Conilpotent form of `algHomConvGroup`. -/
@[instance_reducible]
def IsConilpotent.algHomConvGroup {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
    [CommSemiring A] [Algebra k A] (hH : IsConilpotent k H) :
    Group (WithConv (H →ₐ[k] A)) :=
  ConilpotentAntipode.algHomConvGroup hH.connectedFiltration

/-- Cocommutative connected-filtered bialgebras yield commutative affine group functors. -/
@[instance_reducible]
def algHomConvCommGroup {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
    [Coalgebra.IsCocomm k H] [CommSemiring A] [Algebra k A] (F : ConnectedFiltration k H) :
    CommGroup (WithConv (H →ₐ[k] A)) :=
  { algHomConvGroup (A := A) F with
    mul_comm := mul_comm }

theorem algHomConvGroup_one_apply {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
    [CommSemiring A] [Algebra k A] (F : ConnectedFiltration k H) (x : H) :
    @One.one _ (algHomConvGroup (A := A) F).toOne x =
      algebraMap k A (Coalgebra.counit (R := k) x) :=
  rfl

theorem algHomConvGroup_inv_apply {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
    [CommSemiring A] [Algebra k A] (F : ConnectedFiltration k H)
    (φ : WithConv (H →ₐ[k] A)) (x : H) :
    @Inv.inv _ (algHomConvGroup (A := A) F).toInv φ x = φ.ofConv (takeuchiAntipode F x) :=
  rfl

/-- Covariant functoriality of `Spec H` on `k`-algebras: postcomposition by `g : A →ₐ[k] B` is a
group homomorphism `WithConv (H →ₐ[k] A) →* WithConv (H →ₐ[k] B)` (with respect to the canonical
convolution monoid/group structure). -/
def algHomConvMap {k H A B : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
    [CommSemiring A] [Algebra k A] [CommSemiring B] [Algebra k B] (g : A →ₐ[k] B) :
    WithConv (H →ₐ[k] A) →* WithConv (H →ₐ[k] B) where
  toFun φ := WithConv.toConv (g.comp φ.ofConv)
  map_one' := by
    apply WithConv.ext
    ext x
    simp
  map_mul' φ ψ := by
    apply WithConv.ext
    exact AlgHom.comp_convMul_distrib g φ ψ

/-- Contravariant functoriality of `Spec` on bialgebras: precomposition by `f : H₁ →ₐc[k] H₂` is
a group homomorphism `WithConv (H₂ →ₐ[k] A) →* WithConv (H₁ →ₐ[k] A)`. -/
def bialgHomConvPullback {k H₁ H₂ A : Type*} [CommSemiring k]
    [Semiring H₁] [Bialgebra k H₁] [Semiring H₂] [Bialgebra k H₂]
    [CommSemiring A] [Algebra k A] (f : H₁ →ₐc[k] H₂) :
    WithConv (H₂ →ₐ[k] A) →* WithConv (H₁ →ₐ[k] A) where
  toFun φ := WithConv.toConv (φ.ofConv.comp f.toAlgHom)
  map_one' := by
    apply WithConv.ext
    ext x
    simp
  map_mul' φ ψ := by
    apply WithConv.ext
    apply AlgHom.toLinearMap_injective
    exact LinearMap.convMul_comp_coalgHom_distrib
      (WithConv.toConv φ.ofConv.toLinearMap)
      (WithConv.toConv ψ.ofConv.toLinearMap) f.toCoalgHom

end AffineGroupFunctor

end ExoticS4.ConilpotentAntipode
