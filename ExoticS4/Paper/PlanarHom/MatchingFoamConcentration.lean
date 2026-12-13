import ExoticS4.Lib.Gl2.BrundanStroppel.AllArityBound
import ExoticS4.Paper.PlanarHom.AnnularIdentityRank
import ExoticS4.Paper.PlanarHom.MatchingFoamCutModel
import ExoticS4.Paper.PlanarHom.TensorBound
import ExoticS4.Paper.PlanarHom.TensorModel

/-!
# Matching foam concentration and multi-track tensor bounds

This module applies the all-arity Brundan–Stroppel bound
`ExoticS4.Gl2.BrundanStroppel.normalizedComplex_brundanStroppelBound` (given `Field k`,
`Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`) to the single-annulus Proposition
7.2(1) statements (paper X, lines 3980–4012) and the multi-track tensor product
`ExoticS4.PlanarHom.trackTensor` (paper X, lines 4115–4130):

1. **Single-annulus concentration and Catalan rank** (paper X, Proposition 7.2(1), lines
   3980–4012): for every arity `m : ℕ` and reference matching `r : Matching m`,
   - `Gl2.Annular.normalizedComplex hT r` and `Gl2.Annular.complex hT r` satisfy
     `BrundanStroppelBound`, `CohHLE 0`, `CohGE 0`, and vanishing of `Hdeg h q` on `h + q = 0`,
     `h ≠ 0`;
   - the unreduced reduced-foam cyclic complex
     `Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r)` satisfies `CohHLE 0`,
     `CohGE 0`, vanishing of `Hdeg h q` on `h + q = 0`, `h ≠ 0`, and
     `Module.finrank k (Hdeg 0 0) = catalan m`.
2. **Arbitrary-length `trackTensor` support, Brundan–Stroppel bound, and `(0, 0)` rank**
   (paper X, lines 4115–4130): for any list `tracks : List (GComplex k)` whose factors are
   supported in `h ≤ 0` and `δ = h + q ≥ 0` and satisfy `BrundanStroppelBound`, the ordered tensor
   product `PlanarHom.trackTensor k tracks` inherits `deg_h`, `deg_delta`, `BrundanStroppelBound`,
   `CohHLE 0`, `CohGE 0`, vanishing of `Hdeg h q` on `h + q = 0`, `h ≠ 0`, and the multiplicative
   rank formula `Module.finrank k ((trackTensor k tracks).Hdeg 0 0) =
   (tracks.map fun C => Module.finrank k (C.deg 0 0)).prod`.
3. **Multi-track matching foam specialization**: given `Field k`, `Invertible (2 : R)`, and
   `hT : Transcendental k P.teeVal`, for any list of matching tracks
   `tracks : List (Σ m : ℕ, Matching m)`, the ordered tensor product of the corresponding
   normalized or positive matching complexes satisfies `BrundanStroppelBound`, `CohHLE 0`,
   `CohGE 0`, vanishing of `Hdeg h q` on `h + q = 0`, `h ≠ 0`, and has `Hdeg 0 0` of dimension
   `(tracks.map fun t => catalan t.1).prod`. In particular, this supplies the `bs` field of
   `PlanarHom.CutComplexTensorModel`.
-/

noncomputable section

namespace ExoticS4

open TensorProduct

/-! ### General support, unit, and binary tensor lemmas -/

namespace GComplex

variable {k : Type} [Field k]

/-- Chain support in `h ≤ 0` implies cohomology support in `h ≤ 0`. -/
theorem cohHLE_of_deg_h {C : GComplex k} (hdeg : ∀ h q : ℤ, 0 < h → C.deg h q = ⊥) :
    C.CohHLE 0 :=
  fun h q hh => AnnularCutModel.Hdeg_eq_bot_of_deg (hdeg h q hh)

/-- Chain support in `δ = h + q ≥ 0` implies cohomology support in `δ ≥ 0`. -/
theorem cohGE_of_deg_delta {C : GComplex k} (hdeg : ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥) :
    C.CohGE 0 :=
  GComplex.cohGE_iff.2 fun h q hq => AnnularCutModel.Hdeg_eq_bot_of_deg (hdeg h q hq)

/-- Chain support in `h ≤ 0` together with the Brundan–Stroppel bound concentrates cohomology on
the diagonal `δ = h + q = 0` in bidegree `(0, 0)` (paper X, Proposition 7.2(1), lines 3980–4012).
-/
theorem Hdeg_eq_bot_of_brundanStroppelBound {C : GComplex k}
    (hdeg : ∀ h q : ℤ, 0 < h → C.deg h q = ⊥) (hBS : C.BrundanStroppelBound)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    C.Hdeg h q = ⊥ := by
  rcases lt_or_gt_of_ne hh with hlt | hgt
  · rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, hx, hxdeg, rfl⟩ := GComplex.mem_Hdeg.1 hy
    exact (GComplex.cls_eq_zero_iff hx).2 ⟨0, by rw [map_zero, hBS h q hq hlt x hxdeg hx]⟩
  · exact AnnularCutModel.Hdeg_eq_bot_of_deg (hdeg h q hgt)

/-- The unit complex has no chains in positive homological degree. -/
theorem unit_deg_h (k : Type) [Field k] :
    ∀ h q : ℤ, 0 < h → (GComplex.unit k).deg h q = ⊥ := by
  intro h q hh
  change (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k k) = ⊥
  simp [ne_of_gt hh]

/-- The unit complex has no chains in negative combined degree `δ = h + q`. -/
theorem unit_deg_delta (k : Type) [Field k] :
    ∀ h q : ℤ, h + q < 0 → (GComplex.unit k).deg h q = ⊥ := by
  intro h q hq
  change (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k k) = ⊥
  have hne : ¬ (h = 0 ∧ q = 0) := by omega
  simp [hne]

/-- The unit complex satisfies the Brundan–Stroppel bound vacuously. -/
theorem unit_brundanStroppelBound (k : Type) [Field k] :
    (GComplex.unit k).BrundanStroppelBound := by
  intro h q _ hh x hx _
  have hne : ¬ (h = 0 ∧ q = 0) := by omega
  have hbot : (GComplex.unit k).deg h q = ⊥ := by
    change (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k k) = ⊥
    exact ite_eq_right hne
  rw [hbot, Submodule.mem_bot] at hx
  exact hx

/-- The bidegree `(0, 0)` piece of the unit complex has dimension `1`. -/
theorem finrank_unit_deg_zero (k : Type) [Field k] :
    Module.finrank k ((GComplex.unit k).deg 0 0) = 1 := by
  have htop : (GComplex.unit k).deg 0 0 = ⊤ := by
    change (if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then (⊤ : Submodule k k) else ⊥) = ⊤
    exact ite_eq_left ⟨rfl, rfl⟩
  rw [htop, Submodule.topEquiv.finrank_eq]
  exact Module.finrank_self k

/-- Chain support in `h ≤ 0` is preserved by tensor products. -/
theorem tensor_deg_h {A B : GComplex k}
    (hAh : ∀ h q : ℤ, 0 < h → A.deg h q = ⊥)
    (hBh : ∀ h q : ℤ, 0 < h → B.deg h q = ⊥) :
    ∀ h q : ℤ, 0 < h → (A.tensor B).deg h q = ⊥ := by
  intro h q hh
  change tensorDeg A B h q = ⊥
  rw [eq_bot_iff]
  refine GComplex.tensorDeg_le A B fun a b x y hx hy => ?_
  rw [Submodule.mem_bot]
  by_cases ha : 0 < a
  · rw [hAh a b ha, Submodule.mem_bot] at hx
    rw [hx, TensorProduct.zero_tmul]
  · rw [hBh (h - a) (q - b) (by omega), Submodule.mem_bot] at hy
    rw [hy, TensorProduct.tmul_zero]

/-- Chain support in `δ = h + q ≥ 0` is preserved by tensor products. -/
theorem tensor_deg_delta {A B : GComplex k}
    (hAδ : ∀ h q : ℤ, h + q < 0 → A.deg h q = ⊥)
    (hBδ : ∀ h q : ℤ, h + q < 0 → B.deg h q = ⊥) :
    ∀ h q : ℤ, h + q < 0 → (A.tensor B).deg h q = ⊥ := by
  intro h q hq
  change tensorDeg A B h q = ⊥
  rw [eq_bot_iff]
  refine GComplex.tensorDeg_le A B fun a b x y hx hy => ?_
  rw [Submodule.mem_bot]
  by_cases ha : a + b < 0
  · rw [hAδ a b ha, Submodule.mem_bot] at hx
    rw [hx, TensorProduct.zero_tmul]
  · rw [hBδ (h - a) (q - b) (by omega), Submodule.mem_bot] at hy
    rw [hy, TensorProduct.tmul_zero]

private theorem tensorComponent_tmul_self (A B : GComplex k) (p r : ℤ × ℤ)
    (x : A.deg p.1 p.2) (y : B.deg r.1 r.2) :
    tensorComponent A B (p, r) (x.val ⊗ₜ[k] y.val) = x ⊗ₜ[k] y := by
  simp only [tensorComponent, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.congr_tmul, A.decomp_symm_of_mem p x.property,
    B.decomp_symm_of_mem r y.property, TensorProduct.directSum_lof_tmul_lof,
    DirectSum.component.lof_self]

/-- For complexes supported in `h ≤ 0` and `δ = h + q ≥ 0`, the bidegree `(0, 0)` chains of
`A.tensor B` are canonically isomorphic to `(A.deg 0 0) ⊗[k] (B.deg 0 0)`. -/
def tensorDegZeroEquiv {A B : GComplex k}
    (hAh : ∀ h q : ℤ, 0 < h → A.deg h q = ⊥)
    (hAδ : ∀ h q : ℤ, h + q < 0 → A.deg h q = ⊥)
    (hBh : ∀ h q : ℤ, 0 < h → B.deg h q = ⊥)
    (hBδ : ∀ h q : ℤ, h + q < 0 → B.deg h q = ⊥) :
    (A.deg 0 0) ⊗[k] (B.deg 0 0) ≃ₗ[k] (A.tensor B).deg 0 0 := by
  let incl : (A.deg 0 0) ⊗[k] (B.deg 0 0) →ₗ[k] A.V ⊗[k] B.V :=
    TensorProduct.map (A.deg 0 0).subtype (B.deg 0 0).subtype
  have hincl_mem : ∀ t : (A.deg 0 0) ⊗[k] (B.deg 0 0), incl t ∈ (A.tensor B).deg 0 0 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      exact tmul_mem_tensorDeg A B x.property y.property (by omega) (by omega)
    | add t₁ t₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  let toFun : (A.deg 0 0) ⊗[k] (B.deg 0 0) →ₗ[k] (A.tensor B).deg 0 0 :=
    incl.codRestrict ((A.tensor B).deg 0 0) hincl_mem
  let invFun : (A.tensor B).deg 0 0 →ₗ[k] (A.deg 0 0) ⊗[k] (B.deg 0 0) :=
    (tensorComponent A B ((0, 0), (0, 0))).comp ((A.tensor B).deg 0 0).subtype
  have hleft : invFun.comp toFun = LinearMap.id := by
    refine TensorProduct.ext' fun x y => ?_
    exact tensorComponent_tmul_self A B (0, 0) (0, 0) x y
  have hright_val : ∀ z ∈ (A.tensor B).deg 0 0,
      incl (tensorComponent A B ((0, 0), (0, 0)) z) = z := by
    intro z hz
    rw [tensor_deg] at hz
    refine (tensorDeg_le A B (h := 0) (q := 0)
      (S := LinearMap.eqLocus (incl.comp (tensorComponent A B ((0, 0), (0, 0))))
        LinearMap.id) ?_) hz
    intro a b u v hu hv
    simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.id_apply]
    rcases lt_trichotomy a 0 with ha_lt | rfl | ha_gt
    · rw [hBh (0 - a) (0 - b) (by omega), Submodule.mem_bot] at hv
      rw [hv, TensorProduct.tmul_zero, map_zero, map_zero]
    · rcases lt_trichotomy b 0 with hb_lt | rfl | hb_gt
      · rw [hAδ 0 b (by omega), Submodule.mem_bot] at hu
        rw [hu, TensorProduct.zero_tmul, map_zero, map_zero]
      · rw [show (0 - 0 : ℤ) = 0 from rfl] at hv
        rw [tensorComponent_tmul_self A B (0, 0) (0, 0) ⟨u, hu⟩ ⟨v, hv⟩]
        rfl
      · rw [hBδ (0 - 0) (0 - b) (by omega), Submodule.mem_bot] at hv
        rw [hv, TensorProduct.tmul_zero, map_zero, map_zero]
    · rw [hAh a b ha_gt, Submodule.mem_bot] at hu
      rw [hu, TensorProduct.zero_tmul, map_zero, map_zero]
  exact LinearEquiv.ofLinearMap toFun invFun
    (LinearMap.ext fun z => Subtype.ext (hright_val z.val z.property)) hleft

/-- For complexes supported in `h ≤ 0` and `δ = h + q ≥ 0`, the dimension of `deg 0 0` is
multiplicative under tensor products. -/
theorem finrank_tensor_deg_zero {A B : GComplex k}
    (hAh : ∀ h q : ℤ, 0 < h → A.deg h q = ⊥)
    (hAδ : ∀ h q : ℤ, h + q < 0 → A.deg h q = ⊥)
    (hBh : ∀ h q : ℤ, 0 < h → B.deg h q = ⊥)
    (hBδ : ∀ h q : ℤ, h + q < 0 → B.deg h q = ⊥) :
    Module.finrank k ((A.tensor B).deg 0 0) =
      Module.finrank k (A.deg 0 0) * Module.finrank k (B.deg 0 0) := by
  rw [← (tensorDegZeroEquiv hAh hAδ hBh hBδ).finrank_eq, Module.finrank_tensorProduct]

end GComplex

/-! ### Single-annulus Proposition 7.2(1) results (`Field k`, `Transcendental k P.teeVal`) -/

namespace Gl2.Annular

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)

/-- **All-arity Brundan–Stroppel bound on the positive matching cyclic complex**, given `Field k`,
`Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 3980–4012). -/
theorem complex_brundanStroppelBound : (complex hT r).BrundanStroppelBound := by
  refine GComplex.BrundanStroppelBound.of_injective (f := normalizedInsert hT r) ?_
    (BrundanStroppel.normalizedComplex_brundanStroppelBound hT r)
  exact Function.LeftInverse.injective (g := (normalizedProject hT r).f) fun x =>
    LinearMap.congr_fun (Hochschild.Unreduced.relativeProject_insert (matchingDisk hT r)) x

/-- The normalized matching cyclic complex has cohomology supported in `h ≤ 0`
(paper X, Proposition 7.2(1), lines 3980–3984). -/
theorem normalizedComplex_cohHLE : (normalizedComplex hT r).CohHLE 0 :=
  GComplex.cohHLE_of_deg_h fun _ _ hh => normalizedComplex_degree_h hT r hh

/-- The normalized matching cyclic complex has cohomology supported in `δ = h + q ≥ 0`
(paper X, Proposition 7.2(1), lines 3980–3984). -/
theorem normalizedComplex_cohGE : (normalizedComplex hT r).CohGE 0 :=
  GComplex.cohGE_of_deg_delta fun _ _ hq => normalizedComplex_degree_delta hT r hq

/-- **Concentration on `δ = 0`** for the normalized matching cyclic complex, given `Field k`,
`Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 3980–4012). -/
theorem normalizedComplex_Hdeg_eq_bot {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (normalizedComplex hT r).Hdeg h q = ⊥ :=
  GComplex.Hdeg_eq_bot_of_brundanStroppelBound
    (fun _ _ hpos => normalizedComplex_degree_h hT r hpos)
    (BrundanStroppel.normalizedComplex_brundanStroppelBound hT r) hq hh

/-- The positive matching cyclic complex has cohomology supported in `h ≤ 0`
(paper X, Proposition 7.2(1), lines 3980–3984). -/
theorem complex_cohHLE : (complex hT r).CohHLE 0 :=
  GComplex.cohHLE_of_deg_h fun _ _ hh => complex_degree_h hT r hh

/-- The positive matching cyclic complex has cohomology supported in `δ = h + q ≥ 0`
(paper X, Proposition 7.2(1), lines 3980–3984). -/
theorem complex_cohGE : (complex hT r).CohGE 0 :=
  GComplex.cohGE_of_deg_delta fun _ _ hq => complex_degree_delta hT r hq

/-- **Concentration on `δ = 0`** for the positive matching cyclic complex, given `Field k`,
`Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 3980–4012). -/
theorem complex_Hdeg_eq_bot {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (complex hT r).Hdeg h q = ⊥ :=
  GComplex.Hdeg_eq_bot_of_brundanStroppelBound
    (fun _ _ hpos => complex_degree_h hT r hpos)
    (complex_brundanStroppelBound hT r) hq hh

include hT in
/-- The unreduced matching foam cyclic complex has cohomology supported in `h ≤ 0`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
theorem foamMatchingDisk_cohHLE :
    (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r)).CohHLE 0 :=
  (matchingFoamCutModel hT r).cohHLE

include hT in
/-- The unreduced matching foam cyclic complex has cohomology supported in `δ = h + q ≥ 0`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
theorem foamMatchingDisk_cohGE :
    (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r)).CohGE 0 :=
  (matchingFoamCutModel hT r).cohGE

include hT in
/-- **Concentration on `δ = 0`** for the unreduced matching foam cyclic complex: given `Field k`,
`Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`, for every arity `m : ℕ` and reference
matching `r : Matching m`, cohomology on `δ = h + q = 0` vanishes away from `(0, 0)`
(paper X, Proposition 7.2(1), lines 3980–4012). -/
theorem foamMatchingDisk_Hdeg_eq_bot {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r)).Hdeg h q = ⊥ :=
  (matchingFoamCutModel hT r).Hdeg_eq_bot
    (BrundanStroppel.normalizedComplex_brundanStroppelBound hT r) hq hh

include hT in
/-- **Catalan rank** of the unreduced matching foam cyclic complex in bidegree `(0, 0)`, given
`Field k`, `Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
theorem foamMatchingDisk_finrank_Hdeg_zero :
    Module.finrank k
      ((Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r)).Hdeg 0 0) = catalan m :=
  (matchingFoamCutModel hT r).finrank_Hdeg_zero.trans (finrank_normalized_degree_zero hT r)

end Gl2.Annular

/-! ### Arbitrary-length `trackTensor` bounds and multi-track matching foam specialization -/

namespace PlanarHom

variable {k : Type} [Field k]

/-- Chain support in `h ≤ 0` passes to `trackTensor k tracks` for any list of tracks
(paper X, lines 4115–4130). -/
theorem trackTensor_deg_h {tracks : List (GComplex k)}
    (hdeg : ∀ C ∈ tracks, ∀ h q : ℤ, 0 < h → C.deg h q = ⊥) :
    ∀ h q : ℤ, 0 < h → (trackTensor k tracks).deg h q = ⊥ := by
  induction tracks with
  | nil => exact GComplex.unit_deg_h k
  | cons C ts ih =>
    exact GComplex.tensor_deg_h
      (hdeg C (List.mem_cons_self ..))
      (ih fun D hD => hdeg D (List.mem_cons_of_mem C hD))

/-- Chain support in `δ = h + q ≥ 0` passes to `trackTensor k tracks` for any list of tracks
(paper X, lines 4115–4130). -/
theorem trackTensor_deg_delta {tracks : List (GComplex k)}
    (hdeg : ∀ C ∈ tracks, ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥) :
    ∀ h q : ℤ, h + q < 0 → (trackTensor k tracks).deg h q = ⊥ := by
  induction tracks with
  | nil => exact GComplex.unit_deg_delta k
  | cons C ts ih =>
    exact GComplex.tensor_deg_delta
      (hdeg C (List.mem_cons_self ..))
      (ih fun D hD => hdeg D (List.mem_cons_of_mem C hD))

/-- **The Brundan–Stroppel bound passes to `trackTensor k tracks`** for any list of complexes
supported in `δ = h + q ≥ 0` (paper X, lines 4115–4127). -/
theorem trackTensor_brundanStroppelBound {tracks : List (GComplex k)}
    (hdeg : ∀ C ∈ tracks, ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥)
    (hBS : ∀ C ∈ tracks, C.BrundanStroppelBound) :
    (trackTensor k tracks).BrundanStroppelBound := by
  induction tracks with
  | nil => exact GComplex.unit_brundanStroppelBound k
  | cons C ts ih =>
    exact GComplex.BrundanStroppelBound.tensor
      (hBS C (List.mem_cons_self ..))
      (ih (fun D hD => hdeg D (List.mem_cons_of_mem C hD))
        (fun D hD => hBS D (List.mem_cons_of_mem C hD)))
      (hdeg C (List.mem_cons_self ..))
      (trackTensor_deg_delta fun D hD => hdeg D (List.mem_cons_of_mem C hD))

/-- Cohomology of `trackTensor k tracks` is supported in `h ≤ 0` when every track has chains in
`h ≤ 0` (paper X, lines 4115–4130). -/
theorem trackTensor_cohHLE {tracks : List (GComplex k)}
    (hdeg : ∀ C ∈ tracks, ∀ h q : ℤ, 0 < h → C.deg h q = ⊥) :
    (trackTensor k tracks).CohHLE 0 :=
  GComplex.cohHLE_of_deg_h (trackTensor_deg_h hdeg)

/-- Cohomology of `trackTensor k tracks` is supported in `δ = h + q ≥ 0` when every track has
chains in `δ ≥ 0` (paper X, lines 4115–4130). -/
theorem trackTensor_cohGE {tracks : List (GComplex k)}
    (hdeg : ∀ C ∈ tracks, ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥) :
    (trackTensor k tracks).CohGE 0 :=
  GComplex.cohGE_of_deg_delta (trackTensor_deg_delta hdeg)

/-- **Concentration on `δ = 0` for `trackTensor k tracks`**: if every track has chains in `h ≤ 0`
and `δ ≥ 0` and satisfies `BrundanStroppelBound`, then `(trackTensor k tracks).Hdeg h q = ⊥`
whenever `h + q = 0` and `h ≠ 0` (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem trackTensor_Hdeg_eq_bot {tracks : List (GComplex k)}
    (hdeg_h : ∀ C ∈ tracks, ∀ h q : ℤ, 0 < h → C.deg h q = ⊥)
    (hdeg_δ : ∀ C ∈ tracks, ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥)
    (hBS : ∀ C ∈ tracks, C.BrundanStroppelBound)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (trackTensor k tracks).Hdeg h q = ⊥ :=
  GComplex.Hdeg_eq_bot_of_brundanStroppelBound
    (trackTensor_deg_h hdeg_h) (trackTensor_brundanStroppelBound hdeg_δ hBS) hq hh

/-- Dimension of the bidegree `(0, 0)` chains of `trackTensor k tracks`. -/
theorem trackTensor_finrank_deg_zero {tracks : List (GComplex k)}
    (hdeg_h : ∀ C ∈ tracks, ∀ h q : ℤ, 0 < h → C.deg h q = ⊥)
    (hdeg_δ : ∀ C ∈ tracks, ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥) :
    Module.finrank k ((trackTensor k tracks).deg 0 0) =
      (tracks.map fun C => Module.finrank k (C.deg 0 0)).prod := by
  induction tracks with
  | nil => exact GComplex.finrank_unit_deg_zero k
  | cons C ts ih =>
    have hts_h : ∀ D ∈ ts, ∀ h q : ℤ, 0 < h → D.deg h q = ⊥ :=
      fun D hD => hdeg_h D (List.mem_cons_of_mem C hD)
    have hts_δ : ∀ D ∈ ts, ∀ h q : ℤ, h + q < 0 → D.deg h q = ⊥ :=
      fun D hD => hdeg_δ D (List.mem_cons_of_mem C hD)
    change Module.finrank k ((C.tensor (trackTensor k ts)).deg 0 0) =
      Module.finrank k (C.deg 0 0) * (ts.map fun D => Module.finrank k (D.deg 0 0)).prod
    rw [GComplex.finrank_tensor_deg_zero (hdeg_h C (List.mem_cons_self ..))
      (hdeg_δ C (List.mem_cons_self ..)) (trackTensor_deg_h hts_h) (trackTensor_deg_delta hts_δ),
      ih hts_h hts_δ]

/-- **Multiplicative rank formula for `Hdeg 0 0` of `trackTensor k tracks`**
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem trackTensor_finrank_Hdeg_zero {tracks : List (GComplex k)}
    (hdeg_h : ∀ C ∈ tracks, ∀ h q : ℤ, 0 < h → C.deg h q = ⊥)
    (hdeg_δ : ∀ C ∈ tracks, ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥) :
    Module.finrank k ((trackTensor k tracks).Hdeg 0 0) =
      (tracks.map fun C => Module.finrank k (C.deg 0 0)).prod :=
  ((trackTensor k tracks).finrank_Hdeg_zero_of_adjacent
    (trackTensor_deg_h hdeg_h (0 + 1) 0 (by omega))
    (trackTensor_deg_delta hdeg_δ (0 - 1) 0 (by omega))).trans
    (trackTensor_finrank_deg_zero hdeg_h hdeg_δ)

section MatchingTracks

variable {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {P : Gl2.Pigments R} (hT : Transcendental k P.teeVal)

/-- The list of normalized annular matching complexes associated with a list of matching tracks
(paper X, lines 4115–4127). -/
def matchingTrackComplexes (tracks : List (Σ m : ℕ, ExoticS4.Matching m)) : List (GComplex k) :=
  tracks.map fun t => Gl2.Annular.normalizedComplex hT t.2

/-- The list of positive annular matching complexes associated with a list of matching tracks
(paper X, lines 4115–4127). -/
def positiveMatchingTrackComplexes (tracks : List (Σ m : ℕ, ExoticS4.Matching m)) :
    List (GComplex k) :=
  tracks.map fun t => Gl2.Annular.complex hT t.2

/-- **Multi-track Brundan–Stroppel bound** for normalized matching complexes, given `Field k`,
`Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 3980–4012 and 4115–4130). -/
theorem matchingTrackComplexes_brundanStroppelBound
    (tracks : List (Σ m : ℕ, ExoticS4.Matching m)) :
    (trackTensor k (matchingTrackComplexes (k := k) hT tracks)).BrundanStroppelBound := by
  refine trackTensor_brundanStroppelBound (fun C hC => ?_) (fun C hC => ?_)
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact fun _ _ hq => Gl2.Annular.normalizedComplex_degree_delta hT t.2 hq
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact Gl2.BrundanStroppel.normalizedComplex_brundanStroppelBound hT t.2

/-- Cohomology of the multi-track normalized matching tensor product is supported in `h ≤ 0`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem matchingTrackComplexes_cohHLE (tracks : List (Σ m : ℕ, ExoticS4.Matching m)) :
    (trackTensor k (matchingTrackComplexes (k := k) hT tracks)).CohHLE 0 := by
  refine trackTensor_cohHLE fun C hC => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
  exact fun _ _ hh => Gl2.Annular.normalizedComplex_degree_h hT t.2 hh

/-- Cohomology of the multi-track normalized matching tensor product is supported in `δ ≥ 0`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem matchingTrackComplexes_cohGE (tracks : List (Σ m : ℕ, ExoticS4.Matching m)) :
    (trackTensor k (matchingTrackComplexes (k := k) hT tracks)).CohGE 0 := by
  refine trackTensor_cohGE fun C hC => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
  exact fun _ _ hq => Gl2.Annular.normalizedComplex_degree_delta hT t.2 hq

/-- **Multi-track concentration on `δ = 0`** for normalized matching complexes, given `Field k`,
`Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 3980–4012 and 4115–4130). -/
theorem matchingTrackComplexes_Hdeg_eq_bot (tracks : List (Σ m : ℕ, ExoticS4.Matching m))
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (trackTensor k (matchingTrackComplexes (k := k) hT tracks)).Hdeg h q = ⊥ := by
  refine trackTensor_Hdeg_eq_bot (fun C hC => ?_) (fun C hC => ?_) (fun C hC => ?_) hq hh
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact fun _ _ hpos => Gl2.Annular.normalizedComplex_degree_h hT t.2 hpos
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact fun _ _ hneg => Gl2.Annular.normalizedComplex_degree_delta hT t.2 hneg
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact Gl2.BrundanStroppel.normalizedComplex_brundanStroppelBound hT t.2

/-- **Catalan-product rank** for the multi-track normalized matching tensor product in bidegree
`(0, 0)`, given `Field k`, `Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem matchingTrackComplexes_finrank_Hdeg_zero (tracks : List (Σ m : ℕ, ExoticS4.Matching m)) :
    Module.finrank k ((trackTensor k (matchingTrackComplexes (k := k) hT tracks)).Hdeg 0 0) =
      (tracks.map fun t => catalan t.1).prod := by
  have hrank := trackTensor_finrank_Hdeg_zero
    (tracks := matchingTrackComplexes (k := k) hT tracks)
    (fun C hC => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
      exact fun _ _ hh => Gl2.Annular.normalizedComplex_degree_h hT t.2 hh)
    (fun C hC => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
      exact fun _ _ hq => Gl2.Annular.normalizedComplex_degree_delta hT t.2 hq)
  rw [hrank, matchingTrackComplexes, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  exact Gl2.Annular.finrank_normalized_degree_zero hT t.2

/-- **Multi-track Brundan–Stroppel bound** for positive matching complexes, given `Field k`,
`Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 3980–4012 and 4115–4130). -/
theorem positiveMatchingTrackComplexes_brundanStroppelBound
    (tracks : List (Σ m : ℕ, ExoticS4.Matching m)) :
    (trackTensor k (positiveMatchingTrackComplexes (k := k) hT tracks)).BrundanStroppelBound := by
  refine trackTensor_brundanStroppelBound (fun C hC => ?_) (fun C hC => ?_)
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact fun _ _ hq => Gl2.Annular.complex_degree_delta hT t.2 hq
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact Gl2.Annular.complex_brundanStroppelBound hT t.2

/-- Cohomology of the multi-track positive matching tensor product is supported in `h ≤ 0`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem positiveMatchingTrackComplexes_cohHLE (tracks : List (Σ m : ℕ, ExoticS4.Matching m)) :
    (trackTensor k (positiveMatchingTrackComplexes (k := k) hT tracks)).CohHLE 0 := by
  refine trackTensor_cohHLE fun C hC => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
  exact fun _ _ hh => Gl2.Annular.complex_degree_h hT t.2 hh

/-- Cohomology of the multi-track positive matching tensor product is supported in `δ ≥ 0`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem positiveMatchingTrackComplexes_cohGE (tracks : List (Σ m : ℕ, ExoticS4.Matching m)) :
    (trackTensor k (positiveMatchingTrackComplexes (k := k) hT tracks)).CohGE 0 := by
  refine trackTensor_cohGE fun C hC => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
  exact fun _ _ hq => Gl2.Annular.complex_degree_delta hT t.2 hq

/-- **Multi-track concentration on `δ = 0`** for positive matching complexes, given `Field k`,
`Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 3980–4012 and 4115–4130). -/
theorem positiveMatchingTrackComplexes_Hdeg_eq_bot (tracks : List (Σ m : ℕ, ExoticS4.Matching m))
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (trackTensor k (positiveMatchingTrackComplexes (k := k) hT tracks)).Hdeg h q = ⊥ := by
  refine trackTensor_Hdeg_eq_bot (fun C hC => ?_) (fun C hC => ?_) (fun C hC => ?_) hq hh
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact fun _ _ hpos => Gl2.Annular.complex_degree_h hT t.2 hpos
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact fun _ _ hneg => Gl2.Annular.complex_degree_delta hT t.2 hneg
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact Gl2.Annular.complex_brundanStroppelBound hT t.2

/-- **Catalan-product rank** for the multi-track positive matching tensor product in bidegree
`(0, 0)`, given `Field k`, `Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem positiveMatchingTrackComplexes_finrank_Hdeg_zero
    (tracks : List (Σ m : ℕ, ExoticS4.Matching m)) :
    Module.finrank k
      ((trackTensor k (positiveMatchingTrackComplexes (k := k) hT tracks)).Hdeg 0 0) =
      (tracks.map fun t => catalan t.1).prod := by
  have hrank := trackTensor_finrank_Hdeg_zero
    (tracks := positiveMatchingTrackComplexes (k := k) hT tracks)
    (fun C hC => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
      exact fun _ _ hh => Gl2.Annular.complex_degree_h hT t.2 hh)
    (fun C hC => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
      exact fun _ _ hq => Gl2.Annular.complex_degree_delta hT t.2 hq)
  rw [hrank, positiveMatchingTrackComplexes, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  exact Gl2.Annular.finrank_degree_zero hT t.2

/-- Helper constructor for `CutComplexTensorModel` whose tracks are normalized matching complexes,
given `Field k`, `Invertible (2 : R)`, `hT : Transcendental k P.teeVal`, `base`, and
crossing-boundary data (supplying `bs` via `matchingTrackComplexes_brundanStroppelBound`;
paper X, Proposition 7.2(1), lines 3980–4012 and 4115–4130). -/
def CutComplexTensorModel.ofMatchingTracks {E : Type} [Fintype E] [DecidableEq E]
    {S : Spine E} {C A : GComplex k}
    (base : CutComplexModel k S C A)
    (tracks : List (Σ m : ℕ, ExoticS4.Matching m))
    (τ : ∀ e, Fin (S.k e) → ℕ)
    (nonInterleaving : ∀ e, NonInterleaving (τ e))
    (respects_iff : ∀ w : S.Word, S.Respects w.bar ↔ w.Preserves τ)
    (crossSign : S.Word → E → ℕ → kˣ)
    (cross : C.V →ₗ[k] ((S.Bars × E × ℕ) →₀ k))
    (cross_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      cross (C.d (base.zero z)) = Spine.crossBoundary τ (fun w e i => (crossSign w e i : k)) z)
    (trackZero : (S.Word →₀ k) →ₗ[k] A.V)
    (incl_trackZero : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      base.incl.f (trackZero z) = base.zero z)
    (aw : GComplex.Hom A (trackTensor k (matchingTrackComplexes (k := k) hT tracks)))
    (aw_quasiIso : aw.QuasiIso)
    (aw_unsorted : ∀ w : S.Word, w.Preserves τ → ¬ w.Sorted τ →
      aw.f (trackZero (Finsupp.single w 1)) = 0)
    (aw_indep : ∀ c : S.Word →₀ k, (∀ w ∈ c.support, w.Sorted τ ∧ w.Preserves τ) →
      aw.f (trackZero c) = 0 → c = 0) :
    CutComplexTensorModel k S C A (matchingTrackComplexes (k := k) hT tracks) where
  toCutComplexModel := base
  τ := τ
  nonInterleaving := nonInterleaving
  respects_iff := respects_iff
  crossSign := crossSign
  cross := cross
  cross_d := cross_d
  trackZero := trackZero
  incl_trackZero := incl_trackZero
  aw := aw
  aw_quasiIso := aw_quasiIso
  aw_unsorted := aw_unsorted
  aw_indep := aw_indep
  bs := matchingTrackComplexes_brundanStroppelBound hT tracks

/-- Any complex quasi-isomorphic to the multi-track normalized matching tensor product inherits
`CohHLE 0`, `CohGE 0`, concentration on `δ = 0`, and the Catalan-product rank in bidegree `(0, 0)`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem quasiIso_matchingTrackComplexes_cohHLE {A : GComplex k}
    {tracks : List (Σ m : ℕ, ExoticS4.Matching m)}
    (hA : A.QuasiIsomorphic (trackTensor k (matchingTrackComplexes (k := k) hT tracks))) :
    A.CohHLE 0 :=
  (GComplex.QuasiIsomorphic.cohHLE_iff hA 0).2 (matchingTrackComplexes_cohHLE hT tracks)

/-- Cohomology support in `δ ≥ 0` transported along a quasi-isomorphism to the multi-track
normalized matching tensor product. -/
theorem quasiIso_matchingTrackComplexes_cohGE {A : GComplex k}
    {tracks : List (Σ m : ℕ, ExoticS4.Matching m)}
    (hA : A.QuasiIsomorphic (trackTensor k (matchingTrackComplexes (k := k) hT tracks))) :
    A.CohGE 0 :=
  (GComplex.QuasiIsomorphic.cohGE_iff hA 0).2 (matchingTrackComplexes_cohGE hT tracks)

/-- Concentration on `δ = 0` transported along a quasi-isomorphism to the multi-track normalized
matching tensor product. -/
theorem quasiIso_matchingTrackComplexes_Hdeg_eq_bot {A : GComplex k}
    {tracks : List (Σ m : ℕ, ExoticS4.Matching m)}
    (hA : A.QuasiIsomorphic (trackTensor k (matchingTrackComplexes (k := k) hT tracks)))
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    A.Hdeg h q = ⊥ :=
  (GComplex.QuasiIsomorphic.Hdeg_eq_bot_iff hA h q).2
    (matchingTrackComplexes_Hdeg_eq_bot hT tracks hq hh)

/-- Catalan-product rank in bidegree `(0, 0)` transported along a quasi-isomorphism to the
multi-track normalized matching tensor product. -/
theorem quasiIso_matchingTrackComplexes_finrank_Hdeg_zero {A : GComplex k}
    {tracks : List (Σ m : ℕ, ExoticS4.Matching m)}
    (hA : A.QuasiIsomorphic (trackTensor k (matchingTrackComplexes (k := k) hT tracks))) :
    Module.finrank k (A.Hdeg 0 0) = (tracks.map fun t => catalan t.1).prod :=
  (GComplex.QuasiIsomorphic.finrank_Hdeg hA 0 0).trans
    (matchingTrackComplexes_finrank_Hdeg_zero hT tracks)

end MatchingTracks

end PlanarHom

end ExoticS4
