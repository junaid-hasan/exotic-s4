import ExoticS4.Paper.Annular
import ExoticS4.Paper.Heart.FirstPage
import ExoticS4.Paper.Heart.Placement
import ExoticS4.Paper.Heart.QuantumSorting
import ExoticS4.Paper.PlanarHom.CutComplexTensorTransfer
import ExoticS4.Paper.PlanarHom.PureLabelPadding

/-!
# Proposition 7.2(1)–(3) and Claim 4.0 assembly for surface and annular dg categories

This module wires the merged `PlanarHom` results (`AnnularBound`, `MatchingFoamConcentration`,
`CutComplexTensorTransfer`, and `PureLabelPadding`) directly into the dg-categorical interfaces of
`Heart/Statement.lean`, `Heart/QuantumSorting.lean`, `Heart/Placement.lean`, `Heart/FirstPage.lean`,
and `Paper/Annular.lean` (`AnnularCoreGeometry`):

1. **Cohomological transfer helpers**:
   - `GComplex.QuasiIsomorphic.finite_Hdeg_iff`: finiteness of `Hdeg h q` transfers along
     `GComplex.QuasiIsomorphic`;
   - `GComplex.Hom.QuasiIso.mem_Hδ_iff` and `GComplex.Hom.cone_cohGE_of_cohomology_square`:
     transfer of cofiber bounds `CohGE n` across cohomology-commuting squares of `Hδ`-preserving
     equivalences;
   - `DGCat.Hdeg_zero_eq_span_id_of_finrank_one` and `DGCat.SimpleLabels.prop_7_3_hom`: rank-1
     endomorphism criterion for scalar `(0, 0)` endomorphisms and the exact `AnnularCoreGeometry`
     `prop_7_3` rank/finiteness package from `DGCat.SimpleLabels`.
2. **Proposition 7.2(1): `PlanarBounds` and `QuantumSemiorthogonal`** (paper X, lines 3942–3944,
   3980–4012, 4115–4130):
   - `PlanarHom.CutComplexTensorRealization` bundles a quasi-isomorphic `CutComplexTensorModel` for
     a Hom complex `X`, giving `CohHLE 0`, `CohGE 0`, `δ = 0` concentration at `(0, 0)`,
     `Hδ 0 = Hdeg 0 0`, negative-quantum-degree vanishing, and exact `(0, 0)` dimension;
   - family constructors `planarBounds_of_annularCutModels`,
     `planarBounds_of_cutComplexTensorModels`, `quantumSemiorthogonal_of_annularCutModels`, and
     `quantumSemiorthogonal_of_cutComplexTensorModels`;
   - specialized Catalan-product realizations and family constructors for
     `mkOfStrictMatchingTracks`, `mkOfStrictFoamTracks`, `mkOfExternalMatchingProduct`, and
     `mkOfExternalFoamProduct` (`StrictMatchingRealization`, `StrictFoamRealization`,
     `ExternalMatchingRealization`, `ExternalFoamRealization`).
3. **Proposition 7.2(2): `PureLabelPadding` to `SimpleLabels` and `QuantumSemiorthogonal`**
   (paper X, lines 3945–3951, 4137–4201):
   - two-stage transfer of `CohHLE 0`, `CohGE 0`, `δ = 0` concentration, `Hδ 0 = Hdeg 0 0`, and
     `finrank_Hdeg_zero` across `TriangularPaddingSystem` + `CutComplexTensorModel` and
     `annularCutModelOfQuotientPadding` + `CutComplexTensorModel` (`PureLabelCutTensorModel`);
   - constructors for `DGCat.SimpleLabels`, `DGCat.QuantumSemiorthogonal`,
     `SimpleLabels.cohGE_one`, `SimpleLabels.exists_smul_id`, and `SimpleLabels.firstPageData`
     from either direct scalar/orthogonality data or rank-1 / rank-0 `finrank_Hdeg_zero` data.
4. **Proposition 7.2(3) and `AnnularCoreGeometry` Hom-bound assembly** (paper X, lines 1742–1832,
   3934–4201):
   - `PlacementCutModel` and `placementCofiber_of_placementCutModels` derive
     `DGCat.PlacementCofiber` (and `SimpleLabels.of_placement`) from `CutComplexTensorModel`
     comparisons;
   - `Prop72SurfacePackage` packages Propositions 7.2(1)–(3) on a surface dg category;
   - `Prop72AnnularPackage` discharges `AnnularCoreGeometry`'s `hom_h`, `hom_delta`, `end_rank`,
     `formula_4_1`, and `prop_7_3` fields together with `PlanarBounds`, `SimpleLabels`,
     `QuantumSemiorthogonal`, and `SimpleLabels.firstPageData`, and builds `AnnularCoreGeometry`
     directly via `Prop72AnnularPackage.toAnnularCoreGeometry`.
-/

noncomputable section

namespace ExoticS4

/-! ### Section 1: Cohomological and linear-algebra transfer helpers -/

namespace GComplex

variable {k : Type} [Field k]

/-- Finite-dimensionality of each bidegree cohomology space `Hdeg h q` is invariant under
`GComplex.QuasiIsomorphic`. -/
theorem QuasiIsomorphic.finite_Hdeg_iff {A B : GComplex k} (hAB : A.QuasiIsomorphic B)
    (h q : ℤ) : Module.Finite k ↥(A.Hdeg h q) ↔ Module.Finite k ↥(B.Hdeg h q) := by
  obtain ⟨Z, f, g, hf, hg⟩ := hAB
  refine ⟨fun hA => ?_, fun hB => ?_⟩
  · have : Module.Finite k ↥(Z.Hdeg h q) := Module.Finite.equiv (hf.hdegEquiv h q).symm
    exact Module.Finite.equiv (hg.hdegEquiv h q)
  · have : Module.Finite k ↥(Z.Hdeg h q) := Module.Finite.equiv (hg.hdegEquiv h q).symm
    exact Module.Finite.equiv (hf.hdegEquiv h q)

/-- The linear equivalence on total cohomology induced by a quasi-isomorphism. -/
def Hom.QuasiIso.hEquiv {A B : GComplex k} {φ : Hom A B} (hφ : φ.QuasiIso) :
    A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofBijective φ.mapH hφ

/-- A quasi-isomorphism preserves and reflects membership in `Hδ m`. -/
theorem Hom.QuasiIso.mem_Hδ_iff {A B : GComplex k} {φ : Hom A B} (hφ : φ.QuasiIso)
    {m : ℤ} {ξ : A.H} : ξ ∈ A.Hδ m ↔ φ.mapH ξ ∈ B.Hδ m := by
  refine ⟨fun h => φ.mapH_mem_Hδ h, fun h => ?_⟩
  obtain ⟨ξ', hξ', hEq⟩ := φ.exists_mem_Hδ_of_mapH_mem h
  exact hφ.1 hEq ▸ hξ'

/-- The inverse cohomology equivalence of a quasi-isomorphism preserves and reflects `Hδ m`. -/
theorem Hom.QuasiIso.mem_Hδ_symm_iff {A B : GComplex k} {φ : Hom A B} (hφ : φ.QuasiIso)
    {m : ℤ} {η : B.H} : η ∈ B.Hδ m ↔ hφ.hEquiv.symm η ∈ A.Hδ m := by
  have h := hφ.mem_Hδ_iff (m := m) (ξ := hφ.hEquiv.symm η)
  have heq : φ.mapH (hφ.hEquiv.symm η) = η := hφ.hEquiv.apply_symm_apply η
  rw [heq] at h
  exact h.symm

/-- Transfer a cofiber lower bound `(cone f).CohGE n` across a cohomology-commuting square of
`Hδ`-preserving linear equivalences. -/
theorem Hom.cone_cohGE_of_cohomology_square {A B X Y : GComplex k}
    (f : Hom A B) (g : Hom X Y) {n : ℤ} (hf : (cone f).CohGE n)
    (eA : A.H ≃ₗ[k] X.H) (eB : B.H ≃ₗ[k] Y.H)
    (heA : ∀ m ξ, ξ ∈ A.Hδ m ↔ eA ξ ∈ X.Hδ m)
    (heB : ∀ m η, η ∈ B.Hδ m ↔ eB η ∈ Y.Hδ m)
    (hcomm : ∀ ξ, g.mapH (eA ξ) = eB (f.mapH ξ)) :
    (cone g).CohGE n := by
  refine g.cone_cohGE_of_exact ?_ ?_
  · intro m hm η hη
    have hηB : eB.symm η ∈ B.Hδ m := (heB m (eB.symm η)).2 (by simpa using hη)
    obtain ⟨ξ, hξ, hEq⟩ := f.surjectiveBelow_of_cone hf hm hηB
    refine ⟨eA ξ, (heA m ξ).1 hξ, ?_⟩
    rw [hcomm ξ, hEq, eB.apply_symm_apply]
  · intro m hm x hx hgx
    have hxA : eA.symm x ∈ A.Hδ m := (heA m (eA.symm x)).2 (by simpa using hx)
    have hcomm' : eB (f.mapH (eA.symm x)) = 0 := by
      rw [← hcomm (eA.symm x), eA.apply_symm_apply, hgx]
    have hf0 : f.mapH (eA.symm x) = 0 := eB.injective (hcomm'.trans (map_zero eB).symm)
    have h0 : eA.symm x = 0 := injective_of_cone_cohGE f (hf.mono hm) (eA.symm x) hxA hf0
    have := congrArg eA h0
    simpa using this

end GComplex

namespace DGCat

variable {k : Type} [Field k]

/-- If `(C.Hom X X).Hdeg 0 0` has dimension `1` and the identity class is nonzero, then
`(C.Hom X X).Hdeg 0 0` is spanned by the identity class (paper X, Proposition 7.2(2)). -/
theorem Hdeg_zero_eq_span_id_of_finrank_one {C : DGCat k} (X : C.Obj)
    (hrank : Module.finrank k ↥((C.Hom X X).Hdeg 0 0) = 1)
    (hid : (C.Hom X X).cls (C.id X) (C.id_closed X) ≠ 0) :
    (C.Hom X X).Hdeg 0 0 =
      Submodule.span k {(C.Hom X X).cls (C.id X) (C.id_closed X)} := by
  let H := (C.Hom X X).Hdeg 0 0
  let idCls : (C.Hom X X).H := (C.Hom X X).cls (C.id X) (C.id_closed X)
  have hidMem : idCls ∈ H := GComplex.cls_mem_Hdeg _ _ (C.id_deg X)
  have hle : Submodule.span k {idCls} ≤ H := (Submodule.span_singleton_le_iff_mem idCls H).2 hidMem
  have hleRange : Submodule.span k {idCls} ≤ LinearMap.range H.subtype := by
    rw [Submodule.range_subtype]
    exact hle
  have : Module.Finite k ↥H := Module.finite_of_finrank_pos (hrank ▸ Nat.zero_lt_one)
  let S : Submodule k ↥H := (Submodule.span k {idCls}).comap H.subtype
  have hSfin : Module.finrank k ↥S = 1 := by
    have heq : S.map H.subtype = Submodule.span k {idCls} := Submodule.map_comap_eq_of_le hleRange
    have hinj : Function.Injective H.subtype := Subtype.val_injective
    have e : ↥S ≃ₗ[k] ↥(Submodule.span k {idCls}) :=
      (Submodule.equivMapOfInjective H.subtype hinj S).trans (LinearEquiv.ofEq _ _ heq)
    rw [e.finrank_eq, finrank_span_singleton hid]
  have hStop : S = ⊤ := Submodule.eq_top_of_finrank_eq (hSfin.trans hrank.symm)
  have hmap : S.map H.subtype = H := by
    rw [hStop, Submodule.map_top, Submodule.range_subtype]
  exact ((Submodule.map_comap_eq_of_le hleRange).symm.trans hmap).symm

/-- Any `DGCat.SimpleLabels` family satisfies the exact `CohGE 0`, finiteness, and Kronecker-delta
rank package of `AnnularCoreGeometry.prop_7_3` (paper X, Propositions 7.2(2) and 7.3). -/
theorem SimpleLabels.prop_7_3_hom {C : DGCat k} {ι : Type} [DecidableEq ι]
    {L : ι → C.Obj} (S : C.SimpleLabels L) (a b : ι) :
    (C.Hom (L a) (L b)).CohGE 0 ∧
      Module.Finite k ↥((C.Hom (L a) (L b)).Hδ 0) ∧
      Module.finrank k ↥((C.Hom (L a) (L b)).Hδ 0) = if a = b then 1 else 0 := by
  refine ⟨S.lower a b, ?_, ?_⟩
  · by_cases hab : a = b
    · subst hab
      rw [S.Hδ_zero a]
      exact Module.Finite.span_of_finite k (Set.finite_singleton _)
    · rw [S.Hδ_zero_eq_bot hab]
      infer_instance
  · by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, S.Hδ_zero a]
      exact finrank_span_singleton (S.id_ne_zero a)
    · rw [ite_eq_right hab, S.Hδ_zero_eq_bot hab]
      exact finrank_bot k _

end DGCat

/-! ### Section 2: Proposition 7.2(1) — `PlanarBounds` and `QuantumSemiorthogonal` -/

namespace PlanarHom

section AnnularCutFamily

variable {k : Type} [Field k] {C : DGCat k} {γ : Type} {gen : γ → C.Obj}

/-- **Proposition 7.2(1) from `AnnularCutModel` + `BrundanStroppelBound`**: a family of planar
generators whose Hom complexes admit annular cut models satisfying the Brundan–Stroppel bound
satisfies `DGCat.PlanarBounds`. -/
theorem planarBounds_of_annularCutModels
    (M : ∀ a b, AnnularCutModel (C.Hom (gen a) (gen b)))
    (hBS : ∀ a b, (M a b).C.BrundanStroppelBound) :
    C.PlanarBounds gen where
  upper a b := (M a b).cohHLE
  lower a b := (M a b).cohGE
  boundary a b _ _ hq hq0 := (M a b).Hdeg_eq_bot (hBS a b) hq (by omega)

/-- **Quantum semiorthogonality from `AnnularCutModel`**: `CohHLE 0` and `CohGE 0` alone yield
`DGCat.QuantumSemiorthogonal` (negative-quantum-degree vanishing, paper X, lines 6990–6992). -/
theorem quantumSemiorthogonal_of_annularCutModels
    (M : ∀ a b, AnnularCutModel (C.Hom (gen a) (gen b))) :
    C.QuantumSemiorthogonal gen :=
  DGCat.QuantumSemiorthogonal.of_cohHLE_cohGE (fun a b => (M a b).cohHLE)
    (fun a b => (M a b).cohGE)

/-- On `δ = 0`, Hom cohomology between `AnnularCutModel`-modeled generators equals `Hdeg 0 0`. -/
theorem Hδ_zero_of_annularCutModels
    (M : ∀ a b, AnnularCutModel (C.Hom (gen a) (gen b)))
    (hBS : ∀ a b, (M a b).C.BrundanStroppelBound) (a b : γ) :
    (C.Hom (gen a) (gen b)).Hδ 0 = (C.Hom (gen a) (gen b)).Hdeg 0 0 :=
  (planarBounds_of_annularCutModels M hBS).Hδ_zero a b

/-- Exact `(0, 0)` Hom dimension from an `AnnularCutModel`. -/
theorem finrank_Hdeg_zero_of_annularCutModels
    (M : ∀ a b, AnnularCutModel (C.Hom (gen a) (gen b))) (a b : γ) :
    Module.finrank k ↥((C.Hom (gen a) (gen b)).Hdeg 0 0) =
      Module.finrank k ↥((M a b).C.deg 0 0) :=
  (M a b).finrank_Hdeg_zero

/-- Exact `δ = 0` Hom dimension from an `AnnularCutModel` with the Brundan–Stroppel bound. -/
theorem finrank_Hδ_zero_of_annularCutModels
    (M : ∀ a b, AnnularCutModel (C.Hom (gen a) (gen b)))
    (hBS : ∀ a b, (M a b).C.BrundanStroppelBound) (a b : γ) :
    Module.finrank k ↥((C.Hom (gen a) (gen b)).Hδ 0) =
      Module.finrank k ↥((M a b).C.deg 0 0) := by
  rw [Hδ_zero_of_annularCutModels M hBS a b]
  exact (M a b).finrank_Hdeg_zero

end AnnularCutFamily

/-- A `CutComplexTensorModel` realization of a Hom complex `X` up to quasi-isomorphism
(paper X, Proposition 7.2(1)/(3), lines 3980–4012, 4115–4130). -/
structure CutComplexTensorRealization {k : Type} [Field k] (X : GComplex k) where
  /-- Edge index type of the spine. -/
  E : Type
  [finE : Fintype E]
  [decE : DecidableEq E]
  /-- Spine data of the cut surface. -/
  S : Spine E
  /-- Cut complex of the surface. -/
  C : GComplex k
  /-- Track-respecting subcomplex of `C`. -/
  A : GComplex k
  /-- Ordered list of marked annular track complexes. -/
  tracks : List (GComplex k)
  /-- Full tensor-track cut model. -/
  model : CutComplexTensorModel k S C A tracks
  /-- Cut-formula quasi-isomorphism `X ≃_qi C`. -/
  quasiIso : X.QuasiIsomorphic C

attribute [instance] CutComplexTensorRealization.finE CutComplexTensorRealization.decE

namespace CutComplexTensorRealization

variable {k : Type} [Field k] {X : GComplex k} (R : CutComplexTensorRealization X)

/-- Package a `CutComplexTensorRealization X` as an `AnnularCutModel X`. -/
def toAnnularCutModel : AnnularCutModel X :=
  R.model.annularCutModelOfQuasiIso R.quasiIso

include R in
/-- Proposition 7.2(1): cohomology of `X` is supported in `h ≤ 0`. -/
theorem cohHLE : X.CohHLE 0 :=
  R.model.cohHLE_of_quasiIso R.quasiIso

include R in
/-- Proposition 7.2(1): cohomology of `X` is supported in `δ = h + q ≥ 0`. -/
theorem cohGE : X.CohGE 0 :=
  R.model.cohGE_of_quasiIso R.quasiIso

include R in
/-- Proposition 7.2(1): on `δ = 0`, cohomology of `X` vanishes away from `h = 0`. -/
theorem Hdeg_eq_bot {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) : X.Hdeg h q = ⊥ :=
  R.model.Hdeg_eq_bot_of_quasiIso R.quasiIso hq hh

include R in
/-- Proposition 7.2(1): on `δ = 0`, cohomology of `X` vanishes away from `q = 0`. -/
theorem Hdeg_eq_bot_of_q_ne {h q : ℤ} (hq : h + q = 0) (hq0 : q ≠ 0) : X.Hdeg h q = ⊥ :=
  R.Hdeg_eq_bot hq (by omega)

include R in
/-- On `δ = 0`, cohomology of `X` is concentrated in bidegree `(0, 0)`. -/
theorem Hδ_zero_eq_Hdeg : X.Hδ 0 = X.Hdeg 0 0 :=
  GComplex.Hδ_zero_eq_Hdeg X fun _ _ hq hq0 => R.Hdeg_eq_bot_of_q_ne hq hq0

include R in
/-- Cohomology of `X` vanishes in strictly negative quantum degrees `q < 0`. -/
theorem eq_bot_of_q_neg {h q : ℤ} (hq : q < 0) : X.Hdeg h q = ⊥ := by
  by_cases hh : 0 < h
  · exact R.cohHLE h q hh
  · exact R.cohGE.Hdeg_eq_bot (by omega)

include R in
/-- Exact `(0, 0)` cohomology dimension of `X`, computed by `trackTensor k R.tracks`. -/
theorem finrank_Hdeg_zero :
    Module.finrank k ↥(X.Hdeg 0 0) = Module.finrank k ↥((trackTensor k R.tracks).Hdeg 0 0) :=
  R.model.finrank_Hdeg_zero_of_quasiIso R.quasiIso

include R in
/-- Exact `δ = 0` cohomology dimension of `X`, computed by `trackTensor k R.tracks`. -/
theorem finrank_Hδ_zero :
    Module.finrank k ↥(X.Hδ 0) = Module.finrank k ↥((trackTensor k R.tracks).Hdeg 0 0) := by
  rw [R.Hδ_zero_eq_Hdeg]
  exact R.finrank_Hdeg_zero

include R in
/-- Multiplicative `(0, 0)` rank formula when every track has chains in `h ≤ 0` and `δ ≥ 0`. -/
theorem finrank_Hdeg_zero_eq_prod
    (hH : ∀ T ∈ R.tracks, ∀ h q : ℤ, 0 < h → T.deg h q = ⊥)
    (hδ : ∀ T ∈ R.tracks, ∀ h q : ℤ, h + q < 0 → T.deg h q = ⊥) :
    Module.finrank k ↥(X.Hdeg 0 0) =
      (R.tracks.map fun (T : GComplex k) => Module.finrank k ↥(T.deg 0 0)).prod :=
  R.finrank_Hdeg_zero.trans (trackTensor_finrank_Hdeg_zero hH hδ)

include R in
/-- Finite-dimensionality of `X.Hdeg 0 0` is equivalent to that of
`(trackTensor k R.tracks).Hdeg 0 0`. -/
theorem finite_Hdeg_zero_iff :
    Module.Finite k ↥(X.Hdeg 0 0) ↔
      Module.Finite k ↥((trackTensor k R.tracks).Hdeg 0 0) :=
  (R.quasiIso.finite_Hdeg_iff 0 0).trans
    ⟨fun _ => Module.Finite.equiv R.model.hdegZeroEquivTrackTensor,
     fun _ => Module.Finite.equiv R.model.hdegZeroEquivTrackTensor.symm⟩

include R in
/-- Proposition 7.2(3): the inclusion `R.model.incl : R.A → R.C` has cofiber in `δ ≥ 1`. -/
theorem cone_cohGE : (GComplex.cone R.model.incl).CohGE 1 :=
  R.model.cone_cohGE

/-- Transport a `CutComplexTensorRealization` along a quasi-isomorphism `Y ≃_qi X`. -/
def ofQuasiIso {Y : GComplex k} (hYX : Y.QuasiIsomorphic X) :
    CutComplexTensorRealization Y where
  E := R.E
  S := R.S
  C := R.C
  A := R.A
  tracks := R.tracks
  model := R.model
  quasiIso := hYX.trans R.quasiIso

end CutComplexTensorRealization

section CutComplexTensorFamily

variable {k : Type} [Field k] {C : DGCat k} {γ : Type} {gen : γ → C.Obj}

/-- **Proposition 7.2(1) from `CutComplexTensorRealization`**: a family of planar generators
modeled by `CutComplexTensorModel`s satisfies `DGCat.PlanarBounds`. -/
theorem planarBounds_of_cutComplexTensorModels
    (M : ∀ a b, CutComplexTensorRealization (C.Hom (gen a) (gen b))) :
    C.PlanarBounds gen where
  upper a b := (M a b).cohHLE
  lower a b := (M a b).cohGE
  boundary a b _ _ hq hq0 := (M a b).Hdeg_eq_bot_of_q_ne hq hq0

/-- **Quantum semiorthogonality from `CutComplexTensorRealization`** (paper X, lines 6990–6992). -/
theorem quantumSemiorthogonal_of_cutComplexTensorModels
    (M : ∀ a b, CutComplexTensorRealization (C.Hom (gen a) (gen b))) :
    C.QuantumSemiorthogonal gen :=
  (planarBounds_of_cutComplexTensorModels M).quantumSemiorthogonal

/-- `Hδ 0 = Hdeg 0 0` between `CutComplexTensorModel`-modeled planar generators. -/
theorem Hδ_zero_of_cutComplexTensorModels
    (M : ∀ a b, CutComplexTensorRealization (C.Hom (gen a) (gen b))) (a b : γ) :
    (C.Hom (gen a) (gen b)).Hδ 0 = (C.Hom (gen a) (gen b)).Hdeg 0 0 :=
  (M a b).Hδ_zero_eq_Hdeg

/-- Exact `(0, 0)` Hom dimension from `CutComplexTensorRealization`. -/
theorem finrank_Hdeg_zero_of_cutComplexTensorModels
    (M : ∀ a b, CutComplexTensorRealization (C.Hom (gen a) (gen b))) (a b : γ) :
    Module.finrank k ↥((C.Hom (gen a) (gen b)).Hdeg 0 0) =
      Module.finrank k ↥((trackTensor k (M a b).tracks).Hdeg 0 0) :=
  (M a b).finrank_Hdeg_zero

/-- Exact `δ = 0` Hom dimension from `CutComplexTensorRealization`. -/
theorem finrank_Hδ_zero_of_cutComplexTensorModels
    (M : ∀ a b, CutComplexTensorRealization (C.Hom (gen a) (gen b))) (a b : γ) :
    Module.finrank k ↥((C.Hom (gen a) (gen b)).Hδ 0) =
      Module.finrank k ↥((trackTensor k (M a b).tracks).Hdeg 0 0) :=
  (M a b).finrank_Hδ_zero

end CutComplexTensorFamily

/-! ### Specialized matching, foam, and external-product realizations -/

section SpecializedTrackRealizations

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Gl2.Pigments R} (hT : Transcendental k P.teeVal)

/-- A `CutComplexTensorModel` realization of `X` on strict diagonal matching-disk tracks
`strictMatchingTrackComplexes hT rs` (paper X, Proposition 7.2(1), lines 3980–4012, 4115–4130). -/
structure StrictMatchingRealization (X : GComplex k)
    (rs : List (Σ m : ℕ, ExoticS4.Matching m)) where
  /-- Edge index type of the spine. -/
  E : Type
  [finE : Fintype E]
  [decE : DecidableEq E]
  /-- Spine data of the cut surface. -/
  S : Spine E
  /-- Cut complex of the surface. -/
  C : GComplex k
  /-- Track-respecting subcomplex of `C`. -/
  A : GComplex k
  /-- Cut complex tensor model on strict matching tracks. -/
  model : CutComplexTensorModel k S C A (strictMatchingTrackComplexes hT rs)
  /-- Cut-formula quasi-isomorphism `X ≃_qi C`. -/
  quasiIso : X.QuasiIsomorphic C

attribute [instance] StrictMatchingRealization.finE StrictMatchingRealization.decE

namespace StrictMatchingRealization

/-- Construct a `StrictMatchingRealization` via `CutComplexTensorModel.mkOfStrictMatchingTracks`,
given `base`, `hXC`, crossing-boundary data, and `hT : Transcendental k P.teeVal` (supplying
`bs`). -/
def mkOfStrictMatchingTracks {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E} {C A : GComplex k}
    (base : CutComplexModel k S C A) (hXC : X.QuasiIsomorphic C)
    (τ : ∀ e, Fin (S.k e) → ℕ) (nonInterleaving : ∀ e, NonInterleaving (τ e))
    (respects_iff : ∀ w : S.Word, S.Respects w.bar ↔ w.Preserves τ)
    (crossSign : S.Word → E → ℕ → kˣ) (cross : C.V →ₗ[k] ((S.Bars × E × ℕ) →₀ k))
    (cross_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      cross (C.d (base.zero z)) = Spine.crossBoundary τ (fun w e i => (crossSign w e i : k)) z)
    (trackZero : (S.Word →₀ k) →ₗ[k] A.V)
    (incl_trackZero : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      base.incl.f (trackZero z) = base.zero z)
    (aw : GComplex.Hom A (trackTensor k (strictMatchingTrackComplexes hT rs)))
    (aw_quasiIso : aw.QuasiIso)
    (aw_unsorted : ∀ w : S.Word, w.Preserves τ → ¬ w.Sorted τ →
      aw.f (trackZero (Finsupp.single w 1)) = 0)
    (aw_indep : ∀ c : S.Word →₀ k, (∀ w ∈ c.support, w.Sorted τ ∧ w.Preserves τ) →
      aw.f (trackZero c) = 0 → c = 0) :
    StrictMatchingRealization hT X rs where
  E := E
  S := S
  C := C
  A := A
  model := CutComplexTensorModel.mkOfStrictMatchingTracks hT base rs τ nonInterleaving
    respects_iff crossSign cross cross_d trackZero incl_trackZero aw aw_quasiIso aw_unsorted
    aw_indep
  quasiIso := hXC

/-- Forget the strict matching-track specialization to a general `CutComplexTensorRealization`. -/
def toRealization {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : StrictMatchingRealization hT X rs) : CutComplexTensorRealization X where
  E := M.E
  S := M.S
  C := M.C
  A := M.A
  tracks := strictMatchingTrackComplexes hT rs
  model := M.model
  quasiIso := M.quasiIso

/-- Exact Catalan-product dimension in bidegree `(0, 0)` for a `StrictMatchingRealization`. -/
theorem finrank_Hdeg_zero {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : StrictMatchingRealization hT X rs) :
    Module.finrank k ↥(X.Hdeg 0 0) = (rs.map fun r => catalan r.1).prod :=
  M.model.finrank_Hdeg_zero_strictMatching_of_quasiIso hT M.quasiIso

/-- Exact Catalan-product dimension in `δ = 0` for a `StrictMatchingRealization`. -/
theorem finrank_Hδ_zero {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : StrictMatchingRealization hT X rs) :
    Module.finrank k ↥(X.Hδ 0) = (rs.map fun r => catalan r.1).prod := by
  rw [(M.toRealization hT).Hδ_zero_eq_Hdeg]
  exact M.finrank_Hdeg_zero hT

/-- Single-track specialization: a single matching track of arity `n` has `(0, 0)` rank
`catalan n` (paper X, Claim 4.0 and Proposition 7.2(1)). -/
theorem finrank_Hdeg_zero_singleton {X : GComplex k} {n : ℕ} {r : ExoticS4.Matching n}
    (M : StrictMatchingRealization hT X [⟨n, r⟩]) :
    Module.finrank k ↥(X.Hdeg 0 0) = catalan n := by
  simpa using M.finrank_Hdeg_zero hT

/-- `PlanarBounds` for a family of generators with `StrictMatchingRealization`s. -/
theorem planarBounds {C : DGCat k} {γ : Type} {gen : γ → C.Obj}
    {rs : γ → γ → List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ∀ a b, StrictMatchingRealization hT (C.Hom (gen a) (gen b)) (rs a b)) :
    C.PlanarBounds gen :=
  planarBounds_of_cutComplexTensorModels fun a b => (M a b).toRealization hT

/-- `QuantumSemiorthogonal` for a family of generators with `StrictMatchingRealization`s. -/
theorem quantumSemiorthogonal {C : DGCat k} {γ : Type} {gen : γ → C.Obj}
    {rs : γ → γ → List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ∀ a b, StrictMatchingRealization hT (C.Hom (gen a) (gen b)) (rs a b)) :
    C.QuantumSemiorthogonal gen :=
  (planarBounds hT M).quantumSemiorthogonal

end StrictMatchingRealization

/-- A `CutComplexTensorModel` realization of `X` on strict diagonal reduced-foam tracks
`Gl2.Annular.strictFoamTraceTrackList (k := k) P rs` (paper X, Proposition 7.2(1)). -/
structure StrictFoamRealization (P : Gl2.Pigments R) (X : GComplex k)
    (rs : List (Σ m : ℕ, ExoticS4.Matching m)) where
  /-- Edge index type of the spine. -/
  E : Type
  [finE : Fintype E]
  [decE : DecidableEq E]
  /-- Spine data of the cut surface. -/
  S : Spine E
  /-- Cut complex of the surface. -/
  C : GComplex k
  /-- Track-respecting subcomplex of `C`. -/
  A : GComplex k
  /-- Cut complex tensor model on strict reduced-foam tracks. -/
  model : CutComplexTensorModel k S C A (Gl2.Annular.strictFoamTraceTrackList (k := k) P rs)
  /-- Cut-formula quasi-isomorphism `X ≃_qi C`. -/
  quasiIso : X.QuasiIsomorphic C

attribute [instance] StrictFoamRealization.finE StrictFoamRealization.decE

namespace StrictFoamRealization

/-- Construct a `StrictFoamRealization` via `CutComplexTensorModel.mkOfStrictFoamTracks`, given
`base`, `hXC`, crossing-boundary data, and `hT : Transcendental k P.teeVal` (supplying `bs`). -/
def mkOfStrictFoamTracks {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E} {C A : GComplex k}
    (base : CutComplexModel k S C A) (hXC : X.QuasiIsomorphic C)
    (τ : ∀ e, Fin (S.k e) → ℕ) (nonInterleaving : ∀ e, NonInterleaving (τ e))
    (respects_iff : ∀ w : S.Word, S.Respects w.bar ↔ w.Preserves τ)
    (crossSign : S.Word → E → ℕ → kˣ) (cross : C.V →ₗ[k] ((S.Bars × E × ℕ) →₀ k))
    (cross_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      cross (C.d (base.zero z)) = Spine.crossBoundary τ (fun w e i => (crossSign w e i : k)) z)
    (trackZero : (S.Word →₀ k) →ₗ[k] A.V)
    (incl_trackZero : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      base.incl.f (trackZero z) = base.zero z)
    (aw : GComplex.Hom A (trackTensor k (Gl2.Annular.strictFoamTraceTrackList (k := k) P rs)))
    (aw_quasiIso : aw.QuasiIso)
    (aw_unsorted : ∀ w : S.Word, w.Preserves τ → ¬ w.Sorted τ →
      aw.f (trackZero (Finsupp.single w 1)) = 0)
    (aw_indep : ∀ c : S.Word →₀ k, (∀ w ∈ c.support, w.Sorted τ ∧ w.Preserves τ) →
      aw.f (trackZero c) = 0 → c = 0) :
    StrictFoamRealization (k := k) P X rs where
  E := E
  S := S
  C := C
  A := A
  model := CutComplexTensorModel.mkOfStrictFoamTracks hT base rs τ nonInterleaving respects_iff
    crossSign cross cross_d trackZero incl_trackZero aw aw_quasiIso aw_unsorted aw_indep
  quasiIso := hXC

/-- Forget the strict reduced-foam specialization to a general `CutComplexTensorRealization`. -/
def toRealization {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : StrictFoamRealization (k := k) P X rs) : CutComplexTensorRealization X where
  E := M.E
  S := M.S
  C := M.C
  A := M.A
  tracks := Gl2.Annular.strictFoamTraceTrackList (k := k) P rs
  model := M.model
  quasiIso := M.quasiIso

include hT in
/-- Exact Catalan-product dimension in bidegree `(0, 0)` for a `StrictFoamRealization`. -/
theorem finrank_Hdeg_zero {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : StrictFoamRealization (k := k) P X rs) :
    Module.finrank k ↥(X.Hdeg 0 0) = (rs.map fun r => catalan r.1).prod :=
  M.model.finrank_Hdeg_zero_strictFoam_of_quasiIso hT M.quasiIso

include hT in
/-- Exact Catalan-product dimension in `δ = 0` for a `StrictFoamRealization`. -/
theorem finrank_Hδ_zero {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : StrictFoamRealization (k := k) P X rs) :
    Module.finrank k ↥(X.Hδ 0) = (rs.map fun r => catalan r.1).prod := by
  rw [M.toRealization.Hδ_zero_eq_Hdeg]
  exact M.finrank_Hdeg_zero hT

include hT in
/-- Single-track specialization: a single reduced-foam track of arity `n` has `(0, 0)` rank
`catalan n`. -/
theorem finrank_Hdeg_zero_singleton {X : GComplex k} {n : ℕ} {r : ExoticS4.Matching n}
    (M : StrictFoamRealization (k := k) P X [⟨n, r⟩]) :
    Module.finrank k ↥(X.Hdeg 0 0) = catalan n := by
  simpa using M.finrank_Hdeg_zero hT

/-- `PlanarBounds` for a family of generators with `StrictFoamRealization`s. -/
theorem planarBounds {C : DGCat k} {γ : Type} {gen : γ → C.Obj}
    {rs : γ → γ → List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ∀ a b, StrictFoamRealization (k := k) P (C.Hom (gen a) (gen b)) (rs a b)) :
    C.PlanarBounds gen :=
  planarBounds_of_cutComplexTensorModels fun a b => (M a b).toRealization

/-- `QuantumSemiorthogonal` for a family of generators with `StrictFoamRealization`s. -/
theorem quantumSemiorthogonal {C : DGCat k} {γ : Type} {gen : γ → C.Obj}
    {rs : γ → γ → List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ∀ a b, StrictFoamRealization (k := k) P (C.Hom (gen a) (gen b)) (rs a b)) :
    C.QuantumSemiorthogonal gen :=
  (planarBounds M).quantumSemiorthogonal

end StrictFoamRealization

/-- A `CutComplexTensorModel` realization of `X` on the external product of matching-disk
diagonal bimodules, where `aw`, `aw_quasiIso`, and `bs` follow from the external product
comparison and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1)/(3), lines 3980–4012, 4115–4130). -/
structure ExternalMatchingRealization (X : GComplex k)
    (rs : List (Σ m : ℕ, ExoticS4.Matching m)) where
  /-- Edge index type of the spine. -/
  E : Type
  [finE : Fintype E]
  [decE : DecidableEq E]
  /-- Spine data of the cut surface. -/
  S : Spine E
  /-- Cut complex of the surface. -/
  C : GComplex k
  /-- Cut complex tensor model on the external matching-disk product. -/
  model : CutComplexTensorModel k S C
    (Strict.Trace.complex (Strict.Trace.boxtimesList (strictMatchingEndoBimodules hT rs)).2)
    ((strictMatchingEndoBimodules hT rs).map fun Q => Strict.Trace.complex Q.2)
  /-- Cut-formula quasi-isomorphism `X ≃_qi C`. -/
  quasiIso : X.QuasiIsomorphic C

attribute [instance] ExternalMatchingRealization.finE ExternalMatchingRealization.decE

namespace ExternalMatchingRealization

/-- Construct an `ExternalMatchingRealization` via
`CutComplexTensorModel.mkOfExternalMatchingProduct`. -/
def mkOfExternalMatchingProduct {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E} {C : GComplex k}
    (base : CutComplexModel k S C
      (Strict.Trace.complex (Strict.Trace.boxtimesList (strictMatchingEndoBimodules hT rs)).2))
    (hXC : X.QuasiIsomorphic C)
    (τ : ∀ e, Fin (S.k e) → ℕ) (nonInterleaving : ∀ e, NonInterleaving (τ e))
    (respects_iff : ∀ w : S.Word, S.Respects w.bar ↔ w.Preserves τ)
    (crossSign : S.Word → E → ℕ → kˣ) (cross : C.V →ₗ[k] ((S.Bars × E × ℕ) →₀ k))
    (cross_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      cross (C.d (base.zero z)) = Spine.crossBoundary τ (fun w e i => (crossSign w e i : k)) z)
    (trackZero : (S.Word →₀ k) →ₗ[k]
      (Strict.Trace.complex
        (Strict.Trace.boxtimesList (strictMatchingEndoBimodules hT rs)).2).V)
    (incl_trackZero : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      base.incl.f (trackZero z) = base.zero z)
    (aw_unsorted : ∀ w : S.Word, w.Preserves τ → ¬ w.Sorted τ →
      (Strict.Trace.alexanderWhitneyList (strictMatchingEndoBimodules hT rs)).f
        (trackZero (Finsupp.single w 1)) = 0)
    (aw_indep : ∀ c : S.Word →₀ k, (∀ w ∈ c.support, w.Sorted τ ∧ w.Preserves τ) →
      (Strict.Trace.alexanderWhitneyList (strictMatchingEndoBimodules hT rs)).f
        (trackZero c) = 0 → c = 0) :
    ExternalMatchingRealization hT X rs where
  E := E
  S := S
  C := C
  model := CutComplexTensorModel.mkOfExternalMatchingProduct hT rs base τ nonInterleaving
    respects_iff crossSign cross cross_d trackZero incl_trackZero aw_unsorted aw_indep
  quasiIso := hXC

/-- Forget the external matching-product specialization to a `CutComplexTensorRealization`. -/
def toRealization {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ExternalMatchingRealization hT X rs) : CutComplexTensorRealization X where
  E := M.E
  S := M.S
  C := M.C
  A := Strict.Trace.complex (Strict.Trace.boxtimesList (strictMatchingEndoBimodules hT rs)).2
  tracks := (strictMatchingEndoBimodules hT rs).map fun Q => Strict.Trace.complex Q.2
  model := M.model
  quasiIso := M.quasiIso

/-- Exact Catalan-product dimension in bidegree `(0, 0)` for an `ExternalMatchingRealization`. -/
theorem finrank_Hdeg_zero {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ExternalMatchingRealization hT X rs) :
    Module.finrank k ↥(X.Hdeg 0 0) = (rs.map fun r => catalan r.1).prod :=
  (GComplex.QuasiIsomorphic.finrank_Hdeg M.quasiIso 0 0).trans
    (M.model.externalMatchingProduct_finrank_Hdeg_zero hT)

/-- Exact Catalan-product dimension in `δ = 0` for an `ExternalMatchingRealization`. -/
theorem finrank_Hδ_zero {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ExternalMatchingRealization hT X rs) :
    Module.finrank k ↥(X.Hδ 0) = (rs.map fun r => catalan r.1).prod := by
  rw [(M.toRealization hT).Hδ_zero_eq_Hdeg]
  exact M.finrank_Hdeg_zero hT

/-- Single-track specialization: `(0, 0)` rank `catalan n`. -/
theorem finrank_Hdeg_zero_singleton {X : GComplex k} {n : ℕ} {r : ExoticS4.Matching n}
    (M : ExternalMatchingRealization hT X [⟨n, r⟩]) :
    Module.finrank k ↥(X.Hdeg 0 0) = catalan n := by
  simpa using M.finrank_Hdeg_zero hT

/-- Proposition 7.2(3): placement cofiber bound along `Strict.Trace.shuffleList` for an
`ExternalMatchingRealization`. -/
theorem shuffleList_cone_cohGE {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ExternalMatchingRealization hT X rs) :
    (GComplex.cone
      (M.model.incl.comp
        (Strict.Trace.shuffleList (strictMatchingEndoBimodules hT rs)))).CohGE 1 :=
  M.model.shuffleList_cone_cohGE

/-- `PlanarBounds` for a family of generators with `ExternalMatchingRealization`s. -/
theorem planarBounds {C : DGCat k} {γ : Type} {gen : γ → C.Obj}
    {rs : γ → γ → List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ∀ a b, ExternalMatchingRealization hT (C.Hom (gen a) (gen b)) (rs a b)) :
    C.PlanarBounds gen :=
  planarBounds_of_cutComplexTensorModels fun a b => (M a b).toRealization hT

/-- `QuantumSemiorthogonal` for a family of generators with `ExternalMatchingRealization`s. -/
theorem quantumSemiorthogonal {C : DGCat k} {γ : Type} {gen : γ → C.Obj}
    {rs : γ → γ → List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ∀ a b, ExternalMatchingRealization hT (C.Hom (gen a) (gen b)) (rs a b)) :
    C.QuantumSemiorthogonal gen :=
  (planarBounds hT M).quantumSemiorthogonal

end ExternalMatchingRealization

/-- A `CutComplexTensorModel` realization of `X` on the external product of matching reduced-foam
diagonal bimodules, where `aw`, `aw_quasiIso`, and `bs` follow from the external product
comparison and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1)/(3), lines 3980–4012, 4115–4130). -/
structure ExternalFoamRealization (P : Gl2.Pigments R) (X : GComplex k)
    (rs : List (Σ m : ℕ, ExoticS4.Matching m)) where
  /-- Edge index type of the spine. -/
  E : Type
  [finE : Fintype E]
  [decE : DecidableEq E]
  /-- Spine data of the cut surface. -/
  S : Spine E
  /-- Cut complex of the surface. -/
  C : GComplex k
  /-- Cut complex tensor model on the external reduced-foam product. -/
  model : CutComplexTensorModel k S C
    (Strict.Trace.complex
      (Strict.Trace.boxtimesList (strictFoamEndoBimodules (k := k) P rs)).2)
    ((strictFoamEndoBimodules (k := k) P rs).map fun Q => Strict.Trace.complex Q.2)
  /-- Cut-formula quasi-isomorphism `X ≃_qi C`. -/
  quasiIso : X.QuasiIsomorphic C

attribute [instance] ExternalFoamRealization.finE ExternalFoamRealization.decE

namespace ExternalFoamRealization

/-- Construct an `ExternalFoamRealization` via `CutComplexTensorModel.mkOfExternalFoamProduct`. -/
def mkOfExternalFoamProduct {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E} {C : GComplex k}
    (base : CutComplexModel k S C
      (Strict.Trace.complex
        (Strict.Trace.boxtimesList (strictFoamEndoBimodules (k := k) P rs)).2))
    (hXC : X.QuasiIsomorphic C)
    (τ : ∀ e, Fin (S.k e) → ℕ) (nonInterleaving : ∀ e, NonInterleaving (τ e))
    (respects_iff : ∀ w : S.Word, S.Respects w.bar ↔ w.Preserves τ)
    (crossSign : S.Word → E → ℕ → kˣ) (cross : C.V →ₗ[k] ((S.Bars × E × ℕ) →₀ k))
    (cross_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      cross (C.d (base.zero z)) = Spine.crossBoundary τ (fun w e i => (crossSign w e i : k)) z)
    (trackZero : (S.Word →₀ k) →ₗ[k]
      (Strict.Trace.complex
        (Strict.Trace.boxtimesList (strictFoamEndoBimodules (k := k) P rs)).2).V)
    (incl_trackZero : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      base.incl.f (trackZero z) = base.zero z)
    (aw_unsorted : ∀ w : S.Word, w.Preserves τ → ¬ w.Sorted τ →
      (Strict.Trace.alexanderWhitneyList (strictFoamEndoBimodules (k := k) P rs)).f
        (trackZero (Finsupp.single w 1)) = 0)
    (aw_indep : ∀ c : S.Word →₀ k, (∀ w ∈ c.support, w.Sorted τ ∧ w.Preserves τ) →
      (Strict.Trace.alexanderWhitneyList (strictFoamEndoBimodules (k := k) P rs)).f
        (trackZero c) = 0 → c = 0) :
    ExternalFoamRealization (k := k) P X rs where
  E := E
  S := S
  C := C
  model := CutComplexTensorModel.mkOfExternalFoamProduct hT rs base τ nonInterleaving respects_iff
    crossSign cross cross_d trackZero incl_trackZero aw_unsorted aw_indep
  quasiIso := hXC

/-- Forget the external reduced-foam specialization to a `CutComplexTensorRealization`. -/
def toRealization {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ExternalFoamRealization (k := k) P X rs) : CutComplexTensorRealization X where
  E := M.E
  S := M.S
  C := M.C
  A := Strict.Trace.complex
    (Strict.Trace.boxtimesList (strictFoamEndoBimodules (k := k) P rs)).2
  tracks := (strictFoamEndoBimodules (k := k) P rs).map fun Q => Strict.Trace.complex Q.2
  model := M.model
  quasiIso := M.quasiIso

include hT in
/-- Exact Catalan-product dimension in bidegree `(0, 0)` for an `ExternalFoamRealization`. -/
theorem finrank_Hdeg_zero {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ExternalFoamRealization (k := k) P X rs) :
    Module.finrank k ↥(X.Hdeg 0 0) = (rs.map fun r => catalan r.1).prod :=
  (GComplex.QuasiIsomorphic.finrank_Hdeg M.quasiIso 0 0).trans
    (M.model.externalFoamProduct_finrank_Hdeg_zero hT)

include hT in
/-- Exact Catalan-product dimension in `δ = 0` for an `ExternalFoamRealization`. -/
theorem finrank_Hδ_zero {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ExternalFoamRealization (k := k) P X rs) :
    Module.finrank k ↥(X.Hδ 0) = (rs.map fun r => catalan r.1).prod := by
  rw [M.toRealization.Hδ_zero_eq_Hdeg]
  exact M.finrank_Hdeg_zero hT

include hT in
/-- Single-track specialization: `(0, 0)` rank `catalan n`. -/
theorem finrank_Hdeg_zero_singleton {X : GComplex k} {n : ℕ} {r : ExoticS4.Matching n}
    (M : ExternalFoamRealization (k := k) P X [⟨n, r⟩]) :
    Module.finrank k ↥(X.Hdeg 0 0) = catalan n := by
  simpa using M.finrank_Hdeg_zero hT

/-- Proposition 7.2(3): placement cofiber bound along `Strict.Trace.shuffleList` for an
`ExternalFoamRealization`. -/
theorem shuffleList_cone_cohGE {X : GComplex k} {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ExternalFoamRealization (k := k) P X rs) :
    (GComplex.cone
      (M.model.incl.comp
        (Strict.Trace.shuffleList (strictFoamEndoBimodules (k := k) P rs)))).CohGE 1 :=
  M.model.shuffleList_cone_cohGE

/-- `PlanarBounds` for a family of generators with `ExternalFoamRealization`s. -/
theorem planarBounds {C : DGCat k} {γ : Type} {gen : γ → C.Obj}
    {rs : γ → γ → List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ∀ a b, ExternalFoamRealization (k := k) P (C.Hom (gen a) (gen b)) (rs a b)) :
    C.PlanarBounds gen :=
  planarBounds_of_cutComplexTensorModels fun a b => (M a b).toRealization

/-- `QuantumSemiorthogonal` for a family of generators with `ExternalFoamRealization`s. -/
theorem quantumSemiorthogonal {C : DGCat k} {γ : Type} {gen : γ → C.Obj}
    {rs : γ → γ → List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : ∀ a b, ExternalFoamRealization (k := k) P (C.Hom (gen a) (gen b)) (rs a b)) :
    C.QuantumSemiorthogonal gen :=
  (planarBounds M).quantumSemiorthogonal

end ExternalFoamRealization

end SpecializedTrackRealizations

/-! ### Section 3: Proposition 7.2(2) — `PureLabelPadding` to `SimpleLabels` -/

section PaddingTransfer

variable {k : Type} [Field k]

/-- Build a `PureLabelPaddingModel X` directly from a `TriangularPaddingSystem` on `P` and a
power-level `CutComplexTensorModel` on `C` (paper X, lines 4115–4201). -/
def PureLabelPaddingModel.ofTriangularCutTensor {X P C A : GComplex k} {m : ℕ}
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E} {tracks : List (GComplex k)}
    (T : TriangularPaddingSystem P m) (M : CutComplexTensorModel k S C A tracks)
    (hPure : X.QuasiIsomorphic T.baseSubcomplex.complex)
    (hPow : P.QuasiIsomorphic C) :
    PureLabelPaddingModel X :=
  PureLabelPaddingModel.ofTriangular T hPure hPow M.deg_h M.deg_neg

/-- Combine a `PureLabelPaddingModel X` with a `CutComplexTensorModel` on its power-level cut
complex `P.C` to obtain a `CutComplexTensorRealization X`. -/
def CutComplexTensorRealization.ofPureLabelPadding {X : GComplex k}
    (P : PureLabelPaddingModel X) {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
    {A : GComplex k} {tracks : List (GComplex k)}
    (M : CutComplexTensorModel k S P.C A tracks) :
    CutComplexTensorRealization X where
  E := E
  S := S
  C := P.C
  A := A
  tracks := tracks
  model := M
  quasiIso := P.quasiIsomorphic

/-- Two-stage transfer across a `TriangularPaddingSystem` and a `CutComplexTensorModel`,
yielding a `CutComplexTensorRealization X` (with `CohHLE 0`, `CohGE 0`, `δ = 0` concentration at
`q = 0`, `Hδ 0 = Hdeg 0 0`, and `finrank_Hdeg_zero`). -/
def CutComplexTensorRealization.ofTriangularCutTensor {X P C A : GComplex k} {m : ℕ}
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E} {tracks : List (GComplex k)}
    (T : TriangularPaddingSystem P m) (M : CutComplexTensorModel k S C A tracks)
    (hPure : X.QuasiIsomorphic T.baseSubcomplex.complex)
    (hPow : P.QuasiIsomorphic C) :
    CutComplexTensorRealization X :=
  CutComplexTensorRealization.ofPureLabelPadding
    (PureLabelPaddingModel.ofTriangularCutTensor T M hPure hPow) M

/-- Dual quotient-padding transfer (`annularCutModelOfQuotientPadding` + `CutComplexTensorModel`):
if a padded subcomplex `K ≤ P` has a finite filtration by nonempty `UnitIncidenceSimplexLayer`s,
`X ≃_qi P`, `P / K ≃_qi C`, and `C` carries a `CutComplexTensorModel`, then `X` inherits a full
`CutComplexTensorRealization`. -/
def CutComplexTensorRealization.ofQuotientPaddingCutTensor {X P C A : GComplex k}
    (K : P.Subcomplex) {m : ℕ} (F : GComplex.FiniteSubcomplexFiltration K.complex m)
    (hL : ∀ i : Fin m, UnitIncidenceSimplexLayer (F.layer i))
    (hXP : X.QuasiIsomorphic P) (hKC : K.quotient.QuasiIsomorphic C)
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E} {tracks : List (GComplex k)}
    (M : CutComplexTensorModel k S C A tracks) :
    CutComplexTensorRealization X where
  E := E
  S := S
  C := C
  A := A
  tracks := tracks
  model := M
  quasiIso :=
    (annularCutModelOfQuotientPadding K F hL hXP hKC M.deg_h M.deg_neg).quasiIso

/-- A pure-label Hom complex `X` realized by a `PureLabelPaddingModel` over a power-level
`CutComplexTensorModel` (paper X, Proposition 7.2(1)–(2), lines 3945–3951, 4115–4201). -/
structure PureLabelCutTensorModel {k : Type} [Field k] (X : GComplex k) where
  /-- Two-stage simplex-contraction padding comparison from pure labels to powers. -/
  padding : PureLabelPaddingModel X
  /-- Edge index type of the power-level spine. -/
  E : Type
  [finE : Fintype E]
  [decE : DecidableEq E]
  /-- Spine data of the power-level cut surface. -/
  S : Spine E
  /-- Track-respecting subcomplex of `padding.C`. -/
  A : GComplex k
  /-- Ordered list of annular track complexes. -/
  tracks : List (GComplex k)
  /-- Power-level cut complex tensor model on `padding.C`. -/
  tensor : CutComplexTensorModel k S padding.C A tracks

attribute [instance] PureLabelCutTensorModel.finE PureLabelCutTensorModel.decE

namespace PureLabelCutTensorModel

variable {k : Type} [Field k] {X : GComplex k} (M : PureLabelCutTensorModel X)

/-- Construct a `PureLabelCutTensorModel` directly from a `TriangularPaddingSystem` and a
power-level `CutComplexTensorModel`. -/
def ofTriangular {P C A : GComplex k} {m : ℕ}
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E} {tracks : List (GComplex k)}
    (T : TriangularPaddingSystem P m) (N : CutComplexTensorModel k S C A tracks)
    (hPure : X.QuasiIsomorphic T.baseSubcomplex.complex)
    (hPow : P.QuasiIsomorphic C) :
    PureLabelCutTensorModel X where
  padding := PureLabelPaddingModel.ofTriangularCutTensor T N hPure hPow
  E := E
  S := S
  A := A
  tracks := tracks
  tensor := N

/-- Package a `PureLabelCutTensorModel X` as a `CutComplexTensorRealization X`. -/
def toRealization : CutComplexTensorRealization X :=
  CutComplexTensorRealization.ofPureLabelPadding M.padding M.tensor

/-- Package a `PureLabelCutTensorModel X` as an `AnnularCutModel X`. -/
def toAnnularCutModel : AnnularCutModel X :=
  M.padding.toAnnularCutModel

include M in
/-- Direct transfer of `CohHLE 0` across padding and `CutComplexTensorModel`. -/
theorem cohHLE : X.CohHLE 0 :=
  M.toRealization.cohHLE

include M in
/-- Direct transfer of `CohGE 0` across padding and `CutComplexTensorModel`. -/
theorem cohGE : X.CohGE 0 :=
  M.toRealization.cohGE

include M in
/-- Direct transfer of `δ = 0` concentration at `h = 0` across padding and
`CutComplexTensorModel`. -/
theorem Hdeg_eq_bot {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) : X.Hdeg h q = ⊥ :=
  M.toRealization.Hdeg_eq_bot hq hh

include M in
/-- Direct transfer of `δ = 0` concentration at `q = 0` across padding and
`CutComplexTensorModel`. -/
theorem Hdeg_eq_bot_of_q_ne {h q : ℤ} (hq : h + q = 0) (hq0 : q ≠ 0) : X.Hdeg h q = ⊥ :=
  M.toRealization.Hdeg_eq_bot_of_q_ne hq hq0

include M in
/-- On `δ = 0`, cohomology of `X` equals `Hdeg 0 0`. -/
theorem Hδ_zero_eq_Hdeg : X.Hδ 0 = X.Hdeg 0 0 :=
  M.toRealization.Hδ_zero_eq_Hdeg

include M in
/-- Cohomology of `X` vanishes in negative quantum degrees `q < 0`. -/
theorem eq_bot_of_q_neg {h q : ℤ} (hq : q < 0) : X.Hdeg h q = ⊥ :=
  M.toRealization.eq_bot_of_q_neg hq

include M in
/-- Direct transfer of `finrank_Hdeg_zero` to `trackTensor k M.tracks`. -/
theorem finrank_Hdeg_zero :
    Module.finrank k ↥(X.Hdeg 0 0) = Module.finrank k ↥((trackTensor k M.tracks).Hdeg 0 0) :=
  M.toRealization.finrank_Hdeg_zero

include M in
/-- Direct transfer of `finrank_Hdeg_zero` to the `(0, 0)` chains of `M.padding.C`. -/
theorem finrank_Hdeg_zero_eq_deg :
    Module.finrank k ↥(X.Hdeg 0 0) = Module.finrank k ↥(M.padding.C.deg 0 0) :=
  M.padding.finrank_Hdeg_zero

include M in
/-- Direct transfer of `finrank` on `Hδ 0` to `trackTensor k M.tracks`. -/
theorem finrank_Hδ_zero :
    Module.finrank k ↥(X.Hδ 0) = Module.finrank k ↥((trackTensor k M.tracks).Hdeg 0 0) :=
  M.toRealization.finrank_Hδ_zero

include M in
/-- Finiteness of `X.Hdeg 0 0` matches finiteness of `(trackTensor k M.tracks).Hdeg 0 0`. -/
theorem finite_Hdeg_zero_iff :
    Module.Finite k ↥(X.Hdeg 0 0) ↔
      Module.Finite k ↥((trackTensor k M.tracks).Hdeg 0 0) :=
  M.toRealization.finite_Hdeg_zero_iff

include M in
/-- Finiteness of `X.Hdeg 0 0` matches finiteness of `M.padding.C.deg 0 0`. -/
theorem finite_Hdeg_zero_iff_deg :
    Module.Finite k ↥(X.Hdeg 0 0) ↔ Module.Finite k ↥(M.padding.C.deg 0 0) := by
  let e := M.padding.C.zeroDegreeClassEquiv (M.padding.deg_h (0 + 1) 0 (by omega))
    (M.padding.deg_delta (0 - 1) 0 (by omega))
  exact (M.padding.quasiIsomorphic.finite_Hdeg_iff 0 0).trans
    ⟨fun _ => Module.Finite.equiv e.symm, fun _ => Module.Finite.equiv e⟩

include M in
/-- Proposition 7.2(3) power-level cofiber bound `CohGE 1` for `M.tensor.incl`. -/
theorem cone_cohGE : (GComplex.cone M.tensor.incl).CohGE 1 :=
  M.tensor.cone_cohGE

end PureLabelCutTensorModel

section SimpleLabelsConstructors

variable {C : DGCat k} {ι : Type} {L : ι → C.Obj}

/-- Construct `DGCat.SimpleLabels` from `DGCat.PlanarBounds` together with scalar `(0, 0)`
endomorphisms and orthogonality of distinct labels (paper X, Proposition 7.2(2)). -/
theorem simpleLabels_of_planarBounds (PB : C.PlanarBounds L)
    (scalar : ∀ μ, (C.Hom (L μ) (L μ)).Hdeg 0 0 =
      Submodule.span k {(C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ))})
    (id_ne_zero : ∀ μ, (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0)
    (orthogonal : ∀ μ ν, μ ≠ ν → (C.Hom (L μ) (L ν)).Hdeg 0 0 = ⊥) :
    C.SimpleLabels L where
  lower := PB.lower
  boundary := PB.boundary
  scalar := scalar
  id_ne_zero := id_ne_zero
  orthogonal := orthogonal

/-- Construct `DGCat.SimpleLabels` from `DGCat.PlanarBounds` and rank-1 / rank-0 `(0, 0)` Hom
dimensions (paper X, Proposition 7.2(2)). -/
theorem simpleLabels_of_planarBounds_finrank (PB : C.PlanarBounds L)
    (hdiag : ∀ μ, Module.finrank k ↥((C.Hom (L μ) (L μ)).Hdeg 0 0) = 1)
    (id_ne_zero : ∀ μ, (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0)
    (hoff_fin : ∀ μ ν, μ ≠ ν → Module.Finite k ↥((C.Hom (L μ) (L ν)).Hdeg 0 0))
    (hoff_rank : ∀ μ ν, μ ≠ ν → Module.finrank k ↥((C.Hom (L μ) (L ν)).Hdeg 0 0) = 0) :
    C.SimpleLabels L :=
  simpleLabels_of_planarBounds PB
    (fun μ => DGCat.Hdeg_zero_eq_span_id_of_finrank_one (L μ) (hdiag μ) (id_ne_zero μ))
    id_ne_zero
    (fun μ ν hne => by
      have : Module.Finite k ↥((C.Hom (L μ) (L ν)).Hdeg 0 0) := hoff_fin μ ν hne
      exact Submodule.finrank_eq_zero.1 (hoff_rank μ ν hne))

/-- Construct `DGCat.SimpleLabels` from a family of `PureLabelPaddingModel`s with power-level
Brundan–Stroppel bounds and scalar/orthogonal `(0, 0)` Homs (paper X, Proposition 7.2(2)). -/
theorem simpleLabels_of_pureLabelPadding
    (M : ∀ μ ν, PureLabelPaddingModel (C.Hom (L μ) (L ν)))
    (hBS : ∀ μ ν, (M μ ν).C.BrundanStroppelBound)
    (scalar : ∀ μ, (C.Hom (L μ) (L μ)).Hdeg 0 0 =
      Submodule.span k {(C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ))})
    (id_ne_zero : ∀ μ, (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0)
    (orthogonal : ∀ μ ν, μ ≠ ν → (C.Hom (L μ) (L ν)).Hdeg 0 0 = ⊥) :
    C.SimpleLabels L :=
  simpleLabels_of_planarBounds
    (planarBounds_of_annularCutModels (fun μ ν => (M μ ν).toAnnularCutModel) hBS)
    scalar id_ne_zero orthogonal

/-- Construct `DGCat.SimpleLabels` from `PureLabelPaddingModel`s with Brundan–Stroppel bounds and
rank-1 / rank-0 `(0, 0)` chain spaces `(M μ ν).C.deg 0 0`. -/
theorem simpleLabels_of_pureLabelPadding_finrank
    (M : ∀ μ ν, PureLabelPaddingModel (C.Hom (L μ) (L ν)))
    (hBS : ∀ μ ν, (M μ ν).C.BrundanStroppelBound)
    (hdiag : ∀ μ, Module.finrank k ↥((M μ μ).C.deg 0 0) = 1)
    (id_ne_zero : ∀ μ, (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0)
    (hoff_fin : ∀ μ ν, μ ≠ ν → Module.Finite k ↥((M μ ν).C.deg 0 0))
    (hoff_rank : ∀ μ ν, μ ≠ ν → Module.finrank k ↥((M μ ν).C.deg 0 0) = 0) :
    C.SimpleLabels L :=
  simpleLabels_of_planarBounds_finrank
    (planarBounds_of_annularCutModels (fun μ ν => (M μ ν).toAnnularCutModel) hBS)
    (fun μ => (M μ μ).finrank_Hdeg_zero.trans (hdiag μ))
    id_ne_zero
    (fun μ ν hne => by
      have : Module.Finite k ↥((M μ ν).C.deg 0 0) := hoff_fin μ ν hne
      let e := (M μ ν).C.zeroDegreeClassEquiv ((M μ ν).deg_h (0 + 1) 0 (by omega))
        ((M μ ν).deg_delta (0 - 1) 0 (by omega))
      exact ((M μ ν).quasiIsomorphic.finite_Hdeg_iff 0 0).2 (Module.Finite.equiv e))
    (fun μ ν hne => (M μ ν).finrank_Hdeg_zero.trans (hoff_rank μ ν hne))

/-- `DGCat.PlanarBounds` for pure labels realized by `PureLabelCutTensorModel`s. -/
theorem planarBounds_of_pureLabelCutTensor
    (M : ∀ μ ν, PureLabelCutTensorModel (C.Hom (L μ) (L ν))) :
    C.PlanarBounds L :=
  planarBounds_of_cutComplexTensorModels fun μ ν => (M μ ν).toRealization

/-- `DGCat.QuantumSemiorthogonal` for pure labels realized by `PureLabelCutTensorModel`s. -/
theorem quantumSemiorthogonal_of_pureLabelCutTensor
    (M : ∀ μ ν, PureLabelCutTensorModel (C.Hom (L μ) (L ν))) :
    C.QuantumSemiorthogonal L :=
  (planarBounds_of_pureLabelCutTensor M).quantumSemiorthogonal

/-- **Proposition 7.2(2) from `PureLabelCutTensorModel`**: constructs `DGCat.SimpleLabels` from
two-stage padding + `CutComplexTensorModel` realizations with scalar `(0, 0)` endomorphisms and
orthogonal distinct labels. -/
theorem simpleLabels_of_pureLabelCutTensor
    (M : ∀ μ ν, PureLabelCutTensorModel (C.Hom (L μ) (L ν)))
    (scalar : ∀ μ, (C.Hom (L μ) (L μ)).Hdeg 0 0 =
      Submodule.span k {(C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ))})
    (id_ne_zero : ∀ μ, (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0)
    (orthogonal : ∀ μ ν, μ ≠ ν → (C.Hom (L μ) (L ν)).Hdeg 0 0 = ⊥) :
    C.SimpleLabels L :=
  simpleLabels_of_planarBounds (planarBounds_of_pureLabelCutTensor M) scalar id_ne_zero orthogonal

/-- **Proposition 7.2(2) from `PureLabelCutTensorModel` via track-tensor ranks**: constructs
`DGCat.SimpleLabels` when the track-tensor `(0, 0)` cohomology has rank `1` on the diagonal (with
nonzero identity) and finite rank `0` off the diagonal. -/
theorem simpleLabels_of_pureLabelCutTensor_finrank
    (M : ∀ μ ν, PureLabelCutTensorModel (C.Hom (L μ) (L ν)))
    (hdiag : ∀ μ, Module.finrank k ↥((trackTensor k (M μ μ).tracks).Hdeg 0 0) = 1)
    (id_ne_zero : ∀ μ, (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0)
    (hoff_fin : ∀ μ ν, μ ≠ ν → Module.Finite k ↥((trackTensor k (M μ ν).tracks).Hdeg 0 0))
    (hoff_rank : ∀ μ ν, μ ≠ ν →
      Module.finrank k ↥((trackTensor k (M μ ν).tracks).Hdeg 0 0) = 0) :
    C.SimpleLabels L :=
  simpleLabels_of_planarBounds_finrank (planarBounds_of_pureLabelCutTensor M)
    (fun μ => (M μ μ).finrank_Hdeg_zero.trans (hdiag μ))
    id_ne_zero
    (fun μ ν hne => (M μ ν).finite_Hdeg_zero_iff.2 (hoff_fin μ ν hne))
    (fun μ ν hne => (M μ ν).finrank_Hdeg_zero.trans (hoff_rank μ ν hne))

/-- **Proposition 7.2(2) from `PureLabelCutTensorModel` via `(0, 0)` cut chains**: constructs
`DGCat.SimpleLabels` when `M.padding.C.deg 0 0` has rank `1` on the diagonal (with nonzero
identity) and vanishes off the diagonal. -/
theorem simpleLabels_of_pureLabelCutTensor_deg_zero
    (M : ∀ μ ν, PureLabelCutTensorModel (C.Hom (L μ) (L ν)))
    (hdiag : ∀ μ, Module.finrank k ↥((M μ μ).padding.C.deg 0 0) = 1)
    (id_ne_zero : ∀ μ, (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0)
    (hoff : ∀ μ ν, μ ≠ ν → (M μ ν).padding.C.deg 0 0 = ⊥) :
    C.SimpleLabels L :=
  simpleLabels_of_pureLabelPadding_finrank (fun μ ν => (M μ ν).padding)
    (fun μ ν => (M μ ν).tensor.brundanStroppelBound) hdiag id_ne_zero
    (fun μ ν hne => by rw [hoff μ ν hne]; infer_instance)
    (fun μ ν hne => by rw [hoff μ ν hne]; exact finrank_bot k _)

/-- Distinct pure labels realized by `PureLabelCutTensorModel`s have Hom supported in `δ ≥ 1`
(`SimpleLabels.cohGE_one`). -/
theorem cohGE_one_of_pureLabelCutTensor
    (M : ∀ μ ν, PureLabelCutTensorModel (C.Hom (L μ) (L ν)))
    (hdiag : ∀ μ, Module.finrank k ↥((trackTensor k (M μ μ).tracks).Hdeg 0 0) = 1)
    (id_ne_zero : ∀ μ, (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0)
    (hoff_fin : ∀ μ ν, μ ≠ ν → Module.Finite k ↥((trackTensor k (M μ ν).tracks).Hdeg 0 0))
    (hoff_rank : ∀ μ ν, μ ≠ ν →
      Module.finrank k ↥((trackTensor k (M μ ν).tracks).Hdeg 0 0) = 0)
    {μ ν : ι} (hne : μ ≠ ν) :
    (C.Hom (L μ) (L ν)).CohGE 1 :=
  (simpleLabels_of_pureLabelCutTensor_finrank M hdiag id_ne_zero hoff_fin hoff_rank).cohGE_one hne

/-- Every `δ = 0` endomorphism class of a pure label realized by `PureLabelCutTensorModel` is a
scalar multiple of the identity (`SimpleLabels.exists_smul_id`). -/
theorem exists_smul_id_of_pureLabelCutTensor
    (M : ∀ μ ν, PureLabelCutTensorModel (C.Hom (L μ) (L ν)))
    (hdiag : ∀ μ, Module.finrank k ↥((trackTensor k (M μ μ).tracks).Hdeg 0 0) = 1)
    (id_ne_zero : ∀ μ, (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0)
    (hoff_fin : ∀ μ ν, μ ≠ ν → Module.Finite k ↥((trackTensor k (M μ ν).tracks).Hdeg 0 0))
    (hoff_rank : ∀ μ ν, μ ≠ ν →
      Module.finrank k ↥((trackTensor k (M μ ν).tracks).Hdeg 0 0) = 0)
    (μ : ι) {ξ : (C.Hom (L μ) (L μ)).H} (hξ : ξ ∈ (C.Hom (L μ) (L μ)).Hδ 0) :
    ∃ c : k, c • (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) = ξ :=
  (simpleLabels_of_pureLabelCutTensor_finrank M hdiag id_ne_zero hoff_fin hoff_rank).exists_smul_id
    μ hξ

/-- First-page trace data (`Heart/FirstPage.lean`) built from `PureLabelCutTensorModel`s. -/
def firstPageDataOfPureLabelCutTensor
    (M : ∀ μ ν, PureLabelCutTensorModel (C.Hom (L μ) (L ν)))
    (hdiag : ∀ μ, Module.finrank k ↥((trackTensor k (M μ μ).tracks).Hdeg 0 0) = 1)
    (id_ne_zero : ∀ μ, (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0)
    (hoff_fin : ∀ μ ν, μ ≠ ν → Module.Finite k ↥((trackTensor k (M μ ν).tracks).Hdeg 0 0))
    (hoff_rank : ∀ μ ν, μ ≠ ν →
      Module.finrank k ↥((trackTensor k (M μ ν).tracks).Hdeg 0 0) = 0)
    (Φ : ι → C.Obj) (hΦ : ∀ ν, C.InHeart L (Φ ν)) :
    PageTrace.FirstPageData k ι :=
  (simpleLabels_of_pureLabelCutTensor_finrank M hdiag id_ne_zero hoff_fin hoff_rank).firstPageData
    Φ hΦ

end SimpleLabelsConstructors

end PaddingTransfer

/-! ### Section 4: Proposition 7.2(3) placement cofiber and `AnnularCoreGeometry` assembly -/

section PlacementCofiber

variable {k : Type} [Field k]

/-- Transfer the Proposition 7.2(3) cofiber bound `(GComplex.cone M.incl).CohGE 1` across any
cohomology-commuting square of `Hδ`-preserving linear equivalences. -/
theorem CutComplexTensorModel.cone_cohGE_of_cohomology_square
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
    {C A X Y : GComplex k} {tracks : List (GComplex k)}
    (M : CutComplexTensorModel k S C A tracks) (φ : GComplex.Hom X Y)
    (eA : A.H ≃ₗ[k] X.H) (eC : C.H ≃ₗ[k] Y.H)
    (heA : ∀ m ξ, ξ ∈ A.Hδ m ↔ eA ξ ∈ X.Hδ m)
    (heC : ∀ m η, η ∈ C.Hδ m ↔ eC η ∈ Y.Hδ m)
    (hcomm : ∀ ξ, φ.mapH (eA ξ) = eC (M.incl.mapH ξ)) :
    (GComplex.cone φ).CohGE 1 :=
  M.incl.cone_cohGE_of_cohomology_square φ M.cone_cohGE eA eC heA heC hcomm

/-- Transfer the Proposition 7.2(3) cofiber bound directly from a `CutComplexTensorModel` along
a covariant square of quasi-isomorphisms `ψ : X → A`, `u : C → Y`. -/
theorem CutComplexTensorModel.cone_cohGE_of_quasiIso_square
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
    {C A X Y : GComplex k} {tracks : List (GComplex k)}
    (M : CutComplexTensorModel k S C A tracks) (φ : GComplex.Hom X Y)
    (ψ : GComplex.Hom X A) (hψ : ψ.QuasiIso)
    (u : GComplex.Hom C Y) (hu : u.QuasiIso)
    (hcomm : ∀ ξ, φ.mapH ξ = u.mapH (M.incl.mapH (ψ.mapH ξ))) :
    (GComplex.cone φ).CohGE 1 :=
  M.cone_cohGE_of_cohomology_square φ hψ.hEquiv.symm hu.hEquiv
    (fun _ _ => hψ.mem_Hδ_symm_iff)
    (fun _ _ => hu.mem_Hδ_iff)
    (fun ξ => by
      rw [hcomm (hψ.hEquiv.symm ξ)]
      have h2 : ψ.mapH (hψ.hEquiv.symm ξ) = ξ := hψ.hEquiv.apply_symm_apply ξ
      rw [h2]; rfl)

/-- Transfer the Proposition 7.2(3) cofiber bound directly from a `CutComplexTensorModel` along
a contravariant square of quasi-isomorphisms `ψ : X → A`, `v : Y → C`. -/
theorem CutComplexTensorModel.cone_cohGE_of_contravariant_square
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
    {C A X Y : GComplex k} {tracks : List (GComplex k)}
    (M : CutComplexTensorModel k S C A tracks) (φ : GComplex.Hom X Y)
    (ψ : GComplex.Hom X A) (hψ : ψ.QuasiIso)
    (v : GComplex.Hom Y C) (hv : v.QuasiIso)
    (hcomm : ∀ ξ, v.mapH (φ.mapH ξ) = M.incl.mapH (ψ.mapH ξ)) :
    (GComplex.cone φ).CohGE 1 :=
  M.cone_cohGE_of_cohomology_square φ hψ.hEquiv.symm hv.hEquiv.symm
    (fun _ _ => hψ.mem_Hδ_symm_iff)
    (fun _ _ => hv.mem_Hδ_symm_iff)
    (fun ξ => by
      apply hv.1
      have h2 : ψ.mapH (hψ.hEquiv.symm ξ) = ξ := hψ.hEquiv.apply_symm_apply ξ
      have h3 : v.mapH (hv.hEquiv.symm (M.incl.mapH ξ)) = M.incl.mapH ξ :=
        hv.hEquiv.apply_symm_apply _
      rw [hcomm (hψ.hEquiv.symm ξ), h2, h3])

/-- Transfer the Proposition 7.2(3) cofiber bound using `M.aw_quasiIso` to compare `φ : X → Y`
directly against `trackTensor k tracks` on the source and `C` on the target. -/
theorem CutComplexTensorModel.cone_cohGE_of_trackTensor_square
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
    {C A X Y : GComplex k} {tracks : List (GComplex k)}
    (M : CutComplexTensorModel k S C A tracks) (φ : GComplex.Hom X Y)
    (ψ : GComplex.Hom X (trackTensor k tracks)) (hψ : ψ.QuasiIso)
    (v : GComplex.Hom Y C) (hv : v.QuasiIso)
    (hcomm : ∀ ξ : A.H,
      v.mapH (φ.mapH (hψ.hEquiv.symm (M.aw.mapH ξ))) = M.incl.mapH ξ) :
    (GComplex.cone φ).CohGE 1 := by
  let eA : A.H ≃ₗ[k] X.H := M.aw_quasiIso.hEquiv.trans hψ.hEquiv.symm
  have heA : ∀ m ξ, ξ ∈ A.Hδ m ↔ eA ξ ∈ X.Hδ m := fun m ξ =>
    (M.aw_quasiIso.mem_Hδ_iff (m := m) (ξ := ξ)).trans (hψ.mem_Hδ_symm_iff (m := m))
  refine M.cone_cohGE_of_cohomology_square φ eA hv.hEquiv.symm heA
    (fun _ _ => hv.mem_Hδ_symm_iff) fun ξ => ?_
  apply hv.1
  have h3 : v.mapH (hv.hEquiv.symm (M.incl.mapH ξ)) = M.incl.mapH ξ :=
    hv.hEquiv.apply_symm_apply _
  rw [h3]
  exact hcomm ξ

/-- A `CutComplexTensorModel` comparison realizing a placement functor's morphism map
`F.map a b : A.Hom a b → C.Hom (F.obj a) (F.obj b)` up to `Hδ`-preserving cohomology equivalences
(paper X, Proposition 7.2(3), lines 3952–3954, 4128–4130). -/
structure PlacementCutModel {A C : DGCat k} (F : A.DGFunctor C) (a b : A.Obj) where
  /-- Edge index type of the spine. -/
  E : Type
  [finE : Fintype E]
  [decE : DecidableEq E]
  /-- Spine data of the cut surface. -/
  S : Spine E
  /-- Cut complex modeling `C.Hom (F.obj a) (F.obj b)`. -/
  Ccut : GComplex k
  /-- Track-respecting subcomplex modeling `A.Hom a b`. -/
  Acut : GComplex k
  /-- Ordered list of annular tracks. -/
  tracks : List (GComplex k)
  /-- Full tensor-track cut model. -/
  model : CutComplexTensorModel k S Ccut Acut tracks
  /-- Cohomology identification `Acut.H ≃ (A.Hom a b).H`. -/
  eSource : Acut.H ≃ₗ[k] (A.Hom a b).H
  /-- Cohomology identification `Ccut.H ≃ (C.Hom (F.obj a) (F.obj b)).H`. -/
  eTarget : Ccut.H ≃ₗ[k] (C.Hom (F.obj a) (F.obj b)).H
  /-- `eSource` preserves and reflects diagonal degree `Hδ`. -/
  eSource_Hδ : ∀ m ξ, ξ ∈ Acut.Hδ m ↔ eSource ξ ∈ (A.Hom a b).Hδ m
  /-- `eTarget` preserves and reflects diagonal degree `Hδ`. -/
  eTarget_Hδ : ∀ m η, η ∈ Ccut.Hδ m ↔ eTarget η ∈ (C.Hom (F.obj a) (F.obj b)).Hδ m
  /-- Compatibility of `F.map a b` with `model.incl` on cohomology. -/
  comm : ∀ ξ, (F.map a b).mapH (eSource ξ) = eTarget (model.incl.mapH ξ)

attribute [instance] PlacementCutModel.finE PlacementCutModel.decE

namespace PlacementCutModel

/-- Proposition 7.2(3): the cofiber of `F.map a b` is supported in `δ ≥ 1`. -/
theorem cone_cohGE {A C : DGCat k} {F : A.DGFunctor C} {a b : A.Obj}
    (M : PlacementCutModel F a b) : (GComplex.cone (F.map a b)).CohGE 1 :=
  M.model.cone_cohGE_of_cohomology_square (F.map a b) M.eSource M.eTarget M.eSource_Hδ
    M.eTarget_Hδ M.comm

/-- Build a `PlacementCutModel` from a covariant square of quasi-isomorphisms
`ψ : A.Hom a b → Acut` and `u : Ccut → C.Hom (F.obj a) (F.obj b)`. -/
def ofQuasiIsoSquare {A C : DGCat k} {F : A.DGFunctor C} {a b : A.Obj}
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
    {Ccut Acut : GComplex k} {tracks : List (GComplex k)}
    (M : CutComplexTensorModel k S Ccut Acut tracks)
    (ψ : GComplex.Hom (A.Hom a b) Acut) (hψ : ψ.QuasiIso)
    (u : GComplex.Hom Ccut (C.Hom (F.obj a) (F.obj b))) (hu : u.QuasiIso)
    (hcomm : ∀ ξ, (F.map a b).mapH ξ = u.mapH (M.incl.mapH (ψ.mapH ξ))) :
    PlacementCutModel F a b where
  E := E
  S := S
  Ccut := Ccut
  Acut := Acut
  tracks := tracks
  model := M
  eSource := hψ.hEquiv.symm
  eTarget := hu.hEquiv
  eSource_Hδ _ _ := hψ.mem_Hδ_symm_iff
  eTarget_Hδ _ _ := hu.mem_Hδ_iff
  comm ξ := by
    rw [hcomm (hψ.hEquiv.symm ξ)]
    have h2 : ψ.mapH (hψ.hEquiv.symm ξ) = ξ := hψ.hEquiv.apply_symm_apply ξ
    rw [h2]; rfl

/-- Build a `PlacementCutModel` from a contravariant square of quasi-isomorphisms
`ψ : A.Hom a b → Acut` and `v : C.Hom (F.obj a) (F.obj b) → Ccut`. -/
def ofContravariantSquare {A C : DGCat k} {F : A.DGFunctor C} {a b : A.Obj}
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
    {Ccut Acut : GComplex k} {tracks : List (GComplex k)}
    (M : CutComplexTensorModel k S Ccut Acut tracks)
    (ψ : GComplex.Hom (A.Hom a b) Acut) (hψ : ψ.QuasiIso)
    (v : GComplex.Hom (C.Hom (F.obj a) (F.obj b)) Ccut) (hv : v.QuasiIso)
    (hcomm : ∀ ξ, v.mapH ((F.map a b).mapH ξ) = M.incl.mapH (ψ.mapH ξ)) :
    PlacementCutModel F a b where
  E := E
  S := S
  Ccut := Ccut
  Acut := Acut
  tracks := tracks
  model := M
  eSource := hψ.hEquiv.symm
  eTarget := hv.hEquiv.symm
  eSource_Hδ _ _ := hψ.mem_Hδ_symm_iff
  eTarget_Hδ _ _ := hv.mem_Hδ_symm_iff
  comm ξ := by
    apply hv.1
    have h2 : ψ.mapH (hψ.hEquiv.symm ξ) = ξ := hψ.hEquiv.apply_symm_apply ξ
    have h3 : v.mapH (hv.hEquiv.symm (M.incl.mapH ξ)) = M.incl.mapH ξ :=
      hv.hEquiv.apply_symm_apply _
    rw [hcomm (hψ.hEquiv.symm ξ), h2, h3]

/-- Build a `PlacementCutModel` from an external-product `CutComplexTensorModel` using
`Strict.Trace.shuffleList Ps` as the track-tensor comparison. -/
def ofExternalProductShuffle {A C : DGCat k} {F : A.DGFunctor C} {a b : A.Obj}
    {E : Type} [Fintype E] [DecidableEq E] {S : Spine E} {Ccut : GComplex k}
    {Ps : List (Strict.Trace.EndoBimodule k)}
    (M : CutComplexTensorModel k S Ccut
      (Strict.Trace.complex (Strict.Trace.boxtimesList Ps).2)
      (Ps.map fun Q => Strict.Trace.complex Q.2))
    (ψ : GComplex.Hom (A.Hom a b) (trackTensor k (Ps.map fun Q => Strict.Trace.complex Q.2)))
    (hψ : ψ.QuasiIso)
    (u : GComplex.Hom Ccut (C.Hom (F.obj a) (F.obj b))) (hu : u.QuasiIso)
    (hcomm : ∀ ξ,
      (F.map a b).mapH ξ =
        u.mapH (M.incl.mapH (((Strict.Trace.shuffleList Ps).comp ψ).mapH ξ))) :
    PlacementCutModel F a b :=
  ofQuasiIsoSquare M ((Strict.Trace.shuffleList Ps).comp ψ)
    ((Strict.Trace.shuffleList_quasiIso Ps).comp hψ) u hu hcomm

end PlacementCutModel

/-- **Proposition 7.2(3) (`DGCat.PlacementCofiber`)** from a family of `PlacementCutModel`s
(paper X, lines 3952–3954, 4128–4130). -/
theorem placementCofiber_of_placementCutModels {A C : DGCat k} {F : A.DGFunctor C}
    {purePred : A.Obj → Prop}
    (M : ∀ a b, purePred a → purePred b → PlacementCutModel F a b) :
    DGCat.PlacementCofiber F purePred where
  cofiber a b ha hb := (M a b ha hb).cone_cohGE

/-- **Proposition 7.2(2) + (3)**: placing simple labels of `A` along a functor modeled by
`PlacementCutModel`s yields `DGCat.SimpleLabels` in `C` (`SimpleLabels.of_placement`). -/
theorem placedSimpleLabels_of_placementCutModels {A C : DGCat k} {F : A.DGFunctor C}
    {purePred : A.Obj → Prop} {ι : Type} {L : ι → A.Obj}
    (S : A.SimpleLabels L) (hL : ∀ μ, purePred (L μ))
    (M : ∀ a b, purePred a → purePred b → PlacementCutModel F a b) :
    C.SimpleLabels fun μ => F.obj (L μ) :=
  S.of_placement (placementCofiber_of_placementCutModels M) hL

end PlacementCofiber

/-! ### Combined Proposition 7.2(1)+(2)+(3) surface package and `AnnularCoreGeometry` assembly -/

section UnifiedPackages

variable {k : Type} [Field k]

/-- **Unified Proposition 7.2(1)+(2)+(3) package on a surface dg category `C`** (paper X,
lines 3934–4201): packages planar generator realizations, pure-label padded tensor realizations,
and placement-functor cut models into a single interface supplying `PlanarBounds`, `SimpleLabels`,
`QuantumSemiorthogonal`, `PlacementCofiber`, and `Heart/FirstPage.lean` data. -/
structure Prop72SurfacePackage (C : DGCat k) {γ ι : Type} (gen : γ → C.Obj) (L : ι → C.Obj)
    {A : DGCat k} (F : A.DGFunctor C) (purePred : A.Obj → Prop) where
  /-- Cut-complex tensor realizations between planar generators (Prop 7.2(1)). -/
  genModel : ∀ a b, CutComplexTensorRealization (C.Hom (gen a) (gen b))
  /-- Two-stage padded cut-tensor realizations between pure labels (Prop 7.2(1)–(2)). -/
  labelModel : ∀ μ ν, PureLabelCutTensorModel (C.Hom (L μ) (L ν))
  /-- Nonvanishing of each pure label's identity class. -/
  label_id_ne_zero : ∀ μ,
    (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0
  /-- Rank `1` on the diagonal in `(0, 0)` track cohomology. -/
  label_diag_rank : ∀ μ,
    Module.finrank k ↥((trackTensor k (labelModel μ μ).tracks).Hdeg 0 0) = 1
  /-- Finiteness off the diagonal in `(0, 0)` track cohomology. -/
  label_off_finite : ∀ μ ν, μ ≠ ν →
    Module.Finite k ↥((trackTensor k (labelModel μ ν).tracks).Hdeg 0 0)
  /-- Rank `0` off the diagonal in `(0, 0)` track cohomology. -/
  label_off_rank : ∀ μ ν, μ ≠ ν →
    Module.finrank k ↥((trackTensor k (labelModel μ ν).tracks).Hdeg 0 0) = 0
  /-- Cut-complex placement models on pure objects of `A` (Prop 7.2(3)). -/
  placementModel : ∀ a b, purePred a → purePred b → PlacementCutModel F a b

namespace Prop72SurfacePackage

variable {C : DGCat k} {γ ι : Type} {gen : γ → C.Obj} {L : ι → C.Obj}
  {A : DGCat k} {F : A.DGFunctor C} {purePred : A.Obj → Prop}
  (P : Prop72SurfacePackage C gen L F purePred)
include P

/-- Proposition 7.2(1): `DGCat.PlanarBounds` on planar generators. -/
theorem planarBounds : C.PlanarBounds gen :=
  planarBounds_of_cutComplexTensorModels P.genModel

/-- Quantum semiorthogonality on planar generators. -/
theorem genQuantumSemiorthogonal : C.QuantumSemiorthogonal gen :=
  P.planarBounds.quantumSemiorthogonal

/-- On `δ = 0`, Hom cohomology between planar generators is concentrated in `(0, 0)`. -/
theorem gen_Hδ_zero (a b : γ) :
    (C.Hom (gen a) (gen b)).Hδ 0 = (C.Hom (gen a) (gen b)).Hdeg 0 0 :=
  P.planarBounds.Hδ_zero a b

/-- Proposition 7.2(1) on pure labels: `DGCat.PlanarBounds C L`. -/
theorem labelPlanarBounds : C.PlanarBounds L :=
  planarBounds_of_pureLabelCutTensor P.labelModel

/-- Proposition 7.2(2): `DGCat.SimpleLabels C L`. -/
theorem simpleLabels : C.SimpleLabels L :=
  simpleLabels_of_pureLabelCutTensor_finrank P.labelModel P.label_diag_rank P.label_id_ne_zero
    P.label_off_finite P.label_off_rank

/-- Quantum semiorthogonality on pure labels. -/
theorem labelQuantumSemiorthogonal : C.QuantumSemiorthogonal L :=
  P.labelPlanarBounds.quantumSemiorthogonal

/-- Distinct pure labels have Hom supported in `δ ≥ 1`. -/
theorem label_cohGE_one {μ ν : ι} (hne : μ ≠ ν) : (C.Hom (L μ) (L ν)).CohGE 1 :=
  P.simpleLabels.cohGE_one hne

/-- Every `δ = 0` endomorphism of a pure label is a scalar multiple of the identity. -/
theorem label_exists_smul_id (μ : ι) {ξ : (C.Hom (L μ) (L μ)).H}
    (hξ : ξ ∈ (C.Hom (L μ) (L μ)).Hδ 0) :
    ∃ c : k, c • (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) = ξ :=
  P.simpleLabels.exists_smul_id μ hξ

/-- Pure labels lie in their own heart. -/
theorem label_inHeart (μ : ι) : C.InHeart L (L μ) :=
  P.simpleLabels.inHeart μ

/-- First-page trace data (`Heart/FirstPage.lean`) for any endofunctor landing in the heart. -/
def firstPageData (Φ : ι → C.Obj) (hΦ : ∀ ν, C.InHeart L (Φ ν)) :
    PageTrace.FirstPageData k ι :=
  P.simpleLabels.firstPageData Φ hΦ

/-- Kronecker-delta `Hδ 0` rank and finiteness package on pure labels. -/
theorem prop_7_3_hom [DecidableEq ι] (μ ν : ι) :
    (C.Hom (L μ) (L ν)).CohGE 0 ∧
      Module.Finite k ↥((C.Hom (L μ) (L ν)).Hδ 0) ∧
      Module.finrank k ↥((C.Hom (L μ) (L ν)).Hδ 0) = if μ = ν then 1 else 0 :=
  P.simpleLabels.prop_7_3_hom μ ν

/-- Proposition 7.2(3): `DGCat.PlacementCofiber F purePred`. -/
theorem placementCofiber : DGCat.PlacementCofiber F purePred :=
  placementCofiber_of_placementCutModels P.placementModel

/-- Placed simple labels satisfy Proposition 7.2(2) in `C`. -/
theorem placedSimpleLabels {κ : Type} {LA : κ → A.Obj} (SA : A.SimpleLabels LA)
    (hLA : ∀ μ, purePred (LA μ)) : C.SimpleLabels fun μ => F.obj (LA μ) :=
  SA.of_placement P.placementCofiber hLA

end Prop72SurfacePackage

/-- **Unified `AnnularCoreGeometry` Hom-bound, Catalan-rank, and pure-label package** (paper X,
Claim 4.0, Formula (4.1), and Propositions 7.2(1)–(2) / 7.3, lines 1742–1832, 3934–4201).

Collects the `CutComplexTensorRealization` and `PureLabelCutTensorModel` models for the solid
torus `Ann`, the genus-`g` fiber surfaces `surface g`, and the pure labels `pure : ℕ × ℤ → Ann.Obj`,
discharging every Hom-support, Catalan-rank, Formula (4.1), and simple-label field of
`AnnularCoreGeometry` together with `Heart/Statement.lean`, `Heart/QuantumSorting.lean`, and
`Heart/FirstPage.lean`. -/
structure Prop72AnnularPackage (k : Type) [Field k] where
  /-- The annular (solid-torus) dg category. -/
  Ann : DGCat k
  /-- Parallel core generators `x^P`. -/
  core : List Bool → Ann.Obj
  /-- Cut-complex tensor realizations between parallel cores (Claim 4.0 & Prop 7.2(1)). -/
  coreModel : ∀ P Q, CutComplexTensorRealization (Ann.Hom (core P) (core Q))
  /-- Catalan `(0, 0)` track rank for positive powers `V^n` (implied for single-track matching or
  reduced-foam realizations given `hT : Transcendental k P.teeVal`). -/
  posEndRank : ∀ n : ℕ,
    Module.finrank k
      ↥((trackTensor k (coreModel (List.replicate n true) (List.replicate n true)).tracks).Hdeg
        0 0) = catalan n
  /-- Fiber-parallel surface dg categories `S¹ × U` with `b₁(U) = g`. -/
  surface : ℕ → DGCat k
  /-- Fiber-parallel curve generators on `surface g`. -/
  fibre : ∀ g, List Bool → (surface g).Obj
  /-- Cut-complex tensor realizations on `surface g` (Formula (4.1) & Prop 7.2(1)). -/
  surfaceModel : ∀ g P Q, CutComplexTensorRealization ((surface g).Hom (fibre g P) (fibre g Q))
  /-- Unshifted irreducible ("pure") annular labels. -/
  pure : ℕ × ℤ → Ann.Obj
  /-- Two-stage padded cut-tensor realizations between pure labels (Prop 7.2(1)–(2)). -/
  pureModel : ∀ a b, PureLabelCutTensorModel (Ann.Hom (pure a) (pure b))
  /-- Nonvanishing of each pure label's identity class. -/
  pure_id_ne_zero : ∀ a,
    (Ann.Hom (pure a) (pure a)).cls (Ann.id (pure a)) (Ann.id_closed (pure a)) ≠ 0
  /-- Rank `1` on the diagonal in `(0, 0)` track cohomology. -/
  pure_diag_rank : ∀ a,
    Module.finrank k ↥((trackTensor k (pureModel a a).tracks).Hdeg 0 0) = 1
  /-- Finiteness off the diagonal in `(0, 0)` track cohomology. -/
  pure_off_finite : ∀ a b, a ≠ b →
    Module.Finite k ↥((trackTensor k (pureModel a b).tracks).Hdeg 0 0)
  /-- Rank `0` off the diagonal in `(0, 0)` track cohomology. -/
  pure_off_rank : ∀ a b, a ≠ b →
    Module.finrank k ↥((trackTensor k (pureModel a b).tracks).Hdeg 0 0) = 0

namespace Prop72AnnularPackage

variable (G : Prop72AnnularPackage k)

/-- Proposition 7.2(1) on parallel cores: `DGCat.PlanarBounds G.Ann G.core`. -/
theorem corePlanarBounds : G.Ann.PlanarBounds G.core :=
  planarBounds_of_cutComplexTensorModels G.coreModel

/-- Quantum semiorthogonality on parallel cores. -/
theorem coreQuantumSemiorthogonal : G.Ann.QuantumSemiorthogonal G.core :=
  G.corePlanarBounds.quantumSemiorthogonal

/-- `AnnularCoreGeometry.hom_h`: Hom cohomology between parallel cores is in `h ≤ 0`. -/
theorem hom_h (P Q : List Bool) : (G.Ann.Hom (G.core P) (G.core Q)).CohHLE 0 :=
  G.corePlanarBounds.upper P Q

/-- `AnnularCoreGeometry.hom_delta`: Hom cohomology between parallel cores is in `δ ≥ 0`. -/
theorem hom_delta (P Q : List Bool) : (G.Ann.Hom (G.core P) (G.core Q)).CohGE 0 :=
  G.corePlanarBounds.lower P Q

/-- On `δ = 0`, Hom between parallel cores is concentrated in bidegree `(0, 0)`. -/
theorem core_Hδ_zero (P Q : List Bool) :
    (G.Ann.Hom (G.core P) (G.core Q)).Hδ 0 = (G.Ann.Hom (G.core P) (G.core Q)).Hdeg 0 0 :=
  G.corePlanarBounds.Hδ_zero P Q

/-- `AnnularCoreGeometry.end_rank`: the `(0, 0)` endomorphism space of `V^n` has dimension
`catalan n` (paper X, Claim 4.0, lines 1786–1806). -/
theorem end_rank (n : ℕ) :
    Module.finrank k
      ↥((G.Ann.Hom (G.core (List.replicate n true))
        (G.core (List.replicate n true))).Hdeg 0 0) = catalan n :=
  ((G.coreModel (List.replicate n true) (List.replicate n true)).finrank_Hdeg_zero).trans
    (G.posEndRank n)

/-- Proposition 7.2(1) on `surface g`: `DGCat.PlanarBounds (G.surface g) (G.fibre g)`. -/
theorem surfacePlanarBounds (g : ℕ) : (G.surface g).PlanarBounds (G.fibre g) :=
  planarBounds_of_cutComplexTensorModels (G.surfaceModel g)

/-- Quantum semiorthogonality on `surface g`. -/
theorem surfaceQuantumSemiorthogonal (g : ℕ) :
    (G.surface g).QuantumSemiorthogonal (G.fibre g) :=
  (G.surfacePlanarBounds g).quantumSemiorthogonal

/-- `AnnularCoreGeometry.formula_4_1`: on `surface g`, Hom is supported in `h ≤ 0` and vanishes
in bidegree `(0, q)` for `q < 0` (paper X, Formula (4.1), lines 1818–1832). -/
theorem formula_4_1 (g : ℕ) (P Q : List Bool) :
    ((G.surface g).Hom (G.fibre g P) (G.fibre g Q)).CohHLE 0 ∧
      ∀ q : ℤ, q < 0 → ((G.surface g).Hom (G.fibre g P) (G.fibre g Q)).Hdeg 0 q = ⊥ :=
  ⟨(G.surfacePlanarBounds g).upper P Q,
   fun _ hq => (G.surfacePlanarBounds g).eq_bot_of_q_neg P Q hq⟩

/-- Proposition 7.2(1) on pure annular labels: `DGCat.PlanarBounds G.Ann G.pure`. -/
theorem purePlanarBounds : G.Ann.PlanarBounds G.pure :=
  planarBounds_of_pureLabelCutTensor G.pureModel

/-- Proposition 7.2(2) on pure annular labels: `DGCat.SimpleLabels G.Ann G.pure`. -/
theorem pureSimpleLabels : G.Ann.SimpleLabels G.pure :=
  simpleLabels_of_pureLabelCutTensor_finrank G.pureModel G.pure_diag_rank G.pure_id_ne_zero
    G.pure_off_finite G.pure_off_rank

/-- Quantum semiorthogonality on pure annular labels. -/
theorem pureQuantumSemiorthogonal : G.Ann.QuantumSemiorthogonal G.pure :=
  G.purePlanarBounds.quantumSemiorthogonal

/-- Distinct pure annular labels have Hom supported in `δ ≥ 1`. -/
theorem pure_cohGE_one {a b : ℕ × ℤ} (hab : a ≠ b) :
    (G.Ann.Hom (G.pure a) (G.pure b)).CohGE 1 :=
  G.pureSimpleLabels.cohGE_one hab

/-- Every `δ = 0` endomorphism class of a pure annular label is a scalar multiple of the
identity. -/
theorem pure_exists_smul_id (a : ℕ × ℤ) {ξ : (G.Ann.Hom (G.pure a) (G.pure a)).H}
    (hξ : ξ ∈ (G.Ann.Hom (G.pure a) (G.pure a)).Hδ 0) :
    ∃ c : k, c • (G.Ann.Hom (G.pure a) (G.pure a)).cls (G.Ann.id (G.pure a))
      (G.Ann.id_closed (G.pure a)) = ξ :=
  G.pureSimpleLabels.exists_smul_id a hξ

/-- Pure annular labels lie in their own heart. -/
theorem pure_inHeart (a : ℕ × ℤ) : G.Ann.InHeart G.pure (G.pure a) :=
  G.pureSimpleLabels.inHeart a

/-- First-page trace data (`Heart/FirstPage.lean`) on pure annular labels. -/
def pureFirstPageData (Φ : ℕ × ℤ → G.Ann.Obj) (hΦ : ∀ ν, G.Ann.InHeart G.pure (Φ ν)) :
    PageTrace.FirstPageData k (ℕ × ℤ) :=
  G.pureSimpleLabels.firstPageData Φ hΦ

/-- `AnnularCoreGeometry.prop_7_3`: `CohGE 0`, finiteness, and Kronecker-delta rank on `Hδ 0`
between pure annular labels (paper X, Propositions 7.2(2) and 7.3). -/
theorem prop_7_3 (a b : ℕ × ℤ) :
    (G.Ann.Hom (G.pure a) (G.pure b)).CohGE 0 ∧
      Module.Finite k ↥((G.Ann.Hom (G.pure a) (G.pure b)).Hδ 0) ∧
      Module.finrank k ↥((G.Ann.Hom (G.pure a) (G.pure b)).Hδ 0) = if a = b then 1 else 0 :=
  G.pureSimpleLabels.prop_7_3_hom a b

/-- Assemble `AnnularCoreGeometry k` given `G : Prop72AnnularPackage k` and the remaining
geometric fields (`cores_generate`, `seam`, `seamVac`, `fibrePow`, `lemma_4_1`), deriving `hom_h`,
`hom_delta`, `end_rank`, `formula_4_1`, and `prop_7_3` from `G`. -/
def toAnnularCoreGeometry
    (cores_generate : G.Ann.Generates (Set.range G.core))
    (seam : DGCat k) (seamVac : seam.Obj) (fibrePow : ℕ → seam.Obj)
    (lemma_4_1 : ∀ n, (seam.coyoneda (fibrePow (2 * n))).InLocalizing {seamVac}) :
    AnnularCoreGeometry k where
  Ann := G.Ann
  core := G.core
  cores_generate := cores_generate
  hom_h := G.hom_h
  hom_delta := G.hom_delta
  end_rank := G.end_rank
  surface := G.surface
  fibre := G.fibre
  formula_4_1 := G.formula_4_1
  seam := seam
  seamVac := seamVac
  fibrePow := fibrePow
  lemma_4_1 := lemma_4_1
  pure := G.pure
  prop_7_3 := G.prop_7_3

/-- Deduce `posEndRank` given `hT : Transcendental k P.teeVal` and a single-track
`StrictMatchingRealization` of arity `n`. -/
theorem posEndRank_of_strictMatching {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R]
    {P : Gl2.Pigments R} (hT : Transcendental k P.teeVal) {X : GComplex k} {n : ℕ}
    {r : ExoticS4.Matching n} (M : StrictMatchingRealization hT X [⟨n, r⟩]) :
    Module.finrank k ↥((trackTensor k (M.toRealization hT).tracks).Hdeg 0 0) = catalan n :=
  ((M.toRealization hT).finrank_Hdeg_zero).symm.trans (M.finrank_Hdeg_zero_singleton hT)

/-- Deduce `posEndRank` given `hT : Transcendental k P.teeVal` and a single-track
`StrictFoamRealization` of arity `n`. -/
theorem posEndRank_of_strictFoam {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R]
    {P : Gl2.Pigments R} (hT : Transcendental k P.teeVal) {X : GComplex k} {n : ℕ}
    {r : ExoticS4.Matching n} (M : StrictFoamRealization (k := k) P X [⟨n, r⟩]) :
    Module.finrank k ↥((trackTensor k M.toRealization.tracks).Hdeg 0 0) = catalan n :=
  M.toRealization.finrank_Hdeg_zero.symm.trans (M.finrank_Hdeg_zero_singleton hT)

/-- Deduce `posEndRank` given `hT : Transcendental k P.teeVal` and a single-track
`ExternalMatchingRealization` of arity `n`. -/
theorem posEndRank_of_externalMatching {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R]
    {P : Gl2.Pigments R} (hT : Transcendental k P.teeVal) {X : GComplex k} {n : ℕ}
    {r : ExoticS4.Matching n} (M : ExternalMatchingRealization hT X [⟨n, r⟩]) :
    Module.finrank k ↥((trackTensor k (M.toRealization hT).tracks).Hdeg 0 0) = catalan n :=
  ((M.toRealization hT).finrank_Hdeg_zero).symm.trans (M.finrank_Hdeg_zero_singleton hT)

/-- Deduce `posEndRank` given `hT : Transcendental k P.teeVal` and a single-track
`ExternalFoamRealization` of arity `n`. -/
theorem posEndRank_of_externalFoam {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R]
    {P : Gl2.Pigments R} (hT : Transcendental k P.teeVal) {X : GComplex k} {n : ℕ}
    {r : ExoticS4.Matching n} (M : ExternalFoamRealization (k := k) P X [⟨n, r⟩]) :
    Module.finrank k ↥((trackTensor k M.toRealization.tracks).Hdeg 0 0) = catalan n :=
  M.toRealization.finrank_Hdeg_zero.symm.trans (M.finrank_Hdeg_zero_singleton hT)

end Prop72AnnularPackage

end UnifiedPackages

end PlanarHom

end ExoticS4
