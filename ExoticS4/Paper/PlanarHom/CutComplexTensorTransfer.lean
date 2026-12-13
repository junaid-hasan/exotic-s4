import ExoticS4.Lib.Annular.MatchingTraceComparison
import ExoticS4.Lib.Homological.DGCat.ConeComposition
import ExoticS4.Lib.Strict.TraceAlexanderWhitneyList
import ExoticS4.Paper.PlanarHom.MatchingFoamConcentration

/-!
# Proposition 7.2(1)/(3) transfer and track-bound discharge for `CutComplexTensorModel`

This module completes the Proposition 7.2(1)/(3) homological package for any
`CutComplexTensorModel k S C A tracks` (paper X, lines 3980–4012 and 4115–4130) and discharges
its Brundan–Stroppel (`bs`) and multi-track Alexander–Whitney (`aw`, `aw_quasiIso`) obligations
for annular matching, reduced-foam, and external-product strict-trace tracks:

1. **Proposition 7.2(1) & (3) package for `CutComplexTensorModel`**:
   - `annularCutModel`, `annularCutModelOfQuasiIso`: packages `C` (and any `X` quasi-isomorphic
     to `C`) as an `AnnularCutModel`;
   - `cohHLE`, `cohGE`, `Hdeg_eq_bot`: cohomology support in `h ≤ 0` and `δ = h + q ≥ 0`, with
     concentration at `(0, 0)` along `δ = 0`;
   - `inclHdegZeroEquiv`, `hdegZeroEquivTrackTensor`, `finrank_Hdeg_zero`, and quasi-isomorphism
     transfer (`cohHLE_of_quasiIso`, `cohGE_of_quasiIso`, `Hdeg_eq_bot_of_quasiIso`,
     `finrank_Hdeg_zero_of_quasiIso`);
   - `cone_comp_cohGE`, `postcomp_cone_cohGE`, `trackTensor_cone_cohGE`, and
     `trackTensor_cone_cohGE_of_section`: the Proposition 7.2(3) placement cofiber bound `CohGE 1`
     transferred from `M.incl : A → C` to `trackTensor k tracks → C` via `M.aw_quasiIso` or
     precomposition with a quasi-isomorphism.
2. **Discharging `bs` from per-track bounds and annular matching/foam specializations**:
   - `mkOfTrackBounds` discharges `bs` via `Strict.Trace.trackTensor_brundanStroppelBound`;
   - `mkOfMatchingNormalizedTracks`, `mkOfStrictFoamTracks`, and `mkOfStrictMatchingTracks`
     specialize to `Gl2.Annular.normalizedComplex`, strict diagonal reduced-foam traces, and
     strict diagonal matching-disk traces, giving `CohHLE 0`, `CohGE 0`, `δ = 0` concentration,
     `cone_cohGE`, and Catalan-product rank `(rs.map fun r => catalan r.1).prod`.
3. **External-product `aw` discharge (`mkOfExternalProduct`)**:
   - For `A = Strict.Trace.complex (Strict.Trace.boxtimesList Ps).2`, `mkOfExternalProduct`
     supplies `aw := Strict.Trace.alexanderWhitneyList Ps` and
     `aw_quasiIso := Strict.Trace.alexanderWhitneyList_quasiIso Ps`, proves the `shuffleList`
     placement cofiber bound `(GComplex.cone (M.incl.comp (Strict.Trace.shuffleList Ps))).CohGE 1`,
     and specializes (given `Field k`, `Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`)
     to reduced-foam and matching-disk diagonal endobimodules (`mkOfExternalFoamProduct`,
     `mkOfExternalMatchingProduct`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.PlanarHom

open ExoticS4

private theorem quasiIso_id {k : Type} [Field k] (X : GComplex k) :
    (GComplex.Hom.id X).QuasiIso :=
  ⟨fun _ _ h => by simpa only [GComplex.Hom.mapH_id] using h,
   fun ξ => ⟨ξ, GComplex.Hom.mapH_id X ξ⟩⟩

/-! ### Section 1: Proposition 7.2(1) and (3) package for `CutComplexTensorModel` -/

namespace CutComplexTensorModel

section General

variable {k : Type} [Field k] {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
  {C A : GComplex k} {tracks : List (GComplex k)} (M : CutComplexTensorModel k S C A tracks)

/-- Package the cut complex `C` of a `CutComplexTensorModel` as an `AnnularCutModel`
(paper X, Proposition 7.2(1), lines 3980–4012, 4115–4130). -/
def annularCutModel : AnnularCutModel C where
  C := C
  quasiIso := ⟨C, GComplex.Hom.id C, GComplex.Hom.id C, quasiIso_id C, quasiIso_id C⟩
  deg_h := M.deg_h
  deg_delta := M.deg_neg

/-- Package any complex `X` quasi-isomorphic to `C` as an `AnnularCutModel`
(paper X, Proposition 7.2(1), lines 3980–4012, 4115–4130). -/
def annularCutModelOfQuasiIso {X : GComplex k} (hXC : X.QuasiIsomorphic C) :
    AnnularCutModel X where
  C := C
  quasiIso := hXC
  deg_h := M.deg_h
  deg_delta := M.deg_neg

include M in
/-- Proposition 7.2(1): cohomology of `C` is supported in `h ≤ 0`
(paper X, lines 3980–3984, 4115–4130). -/
theorem cohHLE : C.CohHLE 0 :=
  M.annularCutModel.cohHLE

include M in
/-- Proposition 7.2(1): cohomology of `C` is supported in `δ = h + q ≥ 0`
(paper X, lines 3980–3984, 4115–4130). -/
theorem cohGE : C.CohGE 0 :=
  M.annularCutModel.cohGE

include M in
/-- Proposition 7.2(1): on `δ = h + q = 0`, cohomology of `C` vanishes away from `(0, 0)`
(paper X, lines 3980–4012, 4115–4130). -/
theorem Hdeg_eq_bot {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) : C.Hdeg h q = ⊥ :=
  M.annularCutModel.Hdeg_eq_bot M.brundanStroppelBound hq hh

/-- The inclusion `M.incl : A → C` restricts to a linear equivalence `A.Hdeg 0 0 ≃ₗ[k] C.Hdeg 0 0`
(paper X, lines 4115–4130). Injectivity uses `C.deg (-1) 0 = ⊥` and injectivity of `M.incl`;
surjectivity uses `CutComplexModel.cocycle_mem_range`. -/
def inclHdegZeroEquiv : A.Hdeg 0 0 ≃ₗ[k] C.Hdeg 0 0 := by
  let φ : A.Hdeg 0 0 →ₗ[k] C.Hdeg 0 0 :=
    M.incl.mapH.restrict (p := A.Hdeg 0 0) (q := C.Hdeg 0 0) fun _ hξ => M.incl.mapH_mem_Hdeg hξ
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro ξ hξ
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hmap : M.incl.mapH ξ.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hξ)
    obtain ⟨a, ha, ha_deg, ha_eq⟩ := GComplex.mem_Hdeg.1 ξ.property
    rw [← ha_eq, GComplex.Hom.mapH_cls] at hmap
    obtain ⟨c, hc⟩ := (GComplex.cls_eq_zero_iff (M.incl.map_closed ha)).1 hmap
    obtain ⟨c', hc'_deg, hc'⟩ :=
      GComplex.exists_homogeneous_primitive (M.incl.deg_le 0 0 ha_deg) c hc
    rw [M.deg_neg (0 - 1) 0 (by omega), Submodule.mem_bot] at hc'_deg
    rw [hc'_deg, map_zero] at hc'
    have ha0 : a = 0 := M.incl_injective (hc'.symm.trans (map_zero M.incl.f).symm)
    rw [← ha_eq]
    exact (GComplex.cls_eq_zero_iff ha).2 ⟨0, by rw [map_zero, ha0]⟩
  · intro η
    obtain ⟨x, hx, hx_deg, hx_eq⟩ := GComplex.mem_Hdeg.1 η.property
    obtain ⟨a, ha_eq⟩ := M.cocycle_mem_range (by omega) hx_deg hx
    have ha_deg : a ∈ A.deg 0 0 := M.incl_deg 0 0 a (ha_eq.symm ▸ hx_deg)
    have ha_closed : A.d a = 0 := by
      apply M.incl_injective
      rw [M.incl.comm_apply, ha_eq, hx, map_zero]
    refine ⟨⟨A.cls a ha_closed, GComplex.mem_Hdeg.2 ⟨a, ha_closed, ha_deg, rfl⟩⟩, Subtype.ext ?_⟩
    rw [← hx_eq]
    exact (GComplex.Hom.mapH_cls M.incl a ha_closed).trans (GComplex.cls_congr C _ hx ha_eq)

/-- Evaluation formula for `CutComplexTensorModel.inclHdegZeroEquiv`. -/
theorem inclHdegZeroEquiv_apply (ξ : A.Hdeg 0 0) :
    (M.inclHdegZeroEquiv ξ).val = M.incl.mapH ξ.val := rfl

/-- The linear equivalence `C.Hdeg 0 0 ≃ₗ[k] (trackTensor k tracks).Hdeg 0 0` obtained by
inverting `inclHdegZeroEquiv` and applying `M.aw_quasiIso.hdegEquiv 0 0`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
def hdegZeroEquivTrackTensor : C.Hdeg 0 0 ≃ₗ[k] (trackTensor k tracks).Hdeg 0 0 :=
  M.inclHdegZeroEquiv.symm.trans (M.aw_quasiIso.hdegEquiv 0 0)

/-- Compatibility of `hdegZeroEquivTrackTensor` with `inclHdegZeroEquiv` and `M.aw.mapH`. -/
theorem hdegZeroEquivTrackTensor_incl (ξ : A.Hdeg 0 0) :
    (M.hdegZeroEquivTrackTensor (M.inclHdegZeroEquiv ξ)).val = M.aw.mapH ξ.val := by
  simp only [hdegZeroEquivTrackTensor, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

include M in
/-- Bidegree `(0, 0)` cohomology of `C` has the same dimension as that of `trackTensor k tracks`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem finrank_Hdeg_zero :
    Module.finrank k (C.Hdeg 0 0) = Module.finrank k ((trackTensor k tracks).Hdeg 0 0) :=
  M.hdegZeroEquivTrackTensor.finrank_eq

include M in
/-- When every track has chains in `h ≤ 0` and `δ = h + q ≥ 0`, the dimension of `C.Hdeg 0 0`
is the product of the bidegree `(0, 0)` chain dimensions of the tracks
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem finrank_Hdeg_zero_eq_prod
    (hH : ∀ T ∈ tracks, ∀ h q : ℤ, 0 < h → T.deg h q = ⊥)
    (hδ : ∀ T ∈ tracks, ∀ h q : ℤ, h + q < 0 → T.deg h q = ⊥) :
    Module.finrank k (C.Hdeg 0 0) =
      (tracks.map fun T => Module.finrank k (T.deg 0 0)).prod :=
  M.finrank_Hdeg_zero.trans (trackTensor_finrank_Hdeg_zero hH hδ)

include M in
/-- Transfer `CohHLE 0` along a quasi-isomorphism `X ≃ C`
(paper X, Proposition 7.2(1), lines 3980–3984, 4115–4130). -/
theorem cohHLE_of_quasiIso {X : GComplex k} (hXC : X.QuasiIsomorphic C) : X.CohHLE 0 :=
  (GComplex.QuasiIsomorphic.cohHLE_iff hXC 0).2 M.cohHLE

include M in
/-- Transfer `CohGE 0` along a quasi-isomorphism `X ≃ C`
(paper X, Proposition 7.2(1), lines 3980–3984, 4115–4130). -/
theorem cohGE_of_quasiIso {X : GComplex k} (hXC : X.QuasiIsomorphic C) : X.CohGE 0 :=
  (GComplex.QuasiIsomorphic.cohGE_iff hXC 0).2 M.cohGE

include M in
/-- Transfer `δ = 0` concentration at `(0, 0)` along a quasi-isomorphism `X ≃ C`
(paper X, Proposition 7.2(1), lines 3980–4012, 4115–4130). -/
theorem Hdeg_eq_bot_of_quasiIso {X : GComplex k} (hXC : X.QuasiIsomorphic C)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) : X.Hdeg h q = ⊥ :=
  (GComplex.QuasiIsomorphic.Hdeg_eq_bot_iff hXC h q).2 (M.Hdeg_eq_bot hq hh)

include M in
/-- Transfer the bidegree `(0, 0)` cohomology dimension along a quasi-isomorphism `X ≃ C`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem finrank_Hdeg_zero_of_quasiIso {X : GComplex k} (hXC : X.QuasiIsomorphic C) :
    Module.finrank k (X.Hdeg 0 0) = Module.finrank k ((trackTensor k tracks).Hdeg 0 0) :=
  (GComplex.QuasiIsomorphic.finrank_Hdeg hXC 0 0).trans M.finrank_Hdeg_zero

include M in
/-- Proposition 7.2(3): precomposing `M.incl : A → C` with any quasi-isomorphism `ψ : P → A`
preserves the placement cofiber bound `CohGE 1` (paper X, lines 4115–4130). -/
theorem cone_comp_cohGE {P : GComplex k} (ψ : GComplex.Hom P A) (hψ : ψ.QuasiIso) :
    (GComplex.cone (M.incl.comp ψ)).CohGE 1 :=
  ψ.cone_comp_cohGE M.incl ((ψ.acyclic_cone hψ).cohGE 1) M.cone_cohGE

include M in
/-- Proposition 7.2(3): postcomposing `M.incl : A → C` with any quasi-isomorphism `u : C → X`
preserves the placement cofiber bound `CohGE 1` (paper X, lines 4115–4130). -/
theorem postcomp_cone_cohGE {X : GComplex k} (u : GComplex.Hom C X) (hu : u.QuasiIso) :
    (GComplex.cone (u.comp M.incl)).CohGE 1 :=
  M.incl.cone_comp_cohGE u M.cone_cohGE ((u.acyclic_cone hu).cohGE 1)

include M in
/-- **Proposition 7.2(3) placement cofiber bound on `trackTensor k tracks`** (paper X, lines
4115–4130): any chain map `φ : trackTensor k tracks → C` whose induced map on cohomology agrees
with `M.incl` under `M.aw` has cofiber supported in `δ ≥ 1`. -/
theorem trackTensor_cone_cohGE (φ : GComplex.Hom (trackTensor k tracks) C)
    (hcomm : ∀ ξ : A.H, φ.mapH (M.aw.mapH ξ) = M.incl.mapH ξ) :
    (GComplex.cone φ).CohGE 1 := by
  refine φ.cone_cohGE_of_exact ?_ ?_
  · intro m hm η hη
    obtain ⟨ξ, hξ, rfl⟩ := M.incl.surjectiveBelow_of_cone M.cone_cohGE hm hη
    exact ⟨M.aw.mapH ξ, M.aw.mapH_mem_Hδ hξ, hcomm ξ⟩
  · intro m hm ζ hζ hφζ
    obtain ⟨ξ₀, hξ₀⟩ := M.aw_quasiIso.2 ζ
    obtain ⟨ξ, hξ, hξ_eq⟩ := M.aw.exists_mem_Hδ_of_mapH_mem (hξ₀.symm ▸ hζ)
    have hmap : M.aw.mapH ξ = ζ := hξ_eq.trans hξ₀
    have hincl0 : M.incl.mapH ξ = 0 := by rw [← hcomm ξ, hmap, hφζ]
    have hξ0 : ξ = 0 :=
      GComplex.injective_of_cone_cohGE M.incl (M.cone_cohGE.mono hm) ξ hξ hincl0
    rw [← hmap, hξ0, map_zero]

include M in
/-- **Proposition 7.2(3) placement cofiber bound for any section of `M.aw`** (paper X, lines
4115–4130): if `s : trackTensor k tracks → A` satisfies `M.aw.comp s = id`, then the cofiber
of `M.incl.comp s` has cohomology supported in `δ ≥ 1`. -/
theorem trackTensor_cone_cohGE_of_section (s : GComplex.Hom (trackTensor k tracks) A)
    (hsec : M.aw.comp s = GComplex.Hom.id (trackTensor k tracks)) :
    (GComplex.cone (M.incl.comp s)).CohGE 1 := by
  refine M.trackTensor_cone_cohGE (M.incl.comp s) fun ξ => ?_
  have hs : s.mapH (M.aw.mapH ξ) = ξ := by
    apply M.aw_quasiIso.1
    rw [← GComplex.Hom.mapH_comp, hsec, GComplex.Hom.mapH_id]
  rw [GComplex.Hom.mapH_comp, hs]

end General

/-! ### Section 2: Discharging `bs` from track bounds and annular matching/foam specializations -/

section TrackBounds

variable {k : Type} [Field k] {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
  {C A : GComplex k}

/-- Construct a `CutComplexTensorModel` without supplying `bs` explicitly whenever every track in
`tracks` has chains in `δ = h + q ≥ 0` and satisfies `GComplex.BrundanStroppelBound`, discharging
`bs` via `Strict.Trace.trackTensor_brundanStroppelBound` (paper X, lines 4115–4130). -/
def mkOfTrackBounds (base : CutComplexModel k S C A) (tracks : List (GComplex k))
    (hδ : ∀ T ∈ tracks, ∀ h q : ℤ, h + q < 0 → T.deg h q = ⊥)
    (hBS : ∀ T ∈ tracks, T.BrundanStroppelBound)
    (τ : ∀ e, Fin (S.k e) → ℕ) (nonInterleaving : ∀ e, NonInterleaving (τ e))
    (respects_iff : ∀ w : S.Word, S.Respects w.bar ↔ w.Preserves τ)
    (crossSign : S.Word → E → ℕ → kˣ) (cross : C.V →ₗ[k] ((S.Bars × E × ℕ) →₀ k))
    (cross_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      cross (C.d (base.zero z)) = Spine.crossBoundary τ (fun w e i => (crossSign w e i : k)) z)
    (trackZero : (S.Word →₀ k) →ₗ[k] A.V)
    (incl_trackZero : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      base.incl.f (trackZero z) = base.zero z)
    (aw : GComplex.Hom A (trackTensor k tracks)) (aw_quasiIso : aw.QuasiIso)
    (aw_unsorted : ∀ w : S.Word, w.Preserves τ → ¬ w.Sorted τ →
      aw.f (trackZero (Finsupp.single w 1)) = 0)
    (aw_indep : ∀ c : S.Word →₀ k, (∀ w ∈ c.support, w.Sorted τ ∧ w.Preserves τ) →
      aw.f (trackZero c) = 0 → c = 0) :
    CutComplexTensorModel k S C A tracks where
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
  bs := Strict.Trace.trackTensor_brundanStroppelBound tracks hδ hBS

end TrackBounds

end CutComplexTensorModel

section AnnularTrackFamilies

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Gl2.Pigments R} (hT : Transcendental k P.teeVal)

/-- The list of strict diagonal matching-disk trace complexes associated with a list of matching
tracks (paper X, lines 3980–4012, 4115–4130). -/
def strictMatchingTrackComplexes (rs : List (Σ m : ℕ, ExoticS4.Matching m)) : List (GComplex k) :=
  rs.map fun r => Strict.Trace.complex (Strict.Bimodule.diagonal (Gl2.Annular.matchingDisk hT r.2))

/-- Chain support in `h ≤ 0` for each track in `strictMatchingTrackComplexes`. -/
theorem strictMatchingTrackComplexes_deg_h (rs : List (Σ m : ℕ, ExoticS4.Matching m)) :
    ∀ T ∈ strictMatchingTrackComplexes hT rs, ∀ h q : ℤ, 0 < h → T.deg h q = ⊥ := by
  intro T hTmem
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 hTmem
  exact fun _ _ hh => Gl2.Annular.strictMatchingTrace_deg_h hT r.2 hh

/-- Chain support in `δ = h + q ≥ 0` for each track in `strictMatchingTrackComplexes`. -/
theorem strictMatchingTrackComplexes_deg_delta (rs : List (Σ m : ℕ, ExoticS4.Matching m)) :
    ∀ T ∈ strictMatchingTrackComplexes hT rs, ∀ h q : ℤ, h + q < 0 → T.deg h q = ⊥ := by
  intro T hTmem
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 hTmem
  exact fun _ _ hq => Gl2.Annular.strictMatchingTrace_deg_delta hT r.2 hq

/-- Multi-track Brundan–Stroppel bound for `strictMatchingTrackComplexes`, given `Field k`,
`Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 3980–4012, 4115–4130). -/
theorem strictMatchingTrackComplexes_brundanStroppelBound
    (rs : List (Σ m : ℕ, ExoticS4.Matching m)) :
    (trackTensor k (strictMatchingTrackComplexes hT rs)).BrundanStroppelBound :=
  Strict.Trace.trackTensor_brundanStroppelBound (strictMatchingTrackComplexes hT rs)
    (strictMatchingTrackComplexes_deg_delta hT rs)
    (fun T hTmem => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hTmem
      exact Gl2.Annular.strictMatchingTrace_brundanStroppelBound hT r.2)

/-- Catalan-product rank in bidegree `(0, 0)` for `trackTensor` of `strictMatchingTrackComplexes`,
given `Field k`, `Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem strictMatchingTrackComplexes_finrank_Hdeg_zero (rs : List (Σ m : ℕ, ExoticS4.Matching m)) :
    Module.finrank k ((trackTensor k (strictMatchingTrackComplexes hT rs)).Hdeg 0 0) =
      (rs.map fun r => catalan r.1).prod := by
  rw [trackTensor_finrank_Hdeg_zero (strictMatchingTrackComplexes_deg_h hT rs)
    (strictMatchingTrackComplexes_deg_delta hT rs), strictMatchingTrackComplexes, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  have hadj := (Strict.Trace.complex
    (Strict.Bimodule.diagonal (Gl2.Annular.matchingDisk hT r.2))).finrank_Hdeg_zero_of_adjacent
      (Gl2.Annular.strictMatchingTrace_deg_h hT r.2 (by omega))
      (Gl2.Annular.strictMatchingTrace_deg_delta hT r.2 (by omega))
  exact hadj.symm.trans (Gl2.Annular.strictMatchingTrace_finrank_Hdeg_zero hT r.2)

/-- The list of strict diagonal reduced-foam endobimodules associated with a list of matching
tracks (paper X, lines 4115–4130). -/
def strictFoamEndoBimodules (P : Gl2.Pigments R) (rs : List (Σ m : ℕ, ExoticS4.Matching m)) :
    List (Strict.Trace.EndoBimodule k) :=
  rs.map fun r =>
    let C := Gl2.Annular.foamMatchingDisk (k := k) P r.2
    ⟨C, Strict.Bimodule.diagonal C⟩

/-- Mapping `Strict.Trace.complex` over `strictFoamEndoBimodules` recovers
`Gl2.Annular.strictFoamTraceTrackList`. -/
theorem strictFoamEndoBimodules_map_complex (P : Gl2.Pigments R)
    (rs : List (Σ m : ℕ, ExoticS4.Matching m)) :
    ((strictFoamEndoBimodules (k := k) P rs).map fun Q => Strict.Trace.complex Q.2) =
      Gl2.Annular.strictFoamTraceTrackList (k := k) P rs := by
  simp [strictFoamEndoBimodules, Gl2.Annular.strictFoamTraceTrackList]

/-- The list of strict diagonal matching-disk endobimodules associated with a list of matching
tracks (paper X, lines 4115–4130). -/
def strictMatchingEndoBimodules (rs : List (Σ m : ℕ, ExoticS4.Matching m)) :
    List (Strict.Trace.EndoBimodule k) :=
  rs.map fun r =>
    let C := Gl2.Annular.matchingDisk hT r.2
    ⟨C, Strict.Bimodule.diagonal C⟩

/-- Mapping `Strict.Trace.complex` over `strictMatchingEndoBimodules` recovers
`strictMatchingTrackComplexes`. -/
theorem strictMatchingEndoBimodules_map_complex (rs : List (Σ m : ℕ, ExoticS4.Matching m)) :
    ((strictMatchingEndoBimodules hT rs).map fun Q => Strict.Trace.complex Q.2) =
      strictMatchingTrackComplexes hT rs := by
  simp [strictMatchingEndoBimodules, strictMatchingTrackComplexes]

end AnnularTrackFamilies

namespace CutComplexTensorModel

section AnnularSpecializations

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Gl2.Pigments R} (hT : Transcendental k P.teeVal)
  {E : Type} [Fintype E] [DecidableEq E] {S : Spine E} {C A : GComplex k}

/-- Construct a `CutComplexTensorModel` for normalized matching tracks
`Gl2.Annular.normalizedComplex hT r`, given `base`, crossing-boundary data, and
`hT : Transcendental k P.teeVal` (proving `bs` via `matchingTrackComplexes_brundanStroppelBound`;
paper X, Proposition 7.2(1), lines 3980–4012, 4115–4130). -/
def mkOfMatchingNormalizedTracks (base : CutComplexModel k S C A)
    (rs : List (Σ m : ℕ, ExoticS4.Matching m))
    (τ : ∀ e, Fin (S.k e) → ℕ) (nonInterleaving : ∀ e, NonInterleaving (τ e))
    (respects_iff : ∀ w : S.Word, S.Respects w.bar ↔ w.Preserves τ)
    (crossSign : S.Word → E → ℕ → kˣ) (cross : C.V →ₗ[k] ((S.Bars × E × ℕ) →₀ k))
    (cross_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      cross (C.d (base.zero z)) = Spine.crossBoundary τ (fun w e i => (crossSign w e i : k)) z)
    (trackZero : (S.Word →₀ k) →ₗ[k] A.V)
    (incl_trackZero : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      base.incl.f (trackZero z) = base.zero z)
    (aw : GComplex.Hom A (trackTensor k (matchingTrackComplexes (k := k) hT rs)))
    (aw_quasiIso : aw.QuasiIso)
    (aw_unsorted : ∀ w : S.Word, w.Preserves τ → ¬ w.Sorted τ →
      aw.f (trackZero (Finsupp.single w 1)) = 0)
    (aw_indep : ∀ c : S.Word →₀ k, (∀ w ∈ c.support, w.Sorted τ ∧ w.Preserves τ) →
      aw.f (trackZero c) = 0 → c = 0) :
    CutComplexTensorModel k S C A (matchingTrackComplexes (k := k) hT rs) :=
  mkOfTrackBounds base (matchingTrackComplexes (k := k) hT rs)
    (fun T hTmem => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hTmem
      exact fun _ _ hq => Gl2.Annular.normalizedComplex_degree_delta hT r.2 hq)
    (fun T hTmem => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hTmem
      exact Gl2.BrundanStroppel.normalizedComplex_brundanStroppelBound hT r.2)
    τ nonInterleaving respects_iff crossSign cross cross_d trackZero incl_trackZero
    aw aw_quasiIso aw_unsorted aw_indep

/-- Exact Catalan-product rank in bidegree `(0, 0)` for a `CutComplexTensorModel` on normalized
matching tracks (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem finrank_Hdeg_zero_matchingNormalized {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : CutComplexTensorModel k S C A (matchingTrackComplexes (k := k) hT rs)) :
    Module.finrank k (C.Hdeg 0 0) = (rs.map fun r => catalan r.1).prod :=
  M.finrank_Hdeg_zero.trans (matchingTrackComplexes_finrank_Hdeg_zero hT rs)

/-- Exact Catalan-product rank in bidegree `(0, 0)` transferred along `X ≃ C` for normalized
matching tracks (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem finrank_Hdeg_zero_matchingNormalized_of_quasiIso {X : GComplex k}
    {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : CutComplexTensorModel k S C A (matchingTrackComplexes (k := k) hT rs))
    (hXC : X.QuasiIsomorphic C) :
    Module.finrank k (X.Hdeg 0 0) = (rs.map fun r => catalan r.1).prod :=
  (M.finrank_Hdeg_zero_of_quasiIso hXC).trans (matchingTrackComplexes_finrank_Hdeg_zero hT rs)

/-- Construct a `CutComplexTensorModel` for strict diagonal reduced-foam tracks
`Strict.Trace.complex (Strict.Bimodule.diagonal (Gl2.Annular.foamMatchingDisk P r))`, given
`base`, crossing-boundary data, and `hT : Transcendental k P.teeVal` (proving `bs` via
`strictFoamTraceTrackList_brundanStroppelBound`; paper X, Proposition 7.2(1),
lines 3980–4012, 4115–4130). -/
def mkOfStrictFoamTracks (base : CutComplexModel k S C A)
    (rs : List (Σ m : ℕ, ExoticS4.Matching m))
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
    CutComplexTensorModel k S C A (Gl2.Annular.strictFoamTraceTrackList (k := k) P rs) :=
  mkOfTrackBounds base (Gl2.Annular.strictFoamTraceTrackList (k := k) P rs)
    (fun T hTmem => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hTmem
      exact fun _ _ hq => Gl2.Annular.strictFoamTrace_deg_delta hT r.2 hq)
    (fun T hTmem => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hTmem
      exact Gl2.Annular.strictFoamTrace_brundanStroppelBound hT r.2)
    τ nonInterleaving respects_iff crossSign cross cross_d trackZero incl_trackZero
    aw aw_quasiIso aw_unsorted aw_indep

include hT in
/-- Exact Catalan-product rank in bidegree `(0, 0)` for a `CutComplexTensorModel` on strict
diagonal reduced-foam tracks (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem finrank_Hdeg_zero_strictFoam {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : CutComplexTensorModel k S C A (Gl2.Annular.strictFoamTraceTrackList (k := k) P rs)) :
    Module.finrank k (C.Hdeg 0 0) = (rs.map fun r => catalan r.1).prod :=
  M.finrank_Hdeg_zero.trans (Gl2.Annular.strictFoamTraceTrackList_finrank_Hdeg_zero hT rs)

include hT in
/-- Exact Catalan-product rank in bidegree `(0, 0)` transferred along `X ≃ C` for strict diagonal
reduced-foam tracks (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem finrank_Hdeg_zero_strictFoam_of_quasiIso {X : GComplex k}
    {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : CutComplexTensorModel k S C A (Gl2.Annular.strictFoamTraceTrackList (k := k) P rs))
    (hXC : X.QuasiIsomorphic C) :
    Module.finrank k (X.Hdeg 0 0) = (rs.map fun r => catalan r.1).prod :=
  (M.finrank_Hdeg_zero_of_quasiIso hXC).trans
    (Gl2.Annular.strictFoamTraceTrackList_finrank_Hdeg_zero hT rs)

/-- Construct a `CutComplexTensorModel` for strict diagonal matching-disk tracks
`Strict.Trace.complex (Strict.Bimodule.diagonal (Gl2.Annular.matchingDisk hT r))`, given `base`,
crossing-boundary data, and `hT : Transcendental k P.teeVal` (proving `bs` via
`strictMatchingTrackComplexes_brundanStroppelBound`; paper X, Proposition 7.2(1),
lines 3980–4012, 4115–4130). -/
def mkOfStrictMatchingTracks (base : CutComplexModel k S C A)
    (rs : List (Σ m : ℕ, ExoticS4.Matching m))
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
    CutComplexTensorModel k S C A (strictMatchingTrackComplexes hT rs) :=
  mkOfTrackBounds base (strictMatchingTrackComplexes hT rs)
    (strictMatchingTrackComplexes_deg_delta hT rs)
    (fun T hTmem => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hTmem
      exact Gl2.Annular.strictMatchingTrace_brundanStroppelBound hT r.2)
    τ nonInterleaving respects_iff crossSign cross cross_d trackZero incl_trackZero
    aw aw_quasiIso aw_unsorted aw_indep

/-- Exact Catalan-product rank in bidegree `(0, 0)` for a `CutComplexTensorModel` on strict
diagonal matching-disk tracks (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem finrank_Hdeg_zero_strictMatching {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : CutComplexTensorModel k S C A (strictMatchingTrackComplexes hT rs)) :
    Module.finrank k (C.Hdeg 0 0) = (rs.map fun r => catalan r.1).prod :=
  M.finrank_Hdeg_zero.trans (strictMatchingTrackComplexes_finrank_Hdeg_zero hT rs)

/-- Exact Catalan-product rank in bidegree `(0, 0)` transferred along `X ≃ C` for strict diagonal
matching-disk tracks (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem finrank_Hdeg_zero_strictMatching_of_quasiIso {X : GComplex k}
    {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : CutComplexTensorModel k S C A (strictMatchingTrackComplexes hT rs))
    (hXC : X.QuasiIsomorphic C) :
    Module.finrank k (X.Hdeg 0 0) = (rs.map fun r => catalan r.1).prod :=
  (M.finrank_Hdeg_zero_of_quasiIso hXC).trans
    (strictMatchingTrackComplexes_finrank_Hdeg_zero hT rs)

end AnnularSpecializations

/-! ### Section 3: External-product `aw` discharge and `shuffleList` placement cofiber bound -/

section ExternalProduct

variable {k : Type} [Field k] {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
  {C : GComplex k}

/-- Construct a `CutComplexTensorModel` for an external-product strict trace subcomplex
`A = Strict.Trace.complex (Strict.Trace.boxtimesList Ps).2`, automatically supplying
`aw := Strict.Trace.alexanderWhitneyList Ps`,
`aw_quasiIso := Strict.Trace.alexanderWhitneyList_quasiIso Ps`, and discharging `bs` from
per-factor support and Brundan–Stroppel bounds (paper X, lines 4115–4130). -/
def mkOfExternalProduct (Ps : List (Strict.Trace.EndoBimodule k))
    (base : CutComplexModel k S C (Strict.Trace.complex (Strict.Trace.boxtimesList Ps).2))
    (hδ : ∀ Q ∈ Ps, ∀ h q : ℤ, h + q < 0 → (Strict.Trace.complex Q.2).deg h q = ⊥)
    (hBS : ∀ Q ∈ Ps, (Strict.Trace.complex Q.2).BrundanStroppelBound)
    (τ : ∀ e, Fin (S.k e) → ℕ) (nonInterleaving : ∀ e, NonInterleaving (τ e))
    (respects_iff : ∀ w : S.Word, S.Respects w.bar ↔ w.Preserves τ)
    (crossSign : S.Word → E → ℕ → kˣ) (cross : C.V →ₗ[k] ((S.Bars × E × ℕ) →₀ k))
    (cross_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      cross (C.d (base.zero z)) = Spine.crossBoundary τ (fun w e i => (crossSign w e i : k)) z)
    (trackZero : (S.Word →₀ k) →ₗ[k] (Strict.Trace.complex (Strict.Trace.boxtimesList Ps).2).V)
    (incl_trackZero : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
      base.incl.f (trackZero z) = base.zero z)
    (aw_unsorted : ∀ w : S.Word, w.Preserves τ → ¬ w.Sorted τ →
      (Strict.Trace.alexanderWhitneyList Ps).f (trackZero (Finsupp.single w 1)) = 0)
    (aw_indep : ∀ c : S.Word →₀ k, (∀ w ∈ c.support, w.Sorted τ ∧ w.Preserves τ) →
      (Strict.Trace.alexanderWhitneyList Ps).f (trackZero c) = 0 → c = 0) :
    CutComplexTensorModel k S C
      (Strict.Trace.complex (Strict.Trace.boxtimesList Ps).2)
      (Ps.map fun (Q : Strict.Trace.EndoBimodule k) => Strict.Trace.complex Q.2) where
  toCutComplexModel := base
  τ := τ
  nonInterleaving := nonInterleaving
  respects_iff := respects_iff
  crossSign := crossSign
  cross := cross
  cross_d := cross_d
  trackZero := trackZero
  incl_trackZero := incl_trackZero
  aw := Strict.Trace.alexanderWhitneyList Ps
  aw_quasiIso := Strict.Trace.alexanderWhitneyList_quasiIso Ps
  aw_unsorted := aw_unsorted
  aw_indep := aw_indep
  bs := Strict.Trace.trackTensor_brundanStroppelBound
    (Ps.map fun (Q : Strict.Trace.EndoBimodule k) => Strict.Trace.complex Q.2)
    (fun T hTmem => by obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hTmem; exact hδ Q hQ)
    (fun T hTmem => by obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hTmem; exact hBS Q hQ)

/-- **Proposition 7.2(3) placement cofiber bound along `Strict.Trace.shuffleList Ps`**
(paper X, lines 4115–4130): precomposing `M.incl` with the multi-track Eilenberg–Zilber shuffle
map yields a cofiber supported in `δ ≥ 1`. -/
theorem shuffleList_cone_cohGE {Ps : List (Strict.Trace.EndoBimodule k)}
    (M : CutComplexTensorModel k S C
      (Strict.Trace.complex (Strict.Trace.boxtimesList Ps).2)
      (Ps.map fun Q => Strict.Trace.complex Q.2)) :
    (GComplex.cone (M.incl.comp (Strict.Trace.shuffleList Ps))).CohGE 1 :=
  M.cone_comp_cohGE (Strict.Trace.shuffleList Ps) (Strict.Trace.shuffleList_quasiIso Ps)

/-- Multiplicative bidegree `(0, 0)` rank for a `CutComplexTensorModel` with external-product
strict trace subcomplex (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem externalProduct_finrank_Hdeg_zero {Ps : List (Strict.Trace.EndoBimodule k)}
    (M : CutComplexTensorModel k S C
      (Strict.Trace.complex (Strict.Trace.boxtimesList Ps).2)
      (Ps.map fun Q => Strict.Trace.complex Q.2))
    (hH : ∀ Q ∈ Ps, ∀ h q : ℤ, 0 < h → (Strict.Trace.complex Q.2).deg h q = ⊥)
    (hδ : ∀ Q ∈ Ps, ∀ h q : ℤ, h + q < 0 → (Strict.Trace.complex Q.2).deg h q = ⊥) :
    Module.finrank k (C.Hdeg 0 0) =
      (Ps.map fun Q => Module.finrank k ((Strict.Trace.complex Q.2).deg 0 0)).prod := by
  have hprod := M.finrank_Hdeg_zero_eq_prod
    (fun T hTmem => by obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hTmem; exact hH Q hQ)
    (fun T hTmem => by obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hTmem; exact hδ Q hQ)
  rw [List.map_map] at hprod
  exact hprod

end ExternalProduct

section ExternalAnnularProduct

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Gl2.Pigments R} (hT : Transcendental k P.teeVal)
  {E : Type} [Fintype E] [DecidableEq E] {S : Spine E} {C : GComplex k}

/-- Construct a `CutComplexTensorModel` for the external product of matching reduced-foam diagonal
bimodules, given `base`, crossing-boundary data, and `hT : Transcendental k P.teeVal` (proving
`aw`, `aw_quasiIso`, and `bs`; paper X, Proposition 7.2(1)/(3), lines 3980–4012, 4115–4130). -/
def mkOfExternalFoamProduct (rs : List (Σ m : ℕ, ExoticS4.Matching m))
    (base : CutComplexModel k S C
      (Strict.Trace.complex (Strict.Trace.boxtimesList (strictFoamEndoBimodules (k := k) P rs)).2))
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
    CutComplexTensorModel k S C
      (Strict.Trace.complex (Strict.Trace.boxtimesList (strictFoamEndoBimodules (k := k) P rs)).2)
      ((strictFoamEndoBimodules (k := k) P rs).map fun Q => Strict.Trace.complex Q.2) :=
  mkOfExternalProduct (strictFoamEndoBimodules (k := k) P rs) base
    (fun Q hQ => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hQ
      exact fun _ _ hq => Gl2.Annular.strictFoamTrace_deg_delta hT r.2 hq)
    (fun Q hQ => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hQ
      exact Gl2.Annular.strictFoamTrace_brundanStroppelBound hT r.2)
    τ nonInterleaving respects_iff crossSign cross cross_d trackZero incl_trackZero
    aw_unsorted aw_indep

include hT in
/-- Exact Catalan-product rank in bidegree `(0, 0)` for a `CutComplexTensorModel` on the external
product of matching reduced-foam diagonal bimodules (paper X, Proposition 7.2(1),
lines 4115–4130). -/
theorem externalFoamProduct_finrank_Hdeg_zero {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : CutComplexTensorModel k S C
      (Strict.Trace.complex (Strict.Trace.boxtimesList (strictFoamEndoBimodules (k := k) P rs)).2)
      ((strictFoamEndoBimodules (k := k) P rs).map fun Q => Strict.Trace.complex Q.2)) :
    Module.finrank k (C.Hdeg 0 0) = (rs.map fun r => catalan r.1).prod := by
  rw [M.finrank_Hdeg_zero, strictFoamEndoBimodules_map_complex (k := k) P rs]
  exact Gl2.Annular.strictFoamTraceTrackList_finrank_Hdeg_zero hT rs

/-- Construct a `CutComplexTensorModel` for the external product of matching-disk diagonal
bimodules, given `base`, crossing-boundary data, and `hT : Transcendental k P.teeVal` (proving
`aw`, `aw_quasiIso`, and `bs`; paper X, Proposition 7.2(1)/(3), lines 3980–4012, 4115–4130). -/
def mkOfExternalMatchingProduct (rs : List (Σ m : ℕ, ExoticS4.Matching m))
    (base : CutComplexModel k S C
      (Strict.Trace.complex (Strict.Trace.boxtimesList (strictMatchingEndoBimodules hT rs)).2))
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
    CutComplexTensorModel k S C
      (Strict.Trace.complex (Strict.Trace.boxtimesList (strictMatchingEndoBimodules hT rs)).2)
      ((strictMatchingEndoBimodules hT rs).map fun Q => Strict.Trace.complex Q.2) :=
  mkOfExternalProduct (strictMatchingEndoBimodules hT rs) base
    (fun Q hQ => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hQ
      exact fun _ _ hq => Gl2.Annular.strictMatchingTrace_deg_delta hT r.2 hq)
    (fun Q hQ => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hQ
      exact Gl2.Annular.strictMatchingTrace_brundanStroppelBound hT r.2)
    τ nonInterleaving respects_iff crossSign cross cross_d trackZero incl_trackZero
    aw_unsorted aw_indep

/-- Exact Catalan-product rank in bidegree `(0, 0)` for a `CutComplexTensorModel` on the external
product of matching-disk diagonal bimodules (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem externalMatchingProduct_finrank_Hdeg_zero {rs : List (Σ m : ℕ, ExoticS4.Matching m)}
    (M : CutComplexTensorModel k S C
      (Strict.Trace.complex (Strict.Trace.boxtimesList (strictMatchingEndoBimodules hT rs)).2)
      ((strictMatchingEndoBimodules hT rs).map fun Q => Strict.Trace.complex Q.2)) :
    Module.finrank k (C.Hdeg 0 0) = (rs.map fun r => catalan r.1).prod := by
  rw [M.finrank_Hdeg_zero, strictMatchingEndoBimodules_map_complex hT rs]
  exact strictMatchingTrackComplexes_finrank_Hdeg_zero hT rs

end ExternalAnnularProduct

end CutComplexTensorModel

end ExoticS4.PlanarHom
