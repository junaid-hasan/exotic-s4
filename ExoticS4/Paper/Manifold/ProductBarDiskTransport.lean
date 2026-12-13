module

public import ExoticS4.Paper.Manifold.ProductBarDiskBoundaries
public import ExoticS4.Paper.Manifold.ProductBarCollaredEnd
public import ExoticS4.Paper.Manifold.BarHeegaard
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Topology.Frontier
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology
public import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import all ExoticS4.Paper.Manifold.ProductBarDiskBoundaries
import all ExoticS4.Paper.Manifold.ProductBarCollaredEnd
import all ExoticS4.Paper.Manifold.BarHeegaard
import all TauCeti.Geometry.Manifold.SmoothIsotopy.Extension
import all TauCeti.Geometry.Manifold.Immersion.Differential
import all TauCeti.Topology.Frontier
import all TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology
import all TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Moving the bar 45 meridians into the collar

The original smooth disk charts extend on both sides of the rounded boundary.
To preserve these extensions, move the boundary in the ambient torus times the
real line by smooth isotopy extension (X l.1477–1480, 1619–1620).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology Manifold Metric
open TauCeti TauCeti.EuclideanHalfSpace
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

private abbrev depthModel := (𝓡 2).prod (𝓡∂ 1)

private def ambientCollar (p : RoundedBoundary × normalIioOpens 1) : Ambient :=
  (roundedCoreCollar p).val

private theorem coreIncl_smooth : ContMDiff (𝓡∂ 3) ambientModel ∞
    (Subtype.val : roundedCore → Ambient) :=
  contMDiff_subtypeVal_scalarRegularSublevel coreEquation_regular ambient_dim (by simp)
    coreEquation_contMDiff

private theorem ambientCollar_smooth : ContMDiff depthModel ambientModel ∞ ambientCollar :=
  coreIncl_smooth.comp roundedCoreCollar.contMDiff

private theorem ambientCollar_regular (p : RoundedBoundary × normalIioOpens 1) :
    (mfderiv depthModel ambientModel ambientCollar p).IsInvertible :=
  isInvertible_mfderiv_comp («I» := depthModel) (I' := 𝓡∂ 3) (I'' := ambientModel)
    (f := (roundedCoreCollar : _ → roundedCore)) (g := Subtype.val)
    (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel
    (coreEquation_contMDiff.of_le (by simp)) coreEquation_regular ambient_dim (roundedCoreCollar p))
    ((roundedCoreCollar.isLocalDiffeomorph p).isInvertible_mfderiv (by simp))

private def slice (d : normalIioOpens 1) : C^∞⟮𝓡 2, RoundedBoundary; ambientModel, Ambient⟯ :=
  ⟨fun p => ambientCollar (p, d), ambientCollar_smooth.comp (contMDiff_id.prodMk contMDiff_const)⟩

private theorem slice_embedding (d : normalIioOpens 1) :
    IsSmoothEmbedding (𝓡 2) ambientModel ∞ (slice d) :=
  ⟨(slice d).contMDiff.isImmersion_of_injective_mfderiv (by simp) fun p =>
    have hs : ContMDiff (𝓡 2) depthModel ∞ (fun x : RoundedBoundary => (x, d)) :=
      contMDiff_id.prodMk contMDiff_const
    have hinj : Function.Injective
        (mfderiv (𝓡 2) depthModel (fun x : RoundedBoundary => (x, d)) p) := by
      rw [show (fun x : RoundedBoundary => (x, d)) = (fun x => (id x, (fun _ => d) x)) from rfl,
        mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id, mfderiv_const]
      exact fun _ _ h => congrArg Prod.fst h
    (mfderiv_comp p (ambientCollar_smooth.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))).symm ▸ (ambientCollar_regular (p, d)).injective.comp hinj,
    IsEmbedding.subtypeVal.comp (roundedCoreCollar.isOpenEmbedding.isEmbedding.comp
      (isEmbedding_prodMkLeft d))⟩

private def travel (d : normalIioOpens 1) (t : I) : normalIioOpens 1 :=
  ⟨normalRay (t * d.val.val 0), mem_normalIioOpens.mpr
    ((normalRay_coe_apply_of_nonneg (mul_nonneg t.property.1 d.val.property)).trans_lt
      ((mul_le_of_le_one_left d.val.property t.property.2).trans_lt
        (mem_normalIioOpens.mp d.property)))⟩

private theorem travel_smooth (d : normalIioOpens 1) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (travel d) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (normalIioOpens 1) _).mp
    ((contMDiff_subtypeVal_Icc.mul contMDiff_const).normalRay
      (fun t : I => mul_nonneg t.property.1 d.val.property))

private def inwardIsotopy (d : normalIioOpens 1) :
    SmoothIsotopy (slice (travel d 0)) (slice (travel d 1)) where
  toContMDiffMap := ⟨fun p => ambientCollar (p.2, travel d p.1),
    ambientCollar_smooth.comp (contMDiff_snd.prodMk ((travel_smooth d).comp contMDiff_fst))⟩
  map_zero_left _ := rfl
  map_one_left _ := rfl
  isSmoothEmbedding t := slice_embedding (travel d t)

private theorem travel_zero (d : normalIioOpens 1) : travel d 0 = normalIioOpensZero one_pos :=
  Subtype.ext (by change normalRay ((0 : I).val * _) = _; simp [coe_normalIioOpensZero])

private theorem travel_one (d : normalIioOpens 1) : travel d 1 = d :=
  Subtype.ext (by change normalRay ((1 : I).val * _) = _; simp [normalRay_normalCoord])

private abbrev endBar := roundedCollaredGenusTwoEnd

/-- An ambient diffeomorphism moves every labelled boundary point to the prescribed
height of the marked collar (X l.1619–1620). -/
theorem exists_ambient_collar_transport (h : ℝ) :
    ∃ e : Ambient ≃ₘ⟮ambientModel, ambientModel⟯ Ambient, ∀ b : RoundedBoundary,
      e b.val.val = roundedEndAmbient (endBar.collar (b, h)) := by
  obtain ⟨d, hd⟩ := roundedEndAmbient_collar_depth h
  obtain ⟨Φ, _, _, _, he⟩ := (inwardIsotopy d).exists_diffeotopy_final_apply_eq
    (m := ⊤) isCompact_univ le_top le_top
  refine ⟨Φ.final, fun b => ?_⟩
  have hb := he b (mem_univ b)
  change Φ.final (roundedCoreCollar (b, travel d 0)).val =
    (roundedCoreCollar (b, travel d 1)).val at hb
  simpa only [hd, travel_zero, travel_one, roundedCoreCollar.apply_zero] using hb

private theorem compact_subset_roundedCore {K : Set Ambient} (hc : IsCompact K)
    (hf : frontier K ⊆ {x | coreEquation x = 0}) : K ⊆ roundedCore := by
  intro x hx
  by_contra hn
  have hp : 0 < coreEquation x := lt_of_not_ge hn
  let ray (s : ℝ) : Ambient := (x.1, if 0 ≤ x.2 then x.2 + s else x.2 - s)
  have hcont : Continuous ray := continuous_const.prodMk
    (by by_cases h : 0 ≤ x.2 <;> simp only [h, ↓reduceIte] <;> fun_prop)
  have hsize (s : ℝ) (hs : 0 ≤ s) : |(ray s).2| = |x.2| + s := by
    dsimp [ray]
    split_ifs with h
    · rw [abs_of_nonneg h, abs_of_nonneg (add_nonneg h hs)]
    · rw [abs_of_nonpos (le_of_not_ge h), abs_of_nonpos (by linarith)]
      ring
  have hdisj : Disjoint (ray '' Ici 0) (frontier K) := disjoint_left.mpr fun _ ⟨s, hs, he⟩ hk => by
    have heq : coreEquation (ray s) = 0 := he ▸ hf hk
    have hsq := congrArg (fun z : ℝ => z ^ 2) (hsize s hs)
    simp only [sq_abs] at hsq
    change (ray s).2 ^ 2 + 1 / 2 - torusRadiusSq x.1 = 0 at heq
    change 0 < x.2 ^ 2 + 1 / 2 - torusRadiusSq x.1 at hp
    nlinarith [mul_nonneg (abs_nonneg x.2) hs, sq_abs x.2, sq_nonneg s]
  have hzero : ray 0 = x := by simp [ray]
  have hsub := (isPreconnected_Ici.image _ hcont.continuousOn).subset_of_disjoint_frontier hdisj
    ⟨x, ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl), hzero⟩, hx⟩
  obtain ⟨R, hR⟩ :=
    hc.bddAbove_image (f := fun q : Ambient => |q.2|) continuous_snd.abs.continuousOn
  let s := |R| + 1
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hb := hR (mem_image_of_mem _ (hsub ⟨s, hs, rfl⟩))
  change |(ray s).2| ≤ R at hb
  rw [hsize s hs] at hb
  linarith [le_abs_self R, abs_nonneg x.2]

private theorem compact_eq_roundedCore {K : Set Ambient} (hc : IsCompact K)
    (hf : frontier K ⊆ {x | coreEquation x = 0}) (hi : (interior K).Nonempty) :
    K = roundedCore := by
  have hsub := compact_subset_roundedCore hc hf
  have hInt : interior roundedCore = (roundedInterior : Set Ambient) :=
    coreEquation_regular.interior_setOfPred_le coreEquation_contMDiff.continuous
  have hConn : IsPreconnected (roundedInterior : Set Ambient) :=
    letI := roundedProductHomeomorph.symm.pathConnectedSpace
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  obtain ⟨x, hx⟩ := hi
  have hle := hConn.subset_of_disjoint_frontier
    (disjoint_left.mpr fun q (hq : coreEquation q < 0) hfr => hq.ne (hf hfr))
    ⟨x, hInt ▸ interior_mono hsub hx, interior_subset hx⟩
  have hcl : closure (roundedInterior : Set Ambient) = roundedCore :=
    coreEquation_regular.closure_setOfPred_lt coreEquation_contMDiff.continuous
  exact hsub.antisymm (hcl ▸ closure_minimal hle hc.isClosed)

private abbrev chartModel := 𝓘(ℝ, ℂ × ℝ)
private abbrev CoreChart := PartialDiffeomorph chartModel ambientModel endBar.carrier Ambient ∞

private theorem parallelCore_compact {h : ℝ} (hh : h < 0) :
    IsCompact (endBar.boundaryParallelCore h) :=
  endBar.compact_core.of_isClosed_subset
    ((endBar.isOpenEmbedding_collar.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)).isClosed_compl)
    (fun q hq =>
      have hc : q ∈ endBar.core ∪ endBar.collar '' {p | 0 ≤ p.2} := endBar.core_cover.symm ▸ trivial
      hc.resolve_right (fun ⟨p, hp, he⟩ => hq ⟨p, ⟨trivial, hh.trans_le hp⟩, he⟩))

private theorem parallelCore_hasInterior (h : ℝ) :
    (interior (endBar.boundaryParallelCore h)).Nonempty := by
  let S := endBar.collar '' ((univ : Set endBar.boundary.carrier) ×ˢ Iio h)
  have hs : IsOpen S := endBar.isOpenEmbedding_collar.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  have hsub : S ⊆ endBar.boundaryParallelCore h :=
    fun _ ⟨p, hp, he⟩ ⟨q, hq, hqe⟩ =>
      (show p.2 < h from hp.2).asymm
        (endBar.isOpenEmbedding_collar.injective (he.trans hqe.symm) ▸ hq.2)
  exact ⟨_, interior_maximal hsub hs ⟨(selfCuff true 1, h - 1),
    ⟨trivial, by change h - 1 < h; linarith⟩, rfl⟩⟩

/-- Smooth coordinates from the marked end to the ambient torus product identify the
whole positive side with the original rounded sublevel and preserve the labels of all
points on its boundary (X l.1477–1480, 1619–1620). -/
theorem exists_parallelCore_chart {h : ℝ} (hh : h < 0) :
    ∃ P : CoreChart, P.source = univ ∧
      P '' endBar.boundaryParallelCore h = roundedCore ∧
      ∀ b : RoundedBoundary, P (endBar.collar (b, h)) = b.val.val := by
  obtain ⟨e, he⟩ := exists_ambient_collar_transport h
  let f := e.symm ∘ roundedEndAmbient
  have hf : IsLocalDiffeomorph chartModel ambientModel ∞ f := fun x =>
    (roundedEndAmbient_isLocalDiffeomorph x).comp (hg := e.symm.isLocalDiffeomorph _)
  have hinj : Function.Injective f := e.symm.injective.comp roundedEndAmbient_injective
  let P := (show IsLocalDiffeomorphOn chartModel ambientModel ∞ f univ from fun _ => hf _)
    |>.partialDiffeomorphOfInjOn isOpen_univ hinj.injOn
  have hmap (b : RoundedBoundary) : f (endBar.collar (b, h)) = b.val.val :=
    (congrArg e.symm (he b).symm).trans (e.symm_apply_apply _)
  refine ⟨P, rfl, ?_, hmap⟩
  change f '' endBar.boundaryParallelCore h = roundedCore
  have ho := hf.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  have hcompact := (parallelCore_compact hh).image ho.continuous
  apply compact_eq_roundedCore hcompact
  · intro q hq
    obtain ⟨p, _, rfl⟩ := hcompact.isClosed.frontier_subset hq
    have hpre := ho.isOpenMap.preimage_frontier_eq_frontier_preimage ho.continuous
      (f '' endBar.boundaryParallelCore h)
    rw [preimage_image_eq _ hinj,
      endBar.boundaryParallelCore_frontier hh (roundedEnd_isClosed_ray h)] at hpre
    obtain ⟨b, rfl⟩ := (Set.ext_iff.mp hpre p).mp hq
    change coreEquation (f (endBar.collar (b, h))) = 0
    exact (congrArg coreEquation (hmap b)).trans
      ((Set.ext_iff.mp roundedCore_boundary b.val).mp b.property)
  · exact ((parallelCore_hasInterior h).image f).mono (ho.isOpenMap.image_interior_subset _)

private abbrev block := closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1
private abbrev lateral := sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1
private abbrev meridian := sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ)
private abbrev openBlock := closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1

private def diskAt (i : Fin 2) :=
  if i = 0 then horizontalDiskChart else verticalDiskChart

private theorem diskAt_source (i : Fin 2) : block ⊆ (diskAt i).source := by
  unfold diskAt
  split <;> first | exact horizontalDiskChart_contains | exact verticalDiskChart_contains

private theorem diskAt_core (i : Fin 2) : diskAt i '' block ⊆ roundedCore := by
  unfold diskAt
  split <;> first | exact coordinateDiskCharts_subset.1 | exact coordinateDiskCharts_subset.2

private theorem diskAt_lateral (i : Fin 2) {p : ℂ × ℝ} (hp : p ∈ block) :
    coreEquation (diskAt i p) = 0 ↔ p.1 ∈ sphere (0 : ℂ) 1 := by
  unfold diskAt
  split
  · exact horizontalDiskChart_on_boundary_iff _ (horizontalDiskChart_contains hp)
  · exact verticalDiskChart_on_boundary_iff _ (verticalDiskChart_contains hp)

private theorem diskAt_disjoint :
    Pairwise fun i j => Disjoint (diskAt i '' block) (diskAt j '' block) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact coordinateDiskCharts_disjoint
                                         | exact coordinateDiskCharts_disjoint.symm

private theorem diskAt_nonseparating (i : Fin 2) :
    IsConnected {b : RoundedBoundary | b.val.val ∉ diskAt i '' meridian} := by
  unfold diskAt
  split <;> first | exact horizontalDisk_boundary_nonseparating.isConnected
                  | exact verticalDisk_boundary_nonseparating.isConnected

/-- A complete pair of positive meridians at the specified collar height. Cutting the
two transported open thickenings retains their four end disks and gives a closed ball
(X l.1477–1480, 1619–1620). -/
theorem exists_complete_parallel_disks {h : ℝ} (hh : h < 0) :
    ∃ D : BarDiskSystem (endBar.boundaryParallelSurface hh) (endBar.boundaryParallelCore h) 2,
      Nonempty (D.cutSide ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨P, hP, hcore, hsurf⟩ := exists_parallelCore_chart hh
  have hEmb : IsOpenEmbedding (P : endBar.carrier → Ambient) :=
    P.toOpenPartialHomeomorph.isOpenEmbedding hP
  let T (i : Fin 2) := (diskAt i).trans P.symm
  have htarget {x} (hx : x ∈ roundedCore) : x ∈ P.target := by
    obtain ⟨y, _, rfl⟩ := hcore.symm ▸ hx
    exact P.map_source (hP ▸ mem_univ y)
  have src (i : Fin 2) : block ⊆ (T i).source := fun p hp =>
    ⟨diskAt_source i hp, htarget (diskAt_core i (mem_image_of_mem _ hp))⟩
  have comm (i : Fin 2) {p} (hp : p ∈ block) : P (T i p) = diskAt i p :=
    P.right_inv ((src i hp).2)
  have mem (i : Fin 2) {A : Set (ℂ × ℝ)} (hA : A ⊆ block) (q : endBar.carrier) :
      q ∈ T i '' A ↔ P q ∈ diskAt i '' A :=
    ⟨fun ⟨p, hp, he⟩ => ⟨p, hp, (comm i (hA hp)).symm.trans (congrArg P he)⟩,
      fun ⟨p, hp, he⟩ => ⟨p, hp, hEmb.injective ((comm i (hA hp)).trans he)⟩⟩
  have lat : lateral ⊆ block := prod_mono_left sphere_subset_closedBall
  have mid : meridian ⊆ block :=
    prod_mono sphere_subset_closedBall (singleton_subset_iff.mpr (by norm_num))
  have opn : openBlock ⊆ block := prod_mono_right Ioo_subset_Icc_self
  let D : BarDiskSystem (endBar.boundaryParallelSurface hh) (endBar.boundaryParallelCore h) 2 :=
    { disk := fun i => (T i).toOpenPartialHomeomorph
      source_contains := src
      disk_smooth := fun i => (T i).contMDiffOn
      disk_symm_smooth := fun i => (T i).symm.contMDiffOn
      disk_subset := fun i q hq => by
        have hm := diskAt_core i ((mem i Subset.rfl q).mp hq)
        obtain ⟨y, hy, he⟩ := hcore.symm ▸ hm
        exact hEmb.injective he ▸ hy
      disk_disjoint := fun {i j} hij => disjoint_left.mpr fun q hi hj =>
        (disjoint_left.mp (diskAt_disjoint hij)) ((mem i Subset.rfl q).mp hi)
          ((mem j Subset.rfl q).mp hj)
      meets_surface := fun i => by
        ext q
        constructor
        · rintro ⟨⟨p, hp, he⟩, b, rfl⟩
          have hb := (Set.ext_iff.mp roundedCore_boundary b.val).mp b.property
          have heq := (comm i hp).symm.trans ((congrArg P he).trans (hsurf b))
          exact ⟨p, ⟨(diskAt_lateral i hp).mp ((congrArg coreEquation heq).trans hb), hp.2⟩, he⟩
        · rintro ⟨p, hp, rfl⟩
          have hw := (diskAt_lateral i (lat hp)).mpr hp.1
          let b : RoundedBoundary := ⟨⟨diskAt i p, hw.le⟩,
            (Set.ext_iff.mp roundedCore_boundary _).mpr hw⟩
          exact ⟨⟨p, lat hp, rfl⟩, b, hEmb.injective ((hsurf b).trans (comm i (lat hp)).symm)⟩
      nonseparating := fun i => by
        change IsConnected {b : RoundedBoundary | endBar.collar (b, h) ∉ T i '' meridian}
        have eq : {b : RoundedBoundary | endBar.collar (b, h) ∉ T i '' meridian} =
            {b : RoundedBoundary | b.val.val ∉ diskAt i '' meridian} :=
          Set.ext fun b => not_congr ((mem i mid (endBar.collar (b, h))).trans (by rw [hsurf b]))
        exact eq.symm ▸ diskAt_nonseparating i }
  have hcut : P '' D.cutSide = roundedCore \ (horizontalDiskChart '' openBlock ∪
      verticalDiskChart '' openBlock) := by
    rw [BarDiskSystem.cutSide, image_sdiff hEmb.injective, hcore, image_iUnion]
    congr 1
    ext q
    have hi (i : Fin 2) : P '' (D.disk i '' openBlock) = diskAt i '' openBlock := by
      rw [image_image]
      exact image_congr fun p hp => comm i (opn hp)
    simp only [hi, mem_iUnion, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.exists_fin_zero, or_false]
    rfl
  exact ⟨D, ⟨(hEmb.isEmbedding.homeomorphImage D.cutSide).trans
    ((Homeomorph.setCongr hcut).trans coordinateDiskChartsCutBall)⟩⟩

/-- The bar 45 boundary-parallel splitting with complete positive and negative disk
systems (X l.1455–1461, 1477–1480, 1619–1620). -/
noncomputable def roundedBarHeegaardSplitting {h : ℝ} (hh : h < 0) :
    BarHeegaardSplitting roundedCollaredGenusTwoEnd 2 :=
  endBar.boundaryParallelSplitting hh (roundedEnd_isClosed_ray h)
    (exists_complete_parallel_disks hh).choose (exists_complete_parallel_disks hh).choose_spec.some

@[simp]
theorem roundedBarHeegaardSplitting_surface {h : ℝ} (hh : h < 0) :
    (roundedBarHeegaardSplitting hh).surface = endBar.boundaryParallelSurface hh := rfl

end

end ExoticS4.KnotBar.ProductBar
