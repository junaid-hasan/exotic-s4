module

public import ExoticS4.Lib.HomotopySphere.VanKampen.Functoriality
public import ExoticS4.Paper.Manifold.PolygonCap
public import ExoticS4.Paper.Manifold.PolygonCapHelpers
public import Mathlib.Topology.Homotopy.Product
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.AlgebraicTopology.FundamentalGroup.CoverGeneration

/-!
# Filling the polygon meridians

Each torus cap is attached along a connected torus times an annulus. Every
loop in the cap has a representative in that annulus. Consequently the four
caps introduce no new fundamental group generators and kill their marked
exterior meridians (X l.889–907).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.PolygonCap

open Helpers

private theorem disk_contractible : ContractibleSpace disk :=
  Metric.contractibleSpace_ball (by norm_num : (0 : ℝ) < 1)

private theorem annulus_connected : PathConnectedSpace ↥annulus := by
  let R := {z : ℂ // 1 / 2 < ‖z‖ ∧ ‖z‖ < 1}
  let : PathConnectedSpace R := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_annulus (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  let f : C(Torus × R, ↥annulus) :=
    ⟨fun p ↦ ⟨(p.1, ⟨p.2.val, by exact mem_ball_zero_iff.mpr p.2.property.2⟩), p.2.property.1⟩,
      (continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk
        (fun p ↦ mem_ball_zero_iff.mpr p.2.property.2))).subtype_mk (fun p ↦ p.2.property.1)⟩
  apply Function.Surjective.pathConnectedSpace (f := f) _ f.continuous
  intro p
  exact ⟨(p.val.1, ⟨p.val.2.val, p.property, mem_ball_zero_iff.mp p.val.2.property⟩), rfl⟩

/-- At every annular point, fixing the disk coordinate sends a representative
of every cap loop into the attaching region. -/
theorem annulus_inclusion_surjective (p : ↥annulus) :
    Function.Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal annulus) p) := by
  let : ContractibleSpace disk := disk_contractible
  intro g
  let γ := Quotient.out (FundamentalGroup.toPath g)
  let f : C(Torus, ↥annulus) := ⟨fun t ↦ ⟨(t, p.val.2), p.property⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  refine ⟨FundamentalGroup.fromPath (.mk ((γ.map continuous_fst).map f.continuous)), ?_⟩
  have h := Path.Homotopic.prodHomotopy (Path.Homotopy.refl (γ.map continuous_fst))
    (SimplyConnectedSpace.paths_homotopic (Path.refl p.val.2) (γ.map continuous_snd)).some
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk _ = FundamentalGroup.toPath g
  rw [← Quotient.out_eq (FundamentalGroup.toPath g)]
  exact Path.Homotopic.Quotient.eq.mpr ⟨h⟩

private theorem map_homeomorph_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : Function.Surjective (FundamentalGroup.map (continuousMapOfHomeomorph e) x) := by
  intro g
  obtain ⟨z, hz⟩ := (arrowIso e x x).surjective (FundamentalGroup.toPath g)
  exact ⟨FundamentalGroup.fromPath z, CategoryTheory.End.ext hz⟩

variable {W : Type} [TopologicalSpace W] [PathConnectedSpace W] (C : Collar W)

private abbrev capIn := OpenGlue.inr C.chart
private abbrev extIn := OpenGlue.inl C.chart
private abbrev U := range (extIn C)
private abbrev V := range (capIn C)

omit [PathConnectedSpace W] in
private theorem intersection_eq : U C ∩ V C = capIn C '' annulus := by
  ext z
  constructor
  · rintro ⟨⟨w, hw⟩, p, rfl⟩
    obtain ⟨hs, he⟩ := OpenGlue.inl_eq_inr_iff.mp hw
    exact ⟨p, C.chart_target ▸ he ▸ C.chart.map_source hs, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨C.chart.symm p, (OpenGlue.inr_eq_inl (C.chart_target ▸ hp)).symm⟩, mem_range_self p⟩

private theorem connectedPieces :
    IsPathConnected (U C) ∧ IsPathConnected (V C) ∧ IsPathConnected (U C ∩ V C) := by
  let : ContractibleSpace disk := disk_contractible
  exact ⟨isPathConnected_range OpenGlue.continuous_inl, isPathConnected_range OpenGlue.continuous_inr,
    intersection_eq C ▸ (isPathConnected_iff_pathConnectedSpace.mpr annulus_connected).image
      OpenGlue.continuous_inr⟩

/-- Attaching one polygon cap preserves path connectedness. -/
theorem attached_pathConnectedSpace : PathConnectedSpace (Attached C) := by
  obtain ⟨hl, hr, hi⟩ := connectedPieces C
  rw [pathConnectedSpace_iff_univ, ← OpenGlue.range_inl_union_range_inr (e := C.chart)]
  exact hl.union hr hi.nonempty

/-- The actual exterior inclusion surjects on the fundamental group after one cap
attachment, at every exterior basepoint. -/
theorem attached_inl_surjective (w : W) :
    Function.Surjective (FundamentalGroup.map (⟨OpenGlue.inl C.chart, OpenGlue.continuous_inl⟩ : C(W, Attached C)) w) := by
  let : PathConnectedSpace ↥annulus := annulus_connected
  let : PathConnectedSpace (U C) := isPathConnected_iff_pathConnectedSpace.mp (connectedPieces C).1
  let p := Classical.arbitrary ↥annulus
  let F : C(↥annulus, U C) :=
    ⟨fun z ↦ ⟨capIn C z.val, ⟨C.chart.symm z.val, (OpenGlue.inr_eq_inl ((show z.val ∈ C.chart.target by rw [C.chart_target]; exact z.property))).symm⟩⟩,
      (OpenGlue.continuous_inr.comp continuous_subtypeVal).subtype_mk _⟩
  let R := (OpenGlue.isOpenEmbedding_inr (e := C.chart)).isEmbedding.toHomeomorph
  let L := (OpenGlue.isOpenEmbedding_inl (e := C.chart)).isEmbedding.toHomeomorph
  let T := (continuousMapOfHomeomorph R).comp (ContinuousMap.subtypeVal annulus)
  have ht : Function.Surjective (FundamentalGroup.map T p) := by
    rw [FundamentalGroup.map_comp]
    exact (map_homeomorph_surjective R p.val).comp (annulus_inclusion_surjective p)
  let l := ContinuousMap.subtypeVal (U C)
  let r := ContinuousMap.subtypeVal (V C)
  have hle : (FundamentalGroup.map r (T p)).range ≤ (FundamentalGroup.map l (F p)).range := by
    rintro z ⟨q, rfl⟩
    obtain ⟨q, rfl⟩ := ht q
    refine ⟨FundamentalGroup.map F p q, ?_⟩
    exact (DFunLike.congr_fun (FundamentalGroup.map_comp l F p) q).symm.trans
      (DFunLike.congr_fun (FundamentalGroup.map_comp r T p) q)
  obtain ⟨hU, hV, hI⟩ := connectedPieces C
  have hgen := TauCeti.FundamentalGroup.range_map_subtypeVal_sup_eq_top
    (OpenGlue.interior_images_cover C.chart) hU hV hI (F p).property (T p).property
  have hsurj : Function.Surjective (FundamentalGroup.map l (F p)) := by
    apply MonoidHom.range_eq_top.mp
    exact (sup_eq_left.mpr hle).symm.trans hgen
  have hbase := FundamentalGroup.map_surjective_of_path l (PathConnectedSpace.somePath (F p) (L w)) hsurj
  change Function.Surjective (FundamentalGroup.map (l.comp (continuousMapOfHomeomorph L)) w)
  rw [FundamentalGroup.map_comp]
  exact hbase.comp (map_homeomorph_surjective L w)

variable (D : Fin 4 → Collar W)

/-- Inclusion of the original exterior through the four cap gluings. -/
abbrev includeExteriorMap : C(W, AttachedFour D) :=
  ⟨includeExterior D, (isOpenEmbedding_includeExterior D).continuous⟩

/-- After all four caps the inclusion of the exterior still surjects on the
fundamental group, in traversal-order loop notation. -/
theorem includeExterior_loops_surjective (w : W) : Function.Surjective (mapLoops (includeExteriorMap D) w) := by
  let : PathConnectedSpace (Attached (D 0)) := attached_pathConnectedSpace (D 0)
  let : PathConnectedSpace (Attached (secondCollar D)) := attached_pathConnectedSpace (secondCollar D)
  let : PathConnectedSpace (Attached (thirdCollar D)) := attached_pathConnectedSpace (thirdCollar D)
  let f₀ : C(W, Attached (D 0)) := ⟨_, OpenGlue.continuous_inl⟩
  let f₁ : C(Attached (D 0), Attached (secondCollar D)) := ⟨_, OpenGlue.continuous_inl⟩
  let f₂ : C(Attached (secondCollar D), Attached (thirdCollar D)) := ⟨_, OpenGlue.continuous_inl⟩
  let f₃ : C(Attached (thirdCollar D), AttachedFour D) := ⟨_, OpenGlue.continuous_inl⟩
  have hs : Function.Surjective (FundamentalGroup.map (includeExteriorMap D) w) := by
    change Function.Surjective (FundamentalGroup.map (f₃.comp (f₂.comp (f₁.comp f₀))) w)
    simp only [FundamentalGroup.map_comp, MonoidHom.coe_comp]
    exact (attached_inl_surjective (fourthCollar D) _).comp
      ((attached_inl_surjective (thirdCollar D) _).comp
        ((attached_inl_surjective (secondCollar D) _).comp (attached_inl_surjective (D 0) w)))
  intro g
  obtain ⟨v, hv⟩ := hs (MulOpposite.unop g)
  refine ⟨MulOpposite.op v, toPathClass_injective _ ?_⟩
  simp only [mapLoops, toPathClass_mapBasedLoops, rev_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]
  exact congrArg FundamentalGroup.toPath hv

/-- Each original exterior meridian contracts in its own cap inside the four-cap gluing. -/
theorem exteriorMeridian_four_null (j : Fin 4) (p : Cap) (hp : p ∈ annulus) :
    ((exteriorMeridian (D j) p hp).map (includeExteriorMap D).continuous).Homotopic
      (Path.refl (includeExterior D ((D j).chart.symm p))) := by
  let f : C(Cap, AttachedFour D) := ⟨includeCap D j, (isOpenEmbedding_includeCap D j).continuous⟩
  have hb := (includeCap_eq_exterior D j hp).symm
  have ht := ((meridian_null p).map f).pathCast hb hb
  have h : (exteriorMeridian (D j) p hp).map (includeExteriorMap D).continuous =
      ((meridian p).map f.continuous).cast hb hb := by
    ext t
    exact (includeCap_eq_exterior D j (meridian_annulus hp t)).symm
  have hr : ((Path.refl p).map f.continuous).cast hb hb = Path.refl (includeExterior D ((D j).chart.symm p)) :=
    Path.ext (funext fun _ ↦ hb.symm)
  rw [h, ← hr]
  exact ht

/-- Proposition 2.3, the simple-connectivity conclusion of the four cap fillings.
Normal generation is taken in the original exterior using the supplied basing
paths and the four positive meridians. -/
theorem attachedFour_simplyConnected_of_normalClosure (w : W) (p : Fin 4 → Cap)
    (hp : ∀ j, p j ∈ annulus) (tail : ∀ j, Path w ((D j).chart.symm (p j)))
    (hn : Subgroup.normalClosure (range fun j ↦ toLoop (Path.Homotopic.Quotient.mk (tail j) ▷
      Path.Homotopic.Quotient.mk (exteriorMeridian (D j) (p j) (hp j)) ▷
      (Path.Homotopic.Quotient.mk (tail j)).symm)) = ⊤) :
    SimplyConnectedSpace (AttachedFour D) := by
  let : PathConnectedSpace (Attached (D 0)) := attached_pathConnectedSpace (D 0)
  let : PathConnectedSpace (Attached (secondCollar D)) := attached_pathConnectedSpace (secondCollar D)
  let : PathConnectedSpace (Attached (thirdCollar D)) := attached_pathConnectedSpace (thirdCollar D)
  let : PathConnectedSpace (AttachedFour D) := attached_pathConnectedSpace (fourthCollar D)
  let F := mapLoops (includeExteriorMap D) w
  have hk : (⊤ : Subgroup (Loops W w)) ≤ F.ker := by
    rw [← hn]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    apply F.mem_ker.mpr
    apply toPathClass_injective
    have hm := Path.Homotopic.Quotient.eq.mpr (exteriorMeridian_four_null D j (p j) (hp j))
    simp only [F, mapLoops, toPathClass_mapBasedLoops, toPathClass_toLoop, toPathClass_one, map_trans, map_rev,
      rev_refl, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.mk_map (exteriorMeridian (D j) (p j) (hp j)) (includeExteriorMap D), hm]
    change (Path.Homotopic.Quotient.mk (tail j)).map (includeExteriorMap D) ▷
      (Path.Homotopic.Quotient.refl _ ▷
        ((Path.Homotopic.Quotient.mk (tail j)).map (includeExteriorMap D)).symm) = _
    rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
  have htriv (g : Loops (AttachedFour D) (includeExterior D w)) : g = 1 := by
    obtain ⟨z, rfl⟩ := includeExterior_loops_surjective D w g
    exact F.mem_ker.mp (hk (Subgroup.mem_top z))
  let : Subsingleton (FundamentalGroup (AttachedFour D) (includeExterior D w)) :=
    ⟨fun a b ↦ MulOpposite.op_injective ((htriv (MulOpposite.op a)).trans (htriv (MulOpposite.op b)).symm)⟩
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup (includeExterior D w)

end ExoticS4.KnotBar.PolygonCap
