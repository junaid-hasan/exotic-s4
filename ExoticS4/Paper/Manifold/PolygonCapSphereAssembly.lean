/-
Generic four-cap closure, exterior π₁ transport, meridian reading, and cycle-free
`KnotBarSphere` / `SphereGroupMarking` assembly below `Detection.lean`.
-/
module

public import ExoticS4.Paper.Manifold.SphereGroupMarking
public import ExoticS4.Paper.Manifold.PathGroup
public import ExoticS4.Paper.Manifold.PolygonCapRescale
public import ExoticS4.Paper.Manifold.PolygonMeridianReading
public import ExoticS4.Paper.Manifold.SatelliteBarGroups

/-!
# Generic four-cap closure & cycle-free C6 assembly

Provides `PolygonCapClosureData` for any smooth four-manifold exterior `W` with four disjoint
polygon cap collars and meridian readings, transporting exterior free-group isomorphisms,
discharging `SimplyConnectedSpace` (Proposition 2.3), `eulerChar4 = 2`, and `SphereGroupMarking`
directly below `Detection.lean`.
-/

public section

set_option autoImplicit false

noncomputable section

open Set Topology Metric
open OAI.AlgebraicTopology.AugmentedSingular
open OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff unitInterval OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.PolygonCap

/-! ### Part 2: Generic four-cap closure, exterior π₁ transport, & meridian reading -/

/-- A homeomorphism induces an isomorphism of path-order fundamental groups. -/
private def pathGroupHomeomorphEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : PathGroup X x ≃* PathGroup Y (e x) :=
  groupIso e x

private theorem pathGroupHomeomorphEquiv_pathClass {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {x : X} (γ : Path x x) :
    pathGroupHomeomorphEquiv e x (pathClass γ) = pathClass (γ.map e.continuous) := by
  apply toPathClass_injective (e x)
  change toPathClass (mapLoops (continuousMapOfHomeomorph e) x (pathClass γ)) = _
  simp only [mapLoops, toPathClass_mapBasedLoops, rev_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]
  exact Path.Homotopic.Quotient.mk_map γ (continuousMapOfHomeomorph e)

/-- For an arbitrary cap point `q ∈ annulus`, construct the positive real point
`(q.1, ‖q.2‖) ∈ annulus` at the same torus coordinate and disk radius. -/
@[expose] def realRadiusCapPoint (q : Cap) : Cap :=
  (q.1, ⟨(‖(q.2 : ℂ)‖ : ℂ), by
    change dist ((‖(q.2 : ℂ)‖ : ℂ)) 0 < 1
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact mem_ball_zero_iff.mp q.2.property⟩)

private theorem realRadiusCapPoint_mem_annulus {q : Cap} (hq : q ∈ annulus) :
    realRadiusCapPoint q ∈ annulus := by
  change (1 / 2 : ℝ) < ‖((‖(q.2 : ℂ)‖ : ℂ))‖
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact hq

/-- Angular path in `Circle` from `1` to `z / ‖z‖` along `Circle.exp (t * arg z)`. -/
private def unitPhasePath {z : ℂ} (hz : z ≠ 0) :
    Path (1 : Circle) ⟨z / (‖z‖ : ℂ), by
      change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]⟩ where
  toFun t := Circle.exp ((t : ℝ) * Complex.arg z)
  continuous_toFun := Circle.exp.continuous.comp
    (continuous_subtypeVal.mul continuous_const)
  source' := by simp
  target' := Subtype.ext <| by
    rw [Circle.coe_exp, Set.Icc.coe_one, one_mul]
    have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    exact (eq_div_iff_mul_eq hnorm).mpr (by
      rw [mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I z)

/-- Closure and meridian-reading data for attaching four polygon caps to a smooth
four-manifold exterior `W` (X l.692–715, 815–907). -/
structure PolygonCapClosureData (W : Type) [TopologicalSpace W] [ChartedSpace E4 W]
    (base : W) (circuit : Fin 4 → Loops W base) : Type where
  /-- The four marked polygon cap collars on the exterior `W`. -/
  collar : Fin 4 → Collar W
  /-- Compact truncation of the exterior `W`. -/
  compactCore : Set W
  /-- Uniform cap truncation radius in `[1 / 2, 1)`. -/
  truncRadius : ℝ
  /-- Lower bound `1 / 2 ≤ truncRadius`. -/
  truncLower : 1 / 2 ≤ truncRadius
  /-- Upper bound `truncRadius < 1`. -/
  truncUpper : truncRadius < 1
  /-- Pairwise disjointness of the four polygon collar attaching regions. -/
  collarDisjoint : Pairwise fun i j ↦ Disjoint (collar i).chart.source (collar j).chart.source
  /-- Closedness of the four cap attaching graphs (Hausdorffness). -/
  collarGraphClosed : ∀ j, IsClosed (OpenGlue.graph (collar j).chart)
  /-- Smoothness of the four cap attaching charts. -/
  collarSmooth : ∀ j, (collar j).IsSmooth
  /-- Compactness of the exterior truncation. -/
  compactCoreIsCompact : IsCompact compactCore
  /-- The compact exterior truncation and the four truncated caps cover `W`. -/
  radialCover : ∀ x, x ∈ compactCore ∨
    ∃ j, x ∈ (collar j).chart.source ∧ (collar j).chart x ∈ capTruncation truncRadius
  /-- Reading of the four positive cap meridians onto the four circuit classes. -/
  meridianReading : PolygonMeridianReading collar base circuit

namespace PolygonCapClosureData

variable {W : Type} [TopologicalSpace W] [T2Space W] [PathConnectedSpace W]
  [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {base : W} {circuit : Fin 4 → Loops W base}
  (D : PolygonCapClosureData W base circuit)

/-- The closed smooth four-manifold obtained by attaching the four polygon caps to `W`. -/
@[expose] def closedManifold : ClosedSmooth4 :=
  closedAttachedFour D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover

/-- The four framed `TorusCap` embeddings into `D.closedManifold`. -/
@[expose] def cap (j : Fin 4) : TorusCap D.closedManifold :=
  capOfCollar D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover j

/-- The four torus caps have pairwise disjoint full ranges. -/
theorem cap_disjoint (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (range (D.cap i).ι) (range (D.cap j).ι) :=
  capOfCollar_disjoint D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover i j hij

/-- Each closed radius-one cap disk equals `includeCap D.collar j '' capTruncation (1 / 2)`. -/
theorem cap_closedDisk (j : Fin 4) :
    (D.cap j).closedDisk = includeCap D.collar j '' capTruncation (1 / 2) :=
  capOfCollar_closedDisk D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover j

/-- The exterior of the four `D.cap` closed disks equals the complement of the four
half-radius cap truncations. -/
theorem cap_exterior_eq :
    (⋃ j, (D.cap j).closedDisk)ᶜ =
      (⋃ j, includeCap D.collar j '' capTruncation (1 / 2))ᶜ :=
  capOfCollar_exterior_eq D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover

/-- Homeomorphism identifying `W` with the complement of the four closed radius-one caps. -/
def exteriorHomeomorph : W ≃ₜ ↥(⋃ j, (D.cap j).closedDisk)ᶜ :=
  capOfCollarExteriorHomeomorph D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover

theorem exteriorHomeomorph_apply_val (x : W) :
    (D.exteriorHomeomorph x).val = includeExterior D.collar x := by
  exact capOfCollarExteriorHomeomorph_apply_val D.collar D.compactCore D.truncRadius
    D.truncLower D.truncUpper D.collarDisjoint D.collarGraphClosed D.collarSmooth
    D.compactCoreIsCompact D.radialCover x

/-- Transport a `FreeGroup (Fin 4)` isomorphism on `W` across `D.exteriorHomeomorph` to
every basepoint of the cap exterior. -/
theorem exterior_free (E : PathGroup W base ≃* FreeGroup (Fin 4))
    (w : ↥(⋃ j, (D.cap j).closedDisk)ᶜ) :
    Nonempty (FundamentalGroup ↥(⋃ j, (D.cap j).closedDisk)ᶜ w ≃* FreeGroup (Fin 4)) := by
  let _ : PathConnectedSpace ↥(⋃ j, (D.cap j).closedDisk)ᶜ :=
    D.exteriorHomeomorph.surjective.pathConnectedSpace D.exteriorHomeomorph.continuous
  let γ : Path (D.exteriorHomeomorph base) w :=
    PathConnectedSpace.somePath (D.exteriorHomeomorph base) w
  let eBase : FundamentalGroup ↥(⋃ j, (D.cap j).closedDisk)ᶜ w ≃*
      FundamentalGroup ↥(⋃ j, (D.cap j).closedDisk)ᶜ (D.exteriorHomeomorph base) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
  let eHomeo : FundamentalGroup ↥(⋃ j, (D.cap j).closedDisk)ᶜ (D.exteriorHomeomorph base) ≃*
      PathGroup W base :=
    pathGroupEquiv.symm.trans (pathGroupHomeomorphEquiv D.exteriorHomeomorph base).symm
  exact ⟨(eBase.trans eHomeo).trans E⟩

/-- Simple connectivity of `D.closedManifold` when the read circuits normally generate. -/
theorem simplyConnected (hgen : Subgroup.normalClosure (range circuit) = ⊤) :
    SimplyConnectedSpace D.closedManifold :=
  D.meridianReading.attachedFour_simplyConnected hgen

/-- Euler characteristic two for `D.closedManifold` when `W` has Euler characteristic two. -/
theorem euler (hW : HasEulerCharacteristic ℚ W 2) :
    eulerChar4 D.closedManifold = 2 :=
  closedAttachedFour_euler D.collar D.compactCore D.truncRadius D.truncLower D.truncUpper
    D.collarDisjoint D.collarGraphClosed D.collarSmooth D.compactCoreIsCompact D.radialCover hW

private theorem includeCap_mem_exterior (j : Fin 4) {q : Cap} (hq : q ∈ annulus) :
    includeCap D.collar j q ∈ (⋃ k, (D.cap k).closedDisk)ᶜ := by
  rw [D.cap_exterior_eq, ← range_includeExterior_eq_compl]
  exact ⟨(D.collar j).chart.symm q, (includeCap_eq_exterior D.collar j hq).symm⟩

private def annulusPhasePath (i : Fin 4) (q : Cap) (hq : q ∈ annulus) :
    Path (D.exteriorHomeomorph ((D.collar i).chart.symm (realRadiusCapPoint q)))
      (D.exteriorHomeomorph ((D.collar i).chart.symm q)) :=
  let hz : (q.2 : ℂ) ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hq)
  let ρ : ℝ := ‖(q.2 : ℂ)‖
  let hρ : ρ < 1 := mem_ball_zero_iff.mp q.2.property
  let γ := unitPhasePath hz
  { toFun := fun s ↦
      ⟨includeCap D.collar i
        (q.1, ⟨(γ.toFun s : ℂ) * (ρ : ℂ), by
          change dist ((γ.toFun s : ℂ) * (ρ : ℂ)) 0 < 1
          rw [dist_zero_right, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          exact hρ⟩),
        D.includeCap_mem_exterior i (by
          change (1 / 2 : ℝ) < ‖(γ.toFun s : ℂ) * (ρ : ℂ)‖
          rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          exact hq)⟩
    continuous_toFun := by
      refine ((isOpenEmbedding_includeCap D.collar i).continuous.comp ?_).subtype_mk _
      exact continuous_const.prodMk
        (((continuous_subtypeVal.comp γ.continuous).mul
          continuous_const).subtype_mk _)
    source' := Subtype.ext <| by
      have h1 : (γ.toFun 0 : ℂ) = 1 := congrArg Subtype.val γ.source'
      have hq1 : (q.1, ⟨(γ.toFun 0 : ℂ) * (ρ : ℂ), by
          change dist ((γ.toFun 0 : ℂ) * (ρ : ℂ)) 0 < 1
          rw [dist_zero_right, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          exact hρ⟩) = realRadiusCapPoint q :=
        Prod.ext rfl (Subtype.ext (by
          change (γ.toFun 0 : ℂ) * (ρ : ℂ) = (ρ : ℂ)
          rw [h1, one_mul]))
      exact (congrArg (includeCap D.collar i) hq1).trans
        (includeCap_eq_exterior D.collar i (realRadiusCapPoint_mem_annulus hq))
    target' := Subtype.ext <| by
      have h1 : (γ.toFun 1 : ℂ) = (q.2 : ℂ) / (ρ : ℂ) := congrArg Subtype.val γ.target'
      have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hq1 : (q.1, ⟨(γ.toFun 1 : ℂ) * (ρ : ℂ), by
          change dist ((γ.toFun 1 : ℂ) * (ρ : ℂ)) 0 < 1
          rw [dist_zero_right, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          exact hρ⟩) = q :=
        Prod.ext rfl (Subtype.ext (by
          change (γ.toFun 1 : ℂ) * (ρ : ℂ) = (q.2 : ℂ)
          rw [h1, div_mul_cancel₀ _ hρne]))
      exact (congrArg (includeCap D.collar i) hq1).trans
        (includeCap_eq_exterior D.collar i hq) }

private def capExteriorMeridian (i : Fin 4) (q : Cap) (hq : q ∈ annulus) :
    Path (D.exteriorHomeomorph ((D.collar i).chart.symm q))
      (D.exteriorHomeomorph ((D.collar i).chart.symm q)) :=
  (attachedMeridian D.collar i q hq).map (Homeomorph.setCongr D.cap_exterior_eq.symm).continuous

private theorem capExteriorMeridian_apply_val (i : Fin 4) (q : Cap) (hq : q ∈ annulus) (t : I) :
    (D.capExteriorMeridian i q hq t).val = includeCap D.collar i (meridian q t) := rfl

private theorem annulusPhasePath_homotopic (i : Fin 4) (q : Cap) (hq : q ∈ annulus) :
    ((D.annulusPhasePath i q hq).trans (D.capExteriorMeridian i q hq)).Homotopic
      ((D.capExteriorMeridian i (realRadiusCapPoint q) (realRadiusCapPoint_mem_annulus hq)).trans
        (D.annulusPhasePath i q hq)) := by
  let hz : (q.2 : ℂ) ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hq)
  let ρ : ℝ := ‖(q.2 : ℂ)‖
  let hρ : ρ < 1 := mem_ball_zero_iff.mp q.2.property
  let γ := unitPhasePath hz
  let H : C(I × I, ↥(⋃ j, (D.cap j).closedDisk)ᶜ) :=
    { toFun := fun u ↦
        ⟨includeCap D.collar i
          (q.1, ⟨(Circle.expLoop u.2 : ℂ) * ((γ.toFun u.1 : ℂ) * (ρ : ℂ)), by
            change dist ((Circle.expLoop u.2 : ℂ) * ((γ.toFun u.1 : ℂ) * (ρ : ℂ))) 0 < 1
            rw [dist_zero_right, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe,
              one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
            exact hρ⟩),
          D.includeCap_mem_exterior i (by
            change (1 / 2 : ℝ) <
              ‖(Circle.expLoop u.2 : ℂ) * ((γ.toFun u.1 : ℂ) * (ρ : ℂ))‖
            rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul,
              Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
            exact hq)⟩
      continuous_toFun := by
        have h1 : Continuous fun u : I × I ↦ (Circle.expLoop u.2 : ℂ) :=
          continuous_subtypeVal.comp (Circle.expLoop.continuous.comp continuous_snd)
        have h2 : Continuous fun u : I × I ↦ (γ.toFun u.1 : ℂ) :=
          continuous_subtypeVal.comp (γ.continuous.comp continuous_fst)
        have hdisk : Continuous fun u : I × I ↦
            (⟨(Circle.expLoop u.2 : ℂ) * ((γ.toFun u.1 : ℂ) * (ρ : ℂ)), by
              change dist
                ((Circle.expLoop u.2 : ℂ) * ((γ.toFun u.1 : ℂ) * (ρ : ℂ))) 0 < 1
              rw [dist_zero_right, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe,
                one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
              exact hρ⟩ : disk) :=
          (h1.mul (h2.mul continuous_const)).subtype_mk _
        exact ((isOpenEmbedding_includeCap D.collar i).continuous.comp
          (continuous_const.prodMk hdisk)).subtype_mk _ }
  apply KnotBar.homotopic_of_square H
  · intro s
    apply Subtype.ext
    change includeCap D.collar i _ = includeCap D.collar i _
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    have h0 : (Circle.expLoop 0 : ℂ) = 1 := by
      rw [Circle.expLoop.source]
      rfl
    change (γ.toFun s : ℂ) * (ρ : ℂ) =
      (Circle.expLoop 0 : ℂ) * ((γ.toFun s : ℂ) * (ρ : ℂ))
    rw [h0, one_mul]
  · intro t
    apply Subtype.ext
    rw [capExteriorMeridian_apply_val]
    change includeCap D.collar i _ = includeCap D.collar i _
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    have h1 : (γ.toFun 1 : ℂ) = (q.2 : ℂ) / (ρ : ℂ) := congrArg Subtype.val γ.target'
    have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    change (Circle.expLoop t : ℂ) * (q.2 : ℂ) =
      (Circle.expLoop t : ℂ) * ((γ.toFun 1 : ℂ) * (ρ : ℂ))
    rw [h1, div_mul_cancel₀ _ hρne]
  · intro t
    apply Subtype.ext
    rw [capExteriorMeridian_apply_val]
    change includeCap D.collar i _ = includeCap D.collar i _
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    have h0 : (γ.toFun 0 : ℂ) = 1 := congrArg Subtype.val γ.source'
    change (Circle.expLoop t : ℂ) * (ρ : ℂ) =
      (Circle.expLoop t : ℂ) * ((γ.toFun 0 : ℂ) * (ρ : ℂ))
    rw [h0, one_mul]
  · intro s
    apply Subtype.ext
    change includeCap D.collar i _ = includeCap D.collar i _
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    have h1 : (Circle.expLoop 1 : ℂ) = 1 := by
      rw [Circle.expLoop.target]
      rfl
    change (γ.toFun s : ℂ) * (ρ : ℂ) =
      (Circle.expLoop 1 : ℂ) * ((γ.toFun s : ℂ) * (ρ : ℂ))
    rw [h1, one_mul]

private def unconjugatedTail (i : Fin 4) :
    Path base ((D.collar i).chart.symm (D.meridianReading.point i)) :=
  let t : Loops W base := (D.meridianReading.reading i).choose
  let α : Path base base := Quotient.out (toPathClass t⁻¹)
  α.trans (D.meridianReading.tail i)

omit [T2Space W] [PathConnectedSpace W] [IsManifold (𝓡 4) ∞ W] in
private theorem pathClass_unconjugatedTail (i : Fin 4) :
    pathClass (((D.unconjugatedTail i).trans
      (exteriorMeridian (D.collar i) (D.meridianReading.point i)
        (D.meridianReading.point_mem i))).trans
        (D.unconjugatedTail i).symm) = circuit i := by
  let R := D.meridianReading
  let t : Loops W base := (R.reading i).choose
  have ht : toLoop (Path.Homotopic.Quotient.mk (R.tail i) ▷
      Path.Homotopic.Quotient.mk (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i)) ▷
      (Path.Homotopic.Quotient.mk (R.tail i)).symm) =
      t * circuit i * t⁻¹ :=
    (R.reading i).choose_spec
  let α : Path base base := Quotient.out (toPathClass t⁻¹)
  have hα : pathClass α = t⁻¹ := by
    apply toPathClass_injective base
    change Path.Homotopic.Quotient.mk (Quotient.out (toPathClass t⁻¹)) = toPathClass t⁻¹
    exact Quotient.out_eq (toPathClass t⁻¹)
  have hmid : pathClass (((R.tail i).trans
      (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i))).trans (R.tail i).symm) =
      t * circuit i * t⁻¹ := by
    rw [← ht]
    apply toPathClass_injective base
    change Path.Homotopic.Quotient.mk
      (((R.tail i).trans (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i))).trans
        (R.tail i).symm) = _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rfl
  have hconj : pathClass (((α.trans (R.tail i)).trans
      (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i))).trans
        (α.trans (R.tail i)).symm) =
      pathClass α * pathClass (((R.tail i).trans
        (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i))).trans (R.tail i).symm) *
        (pathClass α)⁻¹ := by
    apply toPathClass_injective base
    simp only [toPathClass_mul, toPathClass_inv]
    change Path.Homotopic.Quotient.mk _ =
      (Path.Homotopic.Quotient.mk α ▷
        Path.Homotopic.Quotient.mk (((R.tail i).trans
          (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i))).trans (R.tail i).symm)) ▷
        (Path.Homotopic.Quotient.mk α).symm
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]
  change pathClass (((α.trans (R.tail i)).trans
      (exteriorMeridian (D.collar i) (R.point i) (R.point_mem i))).trans
        (α.trans (R.tail i)).symm) = _
  rw [hconj, hα, hmid]
  group

/-- The phase-aligned meridian foot in the cap exterior of `D`. -/
abbrev meridianFoot (i : Fin 4) : ↥(⋃ j, (D.cap j).closedDisk)ᶜ :=
  D.exteriorHomeomorph ((D.collar i).chart.symm (realRadiusCapPoint (D.meridianReading.point i)))

/-- The unconjugated, phase-aligned basing tail from `D.exteriorHomeomorph base` to
`D.meridianFoot i`. -/
def meridianTail (i : Fin 4) : Path (D.exteriorHomeomorph base) (D.meridianFoot i) :=
  ((D.unconjugatedTail i).map D.exteriorHomeomorph.continuous).trans
    (D.annulusPhasePath i (D.meridianReading.point i) (D.meridianReading.point_mem i)).symm

/-- The positive product-framed meridian loop at `D.meridianFoot i`. -/
def meridianLoop (i : Fin 4) : Path (D.meridianFoot i) (D.meridianFoot i) :=
  D.capExteriorMeridian i (realRadiusCapPoint (D.meridianReading.point i))
    (realRadiusCapPoint_mem_annulus (D.meridianReading.point_mem i))

/-- The normal coordinate radius in `E2` of `D.meridianLoop i`. -/
def meridianRadius (i : Fin 4) : ℝ :=
  rescaleRadius ‖((D.meridianReading.point i).2 : ℂ)‖

omit [T2Space W] [PathConnectedSpace W] [IsManifold (𝓡 4) ∞ W] in
/-- Each exterior meridian runs at radius strictly greater than `1`. -/
theorem meridianRadius_gt_one (i : Fin 4) : 1 < D.meridianRadius i :=
  one_lt_rescaleRadius (D.meridianReading.point_mem i)
    (mem_ball_zero_iff.mp (D.meridianReading.point i).2.property)

/-- Pointwise agreement of `D.meridianLoop i` with the product-framed circle of `(D.cap i).ι`. -/
theorem meridianLoop_normal_circle (i : Fin 4) (t : I) :
    (D.meridianLoop i t).val = (D.cap i).ι ((D.meridianReading.point i).1,
      WithLp.toLp 2 ![D.meridianRadius i * (Circle.expLoop t : ℂ).re,
        D.meridianRadius i * (Circle.expLoop t : ℂ).im]) := by
  change includeCap D.collar i (meridian (realRadiusCapPoint (D.meridianReading.point i)) t) =
    includeCap D.collar i (letI := capChartedSpace; capRescaleDiffeomorph
      ((D.meridianReading.point i).1,
        WithLp.toLp 2 ![D.meridianRadius i * (Circle.expLoop t : ℂ).re,
          D.meridianRadius i * (Circle.expLoop t : ℂ).im]))
  congr 1
  rw [capRescaleDiffeomorph_apply]
  refine Prod.ext rfl (Subtype.ext ?_)
  exact (radialDiskRescale_circle (D.meridianReading.point_mem i)
    (mem_ball_zero_iff.mp (D.meridianReading.point i).2.property) t).symm

/-- Free-group isomorphism on the cap exterior transported from a `FreeGroupBasis` on `W`. -/
def meridianFreeBasis (B : FreeGroupBasis (Fin 4) (Loops W base)) :
    PathGroup ↥(⋃ j, (D.cap j).closedDisk)ᶜ (D.exteriorHomeomorph base) ≃* FreeGroup (Fin 4) :=
  (pathGroupHomeomorphEquiv D.exteriorHomeomorph base).symm.trans B.repr

/-- Each transported, phase-aligned cap meridian maps to the corresponding generator
of `FreeGroup (Fin 4)` when `B i = circuit i`. -/
theorem meridianFreeBasis_apply (B : FreeGroupBasis (Fin 4) (Loops W base))
    (hB : ∀ i, B i = circuit i) (i : Fin 4) :
    D.meridianFreeBasis B
      (pathClass (((D.meridianTail i).trans (D.meridianLoop i)).trans (D.meridianTail i).symm)) =
      FreeGroup.of i := by
  let q := D.meridianReading.point i
  let hq := D.meridianReading.point_mem i
  have hmap : (((D.unconjugatedTail i).trans (exteriorMeridian (D.collar i) q hq)).trans
      (D.unconjugatedTail i).symm).map D.exteriorHomeomorph.continuous =
      (((D.unconjugatedTail i).map D.exteriorHomeomorph.continuous).trans
        (D.capExteriorMeridian i q hq)).trans
        ((D.unconjugatedTail i).map D.exteriorHomeomorph.continuous).symm := by
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
    congr 2
    apply Path.ext
    funext t
    apply Subtype.ext
    exact congrArg (fun γ ↦ (γ t).val) (map_exteriorMeridian D.collar i q hq)
  have hphase : pathClass (((D.meridianTail i).trans (D.meridianLoop i)).trans
      (D.meridianTail i).symm) =
      pathClass ((((D.unconjugatedTail i).map D.exteriorHomeomorph.continuous).trans
        (D.capExteriorMeridian i q hq)).trans
          ((D.unconjugatedTail i).map D.exteriorHomeomorph.continuous).symm) := by
    have hsq := Path.Homotopic.Quotient.eq.mpr (D.annulusPhasePath_homotopic i q hq)
    simp only [Path.Homotopic.Quotient.mk_trans] at hsq
    apply toPathClass_injective (D.exteriorHomeomorph base)
    change Path.Homotopic.Quotient.mk
        (((D.meridianTail i).trans (D.meridianLoop i)).trans (D.meridianTail i).symm) =
      Path.Homotopic.Quotient.mk _
    dsimp only [meridianTail, meridianLoop]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm, rev_rev, Path.Homotopic.Quotient.trans_assoc]
    have hmid : (Path.Homotopic.Quotient.mk (D.annulusPhasePath i q hq)).symm ▷
        Path.Homotopic.Quotient.mk
          (D.capExteriorMeridian i (realRadiusCapPoint q) (realRadiusCapPoint_mem_annulus hq)) ▷
        Path.Homotopic.Quotient.mk (D.annulusPhasePath i q hq) =
        Path.Homotopic.Quotient.mk (D.capExteriorMeridian i q hq) := by
      rw [← hsq, left_cancelled]
    rw [← Path.Homotopic.Quotient.trans_assoc
        ((Path.Homotopic.Quotient.mk (D.annulusPhasePath i q hq)).symm),
      ← Path.Homotopic.Quotient.trans_assoc
        ((Path.Homotopic.Quotient.mk (D.annulusPhasePath i q hq)).symm ▷ _),
      Path.Homotopic.Quotient.trans_assoc
        ((Path.Homotopic.Quotient.mk (D.annulusPhasePath i q hq)).symm),
      hmid]
  rw [hphase, ← hmap, ← pathGroupHomeomorphEquiv_pathClass D.exteriorHomeomorph,
    D.pathClass_unconjugatedTail i]
  change B.repr ((pathGroupHomeomorphEquiv D.exteriorHomeomorph base).symm
    (pathGroupHomeomorphEquiv D.exteriorHomeomorph base (circuit i))) = FreeGroup.of i
  rw [MulEquiv.symm_apply_apply, ← hB i]
  exact B.repr_apply_coe i

end PolygonCapClosureData

end ExoticS4.KnotBar.PolygonCap


namespace ExoticS4.KnotBar.PolygonCap

/-- A `FreeGroupBasis` of a group generates the whole group normally. -/
theorem normalClosure_freeGroupBasis {G : Type*} [Group G] {ι : Type*}
    (B : FreeGroupBasis ι G) : Subgroup.normalClosure (Set.range (fun i ↦ B i)) = ⊤ := by
  refine top_unique fun g _ ↦ ?_
  have hmem : B.repr g ∈ Subgroup.closure (Set.range (FreeGroup.of : ι → FreeGroup ι)) := by
    induction B.repr g using FreeGroup.induction_on with
    | one => exact Subgroup.one_mem _
    | of i => exact Subgroup.subset_closure (Set.mem_range_self i)
    | inv_of i => exact Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_range_self i))
    | mul x y hx hy => exact Subgroup.mul_mem _ hx hy
  have hsub : Subgroup.closure (Set.range (fun i ↦ B i)) ≤
      Subgroup.normalClosure (Set.range (fun i ↦ B i)) :=
    (Subgroup.closure_le _).mpr Subgroup.subset_normalClosure
  apply hsub
  have himg := Subgroup.mem_map_of_mem B.repr.symm.toMonoidHom hmem
  rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom] at himg
  have hrange : (B.repr.symm : FreeGroup ι → G) '' Set.range FreeGroup.of =
      Set.range (fun i ↦ B i) := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by rw [← B.repr_apply_coe i, MulEquiv.symm_apply_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨FreeGroup.of i, ⟨i, rfl⟩, by rw [← B.repr_apply_coe i, MulEquiv.symm_apply_apply]⟩
  rw [hrange] at himg
  simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using himg

end ExoticS4.KnotBar.PolygonCap

namespace ExoticS4

open KnotBar KnotBar.PolygonCap

/-- Identity marked equivalence of `BarGroups`. -/
@[expose] def barGroupsMarkedEquivId' (A : BarGroups) : BarGroups.MarkedEquiv A A where
  group _ := MulEquiv.refl _
  piece _ _ := MulEquiv.refl _
  incl_eq _ _ _ := rfl
  selfA_eq _ := rfl
  selfB_eq _ := rfl
  external_eq _ := rfl
  longitude_eq _ := rfl
  meridian_eq _ := rfl

/-- Construct a `KnotBarSphere p₁ p₂` from a smooth four-manifold exterior `W` of Euler
characteristic two, a rank-four free basis of `π₁(W, base)`, four polygon cap collars reading
their meridians onto that free basis, an orientation and separating cut `cutY`, and three placed
handle bars marked by `satelliteBarGroups p₁ p₂`. Discharges `X`, `cap`, `cap_disjoint`, `bars`,
`companion₁`, `companion₂`, `exterior_free`, `simplyConnected`, and `euler` unconditionally. -/
@[expose] def KnotBarSphere.ofPolygonCapClosure {p₁ p₂ : ℕ} (hp₁ : Odd p₁) (hp₂ : Odd p₂)
    {W : Type} [TopologicalSpace W] [T2Space W] [PathConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    {base : W} (freeBasis : FreeGroupBasis (Fin 4) (Loops W base))
    (hasEuler : HasEulerCharacteristic ℚ W 2)
    (caps : PolygonCapClosureData W base (fun i ↦ freeBasis i))
    (o : caps.closedManifold.Orientation)
    (cutY : Cut caps.closedManifold)
    (capPos : ∀ j p, 0 < cutY.f ((caps.cap j).ι p))
    (placedBar : ∀ i, PlacedHandleBar cutY (Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) i) :
    KnotBarSphere p₁ p₂ where
  X := caps.closedManifold
  o := o
  cutY := cutY
  cap := caps.cap
  cap_pos := capPos
  cap_disjoint := caps.cap_disjoint
  bars := Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂
  placedBar := placedBar
  companion₁ := Satellite.satelliteBarGroups_companion₁ p₁ p₂ hp₁ hp₂
  companion₂ := Satellite.satelliteBarGroups_companion₂ p₁ p₂ hp₁ hp₂
  exterior_free := caps.exterior_free freeBasis.repr
  simplyConnected := caps.simplyConnected (normalClosure_freeGroupBasis freeBasis)
  euler := caps.euler hasEuler

/-- Construct `SphereGroupMarking` for `KnotBarSphere.ofPolygonCapClosure`, discharging all twelve
exterior-meridian, free-basis, and bar-group marking fields unconditionally. -/
@[expose] def SphereGroupMarking.ofPolygonCapClosure {p₁ p₂ : ℕ} (hp₁ : Odd p₁) (hp₂ : Odd p₂)
    {W : Type} [TopologicalSpace W] [T2Space W] [PathConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    {base : W} (freeBasis : FreeGroupBasis (Fin 4) (Loops W base))
    (hasEuler : HasEulerCharacteristic ℚ W 2)
    (caps : PolygonCapClosureData W base (fun i ↦ freeBasis i))
    (o : caps.closedManifold.Orientation)
    (cutY : Cut caps.closedManifold)
    (capPos : ∀ j p, 0 < cutY.f ((caps.cap j).ι p))
    (placedBar : ∀ i, PlacedHandleBar cutY (Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) i) :
    SphereGroupMarking
      (KnotBarSphere.ofPolygonCapClosure hp₁ hp₂ freeBasis hasEuler
        caps o cutY capPos placedBar) where
  odd₁ := hp₁
  odd₂ := hp₂
  bars := barGroupsMarkedEquivId' _
  base := caps.exteriorHomeomorph base
  foot := caps.meridianFoot
  tail := caps.meridianTail
  loop := caps.meridianLoop
  torusPoint := fun i ↦ (caps.meridianReading.point i).1
  radius := caps.meridianRadius
  outside := caps.meridianRadius_gt_one
  normal_circle := caps.meridianLoop_normal_circle
  basis := caps.meridianFreeBasis freeBasis
  basis_eq := caps.meridianFreeBasis_apply freeBasis (fun _ ↦ rfl)

end ExoticS4
