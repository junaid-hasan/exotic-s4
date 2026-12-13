module

public import ExoticS4.Lib.Movie.Completeness.Transversality.SpatialJets
public import ExoticS4.Lib.Movie.FlagProjectionRank

/-! # Critical height on a separate sheet at a double point (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SpatialJets

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)
local notation "Dual" => (V →L[ℝ] ℝ)
local notation "c" => chartAt V (M := M)

open MixedFlagSites

local notation "Pair" => (Fin 2 → Jet)
local notation "W" => ((Fin 1 → Q) × Dual)

/-! ## The five incidence and critical point equations at MM14 and MM15 -/

section

/-- A linear form taking value one on the prescribed direction. -/
theorem unit_form {v : V} (hv : v ≠ 0) : ∃ L : Dual, L v = 1 := by
  obtain ⟨L, -, h⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  exact ⟨‖v‖⁻¹ • L, by simp [h, norm_ne_zero_iff.mpr hv]⟩

/-- The mixed incidence and height gradient equations (F l.587–601). -/
def passage (z : Pair) : W :=
  (fun _ => (z 1).1 - (z 0).1, ht.comp (z 0).2.1)

theorem smooth_passage : ContDiff ℝ ∞ passage := by
  unfold passage
  fun_prop

theorem passage_linear (z u : Pair) (t : ℝ) :
    passage (z + t • u) = passage z + t • passage u := by
  refine Prod.ext (funext fun _ => ?_) (ContinuousLinearMap.ext fun x => ?_)
  · change (z 1).1 + t • (u 1).1 - ((z 0).1 + t • (u 0).1) =
      (z 1).1 - (z 0).1 + t • ((u 1).1 - (u 0).1)
    rw [smul_sub]
    abel
  · change ht (((z 0).2.1 + t • (u 0).2.1) x) = ht ((z 0).2.1 x) + t • ht ((u 0).2.1 x)
    rw [add_apply, smul_apply, map_add, map_smul]

theorem prescribe_passage (y : W) :
    ∃ u : Pair, (∀ i, Symmetric (u i)) ∧ passage u = y := by
  let D : V →L[ℝ] Q := (0 : Dual).prod ((0 : Dual).prod y.2)
  refine ⟨![(0, D, 0), (y.1 0, 0, 0)], ?_, Prod.ext ?_ rfl⟩
  · intro i
    fin_cases i <;> intro v w <;> rfl
  · funext i
    rw [Subsingleton.elim i 0]
    exact sub_zero _

theorem full_passage : FullRows (univ : Set ℝ) (fun _ => passage) := by
  intro _ _ z hz y
  obtain ⟨u, hu, he⟩ := prescribe_passage y
  refine ⟨u, hu, fun t => ?_⟩
  change passage z = 0 at hz
  change passage (z + t • u) = t • y
  rw [passage_linear, hz, he, zero_add]

/-- These jet equations agree with the actual five equations in the chosen
charts throughout their domain (F l.599–601). -/
theorem passage_eq (B : FlagFamily M) (j : Fin 2 → M) (q : ℝ × (Fin 2 → V))
    (h : q.2 0 ∈ (c (j 0)).target) :
    passage (sample B j q) = B.morseSheetEquation j q := by
  refine Prod.ext (funext fun i => ?_) (grad B _ _ h).symm
  rw [Subsingleton.elim i 0]
  rfl

end

/-! ## A height-critical sheet at a double point is immersed -/

section

/-- Projection to planar coordinates at a critical sheet (F l.587–601). -/
def plane : Q →L[ℝ] V :=
  (fst ℝ ℝ V).prod ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ V))

/-- The mixed equations with a kernel direction on the critical sheet (F l.587–601). -/
def branchRows (v : V) (z : Pair) : W × V :=
  (passage z, plane ((z 0).2.1 v))

theorem smooth_branchRows : ContDiff ℝ ∞ (uncurry branchRows) :=
  (smooth_passage.comp contDiff_snd).prodMk
    (plane.contDiff.comp (((contDiff_apply ℝ _ (0 : Fin 2)).comp
      contDiff_snd).snd.fst.clm_apply contDiff_fst))

theorem full_branchRows : FullRows {v | v ≠ 0} branchRows := by
  rintro v hv z hz ⟨⟨p, g⟩, q⟩
  obtain ⟨L, hL⟩ := unit_form hv
  let D : V →L[ℝ] Q := (L.smulRight q.1).prod ((L.smulRight q.2).prod g)
  let u : Pair := ![(0, D, 0), (p 0, 0, 0)]
  have h₁ : passage z = 0 := congrArg Prod.fst hz
  have h₂ : plane ((z 0).2.1 v) = 0 := congrArg Prod.snd hz
  have he : passage u = (p, g) := by
    refine Prod.ext (funext fun i => ?_) rfl
    rw [Subsingleton.elim i 0]
    exact sub_zero _
  have hd : plane (D v) = q := by simp [D, plane, hL]
  refine ⟨u, fun i => ?_, fun t => Prod.ext ?_ ?_⟩
  · fin_cases i <;> intro v w <;> rfl
  · change passage (z + t • u) = t • (p, g)
    rw [passage_linear, h₁, he, zero_add]
  · change plane (((z 0).2.1 + t • D) v) = t • q
    rw [add_apply, smul_apply, map_add, map_smul, hd, h₂, zero_add]

theorem scale_branchRows (u : V) (hu : u ∈ {v | v ≠ 0}) (z : Pair) (h : branchRows u z = 0) :
    ∃ w : V, w ≠ 0 ∧ ∀ t : ℝ, branchRows (u + t • w) z = 0 := by
  have h₂ : plane ((z 0).2.1 u) = 0 := congrArg Prod.snd h
  have h₁ : passage z = 0 := congrArg Prod.fst h
  refine ⟨u, hu, fun t => Prod.ext h₁ ?_⟩
  change plane ((z 0).2.1 (u + t • u)) = 0
  rw [map_add, map_smul, map_add, map_smul, h₂, smul_zero, zero_add]

end

/-! ## Coordinate independence of the mixed passage rank -/

section

open ProjectionRank

theorem grad_change (B : FlagFamily M) (s : ℝ) {j l : M} {w : V}
    (hj : w ∈ (c j).target) (hl : (c j).symm w ∈ (c l).source) :
    fderiv ℝ (B.heightInChart j s) w =
      (fderiv ℝ (B.heightInChart l s) (c l ((c j).symm w))).comp
        (fderiv ℝ (c l ∘ (c j).symm) w) := by
  have h := (c j).map_target hj
  have germ := EndpointWhitney.reading_chart_germ (B.height s) h hl
  have sm := EndpointWhitney.smooth_reading_transition h hl
  rw [(c j).right_inv hj] at germ sm
  exact germ.fderiv_eq.trans (fderiv_comp (𝕜 := ℝ) (g := B.heightInChart l s)
    (f := c l ∘ (c j).symm) w
    ((smooth_projection B l s ((c l).map_source hl)).snd.snd.differentiableAt (by simp))
    (sm.differentiableAt (by simp)))

/-- The gradient part of the five equations transforms by the derivative
of the spatial coordinate change (F l.599–601). -/
theorem passage_change (B : FlagFamily M) {j x : Fin 2 → M} {s : ℝ}
    (hj : ∀ i, x i ∈ (c (j i)).source)
    (hz : passage (sample B j (center j x s)) = 0)
    (hr : Surjective (fderiv ℝ (fun q : (ℝ × (Fin 2 → V)) × ℝ =>
      passage (sample B j q.1)) (center j x s, 0))) :
    B.IsRegularMorseSheetPassage s x := by
  let X := (ℝ × (Fin 2 → V)) × ℝ
  let p : X := (center j x s, 0)
  let g (q : X) := coords x (back j q.1)
  let φ := c (x 0) ∘ (c (j 0)).symm
  let R (q : X) (u : W) : W := (u.1, u.2.comp (fderiv ℝ φ (q.1.2 0)))
  have h₀ (i : Fin 2) := mem_chart_source V (x i)
  have he : g p = center x x s := by
    change coords x (back j (coords j (s, x))) = _
    rw [back_coords hj]
    rfl
  have hg : ContDiffAt ℝ ∞ g p :=
    (change_smooth (s := s) hj h₀).comp p (f := Prod.fst) contDiffAt_fst
  have hf : ContDiffAt ℝ ∞ (B.morseSheetEquation x) (g p) := by
    rw [he]
    exact B.contDiffAt_morseSheetEquation s x
  have zero : B.morseSheetEquation x (g p) = 0 := by
    rw [passage_eq _ _ _ ((c (j 0)).map_source (hj 0))] at hz
    rw [he, B.morseSheetEquation_eq_zero_iff _ _ (mem_chart_target _ _)]
    rw [B.morseSheetEquation_eq_zero_iff _ _ ((c (j 0)).map_source (hj 0))] at hz
    simp only [center, (c (x 0)).left_inv (h₀ 0), (c (x 1)).left_inv (h₀ 1),
      (c (j 0)).left_inv (hj 0), (c (j 1)).left_inv (hj 1)] at hz ⊢
    exact hz
  have smooth : ContDiffAt ℝ ∞ (uncurry R) (p, 0) := by
    have d : ContDiffAt ℝ ∞ (fderiv ℝ φ) (c (j 0) (x 0)) :=
      (EndpointWhitney.smooth_reading_transition (hj 0) (h₀ 0)).fderiv_right (by simp)
    have hq : ContDiffAt ℝ ∞ (fun z : X × W => z.1.1.2 0) (p, 0) :=
      ((proj (R := ℝ) (φ := fun _ : Fin 2 => V) 0).contDiff.comp
        contDiff_fst.fst.snd).contDiffAt
    exact contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.clm_comp
      (d.comp (p, 0) (f := fun z : X × W => z.1.1.2 0) hq))
  have heq : (fun q : X => passage (sample B j q.1)) =ᶠ[𝓝 p]
      fun q => R q (B.morseSheetEquation x (g q)) := by
    have hq : ContinuousAt (fun q : X => q.1.2 0) p :=
      (continuous_apply _).continuousAt.comp continuousAt_fst.snd
    have mem := (c (j 0)).map_source (hj 0)
    have hmem : (c (j 0)).symm (p.1.2 0) ∈ (c (x 0)).source := by
      change (c (j 0)).symm (c (j 0) (x 0)) ∈ _
      rw [(c (j 0)).left_inv (hj 0)]
      exact h₀ 0
    have back' := (change_back (s := s) hj h₀).comp_tendsto
      (show ContinuousAt Prod.fst p from continuousAt_fst).tendsto
    filter_upwards [hq.eventually_mem ((c (j 0)).open_target.mem_nhds mem),
      (((c (j 0)).symm.continuousAt mem).comp (f := fun q : X => q.1.2 0) hq).eventually_mem
        ((c (x 0)).open_source.mem_nhds hmem), back'] with q hq₁ hq₂ hq₃
    rw [passage_eq B j _ hq₁]
    refine Prod.ext ?_ (grad_change B q.1.1 hq₁ hq₂)
    let f (y : ℝ × (Fin 2 → M)) (i : Fin 1) :=
      B.projection y.1 (y.2 i.succ) - B.projection y.1 (y.2 0)
    exact congrArg f hq₃.symm
  have h := rank_of_change (hg.differentiableAt (by simp))
    (hf.differentiableAt (by simp)) zero (smooth.differentiableAt (by simp))
    (fun _ => by simp [R]) heq hr
  rw [he] at h
  exact h

end

/-! ## Fixed-time double rank at a height-critical immersion -/

section

theorem eq_of_plane_height {p q : Q} (hp : plane p = plane q) (hh : ht p = ht q) : p = q :=
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  Prod.ext h₁ (Prod.ext h₂ hh)

theorem critical_iff (B : FlagFamily M) (s : ℝ) (p : M) :
    B.IsHeightCritical s p ↔ ht.comp (B.projectedTangent s p) = 0 := by
  change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (B.height s) p = 0 ↔ _
  unfold FlagFamily.projectedTangent
  rw [← mvfderiv_eq_zero_iff, ← fderiv_comp_chartAt_symm, ← fderiv_comp_chartAt_symm]
  exact iff_of_eq (congrArg (· = 0) (grad B p s (mem_chart_target _ _)))

/-- An immersed critical sheet spans the horizontal plane. A second
sheet with noncritical height supplies the missing direction (F l.599–601). -/
theorem regular_pair {D T : V →L[ℝ] Q} (hi : Injective D)
    (hz : ht.comp D = 0) (hne : ht.comp T ≠ 0) (y : Q) :
    ∃ v w, T w - D v = y := by
  have hd (v : V) : ht (D v) = 0 := DFunLike.congr_fun hz v
  have inj : Injective (plane.comp D) := fun v w h =>
    hi (eq_of_plane_height h ((hd v).trans (hd w).symm))
  have surj : Surjective (plane.comp D) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (plane.comp D).toLinearMap) rfl).mp inj
  obtain ⟨u, hu⟩ : ∃ u, ht (T u) ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  let w := (ht y / ht (T u)) • u
  have hw : ht (T w) = ht y := by
    unfold w
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]
  obtain ⟨v, hv⟩ := surj (plane (T w - y))
  have h : D v = T w - y := eq_of_plane_height hv
    (by rw [hd, map_sub, hw, sub_self])
  exact ⟨v, w, by rw [h, sub_sub_cancel]⟩

theorem fixed {B : FlagFamily M} {s : ℝ} {x : Fin 2 → M}
    (hc : B.IsHeightCritical s (x 0)) (hn : ¬B.IsHeightCritical s (x 1))
    (hi : ¬B.IsBranch s (x 0)) : B.IsRegularMultipleAtTime s x := by
  rw [critical_iff] at hc hn
  intro y
  obtain ⟨v, w, h⟩ := regular_pair (FlagFamily.projectedTangent_injective hi) hc hn (y 0)
  refine ⟨![v, w], funext fun i => ?_⟩
  rw [Subsingleton.elim i 0]
  exact (B.fixedD_apply s x ![v, w] 0).trans h

end

/-! ## Transverse passages at height-critical double points -/

section

open FlagFamily

variable {B : FlagFamily M} {s : ℝ} {x : Fin 2 → M}

theorem passage_zero {j : Fin 2 → M} (mem : ∀ i, x i ∈ (c (j i)).source)
    (inc : B.projection s (x 1) = B.projection s (x 0)) (hc : B.IsHeightCritical s (x 0)) :
    passage (sample B j (center j x s)) = 0 := by
  refine Prod.ext (funext fun _ => sub_eq_zero.mpr ?_) (critical (mem 0) hc)
  change B.projection s ((c (j 1)).symm (c (j 1) (x 1))) =
    B.projection s ((c (j 0)).symm (c (j 0) (x 0)))
  rw [(c (j 1)).left_inv (mem 1), (c (j 0)).left_inv (mem 0), inc]

variable (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
  (hb : ContDiff ℝ ∞ b) (hd : 5 ≤ d)

include hb hd

theorem ae_passage :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e b a 1 fun B q =>
      B.IsHeightCritical q.val.1 (q.val.2 0) → B.IsRegularMorseSheetPassage q.val.1 q.val.2 := by
  have sm : ContDiff ℝ ∞ (uncurry (fun _ : ℝ => passage)) := smooth_passage.comp contDiff_snd
  filter_upwards [ae_rank_atlas F e hb (k := 1) hd _ _ sm full_passage.lift] with a h
  intro hu B q core act hc
  obtain ⟨j, mem, rank⟩ := h hu _ _ q.property.1 core act
  have zero := passage_zero mem (q.property.2 1 0) hc
  exact passage_change B mem zero (rank 0 trivial zero)

theorem ae_critical_immersed :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e b a 1 fun B q =>
      B.IsHeightCritical q.val.1 (q.val.2 0) → ¬B.IsBranch q.val.1 (q.val.2 0) := by
  have dim : 1 + (1+1)*2 + Module.finrank ℝ V ≤ Module.finrank ℝ (W × V) := by
    simp [dual_finrank_eq, Module.finrank_pi_fintype, Module.finrank_prod,
      FlagProjectionSpace, FlagSourcePlane]
  filter_upwards [ae_avoid F e hb (k := 1) hd _ _ smooth_branchRows full_branchRows
    scale_branchRows dim] with a h
  intro hu B q core act hc
  obtain ⟨j, mem, avoid⟩ := h hu _ _ q.property.1 core act
  apply not_not.mpr
  apply injective_mvfderiv_iff.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hne
  let p := q.val.2 0
  have hi := (CriticalBranchJet.transition_bijective (mem_chart_source V p) (mem 0)).1
  have hz := (first_change B q.val.1 (mem 0) v).symm.trans hv
  apply avoid _ (show _ ≠ 0 from fun he => hne (hi (he.trans (map_zero _).symm)))
  exact Prod.ext (passage_zero mem (q.property.2 1 0) hc)
    ((congrArg plane hz).trans (map_zero _))

theorem ae_other_regular :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e b a 1 fun B q =>
      B.IsHeightCritical q.val.1 (q.val.2 0) →
        ¬B.IsBranch q.val.1 (q.val.2 1) ∧ ¬B.IsHeightCritical q.val.1 (q.val.2 1) := by
  let f : Fin 1 ⊕ Fin 1 ↪ Fin 2 := ((Equiv.sumComm _ _).trans finSumFinEquiv).toEmbedding
  let g : Fin 0 ⊕ Fin 2 ↪ Fin 2 := finSumFinEquiv.toEmbedding
  have hm {r t : ℕ} (mark : Fin r ⊕ Fin t ↪ Fin 2) :=
    ae_mixedSiteBound F e hb (k := 1) (d := d) (by omega)
      (incidenceRows 1) incidenceRows_onto mark
  filter_upwards [hm f, hm g] with a h₁ h₂
  intro hu B q core act hc
  constructor
  · intro h
    have bound := h₁ _ _ q.property.1 core act (fun i => by fin_cases i; exact h)
      (fun i => by fin_cases i; exact hc) (incidenceRows_zero q)
    simp [Module.finrank_prod, Module.finrank_pi_fintype, FlagProjectionSpace] at bound
  · intro h
    have bound := h₂ _ _ q.property.1 core act (fun i => Fin.elim0 i)
      (fun i => by fin_cases i <;> assumption) (incidenceRows_zero q)
    simp [Module.finrank_prod, Module.finrank_pi_fintype, FlagProjectionSpace] at bound

end

/-! ## Excluding null tangents at a Morse point on a double curve -/

section

/-- The rank-one symmetric bilinear map with the indicated value along
a direction on which the linear form takes value one (F l.599–601). -/
def square (L : Dual) (a : Q) : V →L[ℝ] V →L[ℝ] Q :=
  L.smulRight (L.smulRight a)

theorem square_symm (L : Dual) (a : Q) (v w : V) : square L a v w = square L a w v := by
  simp [square, smul_smul, mul_comm]

theorem square_apply {L : Dual} {v : V} (hv : L v = 1) (a : Q) : square L a v v = a := by
  simp [square, hv]

/-- The mixed equations with a null tangent of the double height (F l.587–601). -/
def nullRows (u : V × V) (z : Pair) : W × Q × ℝ :=
  (passage z, (z 1).2.1 u.2 - (z 0).2.1 u.1, ht ((z 0).2.2 u.1 u.1))

theorem smooth_nullRows : ContDiff ℝ ∞ (uncurry nullRows) := by
  unfold uncurry nullRows
  have hp := smooth_passage
  fun_prop

theorem full_nullRows : FullRows {u : V × V | u.1 ≠ 0 ∧ u.2 ≠ 0} nullRows := by
  rintro ⟨v, w⟩ ⟨hv, hw⟩ z hz ⟨⟨p, g⟩, q, r⟩
  obtain ⟨L, hL⟩ := unit_form hv
  obtain ⟨N, hN⟩ := unit_form hw
  let a : Q := (0, 0, r)
  let D : V →L[ℝ] Q := (0 : Dual).prod ((0 : Dual).prod g)
  let T := N.smulRight (q + D v)
  let u : Pair := ![(0, D, square L a), (p 0, T, 0)]
  have h₁ : passage z = 0 := congrArg Prod.fst hz
  have h₂ : (z 1).2.1 w - (z 0).2.1 v = 0 := congrArg (fun x => x.2.1) hz
  have h₃ : ht ((z 0).2.2 v v) = 0 := congrArg (fun x => x.2.2) hz
  have he : passage u = (p, g) := by
    refine Prod.ext (funext fun i => ?_) rfl
    rw [Subsingleton.elim i 0]
    exact sub_zero _
  refine ⟨u, fun i => ?_, fun t => Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · fin_cases i
    · exact square_symm L a
    · intro v w; rfl
  · change passage (z + t • u) = t • (p, g)
    rw [passage_linear, h₁, he, zero_add]
  · change ((z 1).2.1 + t • T) w - ((z 0).2.1 + t • D) v = t • q
    have hT : T w = q + D v := by simp [T, hN]
    rw [add_apply, smul_apply, add_apply, smul_apply, hT, smul_add, sub_eq_zero.mp h₂]
    abel
  · change ht (((z 0).2.2 + t • square L a) v v) = t • r
    rw [add_apply, smul_apply, add_apply, smul_apply, square_apply hL, map_add,
      map_smul, h₃, zero_add]
    rfl

theorem scale_nullRows (u : V × V) (hu : u ∈ {u : V × V | u.1 ≠ 0 ∧ u.2 ≠ 0})
    (z : Pair) (h : nullRows u z = 0) :
    ∃ w : V × V, w ≠ 0 ∧ ∀ t : ℝ, nullRows (u + t • w) z = 0 := by
  have h₁ : passage z = 0 := congrArg Prod.fst h
  have h₂ : (z 1).2.1 u.2 = (z 0).2.1 u.1 := sub_eq_zero.mp (congrArg (fun x => x.2.1) h)
  have h₃ : ht ((z 0).2.2 u.1 u.1) = 0 := congrArg (fun x => x.2.2) h
  refine ⟨u, fun he => hu.1 (congrArg Prod.fst he), fun t => ?_⟩
  rw [← one_smul ℝ u, smul_smul, mul_one, ← add_smul]
  refine Prod.ext h₁ (Prod.ext ?_ ?_)
  · change (z 1).2.1 ((1+t) • u.2) - (z 0).2.1 ((1+t) • u.1) = 0
    rw [map_smul, map_smul, h₂, sub_self]
  · change ht ((z 0).2.2 ((1+t) • u.1) ((1+t) • u.1)) = 0
    rw [map_smul, map_smul, map_smul, smul_apply, map_smul, h₃, smul_zero, smul_zero]

end

/-! ## All Morse–sheet tests on the common active region -/

section

open FlagFamily

theorem no_null_tangent {B : FlagFamily M} {s : ℝ} {x j : Fin 2 → M}
    (mem : ∀ i, x i ∈ (c (j i)).source)
    (inc : B.projection s (x 1) = B.projection s (x 0))
    (hc : B.IsHeightCritical s (x 0)) (hi : ∀ i, ¬B.IsBranch s (x i))
    (avoid : ∀ u ∈ {u : V × V | u.1 ≠ 0 ∧ u.2 ≠ 0},
      nullRows u (sample B j (center j x s)) ≠ 0)
    (v : Fin 2 → V) (ne : v ≠ 0) (ker : B.fixedD s x v = 0) :
    flagHessian (B.heightInChart (x 0) s) (c (x 0) (x 0)) (v 0) ≠ 0 := by
  let z := sample B j (center j x s)
  let w (i) := fderiv ℝ (c (j i) ∘ (c (x i)).symm) (c (x i) (x i)) (v i)
  let a := B.projectedTangent s (x 0) (v 0)
  have ha : a ≠ 0 := (nonzero_common_tangent hi ker ne).1
  have eq (i) : (z i).2.1 (w i) = a :=
    (first_change B s (mem i) _).symm.trans (fixedD_ker ker i)
  have hw (i) : w i ≠ 0 := fun h => ha ((eq i).symm.trans (by rw [h, map_zero]))
  intro h
  apply avoid (w 0, w 1) ⟨hw 0, hw 1⟩
  refine Prod.ext (passage_zero mem inc hc)
    (Prod.ext (sub_eq_zero.mpr ((eq 1).trans (eq 0).symm)) ?_)
  unfold flagHessian at h
  rw [iteratedFDeriv_two_apply] at h
  exact (second_change (mem 0) (critical (mem 0) hc) (v 0) (v 0)).symm.trans h

/-- At every active mixed height critical point, the actual equations have
rank five, the two projected sheets meet transversely and the restricted
height is Morse, also for a saddle (F l.599–601, MM14/15). -/
theorem ae_morse_sheet (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : 5 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e b a 1 fun B q =>
      B.IsHeightCritical q.val.1 (q.val.2 0) →
        B.MorseSheetRegular q.val.1 q.val.2 ∧
        (∀ i, ¬B.IsBranch q.val.1 (q.val.2 i)) ∧
        ¬B.IsHeightCritical q.val.1 (q.val.2 1) := by
  have dim : 1 + (1+1)*2 + Module.finrank ℝ (V × V) ≤ Module.finrank ℝ (W × Q × ℝ) := by
    simp [dual_finrank_eq, Module.finrank_pi_fintype, Module.finrank_prod,
      FlagProjectionSpace, FlagSourcePlane]
  filter_upwards [ae_avoid F e hb (k := 1) hd _ _ smooth_nullRows full_nullRows
    scale_nullRows dim, ae_passage F e hb hd, ae_critical_immersed F e hb hd,
    ae_other_regular F e hb hd] with a hn hp hi ho
  intro hu B q core act hc
  obtain ⟨j, mem, avoid⟩ := hn hu _ _ q.property.1 core act
  obtain ⟨h₁, h₂⟩ := ho hu q core act hc
  have hi₀ := hi hu q core act hc
  have all : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i) := by
    intro i
    fin_cases i
    · exact hi₀
    · exact h₁
  exact ⟨⟨hp hu q core act hc, fixed hc h₂ hi₀,
    no_null_tangent mem (q.property.2 1 0) hc all avoid⟩, all, h₂⟩

end

end ExoticS4.Movie.SpatialJets
