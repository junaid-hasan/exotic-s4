module

public import ExoticS4.Lib.Movie.Completeness.Transversality.CriticalPassage

/-! # Conormal equations for double confluences (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.Confluence

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}

/-! ## Common conormals of two immersed projection sheets -/

section

open SpatialJets CriticalProjection

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)
local notation "Pair" => (Fin 2 → Jet)
local notation "Rows" => (Q × Dual × Dual)
local notation "Cov" => (Q →L[ℝ] ℝ)

/-- Normalize a nonvertical conormal in a planar coordinate (F l.587–601). -/
def normal (b : Bool) (r : V) : Cov := transverse b r.1 - r.2 • ht

theorem normal_apply (b : Bool) (r : V) (p : Q) :
    normal b r p = other b p - r.1 * pivot b p - r.2 * ht p := rfl

theorem normal_unit (b : Bool) (r : V) : ∃ p, normal b r p = 1 := by
  cases b
  · exact ⟨(0, 1, 0), by simp [normal_apply, pivot, other, flagCoordinate, ht]⟩
  · exact ⟨(1, 0, 0), by simp [normal_apply, pivot, other, flagCoordinate, ht]⟩

theorem normalize {n : Cov} (hn : n ≠ 0) {D : DMap}
    (hD : n.comp D = 0) (hh : ht.comp D ≠ 0) :
    ∃ (b : Bool) (r : V) (t : ℝ), normal b r = t • n := by
  let x := n (1, 0, 0)
  let y := n (0, 1, 0)
  let z := n (0, 0, 1)
  have split (p : Q) : n p = p.1 * x + p.2.1 * y + p.2.2 * z := by
    have eq : p.1 • ((1, 0, 0) : Q) + p.2.1 • ((0, 1, 0) : Q) +
        p.2.2 • ((0, 0, 1) : Q) = p := by ext <;> simp
    exact (congrArg n eq).symm.trans (by simp only [map_add, map_smul, smul_eq_mul]; rfl)
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · have hz : z ≠ 0 := fun h => hn (ContinuousLinearMap.ext fun p => by simp [split, hx, hy, h])
      apply (hh _).elim
      refine ContinuousLinearMap.ext fun v => ?_
      have h : n (D v) = 0 := DFunLike.congr_fun hD v
      rw [split, hx, hy, mul_zero, mul_zero, zero_add, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hz
    · refine ⟨false, (-x/y, -z/y), y⁻¹, ContinuousLinearMap.ext fun p => ?_⟩
      rw [normal_apply, smul_apply, smul_eq_mul, split]
      change p.2.1 - (-x/y) * p.1 - (-z/y) * p.2.2 = _
      field_simp
      ring
  · refine ⟨true, (-y/x, -z/x), x⁻¹, ContinuousLinearMap.ext fun p => ?_⟩
    rw [normal_apply, smul_apply, smul_eq_mul, split]
    change p.1 - (-y/x) * p.2.1 - (-z/x) * p.2.2 = _
    field_simp
    ring

theorem prescribe (b : Bool) (r : V) (n l h : Dual) :
    ∃ D : DMap, (normal b r).comp D = n ∧ (pivot b).comp D = l ∧ ht.comp D = h := by
  obtain ⟨D, hp, he⟩ := lift_slope b r.1 l (n + r.2 • h, h)
  have hh : ht.comp D = h := congrArg Prod.snd he
  have hn : (transverse b r.1).comp D = n + r.2 • h := congrArg Prod.fst he
  refine ⟨D, ?_, hp, hh⟩
  rw [normal, sub_comp, smul_comp, hh, hn, add_sub_cancel_right]

/-- Coincidence of the projections and a common conormal to both sheets (F l.587–601). -/
def rows (b : Bool) (r : V) (z : Pair) : Rows :=
  ((z 1).1 - (z 0).1, (normal b r).comp (z 0).2.1, (normal b r).comp (z 1).2.1)

theorem rows_linear (b : Bool) (r : V) (z u : Pair) (t : ℝ) :
    rows b r (z + t • u) = rows b r z + t • rows b r u := by
  simp only [rows, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, comp_add, comp_smul, Prod.mk_add_mk, Prod.smul_mk, smul_sub]
  exact Prod.ext (by abel_nf) rfl

end

/-! ## A branch cannot have a common conormal with a separate sheet -/

section

open SpatialJets CriticalProjection

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)
local notation "Bilin" => (V →L[ℝ] V →L[ℝ] Q)
local notation "Pair" => (Fin 2 → Jet)
local notation "Rows" => (Q × Dual × Dual)

/-- The common conormal equations with a kernel direction on the first sheet (F l.587–601). -/
def branch (b : Bool) (x : V × V) (z : Pair) : Rows × V :=
  (rows b x.1 z, pivot b ((z 0).2.1 x.2), ht ((z 0).2.1 x.2))

theorem smooth_rows (b : Bool) : ContDiff ℝ ∞ (uncurry (rows b)) := by
  unfold uncurry rows normal transverse
  fun_prop

theorem smooth_branch (b : Bool) : ContDiff ℝ ∞ (uncurry (branch b)) := by
  refine ((smooth_rows b).comp (contDiff_fst.fst.prodMk contDiff_snd)).prodMk ?_
  fun_prop

theorem rows_target {b : Bool} {r : V} {D T : DMap} {H K : Bilin}
    {n m : Dual} {p : Q} (h : (normal b r).comp D = n) (g : (normal b r).comp T = m) :
    rows b r ![(0, D, H), (p, T, K)] = (p, n, m) :=
  Prod.ext (sub_zero p) (Prod.ext h g)

theorem full_branch (b : Bool) : FullRows {x : V × V | x.2 ≠ 0} (branch b) := by
  rintro ⟨r, v⟩ hv z hz ⟨⟨p, n, m⟩, x, y⟩
  obtain ⟨L, hL⟩ := unit_form hv
  obtain ⟨D, hD, hx, hy⟩ := prescribe b r n (x • L) (y • L)
  obtain ⟨T, hT, _, _⟩ := prescribe b r m 0 0
  let u : Pair := ![(0, D, 0), (p, T, 0)]
  have h₁ : rows b r z = 0 := congrArg Prod.fst hz
  have h₂ : pivot b ((z 0).2.1 v) = 0 := congrArg (fun u => u.2.1) hz
  have h₃ : ht ((z 0).2.1 v) = 0 := congrArg (fun u => u.2.2) hz
  have he : rows b r u = (p, n, m) := rows_target hD hT
  refine ⟨u, fun i => ?_, fun t => Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · fin_cases i <;> intro _ _ <;> rfl
  · change rows b r (z + t • u) = t • (p, n, m)
    rw [rows_linear, h₁, he, zero_add]
  · change pivot b (((z 0).2.1 + t • D) v) = t • x
    have e : pivot b (D v) = x := (DFunLike.congr_fun hx v).trans (by simp [hL])
    rw [add_apply, smul_apply, map_add, map_smul, h₂, e, zero_add]
  · change ht (((z 0).2.1 + t • D) v) = t • y
    have e : ht (D v) = y := (DFunLike.congr_fun hy v).trans (by simp [hL])
    rw [add_apply, smul_apply, map_add, map_smul, h₃, e, zero_add]

theorem scale_branch (b : Bool) (x : V × V) (hx : x ∈ {x : V × V | x.2 ≠ 0})
    (z : Pair) (h : branch b x z = 0) :
    ∃ w : V × V, w ≠ 0 ∧ ∀ t : ℝ, branch b (x + t • w) z = 0 := by
  have h₁ : rows b x.1 z = 0 := congrArg Prod.fst h
  have h₂ : pivot b ((z 0).2.1 x.2) = 0 := congrArg (fun u => u.2.1) h
  have h₃ : ht ((z 0).2.1 x.2) = 0 := congrArg (fun u => u.2.2) h
  refine ⟨(0, x.2), fun h => hx (congrArg Prod.snd h), fun t => ?_⟩
  simp [branch, h₁, h₂, h₃]

end

/-! ## Excluding horizontal null directions at double confluences -/

section

open SpatialJets CriticalProjection

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "Pair" => (Fin 2 → Jet)
local notation "Rows" => (Q × Dual × Dual)
local notation "Dir" => (V × V × V)

/-- Test a common horizontal velocity and zero second difference normal
to the common tangent plane (F l.599–601, MM3/4). -/
def horizontal (b : Bool) (x : Dir) (z : Pair) : Rows × V × V :=
  (rows b x.1 z, (ht ((z 0).2.1 x.2.1), ht ((z 1).2.1 x.2.2)),
    pivot b ((z 1).2.1 x.2.2) - pivot b ((z 0).2.1 x.2.1),
    normal b x.1 ((z 1).2.2 x.2.2 x.2.2) - normal b x.1 ((z 0).2.2 x.2.1 x.2.1))

theorem smooth_horizontal (b : Bool) : ContDiff ℝ ∞ (uncurry (horizontal b)) := by
  refine ((smooth_rows b).comp (contDiff_fst.fst.prodMk contDiff_snd)).prodMk ?_
  unfold normal transverse
  fun_prop

theorem horizontal_linear (b : Bool) (x : Dir) (z u : Pair) (t : ℝ) :
    horizontal b x (z + t • u) = horizontal b x z + t • horizontal b x u := by
  simp only [horizontal, rows_linear, Pi.add_apply, Pi.smul_apply, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.mk_add_mk, Prod.smul_mk, add_apply,
    smul_apply, map_add, map_smul, smul_sub]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by abel_nf) (by abel_nf)))

theorem full_horizontal (b : Bool) :
    FullRows {x : Dir | x.2.1 ≠ 0 ∧ x.2.2 ≠ 0} (horizontal b) := by
  rintro ⟨r, v, w⟩ ⟨hv, hw⟩ z hz ⟨⟨p, n, m⟩, ⟨h, g⟩, a, t⟩
  obtain ⟨L, hL⟩ := unit_form hv
  obtain ⟨R, hR⟩ := unit_form hw
  obtain ⟨D, hD, hp, hh⟩ := prescribe b r n 0 (h • L)
  obtain ⟨T, hT, ha, hg⟩ := prescribe b r m (a • R) (g • R)
  obtain ⟨q, hq⟩ := normal_unit b r
  let H := square R (t • q)
  let u : Pair := ![(0, D, 0), (p, T, H)]
  have he : horizontal b (r, v, w) u = ((p, n, m), (h, g), a, t) := by
    refine Prod.ext (rows_target hD hT) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · exact (DFunLike.congr_fun hh v).trans (by simp [hL])
    · exact (DFunLike.congr_fun hg w).trans (by simp [hR])
    · have h₁ : pivot b (T w) = a := (DFunLike.congr_fun ha w).trans (by simp [hR])
      have h₂ : pivot b (D v) = 0 := DFunLike.congr_fun hp v
      change pivot b (T w) - pivot b (D v) = a
      rw [h₁, h₂, sub_zero]
    · change normal b r (H w w) - normal b r 0 = t
      simp [H, square_apply hR, hq]
  refine ⟨u, fun i => ?_, fun l => ?_⟩
  · fin_cases i
    · intro _ _; rfl
    · exact square_symm _ _
  · rw [horizontal_linear, hz, he, zero_add]

theorem scale_horizontal (b : Bool) (x : Dir)
    (hx : x ∈ {x : Dir | x.2.1 ≠ 0 ∧ x.2.2 ≠ 0}) (z : Pair) (h : horizontal b x z = 0) :
    ∃ w : Dir, w ≠ 0 ∧ ∀ t : ℝ, horizontal b (x + t • w) z = 0 := by
  have h₁ : rows b x.1 z = 0 := congrArg Prod.fst h
  have h₂ : ht ((z 0).2.1 x.2.1) = 0 := congrArg (fun y => y.2.1.1) h
  have h₃ : ht ((z 1).2.1 x.2.2) = 0 := congrArg (fun y => y.2.1.2) h
  have h₄ : pivot b ((z 1).2.1 x.2.2) = pivot b ((z 0).2.1 x.2.1) :=
    sub_eq_zero.mp (congrArg (fun y => y.2.2.1) h)
  have h₅ : normal b x.1 ((z 1).2.2 x.2.2 x.2.2) = normal b x.1 ((z 0).2.2 x.2.1 x.2.1) :=
    sub_eq_zero.mp (congrArg (fun y => y.2.2.2) h)
  refine ⟨(0, x.2), fun h => hx.1 (congrArg (fun w => w.2.1) h), fun t => ?_⟩
  have eq : x + t • ((0, x.2) : Dir) = (x.1, (1+t) • x.2) := by
    exact Prod.ext (by simp) (by simp [add_smul])
  rw [eq]
  simp [horizontal, h₁, h₂, h₃, h₄, h₅]

end

/-! ## No common conormal at a branch passing through another sheet -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets MixedFlagSites CriticalProjection

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "c" => chartAt V (M := M)
local notation "Rows" => (Q × Dual × Dual)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily

/-- A covector annihilating both projected tangent planes (F l.587–601). -/
def Common (B : FlagFamily M) (s : ℝ) (x : Fin 2 → M) (n : Cov) : Prop :=
  ∀ i, n.comp (B.projectedTangent s (x i)) = 0

variable {B : FlagFamily M} {s : ℝ} {x : Fin 2 → M} {b : Bool} {r : V}

theorem exists_common (hr : ¬B.IsRegularMultipleAtTime s x)
    (hh : ¬B.IsHeightCritical s (x 0)) : ∃ b r, Common B s x (normal b r) := by
  have hc : ∃ n : Cov, n ≠ 0 ∧ Common B s x n := by
    by_contra! h
    apply hr
    apply pair_of_no_conormal
    intro n hn he
    exact h n hn fun i => ContinuousLinearMap.ext fun v => he i _ (LinearMap.mem_range_self _ _)
  obtain ⟨n, hne, hn⟩ := hc
  obtain ⟨b, r, t, he⟩ := normalize hne (hn 0) (mt (critical_iff _ _ _).mpr hh)
  refine ⟨b, r, fun i => ?_⟩
  rw [he, smul_comp, hn i, smul_zero]

theorem rows_zero {j : Fin 2 → M} (mem : ∀ i, x i ∈ (c (j i)).source)
    (inc : B.projection s (x 1) = B.projection s (x 0))
    (hn : Common B s x (normal b r)) :
    rows b r (sample B j (center j x s)) = 0 := by
  refine Prod.ext (sub_eq_zero.mpr ?_) (Prod.ext (conormal_change (mem 0) (hn 0))
    (conormal_change (mem 1) (hn 1)))
  change B.projection s ((c (j 1)).symm (c (j 1) (x 1))) =
    B.projection s ((c (j 0)).symm (c (j 0) (x 0)))
  rw [(c (j 1)).left_inv (mem 1), (c (j 0)).left_inv (mem 0), inc]

theorem ae_immersed (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 5 ≤ d) (sw : Bool) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e cut a 1 fun B q =>
      ∀ r, Common B q.val.1 q.val.2 (normal sw r) → ¬B.IsBranch q.val.1 (q.val.2 0) := by
  have dim : 1 + (1+1)*2 + Module.finrank ℝ (V × V) ≤ Module.finrank ℝ (Rows × V) := by
    simp [dual_finrank_eq, Module.finrank_prod, FlagSourcePlane, FlagProjectionSpace]
  filter_upwards [ae_avoid F e hb (k := 1) hd _ _ (smooth_branch sw)
    (full_branch sw) (scale_branch sw) dim] with a h
  intro hu B q core act r hn
  obtain ⟨j, mem, avoid⟩ := h hu _ _ q.property.1 core act
  apply not_not.mpr
  apply injective_mvfderiv_iff.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hne
  let w := transitionD (q.val.2 0) (j 0) v
  have he : (sample B j (center j q.val.2 q.val.1) 0).2.1 w = 0 :=
    (first_change B _ (mem 0) v).symm.trans hv
  apply avoid (r, w) (change_nonzero (mem 0) hne)
  exact Prod.ext (rows_zero mem (q.property.2 1 0) hn)
    (Prod.ext ((congrArg (pivot sw) he).trans (map_zero _))
      ((congrArg ht he).trans (map_zero _)))

end

/-! ## A common horizontal velocity is not null for the normal curvature -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets MixedFlagSites CriticalProjection

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "c" => chartAt V (M := M)
local notation "Rows" => (Q × Dual × Dual)
local notation "Cov" => (Q →L[ℝ] ℝ)

theorem second_normal {B : FlagFamily M} {s : ℝ} {p j : M} {n : Cov}
    (hj : p ∈ (c j).source) (hn : n.comp (B.projectedTangent s p) = 0) (v w : V) :
    n ((atChart B.projection j s (c j p)).2.2 (transitionD p j v) (transitionD p j w)) =
      n (second B s p v w) :=
  (second_change hj (conormal_change hj hn) v w).symm.trans
    (hess n B p s (mem_chart_target _ _) v w)

/-- The quadratic form in the double confluence test is the difference
between the two second derivatives paired with the common conormal (F l.599–601). -/
def curvature (B : FlagFamily M) (s : ℝ) (x : Fin 2 → M) (n : Cov)
    (v w : Fin 2 → V) : ℝ :=
  n (second B s (x 1) (v 1) (w 1)) - n (second B s (x 0) (v 0) (w 0))

theorem ae_horizontal (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 5 ≤ d) (sw : Bool) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e cut a 1 fun B q =>
      let s := q.val.1
      let x := q.val.2
      ∀ r, Common B s x (normal sw r) → ∀ v : Fin 2 → V, (∀ i, v i ≠ 0) →
        ∀ y : Q, ht y = 0 → (∀ i, B.projectedTangent s (x i) (v i) = y) →
        curvature B s x (normal sw r) v v ≠ 0 := by
  have dim : 1 + (1+1)*2 + Module.finrank ℝ (V × V × V) ≤
      Module.finrank ℝ (Rows × V × V) := by
    simp [dual_finrank_eq, Module.finrank_prod, FlagSourcePlane, FlagProjectionSpace]
  filter_upwards [ae_avoid F e hb (k := 1) hd _ _ (smooth_horizontal sw)
    (full_horizontal sw) (scale_horizontal sw) dim] with a h
  intro hu B q core act s x r hn v hv y hy heq hzero
  obtain ⟨j, mem, avoid⟩ := h hu _ _ q.property.1 core act
  let w (i) := transitionD (x i) (j i) (v i)
  let z := sample B j (center j x s)
  have eq (i) : (z i).2.1 (w i) = y :=
    (first_change B s (mem i) (v i)).symm.trans (heq i)
  have hs (i) : normal sw r ((z i).2.2 (w i) (w i)) =
      normal sw r (second B s (x i) (v i) (v i)) :=
    second_normal (mem i) (hn i) _ _
  apply avoid (r, w 0, w 1) ⟨change_nonzero (mem 0) (hv 0), change_nonzero (mem 1) (hv 1)⟩
  refine Prod.ext (rows_zero mem (q.property.2 1 0) hn)
    (Prod.ext (Prod.ext ((congrArg ht (eq 0)).trans hy) ((congrArg ht (eq 1)).trans hy))
      (Prod.ext ?_ ?_))
  · exact sub_eq_zero.mpr (congrArg (pivot sw) ((eq 1).trans (eq 0).symm))
  · exact sub_eq_zero.mpr ((hs 1).trans ((sub_eq_zero.mp hzero).trans (hs 0).symm))

end

end ExoticS4.Movie.Confluence

namespace ExoticS4.Movie.Confluence

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets MixedFlagSites CriticalProjection

local notation "c" => chartAt V (M := M)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily

/-! ## Velocities of the individual sources in an incidence chart -/

section

variable {B : FlagFamily M} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {q : B.multiple k}
  (d₀ : FlagStratumChart (B.multiple k) q Z)

/-- Spatial part of the tuple of chart coordinates. -/
def sources (z : Z) (i : Fin k) : V := c (q.val.2 i) ((d₀.chart z).val.2 i)

/-- Velocity of the sources in incidence coordinates (F l.587–601). -/
def velocity (v : Z) := fderiv ℝ (sources d₀) 0 v

/-- Time and coordinates of a single sheet in an incidence chart (F l.587–601). -/
def node (i : Fin k) (z : Z) : S := (d₀.time z, sources d₀ z i)

/-- The projected position in chosen source coordinates (F l.587–601). -/
def position (B : FlagFamily M) (p : M) (z : S) : Q :=
  B.projection z.1 ((c p).symm z.2)

/-- Projected position along an incidence chart (F l.587–601). -/
def projected (i : Fin k) := position B (q.val.2 i) ∘ node d₀ i

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem node_center (i : Fin k) : node d₀ i 0 = (q.val.1, c (q.val.2 i) (q.val.2 i)) := by
  simp [node, sources, FlagStratumChart.time, d₀.centered]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem smooth_node (i : Fin k) : ContDiffAt ℝ ∞ (node d₀ i) 0 :=
  d₀.smooth.fst.prodMk ((contDiffAt_apply ℝ _ i _).comp _ d₀.smooth.snd)

theorem smooth_position (B : FlagFamily M) (p : M) (s : ℝ) :
    ContDiffAt ℝ ∞ (position B p) (s, c p p) :=
  ((contDiffOn_family_chart B.smooth p).contDiffAt
    ((isOpen_univ.prod (c p).open_target).mem_nhds
      (x := (s, c p p)) ⟨trivial, mem_chart_target _ _⟩)).fst

theorem smooth_projected_base (i : Fin k) :
    ContDiffAt ℝ ∞ (position B (q.val.2 i)) (node d₀ i 0) := by
  rw [node_center]
  exact smooth_position _ _ _

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem projection_germ (i : Fin k) :
    projected d₀ i =ᶠ[𝓝 0] fun z =>
      B.projection (d₀.time z) ((d₀.chart z).val.2 i) := by
  have h : Tendsto (fun z => (d₀.chart z).val) (𝓝 0) (𝓝 q.val) := by
    simpa only [comp_def, d₀.centered] using
      (continuousAt_subtypeVal.comp (d₀.chart.continuousAt d₀.zero_mem)).tendsto
  have he := (continuous_apply i).continuousAt.tendsto.comp h.snd_nhds
  exact (he.eventually ((c (q.val.2 i)).eventually_left_inverse
    (mem_chart_source _ _))).mono fun z hz => congrArg (B.projection (d₀.time z)) hz

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem projected_eq (i j : Fin k) : projected d₀ i =ᶠ[𝓝 0] projected d₀ j :=
  by
    filter_upwards [projection_germ d₀ i, projection_germ d₀ j] with z hi hj
    exact hi.trans (((d₀.chart z).property.2 i j).trans hj.symm)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem node_derivative (i : Fin k) (v : Z) :
    fderiv ℝ (node d₀ i) 0 v = (fderiv ℝ d₀.time 0 v, velocity d₀ v i) := by
  have h₁ : ContDiffAt ℝ ∞ (sources d₀) 0 := d₀.smooth.snd
  have h₂ : ContDiffAt ℝ ∞ d₀.time 0 := d₀.smooth.fst
  have d := (h₂.differentiableAt (by simp)).hasFDerivAt.prodMk
    ((hasFDerivAt_apply i _).comp _ (h₁.differentiableAt (by simp)).hasFDerivAt)
  exact DFunLike.congr_fun d.fderiv v

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem velocity_nonzero {v : Z} (hv : v ≠ 0) (h : fderiv ℝ d₀.time 0 v = 0) :
    velocity d₀ v ≠ 0 := by
  intro he
  have h₁ : ContDiffAt ℝ ∞ (sources d₀) 0 := d₀.smooth.snd
  have h₂ : ContDiffAt ℝ ∞ d₀.time 0 := d₀.smooth.fst
  have hd := (h₂.differentiableAt (by simp)).hasFDerivAt.prodMk
    (h₁.differentiableAt (by simp)).hasFDerivAt
  apply hv
  apply d₀.immersion
  rw [map_zero]
  exact (DFunLike.congr_fun hd.fderiv v).trans (Prod.ext h he)

end

/-! ## The tangent of a stationary time slice of an incidence stratum -/

section

variable {B : FlagFamily M} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {q : B.multiple k}
  (d₀ : FlagStratumChart (B.multiple k) q Z)

theorem position_derivative (B : FlagFamily M) (p : M) (s : ℝ) (v : V) :
    fderiv ℝ (position B p) (s, c p p) (0, v) = B.projectedTangent s p v :=
  (DFunLike.congr_fun (fderiv_slice_right
    ((smooth_position B p s).differentiableAt (by simp))).symm v).trans
    (DFunLike.congr_fun (slope_center B p s) v)

theorem projection_velocity (i : Fin k) {v : Z} (hv : fderiv ℝ d₀.time 0 v = 0) :
    fderiv ℝ (projected d₀ i) 0 v =
      B.projectedTangent q.val.1 (q.val.2 i) (velocity d₀ v i) := by
  have h := fderiv_comp (𝕜 := ℝ) (g := position B (q.val.2 i)) (f := node d₀ i) 0
    ((smooth_projected_base d₀ i).differentiableAt (by simp))
    ((smooth_node d₀ i).differentiableAt (by simp))
  unfold projected
  rw [h, ContinuousLinearMap.comp_apply, node_derivative, hv, node_center]
  exact position_derivative _ _ _ _

theorem height_velocity (i : Fin k) {v : Z} (hv : fderiv ℝ d₀.time 0 v = 0) :
    fderiv ℝ (d₀.height B i) 0 v =
      ht (B.projectedTangent q.val.1 (q.val.2 i) (velocity d₀ v i)) := by
  have h : ht ∘ projected d₀ i =ᶠ[𝓝 0] d₀.height B i := (projection_germ d₀ i).fun_comp ht
  have sm : ContDiffAt ℝ ∞ (projected d₀ i) 0 :=
    (smooth_projected_base d₀ i).comp 0 (smooth_node d₀ i)
  rw [← h.fderiv_eq, ht.fderiv_comp_left (sm.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, projection_velocity _ _ hv]

theorem same_velocity (i j : Fin k) {v : Z} (hv : fderiv ℝ d₀.time 0 v = 0) :
    B.projectedTangent q.val.1 (q.val.2 i) (velocity d₀ v i) =
      B.projectedTangent q.val.1 (q.val.2 j) (velocity d₀ v j) := by
  rw [← projection_velocity _ _ hv, ← projection_velocity _ _ hv, (projected_eq d₀ i j).fderiv_eq]

/-- At a critical point of outer time, the whole two-plane would have
to fit inside the kernel of the fixed-time difference. Hence the latter
cannot have full rank (F l.599–601). -/
theorem singular_pair {q : B.multiple 2} (d : FlagStratumChart (B.multiple 2) q V)
    (h : fderiv ℝ d.time 0 = 0) : ¬B.IsRegularMultipleAtTime q.val.1 q.val.2 := by
  intro hr
  let T := B.fixedD q.val.1 q.val.2
  let L := fderiv ℝ (sources d) 0
  have ht (v : V) : fderiv ℝ d.time 0 v = 0 := DFunLike.congr_fun h v
  have hi : Injective L := (injective_iff_map_eq_zero _).mpr fun v hv =>
    by_contra fun he => velocity_nonzero d he (ht v) hv
  have sub : L.toLinearMap.range ≤ T.toLinearMap.ker := by
    rintro _ ⟨v, rfl⟩
    exact funext fun i => (B.fixedD_apply _ _ _ _).trans
      (sub_eq_zero.mpr (same_velocity d i.succ 0 (ht v)))
  have bound := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj hi] at bound
  have dim := T.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Surjective T from hr), finrank_top] at dim
  simp only [FlagProjectionSpace, FlagSourcePlane, Module.finrank_pi_fintype,
    Module.finrank_prod, Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id] at bound dim
  norm_num at bound dim
  exact (show ¬ 3 + 2 ≤ 4 by decide) ((Nat.add_le_add_left bound 3).trans dim.le)

end

/-! ## The second derivative of projected incidence along a time-critical tangent -/

section

variable {B : FlagFamily M} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {q : B.multiple k}
  (d₀ : FlagStratumChart (B.multiple k) q Z)

theorem position_second (B : FlagFamily M) (p : M) (s : ℝ) (v w : V) :
    fderiv ℝ (fderiv ℝ (position B p)) (s, c p p) (0, v) (0, w) =
      second B s p v w := by
  let g (z : V) : S := (s, z)
  have dg : fderiv ℝ g = fun _ => inr ℝ ℝ V := funext fun z =>
    ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)).fderiv
  have sm : ContDiff ℝ 2 g := contDiff_const.prodMk contDiff_id
  have h := TauCeti.fderiv_fderiv_comp_apply (φ := g) (b := c p p)
    ((smooth_position B p s).of_le (by simp)) sm.contDiffAt v w
  rw [dg, (hasFDerivAt_const (inr ℝ ℝ V) _).fderiv, zero_apply, zero_apply, map_zero,
    add_zero] at h
  exact h.symm

theorem normal_acceleration (i : Fin k) {n : Cov}
    (hn : n.comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0) {v w : Z}
    (hv : fderiv ℝ d₀.time 0 v = 0) (hw : fderiv ℝ d₀.time 0 w = 0)
    (ha : fderiv ℝ (fderiv ℝ d₀.time) 0 v w = 0) :
    n (fderiv ℝ (fderiv ℝ (projected d₀ i)) 0 v w) =
      n (second B q.val.1 (q.val.2 i) (velocity d₀ v i) (velocity d₀ w i)) := by
  have h₁ := (smooth_projected_base d₀ i).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have h₂ := (smooth_node d₀ i).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have h := TauCeti.fderiv_fderiv_comp_apply h₁ h₂ v w
  let a := fderiv ℝ (fderiv ℝ (node d₀ i)) 0 v w
  have ht : a.1 = 0 :=
    ((fst ℝ ℝ V).fderiv_fderiv_comp_apply h₂ v w).symm.trans ha
  have he : a = (0, a.2) := Prod.ext ht rfl
  rw [node_derivative, node_derivative, hv, hw, node_center, position_second,
    show fderiv ℝ (fderiv ℝ (node d₀ i)) 0 v w = _ from he, position_derivative] at h
  unfold projected
  rw [h, map_add, show n (B.projectedTangent _ _ a.2) = 0 from DFunLike.congr_fun hn a.2,
    add_zero]

/-- If the time Hessian vanishes in two directions tangent to the time
slice then the corresponding normal curvatures of the two sheets agree.
This works in every immersed incidence chart (F l.599–601). -/
theorem curvature_zero {q : B.multiple 2} (d : FlagStratumChart (B.multiple 2) q Z)
    {n : Cov} (hn : Common B q.val.1 q.val.2 n) {v w : Z}
    (hv : fderiv ℝ d.time 0 v = 0) (hw : fderiv ℝ d.time 0 w = 0)
    (ha : fderiv ℝ (fderiv ℝ d.time) 0 v w = 0) :
    curvature B q.val.1 q.val.2 n (velocity d v) (velocity d w) = 0 := by
  have h := ((projected_eq d 1 0).sameJetAt (n := 2) (𝕜 := ℝ)).fderiv.fderiv_eq le_rfl
  unfold curvature
  rw [← normal_acceleration d 1 (hn 1) hv hw ha, ← normal_acceleration d 0 (hn 0) hv hw ha,
    h, sub_self]

end

/-! ## Confluences occur only at two height-regular immersions -/

section

theorem normal_height {B : FlagFamily M} {s : ℝ} {p : M} {b : Bool} {r : V}
    (hn : (normal b r).comp (B.projectedTangent s p) = 0) (hi : ¬ B.IsBranch s p) :
    ¬B.IsHeightCritical s p := by
  rw [critical_iff]
  intro hz
  let L := (pivot b).comp (B.projectedTangent s p)
  have hit : Injective L := by
    intro u v h
    apply projectedTangent_injective hi
    have hh (w) : ht (B.projectedTangent s p w) = 0 := DFunLike.congr_fun hz w
    have hn' (w) : other b (B.projectedTangent s p w) = r.1 * L w := by
      have eq : normal b r (B.projectedTangent s p w) = 0 := DFunLike.congr_fun hn w
      rw [normal_apply, hh, mul_zero, sub_zero] at eq
      exact sub_eq_zero.mp eq
    exact pivot_coordinates b h (by rw [hn', hn', h]) ((hh u).trans (hh v).symm)
  have dim := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hit
  simp [FlagSourcePlane, Module.finrank_prod] at dim

/-- When fixed-time rank fails the two sheets are both immersed and
height-regular. The same common conormal applies in either ordering
of the two sources (F l.587–601). -/
theorem ae_pair (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 5 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e cut a 1 fun B q =>
      ¬B.IsRegularMultipleAtTime q.val.1 q.val.2 →
      (∀ i, ¬ B.IsBranch q.val.1 (q.val.2 i) ∧ ¬ B.IsHeightCritical q.val.1 (q.val.2 i)) ∧
        ∃ b r, Common B q.val.1 q.val.2 (normal b r) := by
  filter_upwards [ae_all_iff.mpr (ae_immersed F e hb hd), ae_morse_sheet F e hb hd] with a h hp
  intro hu B q hc act hr
  have hh : ¬ B.IsHeightCritical q.val.1 (q.val.2 0) :=
    fun he => hr (hp hu q hc act he).1.fixed_time
  obtain ⟨b, r, hn⟩ := exists_common hr hh
  refine ⟨fun i => ?_, b, r, hn⟩
  let ρ := Equiv.swap (0 : Fin 2) i
  let p : B.multiple 2 := ⟨(q.val.1, q.val.2 ∘ ρ), q.property.1.comp ρ.injective,
    fun i j => q.property.2 (ρ i) (ρ j)⟩
  have hi : ¬B.IsBranch q.val.1 (q.val.2 (ρ 0)) :=
    h b hu p (fun j => hc (ρ j)) (fun j => act (ρ j)) r (fun j => hn (ρ j))
  rw [show ρ 0 = i from Equiv.swap_apply_left _ _] at hi
  exact ⟨hi, normal_height (hn i) hi⟩

theorem velocity_ne {B : FlagFamily M} {q : B.multiple 2}
    (d : FlagStratumChart (B.multiple 2) q V)
    (hi : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i)) {v : V} (hv : v ≠ 0)
    (h : fderiv ℝ d.time 0 v = 0) (i : Fin 2) : velocity d v i ≠ 0 := by
  intro hz
  apply velocity_nonzero d hv h
  exact funext fun j => projectedTangent_injective (hi j)
    ((same_velocity d j i h).trans (by rw [hz, map_zero]; exact (map_zero _).symm))

end

end ExoticS4.Movie.Confluence

/-! ## The constant-height test at every double confluence -/

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M}

open MeasureTheory SpatialJets

local notation "V" => FlagAmbientSpace
variable {Φ : Diffeotopy 𝓘(ℝ, V) ∞ V} {h : m.surface.RealizesIsotopyRelEnds n.surface Φ}
  (w : (ofIsotopy Φ h).Window)

open Confluence

/-- At every critical point of outer time on the actual double surface,
its Hessian is nonzero in every nonzero direction killed by height.
No distinguished double chart is needed (F l.599–601, MM3/4). -/
theorem Window.ae_confluence {ι : Type*} [Fintype ι] {d : ℕ} (hd : 5 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        let B := ((ofIsotopy Φ h).perturb hu).family
        ∀ q : B.multiple 2, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ B.core) →
          ∀ d : FlagStratumChart (B.multiple 2) q FlagSourcePlane, fderiv ℝ d.time 0 = 0 →
          ∀ v : FlagSourcePlane, v ≠ 0 → fderiv ℝ (d.height B 0) 0 v = 0 →
            flagHessian d.time 0 v ≠ 0 := by
  let F := (ofIsotopy Φ h).family
  filter_upwards [ae_pair F e hb hd, ae_all_iff.mpr (ae_horizontal F e hb hd)] with a hp ha
  intro hu hf B q hq hc d₀ htime v hv hh hz
  have hr := singular_pair d₀ htime
  have act (i) : b (e (q.val.1, F.embed q.val.1 (q.val.2 i))) ≠ 0 :=
    show _ ∈ support (b ∘ e) from hs.symm ▸
      (w.active_or_fixedRank hu hf (k := 1) le_rfl q hq hc).resolve_right hr i
  obtain ⟨hi, b', r, hn⟩ := hp hu q hc act hr
  have ht : fderiv ℝ d₀.time 0 v = 0 := DFunLike.congr_fun htime v
  have nz := velocity_ne d₀ (fun i => (hi i).1) hv ht
  rw [height_velocity d₀ 0 ht] at hh
  apply ha b' hu q hc act r hn _ nz _ hh (fun i => same_velocity d₀ i 0 ht)
  unfold flagHessian at hz
  rw [iteratedFDeriv_two_apply] at hz
  exact curvature_zero d₀ hn ht ht hz

end ExoticS4.Movie.SmoothDiagramMovie.Motion
