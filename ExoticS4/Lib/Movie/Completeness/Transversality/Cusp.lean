module

public import ExoticS4.Lib.Movie.Completeness.Transversality.Intersections

/-! # Cusps of double height (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.HeightCusp

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "Ambient" => FlagAmbientSpace
variable {k : ℕ}

/-! ## Differentiating the conormal equations along the double curve -/

section

open SpatialJets CriticalProjection

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily FlagNormals Confluence

local notation "Pair" => (Fin 2 → Jet)
local notation "U" => (Fin 2 → V)
local notation "Y" => (Fin 1 → Q)
local notation "Forms" => (Fin 2 → Dual)
local notation "Rows" => (Y × Forms)
local notation "Vel" => (U × Cov)
local notation "Aux" => (Cov × Vel)
local notation "both" => (Embedding.refl (Fin 2))

/-- Opposite variations of the two height conormals (F l.587–601). -/
def delta (μ : Cov) : Fin 2 → Cov := ![-μ, μ]

theorem smooth_delta : ContDiff ℝ ∞ delta := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_id.neg
  · exact contDiff_id

/-- The linearized incidence and conormal equations at fixed time (F l.587–601). -/
def speedRows (x : Aux) (z : Pair) : Rows :=
  (incidenceRows 1 fun i => (z i).2.1 (x.2.1 i), fun i =>
    (heightNormals x.1 i).comp ((z i).2.2 (x.2.1 i)) + (delta x.2.2 i).comp (z i).2.1)

/-- The equations for a critical point and a fixed-time tangent to its locus (F l.587–601). -/
def augmented (x : Aux) (z : Pair) : Rows × Rows :=
  (rows both heightNormals x.1 z, speedRows x z)

theorem smooth_augmented : ContDiff ℝ ∞ (uncurry augmented) := by
  refine ((smooth_rows both _ smooth_heightNormals).comp
    (contDiff_fst.fst.prodMk contDiff_snd)).prodMk
    (((incidenceRows 1).contDiff.comp (contDiff_pi.mpr fun i => ?_)).prodMk
      (contDiff_pi.mpr fun i => ?_))
  · fun_prop
  · have jetAt : ContDiff ℝ ∞ (fun p : Aux × Pair => p.2 i) :=
      (contDiff_apply ℝ _ i).comp contDiff_snd
    have vel : ContDiff ℝ ∞ (fun p : Aux × Pair => p.1.2.1 i) :=
      (contDiff_apply ℝ _ i).comp contDiff_fst.snd.fst
    exact (((contDiff_pi.mp smooth_heightNormals i).comp contDiff_fst.fst).clm_comp
      (jetAt.snd.snd.clm_apply vel)).add
      (((contDiff_pi.mp smooth_delta i).comp contDiff_fst.snd.snd).clm_comp jetAt.snd.fst)

/-- The open set of nonzero velocities and independent height conormals (F l.587–601). -/
def good : Set Aux :=
  {x | (∀ i, x.2.1 i ≠ 0) ∧ (∀ i, heightNormals x.1 i ≠ 0) ∧
    Surjective ((heightNormals x.1 0).prod (heightNormals x.1 1))}

/-- Prescribe a velocity and a scalar row subject to their single overlap. -/
theorem lift_velocity {v : V} (hv : v ≠ 0) {n : Cov} (hn : n ≠ 0) (y : Q) (a : Dual)
    (h : n y = a v) : ∃ D : DMap, D v = y ∧ n.comp D = a := by
  obtain ⟨e, he⟩ := (ContinuousLinearMap.surjective_iff_ne_zero.mpr hn) 1
  obtain ⟨L, hL⟩ := unit_form hv
  refine ⟨a.smulRight e + L.smulRight (y - a v • e), ?_, ContinuousLinearMap.ext fun u => ?_⟩
  · simp [hL]
  · simp [map_sub, h, he]

end

/-! ## Independent variation of the double cusp equations -/

section

open SpatialJets MixedFlagSites CriticalProjection

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily FlagNormals

local notation "Pair" => (Fin 2 → Jet)
local notation "U" => (Fin 2 → V)
local notation "Y" => (Fin 1 → Q)
local notation "Forms" => (Fin 2 → Dual)
local notation "Vel" => (U × Cov)
local notation "Aux" => (Cov × Vel)

theorem lift_speeds {x : Aux} (hx : x ∈ good) (a : Forms) (w : Y) :
    ∃ D : Fin 2 → DMap, (∀ i, (heightNormals x.1 i).comp (D i) = a i) ∧
      incidenceRows 1 (fun i => D i (x.2.1 i)) = w := by
  let n := heightNormals x.1
  let v := x.2.1
  obtain ⟨y, hy⟩ := hx.2.2 (a 0 (v 0), a 1 (v 1) - n 1 (w 0))
  let T : Fin 2 → Q := ![y, y + w 0]
  have h (i) : n i (T i) = a i (v i) := by
    fin_cases i
    · exact congrArg Prod.fst hy
    · change n 1 (y + w 0) = a 1 (v 1)
      rw [map_add, show n 1 y = _ from congrArg Prod.snd hy]
      exact sub_add_cancel _ _
  choose D hD hn using fun i => lift_velocity (hx.1 i) (hx.2.1 i) (T i) (a i) (h i)
  refine ⟨D, hn, ?_⟩
  rw [funext hD]
  funext i
  fin_cases i
  exact add_sub_cancel_left y (w 0)

theorem augmented_linear (x : Aux) (z u : Pair) (t : ℝ) :
    augmented x (z + t • u) = augmented x z + t • augmented x u := by
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (Prod.ext ?_ (funext fun i => ?_))
  · exact (map_add (incidenceRows 1) (fun i => (z i).1) (t • fun i => (u i).1)).trans
      (congrArg (_ + ·) (map_smul (incidenceRows 1) t (fun i => (u i).1)))
  · exact (comp_add (heightNormals x.1 i) (z i).2.1 (t • (u i).2.1)).trans
      (congrArg (_ + ·) (comp_smul (heightNormals x.1 i) t (u i).2.1))
  · let a (r : Pair) := fun i => (r i).2.1 (x.2.1 i)
    have ha : a (z + t • u) = a z + t • a u := by
      funext i
      rfl
    change incidenceRows 1 (a (z + t • u)) = incidenceRows 1 (a z) + t • incidenceRows 1 (a u)
    rw [ha, map_add, map_smul]
  · change (heightNormals x.1 i).comp (((z i).2.2 + t • (u i).2.2) (x.2.1 i)) +
      (delta x.2.2 i).comp ((z i).2.1 + t • (u i).2.1) =
      (speedRows x z).2 i + t • (speedRows x u).2 i
    rw [add_apply, smul_apply, comp_add, comp_add, comp_smul, comp_smul,
      add_add_add_comm, ← smul_add]
    rfl

theorem full_augmented : FullRows good augmented := by
  rintro x hx z hz ⟨⟨y, a⟩, w, b⟩
  obtain ⟨p, hp⟩ := incidenceRows_onto y
  obtain ⟨D, hD, hw⟩ := lift_speeds hx a w
  choose e he using fun i => (ContinuousLinearMap.surjective_iff_ne_zero.mpr (hx.2.1 i)) 1
  choose H symm hH using fun i => lift_hessian (hx.1 i)
    ((b i - (delta x.2.2 i).comp (D i)).smulRight (e i))
  let u : Pair := fun i => (p i, D i, H i)
  refine ⟨u, symm, fun t => ?_⟩
  have hu : augmented x u = ((y, a), w, b) := by
    refine Prod.ext (Prod.ext hp (funext hD)) (Prod.ext hw
      (funext fun i => ContinuousLinearMap.ext fun v => ?_))
    change ((heightNormals x.1 i).comp (H i (x.2.1 i)) + (delta x.2.2 i).comp (D i)) v = b i v
    simp [hH, he]
  rw [augmented_linear, hz, hu, zero_add]

end

/-! ## Variation of the spatial incidence along tangent vectors -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "c" => chartAt V (M := M)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily FlagNormals Confluence

local notation "U" => (Fin 2 → V)
local notation "Z" => (ℝ × U)
local notation "Y" => (Fin 1 → Q)
local notation "Forms" => (Fin 2 → Dual)
local notation "Rows" => (Y × Forms)
local notation "State" => (Z × Cov)
local notation "Vel" => (U × Cov)
local notation "both" => (Embedding.refl (Fin 2))

/-- Inclusion of source and conormal velocities at fixed time (F l.587–601). -/
def vertical : Vel →L[ℝ] State :=
  ((inr ℝ ℝ U).comp (fst ℝ U Cov)).prod (snd ℝ U Cov)

/-- The time coordinate of a double point with conormal data (F l.587–601). -/
def time : State →L[ℝ] ℝ := (fst ℝ ℝ U).comp (fst ℝ Z Cov)

variable (B : FlagFamily M) (j : Fin 2 → M) {p : State}

/-- Equations for a critical point of height on a double curve (F l.587–601). -/
def critical : State → Rows := equation B j both heightNormals

theorem smooth_critical (mem : ∀ i, p.1.2 i ∈ (c (j i)).target) :
    ContDiffAt ℝ ∞ (critical B j) p := by
  have hs : ContDiffAt ℝ ∞ (fun z : State => sample B j z.1) p := by
    refine contDiffAt_pi.mpr fun i => ?_
    have h := (contDiffOn_family_chart B.smooth (j i)).contDiffAt
      ((isOpen_univ.prod (c (j i)).open_target).mem_nhds (x := (p.1.1, p.1.2 i))
        ⟨trivial, mem i⟩)
    exact smooth_jet (g := fun z : State => B.projection z.1.1 ∘ (c (j i)).symm)
      (w := fun z => z.1.2 i)
      (h.fst.comp (g := fun z : S => B.projection z.1 ((c (j i)).symm z.2))
        (f := fun z : State × V => (z.1.1.1, z.2)) (p, p.1.2 i)
        (contDiffAt_fst.fst.fst.prodMk contDiffAt_snd))
      ((contDiffAt_apply ℝ _ i _).comp p contDiffAt_fst.snd)
  exact (FlagNormals.smooth_rows both _ smooth_heightNormals).contDiffAt.comp
    (f := fun z : State => (z.2, sample B j z.1)) p (contDiffAt_snd.prodMk hs)

theorem normal_line (x μ : Cov) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => heightNormals (x + t • μ) i) (delta μ i) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • μ) μ 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const μ).const_add x
  fin_cases i
  · exact (h.const_sub ht)
  · exact h

theorem speed_line (mem : ∀ i, p.1.2 i ∈ (c (j i)).target) (u : Vel) :
    HasDerivAt (fun t : ℝ => critical B j (p + t • vertical u))
      (speedRows (p.2, u) (sample B j p.1)) 0 := by
  let a (i : Fin 2) (t : ℝ) := p.1.2 i + t • u.1 i
  have ha (i) : HasDerivAt (a i) (u.1 i) 0 := by
    simpa [a] using ((hasDerivAt_id' (0 : ℝ)).smul_const (u.1 i)).const_add (p.1.2 i)
  have h₀ (i) : a i 0 = p.1.2 i := by simp [a]
  let f (i) := B.projection p.1.1 ∘ (c (j i)).symm
  have h (i) : ContDiffAt ℝ ∞ (f i) (a i 0) :=
    smooth_projection B _ _ (by rw [h₀]; exact mem i)
  have e (t : ℝ) :
      p + t • vertical u = ((p.1.1, fun i => a i t), p.2 + t • u.2) := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact show p.1.1 + t • (0 : ℝ) = _ by rw [smul_zero, add_zero]
  simp_rw [e]
  refine HasDerivAt.prodMk ?_ ?_
  · have d (i) := ((h i).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (ha i)
    simp only [h₀] at d
    exact (incidenceRows 1).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr d)
  · refine hasDerivAt_pi.mpr fun i => ?_
    have d := ((h i).hasFDerivAt_fderiv (by simp)).comp_hasDerivAt 0 (ha i)
    have dh := (normal_line p.2 u.2 i).clm_comp d
    simp only [Function.comp_apply, h₀, zero_smul, add_zero] at dh
    rw [add_comm] at dh
    exact dh

theorem speed_eq (mem : ∀ i, p.1.2 i ∈ (c (j i)).target) (u : Vel) :
    fderiv ℝ (critical B j) p (vertical u) = speedRows (p.2, u) (sample B j p.1) := by
  have d : HasDerivAt (fun t : ℝ => p + t • vertical u) (vertical u) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (vertical u)).const_add p
  have h : ContDiffAt ℝ ∞ (critical B j) (p + (0 : ℝ) • vertical u) := by
    rw [zero_smul, add_zero]
    exact smooth_critical B j mem
  have he := ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 d).unique
    (speed_line B j mem u)
  simpa only [zero_smul, add_zero] using he

end

/-! ## Nondegenerate parameters in the double cusp equations -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets CriticalProjection

local notation "c" => chartAt V (M := M)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily FlagNormals

local notation "U" => (Fin 2 → V)
local notation "Vel" => (U × Cov)
variable {B : FlagFamily M} {q : B.multiple 2} {j : Fin 2 → M} {x : Cov}

theorem joint (hc : ∀ i, ¬B.IsHeightCritical q.val.1 (q.val.2 i))
    (hz : ∀ i, (heightNormals x i).comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0) :
    Surjective ((heightNormals x 0).prod (heightNormals x 1)) := by
  rintro ⟨a, b⟩
  obtain ⟨w, hw⟩ := (surjective_iff_ne_zero.mpr (height_normals_ne hc hz 0)) a
  have hs := sum_heightNormals x
  rw [Fin.sum_univ_two] at hs
  have hd := mt (critical_iff B _ _).mpr (hc 0)
  rw [← hs, add_comp, hz, zero_add] at hd
  obtain ⟨v, hv⟩ := (surjective_iff_ne_zero.mpr hd) (b - heightNormals x 1 w)
  let y := B.projectedTangent q.val.1 (q.val.2 0) v
  refine ⟨y + w, Prod.ext ?_ ?_⟩
  · change heightNormals x 0 (y + w) = a
    rw [map_add, show heightNormals x 0 y = 0 from DFunLike.congr_fun (hz 0) v, zero_add, hw]
  · change heightNormals x 1 (y + w) = b
    rw [map_add, show heightNormals x 1 y = _ from hv, sub_add_cancel]

theorem delta_zero (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2)
    (mem : ∀ i, q.val.2 i ∈ (c (j i)).source) {μ : Cov}
    (hz : ∀ i, (delta μ i).comp (sample B j (center j q.val.2 q.val.1) i).2.1 = 0) :
    μ = 0 := by
  have h (i) : (delta μ i).comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    exact (congrArg (delta μ i) (first_change B q.val.1 (mem i) w)).trans
      (DFunLike.congr_fun (hz i) _)
  exact congrFun (pair_zero hr (by simp [Fin.sum_univ_two, delta]) h) 1

theorem proper (mem : ∀ i, q.val.2 i ∈ (c (j i)).source)
    (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2)
    (hi : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i)) {u : Vel}
    (hu : vertical u ≠ 0)
    (hz : speedRows (x, u) (sample B j (center j q.val.2 q.val.1)) = 0) :
    ∀ i, u.1 i ≠ 0 := by
  let z := sample B j (center j q.val.2 q.val.1)
  have inj (i) : Injective (z i).2.1 := by
    intro a b
    obtain ⟨v, rfl⟩ := (change_bijective (mem i)).2 a
    obtain ⟨w, rfl⟩ := (change_bijective (mem i)).2 b
    intro h
    exact congrArg _ (projectedTangent_injective (hi i)
      ((first_change B _ (mem i) v).trans (h.trans (first_change B _ (mem i) w).symm)))
  have same (i) : (z i).2.1 (u.1 i) = (z 0).2.1 (u.1 0) := by
    fin_cases i
    · rfl
    · exact sub_eq_zero.mp (congrArg (fun r => r.1 0) hz)
  intro i h
  have zero (l) : u.1 l = 0 := inj l ((same l).trans ((same i).symm.trans
    (by rw [h, map_zero, map_zero])))
  have hμ : u.2 = 0 := by
    apply delta_zero hr mem
    intro l
    have e : (heightNormals x l).comp ((z l).2.2 (u.1 l)) +
        (delta u.2 l).comp (z l).2.1 = 0 := congrArg (fun r => r.2 l) hz
    rw [zero, map_zero, comp_zero, zero_add] at e
    exact e
  exact hu ((congrArg vertical (show u = 0 from Prod.ext (funext zero) hμ)).trans (map_zero _))

end

/-! ## Generic fold of outer time among double height extrema -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets MixedFlagSites CriticalProjection

local notation "c" => chartAt V (M := M)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily FlagNormals CerfTest

local notation "U" => (Fin 2 → V)
local notation "Z" => (ℝ × U)
local notation "State" => (Z × Cov)
local notation "Vel" => (U × Cov)
local notation "Aux" => (Cov × Vel)
local notation "both" => (Embedding.refl (Fin 2))
variable {B : FlagFamily M} {q : B.multiple 2} {j : Fin 2 → M} {x : Cov}

/-- The fold condition at an immersed double point away from critical sheets (F l.587–601). -/
def Folds (B : FlagFamily M) (q : B.multiple 2) : Prop :=
  B.IsRegularMultipleAtTime q.val.1 q.val.2 →
  (∀ i, ¬B.IsBranch q.val.1 (q.val.2 i)) →
  (∀ i, ¬B.IsHeightCritical q.val.1 (q.val.2 i)) →
  ∀ x : Cov, (∀ i, (heightNormals x i).comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0) →
    Fold (critical B q.val.2) time (center q.val.2 q.val.2 q.val.1, x)

theorem folds_atlas (mem : ∀ i, q.val.2 i ∈ (c (j i)).source)
    (rank : ∀ a ∈ good,
      let row (z : Z × Aux) := augmented z.2 (sample B j z.1)
      row (center j q.val.2 q.val.1, a) = 0 →
        Surjective (fderiv ℝ row (center j q.val.2 q.val.1, a))) : Folds B q := by
  intro hr hi hc x hz
  let p := (center j q.val.2 q.val.1, x)
  let f := critical B j
  have hm (i) : p.1.2 i ∈ (c (j i)).target := (c (j i)).map_source (mem i)
  have hs := smooth_critical B j hm
  have h₀ : f p = 0 := by
    refine Prod.ext (funext fun i => sub_eq_zero.mpr ?_)
      (funext fun i => conormal_change (mem i) (hz i))
    let y (i) := (c (j i)).symm (c (j i) (q.val.2 i))
    have hy (i) : y i = q.val.2 i := (c (j i)).left_inv (mem i)
    change B.projection q.val.1 (y i.succ) = B.projection q.val.1 (y 0)
    rw [hy, hy]
    exact q.property.2 _ _
  apply (equation_change (pick := both) mem smooth_heightNormals hz).2
  apply fold_of_prolong (L := vertical) hs (fun w h => ⟨(w.1.2, w.2), Prod.ext
    (Prod.ext (Eq.symm h) rfl) rfl⟩) (by simp [FlagProjectionSpace, FlagSourcePlane,
      Module.finrank_prod, Module.finrank_pi_fintype, dual_finrank_eq])
  intro u hu h
  have sp := (speed_eq B j hm u).symm.trans h
  have good₀ : (x, u) ∈ good :=
    ⟨proper mem hr hi hu sp, height_normals_ne hc hz, joint hc hz⟩
  let π₀ (z : Z × Aux) : State × Vel := ((z.1, z.2.1), z.2.2)
  let row (z : Z × Aux) := augmented z.2 (sample B j z.1)
  let a := (p.1, x, u)
  have he : row =ᶠ[𝓝 a] prolong f vertical ∘ π₀ := by
    have hs := (show ContinuousAt Prod.fst a from continuousAt_fst).tendsto
    filter_upwards [hs.eventually (charts_near mem q.val.1)] with z h
    exact Prod.ext rfl (speed_eq B j (p := (z.1, z.2.1)) (fun i => (h i).1) z.2.2).symm
  have ht : row a = 0 := he.eq_of_nhds.trans (Prod.ext h₀ h)
  have hπ : ContDiff ℝ ∞ π₀ := by unfold π₀; fun_prop
  apply descend (g := π₀) (x := a) (hπ.differentiable (by simp) _)
    ((smooth_prolong hs vertical u).differentiableAt (by simp))
  rw [← he.fderiv_eq]
  exact rank _ good₀ ht

theorem ae_folds (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 5 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e cut a 1 Folds := by
  filter_upwards [ae_rank_atlas F e hb (k := 1) hd good augmented smooth_augmented
    full_augmented.lift] with a h
  intro hu B q hc act
  obtain ⟨j, mem, hr⟩ := h hu _ _ q.property.1 hc act
  exact folds_atlas mem hr

end

end ExoticS4.Movie.HeightCusp

namespace ExoticS4.Movie.HeightCusp

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace

/-! ## Folds on the actual extremum locus -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets CriticalProjection

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily FlagNormals CerfTest

local notation "Y" => (Fin 1 → Q)
local notation "Forms" => (Fin 2 → Dual)
local notation "Rows" => (Y × Forms)
local notation "both" => (Embedding.refl (Fin 2))
variable {B : FlagFamily M} {q : B.multiple 2} {x : Cov} (D : FlagDoubleTimeChart B q)

/-- The conormal equations in time-normalized double coordinates (F l.587–601). -/
def restricted (z : V × Cov) : Forms :=
  pairing B q.val.2 both heightNormals (chartMap D.chart z.1, z.2)

theorem restrict_fold (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2)
    (hz : ∀ i, (heightNormals x i).comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0)
    (hf : Fold (critical B q.val.2) time (center q.val.2 q.val.2 q.val.1, x)) :
    ContDiffAt ℝ ∞ (restricted D) (0, x) ∧ restricted D (0, x) = 0 ∧
    Fold (restricted D) ((fst ℝ ℝ ℝ).comp (fst ℝ V Cov)) (0, x) ∧
    ∀ u, fderiv ℝ (restricted D) (0, x) (0, u) = 0 → u = 0 := by
  let β (z : V × Cov) := (chartMap D.chart z.1, z.2)
  let a := ((0 : V), x)
  let p := (center q.val.2 q.val.2 q.val.1, x)
  let f := critical B q.val.2
  have e : β a = p := Prod.ext (chartMap_zero D.chart) rfl
  have hg : ContDiffAt ℝ ∞ (chartMap D.chart) 0 := D.chart.smooth
  have hb : ContDiffAt ℝ ∞ β a :=
    (hg.comp (f := Prod.fst) a contDiffAt_fst).prodMk contDiffAt_snd
  have db (v : V × Cov) :
      fderiv ℝ β a v = (fderiv ℝ (chartMap D.chart) 0 v.1, v.2) :=
    DFunLike.congr_fun (((hg.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.fst)
      a hasFDerivAt_fst).prodMk hasFDerivAt_snd).fderiv v
  have hf' : ContDiffAt ℝ ∞ f p := smooth_equation B _ _ _ smooth_heightNormals _ _
  have h₁ : ContDiffAt ℝ ∞ f (β a) := e.symm ▸ hf'
  have h₂ : ContDiffAt ℝ ∞ (restricted D) a := (h₁.comp a hb).snd
  have h₃ : restricted D a = 0 := by
    change pairing B _ _ _ (β a) = _
    rw [e]
    exact funext fun i => conormal_change (mem_chart_source _ _) (hz i)
  have h₄ : Injective (fderiv ℝ β a) := by
    intro v w he
    rw [db, db] at he
    exact Prod.ext (D.chart.immersion (Prod.mk.inj he).1) (Prod.mk.inj he).2
  let R (_ : V × Cov) (w : Forms) : Rows := (0, w)
  have hR : ContDiffAt ℝ ∞ (uncurry R) (a, 0) := contDiffAt_const.prodMk contDiffAt_snd
  have he : f ∘ β =ᶠ[𝓝 a] fun z => R z (restricted D z) := by
    filter_upwards [(show ContinuousAt Prod.fst a from continuousAt_fst).tendsto.eventually
      (chartMap_level D.chart)] with z hz
    exact Prod.ext hz rfl
  refine ⟨h₂, h₃, ?_, ?_⟩
  · change Fold f time p at hf
    rw [← e] at hf
    have ht : time ∘ β =ᶠ[𝓝 a] fun z => (fst ℝ ℝ ℝ).comp (fst ℝ V Cov) z + q.val.1 := by
      filter_upwards [(show ContinuousAt Prod.fst a from continuousAt_fst).tendsto.eventually
        D.time_eq] with z hz
      exact hz.trans (add_comm _ _)
    exact (hf.pull hb h₄ h₁ ht).of_action h₂ h₃ hR (fun _ => rfl) he
  · intro u hu
    have h : fderiv ℝ (f ∘ β) a (0, u) = 0 := by
      rw [he.fderiv_eq]
      exact (DFunLike.congr_fun ((hasFDerivAt_const (0 : Y) a).prodMk
        (h₂.differentiableAt (by simp)).hasFDerivAt).fderiv _).trans (Prod.ext rfl hu)
    rw [fderiv_comp _ (h₁.differentiableAt (by simp)) (hb.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, db, e] at h
    have hm (i) := mem_chart_source V (q.val.2 i)
    have hv : fderiv ℝ f p (vertical (0, u)) = 0 := by
      simp only [map_zero] at h
      exact h
    have hs := (speed_eq B _ (p := p) (fun i => mem_chart_target _ _) (0, u)).symm.trans hv
    apply delta_zero hr hm
    intro i
    have h' := congrArg (fun r => r.2 i) hs
    simp only [speedRows, Pi.zero_apply, map_zero, comp_zero, zero_add] at h'
    exact h'

end

/-! ## The cubic and unfolding tests at a double height cusp -/

section

open FlagFamily FlagNormals CerfTest

theorem cubic {H : V → ℝ} (h : ContDiffAt ℝ ∞ H 0)
    (hf : Fold (fibre H) (fst ℝ ℝ ℝ) 0) (hd : fderiv ℝ (fibre H) 0 ≠ 0)
    (hz : fibre H 0 = 0) (h₂ : iteratedDeriv 2 (fun r => H (0, r)) 0 = 0) :
    IsDoubleHeightCusp H := by
  have hs := smooth_fibre h
  have h₀ := hs.differentiableAt (by simp)
  have v : fderiv ℝ (fun r => fibre H (0, r)) 0 1 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one] at h₂
    exact h₂
  refine ⟨hz, h₂, ?_, ?_⟩
  · have h₃ := Fold.slice (t := 0) (x := (0 : ℝ)) hf hs one_ne_zero v 0
    rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDeriv_two_apply]
    rw [acc, map_zero, add_zero] at h₃
    exact h₃
  · intro hu
    have h₁ : fderiv ℝ (fibre H) 0 (1, 0) = 0 :=
      (DFunLike.congr_fun (fderiv_slice_left h₀) 1).symm.trans hu
    have h₂ : fderiv ℝ (fibre H) 0 (0, 1) = 0 :=
      (DFunLike.congr_fun (fderiv_slice_right h₀) 1).symm.trans v
    refine hd (ContinuousLinearMap.ext fun w => ?_)
    have hw : w = w.1 • ((1, 0) : V) + w.2 • ((0, 1) : V) := by ext <;> simp
    nth_rw 1 [hw]
    rw [map_add, map_smul, map_smul, h₁, h₂, smul_zero, smul_zero, zero_add, zero_apply]

end

/-! ## The Morse or cusp alternative on the double stratum -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily FlagNormals Confluence

local notation "Forms" => (Fin 2 → Dual)
local notation "vert" => ((0, 1) : V)
local notation "both" => (Embedding.refl (Fin 2))
variable {B : FlagFamily M} {q : B.multiple 2} {x : Cov} (D : FlagDoubleTimeChart B q)

theorem cusp (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2)
    (hi : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i))
    (hc : ∀ i, ¬B.IsHeightCritical q.val.1 (q.val.2 i))
    (hn : ExtremumRank B q both) (hf : Folds B q)
    (hz : fibre (D.chart.height B 0) 0 = 0)
    (h₂ : iteratedDeriv 2 (fun r => D.chart.height B 0 (0, r)) 0 = 0) :
    IsDoubleHeightCusp (D.chart.height B 0) := by
  have h := smooth_chart_height D.chart 0
  have hd : fderiv ℝ (fibre (D.chart.height B 0)) 0 ≠ 0 :=
    fibre_regular (pick := both) D.chart D (hr.isRegularMultiple (q := q))
      (by simp [FlagSourcePlane, Module.finrank_prod]) hr hc hn hz
      (r := id) contDiffAt_id rfl (Eventually.of_forall fun _ _ => rfl)
  refine cubic h ?_ hd hz h₂
  obtain ⟨x, hx⟩ := height_normals_of_singular hr
    (fun he => (still_iff_fibre_ne D hr).mp he hz)
  obtain ⟨hs, h₀, hf', hinj⟩ := restrict_fold D hr hx (hf hr hi hc x hx)
  let R (z : V × Cov) (w : Forms) := ∑ i, w i (fderiv ℝ (sources D.chart) z.1 vert i)
  have hR : ContDiffAt ℝ ∞ (uncurry R) (((0 : V), x), 0) := by
    let p := (((0 : V), x), (0 : Forms))
    have hh (i : Fin 2) : ContDiffAt ℝ ∞ (fun z : (V × Cov) × Forms =>
        z.2 i (fderiv ℝ (sources D.chart) z.1.1 vert i)) p :=
      ((contDiffAt_apply ℝ _ i _).comp p contDiffAt_snd).clm_apply
        ((contDiffAt_apply ℝ _ i _).comp p ((smooth_speed D.chart vert).comp
          (f := fun z : (V × Cov) × Forms => z.1.1) p contDiffAt_fst.fst))
    simp only [R, Fin.sum_univ_two]
    exact (hh 0).add (hh 1)
  have he : fibre (D.chart.height B 0) ∘ Prod.fst =ᶠ[𝓝 (0, x)]
      fun z => R z (restricted D z) := by
    have ht := (show ContinuousAt Prod.fst ((0 : V), x) from continuousAt_fst).tendsto
    filter_upwards [ht.eventually (fibre_pairing D)] with z hm
    exact (hm z.2).symm
  exact hf'.eliminate hs h₀ hR (fun _ => by simp [R]) he (smooth_fibre h) hd hinj
    (by simp [FlagProjectionSpace, FlagSourcePlane, Module.finrank_prod,
      Module.finrank_pi_fintype, dual_finrank_eq])

theorem ordinary (core : ∀ i, q.val.2 i ∈ B.core) (hs : q.val.1 ∈ Ioo (0 : ℝ) 1)
    (ho : B.IsNonexceptional q.val.1) (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2)
    (hi : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i))
    (hc : ∀ i, ¬B.IsHeightCritical q.val.1 (q.val.2 i))
    (hn : ExtremumRank B q both) (hf : Folds B q) :
    deriv (fun r => D.chart.height B 0 (0, r)) 0 ≠ 0 ∨
      iteratedDeriv 2 (fun r => D.chart.height B 0 (0, r)) 0 ≠ 0 := by
  by_cases hz : fibre (D.chart.height B 0) 0 = 0
  · exact .inr fun h₂ => no_exception (a := configuration q core) hs ho .doubleHeightCusp
      ⟨q, rfl, configuration_lists q core, fun i => ⟨hi i, hc i⟩, D, cusp D hr hi hc hn hf hz h₂⟩
  · exact .inl hz

end

end ExoticS4.Movie.HeightCusp
