module

public import ExoticS4.Lib.Movie.Completeness.Transversality.TimeFunction

/-! # Transversality of the conormal equations (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagNormals

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)

/-! ## Incidence with prescribed spatial conormals -/

section

open SpatialJets MixedFlagSites CriticalProjection

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily

variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "Y" => (Fin k → Q)

/-- The same Lagrange multiplier equations cover ordinary tangencies of
two stills, double confluences and folds of triple time (F l.587–601). -/
def rows (pick : I ↪ J) (N : X → I → Cov) (x : X) (z : J → Jet) : Y × (I → Dual) :=
  (incidenceRows k (fun i => (z i).1), fun i => (N x i).comp (z (pick i)).2.1)

theorem smooth_rows (pick : I ↪ J) (N : X → I → Cov) (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ (uncurry (rows pick N)) := by
  refine ((incidenceRows k).contDiff.comp (contDiff_pi.mpr fun i => ?_)).prodMk
    (contDiff_pi.mpr fun i => ?_)
  · fun_prop
  · exact (((contDiff_pi.mp hN i).comp contDiff_fst).clm_comp
      (((contDiff_apply ℝ _ (pick i)).comp contDiff_snd).snd.fst))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem full_rows (pick : I ↪ J) (N : X → I → Cov) :
    FullRows {x | ∀ i, N x i ≠ 0} (rows pick N) := by
  rintro x hx z hz ⟨y, l⟩
  obtain ⟨p, hp⟩ := incidenceRows_onto y
  choose e he using fun i => (ContinuousLinearMap.surjective_iff_ne_zero.mpr (hx i)) 1
  let D : J → DMap := extend pick (fun i => (l i).smulRight (e i)) 0
  have hD (i) : (N x i).comp (D (pick i)) = l i := by
    refine ContinuousLinearMap.ext fun u => ?_
    simp [D, pick.injective.extend_apply, he]
  let v : J → Jet := fun j => (p j, D j, 0)
  have h₁ : incidenceRows k (fun i => (z i).1) = 0 := congrArg Prod.fst hz
  have h₂ (i) : (N x i).comp (z (pick i)).2.1 = 0 := congrArg (fun q => q.2 i) hz
  refine ⟨v, fun _ _ _ => rfl, fun t => Prod.ext ?_ (funext fun i => ?_)⟩
  · change incidenceRows k ((fun i => (z i).1) + t • p) = t • y
    rw [map_add, map_smul, h₁, hp, zero_add]
  · change (N x i).comp ((z (pick i)).2.1 + t • D (pick i)) = t • l i
    rw [comp_add, comp_smul, h₂, hD, zero_add]

end

/-! ## The normal equations in moving source coordinates -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets CriticalProjection

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "c" => chartAt V (M := M)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily

variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "U" => (J → V)
local notation "Y" => (Fin k → Q)
local notation "Z" => (ℝ × U)

open ProjectionRank

/-- The conormals pulled back to their respective sources (F l.587–601). -/
def pairing (B : FlagFamily M) (j : J → M) (pick : I ↪ J)
    (N : X → I → Cov) (q : Z × X) (i : I) : Dual :=
  (N q.2 i).comp (slope B (j (pick i)) (q.1.1, q.1.2 (pick i)))

/-- The incidence equations together with the pulled-back conormals (F l.587–601). -/
def equation (B : FlagFamily M) (j : J → M) (pick : I ↪ J)
    (N : X → I → Cov) (q : Z × X) : Y × (I → Dual) :=
  (B.multipleDifference j q.1, pairing B j pick N q)

theorem smooth_equation (B : FlagFamily M) (j : J → M) (pick : I ↪ J)
    (N : X → I → Cov) (hN : ContDiff ℝ ∞ N) (s : ℝ) (x : X) :
    ContDiffAt ℝ ∞ (equation B j pick N) (center j j s, x) := by
  let p := (center j j s, x)
  refine ((B.contDiffAt_multipleDifference s j).comp p (f := Prod.fst)
    contDiffAt_fst).prodMk (contDiffAt_pi.mpr fun i => ?_)
  have h := smooth_slope B (j (pick i)) (x := (s, c (j (pick i)) (j (pick i))))
    (mem_chart_target _ _)
  have hn : ContDiff ℝ ∞ (fun q : Z × X => (q.1.1, q.1.2 (pick i))) :=
    contDiff_fst.fst.prodMk ((proj (R := ℝ) (φ := fun _ : J => V)
      (pick i)).contDiff.comp contDiff_fst.snd)
  exact ((contDiff_pi.mp hN i).comp contDiff_snd).contDiffAt.clm_comp
    (h.comp p (f := fun q : Z × X => (q.1.1, q.1.2 (pick i))) hn.contDiffAt)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem charts_near {j y : J → M} (mem : ∀ i, y i ∈ (c (j i)).source) (s : ℝ) :
    ∀ᶠ q : Z in 𝓝 (center j y s), ∀ i, q.2 i ∈ (c (j i)).target ∧
      (c (j i)).symm (q.2 i) ∈ (c (y i)).source := by
  refine eventually_all.mpr fun i => ?_
  have h : ContinuousAt (fun q : Z => q.2 i) (center j y s) :=
    (continuous_apply i).continuousAt.comp continuousAt_snd
  have hm := (c (j i)).map_source (mem i)
  have h' : (c (j i)).symm (c (j i) (y i)) ∈ (c (y i)).source := by
    rw [(c (j i)).left_inv (mem i)]
    exact mem_chart_source _ _
  exact (h.eventually_mem ((c (j i)).open_target.mem_nhds hm)).and
    ((((c (j i)).symm.continuousAt hm).comp (f := fun q : Z => q.2 i) h).eventually_mem
      ((c (y i)).open_source.mem_nhds h'))

end

/-! ## Regularity of conormal incidences in the standard charts -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets CriticalProjection

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)
local notation "c" => chartAt V (M := M)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily

variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "U" => (J → V)
local notation "Y" => (Fin k → Q)
local notation "Z" => (ℝ × U)

open ProjectionRank

theorem equation_change {B : FlagFamily M} {q : B.multiple (k + 1)}
    {j : J → M} (mem : ∀ i, q.val.2 i ∈ (c (j i)).source)
    {pick : I ↪ J} {N : X → I → Cov} (hN : ContDiff ℝ ∞ N) {x : X}
    (hz : ∀ i, (N x i).comp (B.projectedTangent q.val.1 (q.val.2 (pick i))) = 0) :
      let τ := (fst ℝ ℝ U).comp (fst ℝ Z X)
      (Surjective (fderiv ℝ (equation B j pick N) (center j q.val.2 q.val.1, x)) →
       Surjective (fderiv ℝ (equation B q.val.2 pick N) (center q.val.2 q.val.2 q.val.1, x))) ∧
      (CerfTest.Fold (equation B j pick N) τ (center j q.val.2 q.val.1, x) →
       CerfTest.Fold (equation B q.val.2 pick N) τ (center q.val.2 q.val.2 q.val.1, x)) := by
  let y := q.val.2
  let s := q.val.1
  let p := (center j y s, x)
  let e := center y y s
  let g (z : Z × X) := (coords y (back j z.1), z.2)
  let φ (i) := c (y i) ∘ (c (j i)).symm
  let R (z : Z × X) (v : Y × (I → Dual)) : Y × (I → Dual) :=
    (v.1, fun i => (v.2 i).comp (fderiv ℝ (φ (pick i)) (z.1.2 (pick i))))
  have h₀ (i : J) := mem_chart_source V (y i)
  have ep : g p = (e, x) := by
    change (coords y (back j (coords j (s, y))), x) = _
    rw [back_coords mem]
    rfl
  have hg : ContDiffAt ℝ ∞ g p := ((change_smooth (s := s) mem h₀).comp p
    (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd
  have hf : ContDiffAt ℝ ∞ (equation B y pick N) (g p) := by
    rw [ep]
    exact smooth_equation B y pick N hN s x
  have zero : equation B y pick N (g p) = 0 := by
    rw [ep]
    refine Prod.ext (difference_center q) (funext fun i => ?_)
    change (N x i).comp (slope B (y (pick i)) (s, c (y (pick i)) (y (pick i)))) = 0
    rw [slope_center]
    exact hz i
  have smooth : ContDiffAt ℝ ∞ (uncurry R) (p, 0) := by
    let W := (Z × X) × (Y × (I → Dual))
    refine contDiffAt_snd.fst.prodMk (contDiffAt_pi.mpr fun i => ?_)
    have d : ContDiffAt ℝ ∞ (fderiv ℝ (φ (pick i))) (c (j (pick i)) (y (pick i))) :=
      (EndpointWhitney.smooth_reading_transition (mem (pick i)) (h₀ (pick i))).fderiv_right
        (by simp)
    have hq : ContDiffAt ℝ ∞ (fun z : W => z.1.1.2 (pick i)) (p, 0) :=
      ((proj (R := ℝ) (φ := fun _ : J => V) (pick i)).contDiff.comp
        contDiff_fst.fst.snd).contDiffAt
    exact ((contDiffAt_apply ℝ _ i _).comp _ contDiffAt_snd.snd).clm_comp
      (d.comp (p, 0) (f := fun z : W => z.1.1.2 (pick i)) hq)
  have eq : equation B j pick N =ᶠ[𝓝 p] fun z => R z (equation B y pick N (g z)) := by
    have hs := (show ContinuousAt Prod.fst p from continuousAt_fst).tendsto
    filter_upwards [hs.eventually (charts_near mem s),
      hs.eventually (change_back (s := s) mem h₀)] with z hm he
    refine Prod.ext ?_ (funext fun i => ?_)
    · let f (w : ℝ × (J → M)) (i : Fin k) :=
        B.projection w.1 (w.2 i.succ) - B.projection w.1 (w.2 0)
      exact congrArg f he.symm
    · have h := slope_change B z.1.1 (hm (pick i)).1 (hm (pick i)).2
      exact congrArg (fun D : DMap => (N z.2 i).comp D) h
  constructor
  · intro hr
    have rank := rank_of_change (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp))
      zero (smooth.differentiableAt (by simp)) (fun _ => by ext <;> simp [R]) eq hr
    rw [ep] at rank
    exact rank
  · intro ht
    let r (z : Z × X) := (coords j (back y z.1), z.2)
    have hr : ContDiffAt ℝ ∞ r (e, x) := ((change_smooth (s := s) h₀ mem).comp (e, x)
      (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd
    have re : r (e, x) = p := by
      change (coords j (back y (coords y (s, y))), x) = _
      rw [back_coords h₀]
      rfl
    have inv : g ∘ r =ᶠ[𝓝 (e, x)] id := by
      have hs := (show ContinuousAt Prod.fst (e, x) from continuousAt_fst).tendsto
      filter_upwards [hs.eventually (charts_near h₀ s),
        hs.eventually (change_back (s := s) h₀ mem)] with z hm he
      refine Prod.ext ((congrArg (coords y) he).trans (Prod.ext rfl (funext fun i => ?_))) rfl
      exact (c (y i)).right_inv (hm i).1
    rw [ep] at hf zero
    exact CerfTest.Fold.change ht hg hr re inv (fun _ => rfl) hf zero smooth
      (fun _ => by ext <;> simp [R]) eq

theorem rank_change {B : FlagFamily M} {q : B.multiple (k + 1)}
    {j : J → M} (mem : ∀ i, q.val.2 i ∈ (c (j i)).source)
    {pick : I ↪ J} {N : X → I → Cov} (hN : ContDiff ℝ ∞ N) {x : X}
    (hz : ∀ i, (N x i).comp (B.projectedTangent q.val.1 (q.val.2 (pick i))) = 0)
    (hr : Surjective (fderiv ℝ (equation B j pick N) (center j q.val.2 q.val.1, x))) :
    Surjective (fderiv ℝ (equation B q.val.2 pick N)
      (center q.val.2 q.val.2 q.val.1, x)) :=
  (equation_change mem hN hz).1 hr

end

/-! ## Transversality of the conormal equations on the active set -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets MixedFlagSites CriticalProjection

local notation "c" => chartAt V (M := M)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily

variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Full rank for the incidence and all selected conormal equations on
the actual source tuple, in its standard charts (F l.599–601). -/
def Regular (B : FlagFamily M) (q : B.multiple (k + 1))
    (pick : I ↪ J) (N : X → I → Cov) : Prop :=
  ∀ x, (∀ i, N x i ≠ 0) →
    (∀ i, (N x i).comp (B.projectedTangent q.val.1 (q.val.2 (pick i))) = 0) →
    Surjective (fderiv ℝ (equation B q.val.2 pick N) (center q.val.2 q.val.2 q.val.1, x))

theorem ae_regular [FiniteDimensional ℝ X]
    (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 2 + 3 * k ≤ d)
    (pick : I ↪ J) (N : X → I → Cov) (hN : ContDiff ℝ ∞ N) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e cut a k fun B q => Regular B q pick N := by
  filter_upwards [ae_rank_atlas F e hb hd _ _ (smooth_rows pick N hN)
    (full_rows pick N).lift] with a h
  intro hu B q hc act x hx hz
  obtain ⟨j, mem, rank⟩ := h hu _ _ q.property.1 hc act
  apply rank_change mem hN hz
  have zero : equation B j pick N (center j q.val.2 q.val.1, x) = 0 := by
    refine Prod.ext (funext fun i => sub_eq_zero.mpr ?_)
      (funext fun i => conormal_change (mem _) (hz i))
    let z (i) := (c (j i)).symm (c (j i) (q.val.2 i))
    have eq (i) : z i = q.val.2 i := (c (j i)).left_inv (mem i)
    change B.projection q.val.1 (z i.succ) = B.projection q.val.1 (z 0)
    rw [eq, eq]
    exact q.property.2 _ _
  exact rank x hx zero

end

end ExoticS4.Movie.FlagNormals

/-! ## Restricting a system of equations to an immersed regular level -/

namespace ExoticS4.Movie.FlagNormals

open Set Function Filter
open scoped Manifold ContDiff Topology
open ContinuousLinearMap TauCeti

variable {E P U V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The tangent of an immersed chart of the expected dimension fills the
whole kernel of the defining equations (F l.587–601). -/
theorem tangent_range [FiniteDimensional ℝ U]
    {g : E → U} {f : U → V} {p : E}
    (hg : DifferentiableAt ℝ g p) (hi : Injective (fderiv ℝ g p))
    (hf : DifferentiableAt ℝ f (g p)) (hr : Surjective (fderiv ℝ f (g p)))
    (hz : f ∘ g =ᶠ[𝓝 p] fun _ => 0)
    (dim : Module.finrank ℝ V + Module.finrank ℝ E = Module.finrank ℝ U) :
    (fderiv ℝ g p).range = (fderiv ℝ f (g p)).ker := by
  have sub : (fderiv ℝ g p).range ≤ (fderiv ℝ f (g p)).ker := by
    rintro _ ⟨v, rfl⟩
    have he := (fderiv_comp p hf hg).symm.trans
      ((hz.fderiv_eq (𝕜 := ℝ)).trans (hasFDerivAt_const 0 p).fderiv)
    exact DFunLike.congr_fun he v
  apply Submodule.eq_of_le_of_finrank_le sub
  have h := (fderiv ℝ f (g p)).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hr, finrank_top] at h
  rw [LinearMap.finrank_range_of_inj hi]
  exact (Nat.add_left_cancel (h.trans dim.symm)).le

/-- If the full system is a submersion, the remaining rows are a
submersion in level coordinates with the auxiliary parameters left free
(F l.587–601). -/
theorem restrict_rank {g : E → U} {f : U → V} {h : U × P → Y} {p : E} {a : P}
    (hg : DifferentiableAt ℝ g p)
    (hf : DifferentiableAt ℝ f (g p)) (hh : DifferentiableAt ℝ h (g p, a))
    (hk : (fderiv ℝ g p).range = (fderiv ℝ f (g p)).ker)
    (hr : Surjective (fderiv ℝ (fun z : U × P => (f z.1, h z)) (g p, a))) :
    Surjective (fderiv ℝ (fun w : E × P => h (g w.1, w.2)) (p, a)) := by
  have d₁ := (hf.hasFDerivAt.comp (g p, a) hasFDerivAt_fst).prodMk hh.hasFDerivAt
  have ds := (hg.hasFDerivAt.comp (f := Prod.fst) (p, a) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have d₂ := hh.hasFDerivAt.comp (f := fun w : E × P => (g w.1, w.2)) (p, a) ds
  intro y
  obtain ⟨w, hw⟩ := hr (0, y)
  have he := (DFunLike.congr_fun d₁.fderiv w).symm.trans hw
  have hker : w.1 ∈ (fderiv ℝ f (g p)).ker := congrArg Prod.fst he
  rw [← hk] at hker
  obtain ⟨v, hv⟩ := hker
  refine ⟨(v, w.2), (DFunLike.congr_fun d₂.fderiv _).trans ?_⟩
  change fderiv ℝ h (g p, a) (fderiv ℝ g p v, w.2) = y
  exact (congrArg (fderiv ℝ h (g p, a)) (Prod.ext hv rfl : (_, w.2) = w)).trans
    (congrArg Prod.snd he)

end ExoticS4.Movie.FlagNormals

/-! ## Detecting the derivative of a vanishing conormal equation -/

namespace ExoticS4.Movie.FlagNormals

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane

open SpatialJets CriticalProjection

local notation "Dual" => (V →L[ℝ] ℝ)

open FlagFamily

variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A nonzero test vector paired with a regular system of vanishing
covectors gives a scalar regular equation (F l.599–601). -/
theorem nonzero_pairing {g : X → I → Dual} {v : X → I → V} {x : X}
    (hg : DifferentiableAt ℝ g x) (hz : g x = 0) (hr : Surjective (fderiv ℝ g x))
    (hv : ∀ i, DifferentiableAt ℝ (fun z => v z i) x) (hne : v x ≠ 0) :
    fderiv ℝ (fun z => ∑ i, g z i (v z i)) x ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, v x j ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨L, hL⟩ := unit_form hj
  let T (i : I) := (proj (R := ℝ) (φ := fun _ : I => Dual) i).comp (fderiv ℝ g x)
  have dg (i) : HasFDerivAt (fun z => g z i) (T i) x :=
    (proj (R := ℝ) (φ := fun _ : I => Dual) i).hasFDerivAt.comp x hg.hasFDerivAt
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (A := fun i z => g z i (v z i))
    fun i _ => differential_eval (dg i) (congrFun hz i) (hv i)
  obtain ⟨w, hw⟩ := hr (Pi.single j L)
  have he : fderiv ℝ (fun z => ∑ i, g z i (v z i)) x w = 1 := by
    rw [h.fderiv, _root_.sum_apply]
    change (∑ i, fderiv ℝ g x w i (v x i)) = 1
    rw [hw, Finset.sum_eq_single j]
    · simp [hL]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · simp
  exact fun hzero => one_ne_zero (he.symm.trans (DFunLike.congr_fun hzero w))

end ExoticS4.Movie.FlagNormals

/-! ## Lagrange multiplier equations restricted to a multiple stratum -/

namespace ExoticS4.Movie.FlagNormals

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets CriticalProjection

local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily

variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "U" => (J → V)
local notation "Z" => (ℝ × U)

open Confluence

variable {B : FlagFamily M} {q : B.multiple (k + 1)} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] (δ : FlagStratumChart (B.multiple (k + 1)) q W)

/-- Time and all source coordinates in an incidence chart (F l.587–601). -/
def chartMap (u : W) : Z := (δ.time u, sources δ u)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem chartMap_zero : chartMap δ 0 = center q.val.2 q.val.2 q.val.1 := by
  unfold chartMap Confluence.sources FlagStratumChart.time SpatialJets.center
  rw [δ.centered]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem chartMap_level : B.multipleDifference q.val.2 ∘ chartMap δ =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [eventually_all.mpr fun i : Fin k => projected_eq δ i.succ 0]
    with w hw
  exact funext fun i => sub_eq_zero.mpr (hw i)

theorem chartMap_range (hr : B.IsRegularMultiple q)
    (dim : 3 * k + Module.finrank ℝ W = 1 + (k + 1) * 2) :
    (fderiv ℝ (chartMap δ) 0).range =
      (fderiv ℝ (B.multipleDifference q.val.2) (center q.val.2 q.val.2 q.val.1)).ker := by
  rw [← chartMap_zero δ]
  apply tangent_range (g := chartMap δ) (f := B.multipleDifference q.val.2)
    (δ.smooth.differentiableAt (by simp)) δ.immersion
  · rw [chartMap_zero]
    exact (B.contDiffAt_multipleDifference q.val.1 q.val.2).differentiableAt (by simp)
  · rw [chartMap_zero]
    exact hr
  · exact chartMap_level δ
  · simp only [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod, Module.finrank_self,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
    omega

/-- On the stratum the incidence rows disappear. The conormal equations
still have full derivative rank in the remaining variables (F l.587–601). -/
theorem pairing_rank {pick : I ↪ J} {N : X → I → Cov} (hN : ContDiff ℝ ∞ N)
    (hr : B.IsRegularMultiple q) (dim : 3 * k + Module.finrank ℝ W = 1 + (k + 1) * 2)
    (h : Regular B q pick N) {x : X} (hn : ∀ i, N x i ≠ 0)
    (hz : ∀ i, (N x i).comp (B.projectedTangent q.val.1 (q.val.2 (pick i))) = 0) :
    let g (z : W × X) := pairing B q.val.2 pick N (chartMap δ z.1, z.2)
    DifferentiableAt ℝ g (0, x) ∧ g (0, x) = 0 ∧ Surjective (fderiv ℝ g (0, x)) := by
  have h₀ : ContDiffAt ℝ ∞ (chartMap δ) 0 := δ.smooth
  have hp : DifferentiableAt ℝ (pairing B q.val.2 pick N) (chartMap δ 0, x) := by
    rw [chartMap_zero]
    exact (smooth_equation B q.val.2 pick N hN _ _).snd.differentiableAt (by simp)
  refine ⟨hp.comp (0, x) (f := fun z : W × X => (chartMap δ z.1, z.2))
    (((h₀.differentiableAt (by simp)).comp (f := Prod.fst) ((0 : W), x) differentiableAt_fst).prodMk
      differentiableAt_snd), funext fun i => ?_, ?_⟩
  · change (N x i).comp (slope B (q.val.2 (pick i))
      ((chartMap δ 0).1, (chartMap δ 0).2 (pick i))) = 0
    rw [chartMap_zero]
    exact conormal_change (mem_chart_source _ _) (hz i)
  · have hk := chartMap_range δ hr dim
    rw [← chartMap_zero δ] at hk
    apply restrict_rank (h₀.differentiableAt (by simp)) _ hp hk
    · rw [chartMap_zero]
      exact h x hn hz
    · rw [chartMap_zero]
      exact (B.contDiffAt_multipleDifference _ _).differentiableAt (by simp)

end ExoticS4.Movie.FlagNormals
