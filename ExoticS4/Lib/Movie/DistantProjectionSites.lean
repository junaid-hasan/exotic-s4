module

public import ExoticS4.Lib.Movie.FlagProjectionRank
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import Mathlib.Data.Set.Card

/-!
# Separated projection sites on the relative family

F l.599–601. The projected values at distinct active sources can be tested in groups at a
single outer time. All groups use the same space-time polynomial, even near a source diagonal.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Function Set MeasureTheory TauCeti ContinuousLinearMap
open scoped ContDiff Topology Manifold

variable {ι J : Type*} [Fintype ι] [Fintype J] [Nonempty J] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => Fin 3 → FlagPolynomialCoefficients ι d

private def projectedValues (d : ℕ) (b : E → ℝ) (z : J → E) :
    (Fin 3 → FlagPolynomialCoefficients ι d) →L[ℝ] (J → FlagProjectionSpace) :=
  pi fun i =>
    let val (j : Fin 3) := (flagPolynomialEval d b (z i)).comp (proj j)
    (val 0).prod ((val 1).prod (val 2))

omit [Fintype J] [Nonempty J] in
private theorem values_apply_motion (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E)
    (b : E → ℝ) (a : P) (z : J → ℝ × FlagAmbientSpace) (i : J) :
    projectedValues d b (e ∘ z) a i = (projectedPolynomialMotion e b a (z i)).1 := by
  simp [projectedValues, projectedPolynomialMotion, Fin.sum_univ_three]

private theorem prescribe_values {b : E → ℝ} (hb : ContDiff ℝ ∞ b) {z : J → E}
    (hz : Injective z) (hactive : ∀ i, b (z i) ≠ 0) (budget : Fintype.card J ≤ d + 1)
    (w : J → ℝ) : ∃ a : FlagPolynomialCoefficients ι d, ∀ i, flagPolynomialEval d b (z i) a = w i :=
  have pos := Fintype.card_pos (α := J)
  let order := (Fintype.equivFinOfCardEq (α := J)
    (show Fintype.card J = (Fintype.card J - 1) + 1 by omega)).symm
  let ⟨a, ha⟩ := exists_flagPolynomialEval_sameJets (r := 0) (d := d) (by omega)
    (z ∘ order) (hz.comp order.injective) (hb.of_le (by simp)) (fun i => hactive (order i))
    (fun i _ => w (order i)) (fun _ => contDiffAt_const)
  ⟨a, fun i => by simpa [order] using (ha (order.symm i)).apply_eq⟩

/-- Interpolation of values through the cutoff. A frozen slot is permitted
exactly when its requested perturbation vanishes (F l.587–599). -/
private theorem prescribe_supported {b : E → ℝ} {z : J → E} (hz : Injective z)
    (budget : Fintype.card J ≤ d + 1) (w : J → ℝ) (off : ∀ i, b (z i) = 0 → w i = 0) :
    ∃ a : FlagPolynomialCoefficients ι d, ∀ i, flagPolynomialEval d b (z i) a = w i :=
  let ⟨a, ha⟩ := prescribe_values (b := fun _ => 1) contDiff_const hz (fun _ => one_ne_zero)
    budget (fun i => w i / b (z i))
  ⟨a, fun i =>
    have eqn : flagPolynomialEval d b (z i) a =
        b (z i) * flagPolynomialEval d (fun _ => 1) (z i) a := by simp [flagPolynomialEval]
    (eqn.trans (congrArg (b (z i) * ·) (ha i))).trans
      (if h : b (z i) = 0 then by simp [h, off i h] else mul_div_cancel₀ (w i) h)⟩

private theorem lift_values {b : E → ℝ} {z : J → E} (hz : Injective z)
    (budget : Fintype.card J ≤ d + 1) (w : J → FlagProjectionSpace)
    (off : ∀ i, b (z i) = 0 → w i = 0) : ∃ a : P, projectedValues d b z a = w :=
  let get := prescribe_supported (b := b) hz budget
  let ⟨a, ha⟩ := get (fun i => (w i).1) (fun i h => congrArg Prod.fst (off i h))
  let ⟨c, hc⟩ := get (fun i => (w i).2.1) (fun i h => congrArg (fun v => v.2.1) (off i h))
  let ⟨g, hg⟩ := get (fun i => (w i).2.2) (fun i h => congrArg (fun v => v.2.2) (off i h))
  ⟨![a, c, g], funext fun i => Prod.ext (ha i) (Prod.ext (hc i) (hg i))⟩

variable {R X : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Dimension and isolation at a zero of the measured equations. Isolation is
in the full ordered source product, with outer time allowed to vary. -/
def ProjectionFiberRegular {B : Type*} [TopologicalSpace B] (f : B → R) (time : B → ℝ) (q : B)
    (dim : ℕ) : Prop :=
  f q = 0 → Module.finrank ℝ R ≤ dim ∧
    (dim = Module.finrank ℝ R → (∀ᶠ u in 𝓝 q, f u = 0 → u = q) ∧
      ∃ clock : R → ℝ, DifferentiableAt ℝ clock 0 ∧ ∀ᶠ u in 𝓝 q, clock (f u) = time u)

omit [FiniteDimensional ℝ R] in
private theorem ProjectionFiberRegular.of_chart
    {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    {f : B → R} {g : C → R} {time : B → ℝ} {t : C → ℝ}
    {chart : B → C} {back : C → B} {x : B} {dim : ℕ}
    (h : ProjectionFiberRegular g t (chart x) dim) (hc : ContinuousAt chart x)
    (inv : ∀ᶠ u in 𝓝 x, back (chart u) = u)
    (eqn : ∀ᶠ u in 𝓝 x, g (chart u) = f u) (clock_eq : ∀ u, t (chart u) = time u) :
    ProjectionFiberRegular f time x dim := fun zero =>
  let atZero := h (eqn.self_of_nhds.trans zero)
  ⟨atZero.1, fun sq =>
    let ⟨iso, clock, deriv, reads⟩ := atZero.2 sq
    ⟨((hc.eventually iso).and (inv.and eqn)).mono fun _ ⟨hi, hu, he⟩ hz =>
        hu.symm.trans ((congrArg back (hi (he.trans hz))).trans inv.self_of_nhds),
      clock, deriv, ((hc.eventually reads).and eqn).mono fun u ⟨hu, he⟩ =>
        (congrArg clock he).symm.trans (hu.trans (clock_eq u))⟩⟩

private theorem smooth_projected_motion (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (a : P) :
    ContDiff ℝ ∞ (projectedPolynomialMotion e b a) :=
  ContDiff.sum fun i _ => (((contDiff_flagPolynomialEval d hb).comp e.contDiff).clm_apply
    (contDiff_const (c := a i))).smul contDiff_const

/-- The cutoff kills every jet of the physical displacement at a frozen point,
including on the boundary of the active set (F l.587–601). -/
theorem sameJetAt_projectedPolynomialMotion {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) (a : P) {n : ℕ} {q : ℝ × FlagAmbientSpace}
    (flat : SameJetAt ℝ n q (b ∘ e) (fun _ => 0)) :
    SameJetAt ℝ n q (projectedPolynomialMotion e b a) (fun _ => 0) :=
  let raw := projectedPolynomialMotion e (fun _ => 1) a
  have hr : ContDiff ℝ n raw := (smooth_projected_motion e contDiff_const a).of_le (by simp)
  have hc : ContDiff ℝ n (b ∘ e) := (hb.comp e.contDiff).of_le (by simp)
  have both := flat.prodMk (SameJetAt.refl raw q) hc.contDiffAt contDiffAt_const
    hr.contDiffAt hr.contDiffAt
  let scale (v : ℝ × FlagAmbientSpace) := v.1 • v.2
  have hs : ContDiff ℝ n scale := contDiff_fst.smul contDiff_snd
  have h := both.comp (SameJetAt.refl scale _) (hc.prodMk hr).contDiffAt
    (contDiff_const.prodMk hr).contDiffAt hs.contDiffAt hs.contDiffAt
  have fact : projectedPolynomialMotion e b a = fun z => (b ∘ e) z • raw z := funext fun z => by
    simp [raw, projectedPolynomialMotion, flagPolynomialEval, Finset.smul_sum,
      smul_smul, Finset.mul_sum, mul_assoc]
  by simpa only [fact, Function.comp_def, scale, zero_smul] using h

private theorem ae_regular_on_chart (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (budget : Fintype.card J ≤ d + 1)
    (L : (J → FlagProjectionSpace) →L[ℝ] R) (time : X →L[ℝ] ℝ)
    (z : X → J → ℝ × FlagAmbientSpace) (U : Set (X × P))
    (smooth : ∀ p ∈ U, ∀ i, ContDiffAt ℝ ∞ (z · i) p.1)
    (distinct : ∀ p ∈ U, Injective (z p.1))
    (lift : ∀ p ∈ U, ∀ y, ∃ v w, L w = y ∧ ∀ i,
      b (e (z p.1 i)) = 0 → w i =
        fderiv ℝ (fun q => ((z q i).2 + projectedPolynomialMotion e b p.2 (z q i)).1) p.1 v) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ x, (x, a) ∈ U →
      let G (q : X) := L (fun i => ((z q i).2 + projectedPolynomialMotion e b a (z q i)).1)
      ProjectionFiberRegular G time x (Module.finrank ℝ X) ∧
        (G x = 0 → ContDiffAt ℝ ∞ G x ∧ Surjective (fderiv ℝ G x)) := by
  let F (p : X × P) := L (fun i => (z p.1 i).2.1 + projectedValues d b (e ∘ z p.1) p.2 i)
  have hs (p : X × P) (hp : p ∈ U) : ContDiffAt ℝ ∞ F p :=
    L.contDiff.contDiffAt.comp p (contDiffAt_pi.mpr fun i =>
      let hz := (smooth p hp i).comp p contDiffAt_fst
      let val (j : Fin 3) := ((contDiff_flagPolynomialEval d hb).contDiffAt.comp p
        (e.contDiff.contDiffAt.comp p hz)).clm_apply
          (show ContDiffAt ℝ ∞ (fun t : X × P => t.2 j) p from
            ((proj (R := ℝ) (φ := fun _ : Fin 3 => FlagPolynomialCoefficients ι d) j).contDiff
              |>.contDiffAt).comp p contDiffAt_snd)
      hz.snd.fst.add ((val 0).prodMk ((val 1).prodMk (val 2))))
  have full (p : X × P) (hp : p ∈ U) : Surjective (fderiv ℝ F p) :=
    let V := projectedValues d b (e ∘ z p.1)
    have eqn : (fun a => F (p.1, a)) = fun a => L (fun i => (z p.1 i).2.1) + (L.comp V) a :=
      funext fun a => L.map_add (fun i => (z p.1 i).2.1) (V a)
    have hd := fderiv_slice_right ((hs p hp).differentiableAt (by simp))
    have he := (congrArg (fun f : P → R => fderiv ℝ f p.2) eqn).trans
      (((L.comp V).hasFDerivAt.const_add _).fderiv)
    let Z (q : X) (i : J) := ((z q i).2 + projectedPolynomialMotion e b p.2 (z q i)).1
    have hZ : DifferentiableAt ℝ Z p.1 := differentiableAt_pi.mpr fun i =>
      let hz := (smooth _ hp i).differentiableAt (by simp)
      (hz.snd.add (((smooth_projected_motion e hb p.2).differentiable (by simp) _).comp _ hz)).fst
    have eqZ : (fun q => F (q, p.2)) = L ∘ Z := funext fun q => by
      simp only [F, Z, values_apply_motion, Prod.fst_add, Function.comp_apply]
    have hx := (fderiv_slice_left ((hs p hp).differentiableAt (by simp))).symm.trans
      ((congrArg (fun f : X → R => fderiv ℝ f p.1) eqZ).trans
        (L.hasFDerivAt.comp _ hZ.hasFDerivAt).fderiv)
    fun y => by
      obtain ⟨v, w, hw, off⟩ := lift p hp y
      obtain ⟨c, hc⟩ := lift_values (e.injective.comp (distinct _ hp)) budget
        (w - fderiv ℝ Z p.1 v) (fun i hi => sub_eq_zero.mpr ((off i hi).trans
          (DFunLike.congr_fun ((hasFDerivAt_apply i _).comp _ hZ.hasFDerivAt).fderiv v)))
      have dx : fderiv ℝ F p (v, 0) = L (fderiv ℝ Z p.1 v) := DFunLike.congr_fun hx v
      have da : fderiv ℝ F p (0, c) = L (V c) := DFunLike.congr_fun (hd.symm.trans he) c
      refine ⟨(v, c), ?_⟩
      simpa only [Prod.mk_add_mk, add_zero, zero_add] using
        ((fderiv ℝ F p).map_add (v, 0) (0, c)).trans
          (by rw [dx, da, show V c = _ from hc, ← L.map_add,
            add_comm _ (w - _), sub_add_cancel, hw])
  have reg := ae_isRegularParameterOn Measure.addHaar (f := F) (U := U) (c := 0) (n := ∞)
    (fun p hp _ => hs p hp) (fun p hp _ => full p hp) (by simp)
  have eqn (a : P) (q : X) : F (q, a) = L (fun i =>
      ((z q i).2 + projectedPolynomialMotion e b a (z q i)).1) := by
    simp only [F, values_apply_motion, Prod.fst_add]
  exact reg.mono fun a ha x hx =>
    let smoothF := (hs (x, a) hx).comp x (contDiffAt_id.prodMk (contDiffAt_const (c := a)))
    have surj (hz : L (fun i =>
        ((z x i).2 + projectedPolynomialMotion e b a (z x i)).1) = 0) :
        Surjective (fderiv ℝ (fun q => F (q, a)) x) :=
      (fderiv_slice_left ((hs _ hx).differentiableAt (by simp))).symm ▸
        (isRegularParameterOn_iff.mp ha) x hx ((eqn a x).trans hz)
    ⟨fun hz =>
      have surj := surj hz
      ⟨LinearMap.finrank_le_finrank_of_surjective
          (f := (fderiv ℝ (fun q => F (q, a)) x).toLinearMap) surj, fun dim =>
        let ⟨T, hT⟩ := (isInvertible_iff_surjective_of_finrank_eq dim).mpr surj
        have hd : HasStrictFDerivAt (fun q => F (q, a)) (T : X →L[ℝ] R) x :=
          smoothF.hasStrictFDerivAt (hT.symm ▸ (smoothF.differentiableAt (by simp)).hasFDerivAt)
            (by simp)
        let clock := time ∘ hd.localInverse _ _ _
        ⟨hd.eventually_left_inverse.mono fun u hu zero => hu.symm.trans
          ((congrArg _ (((eqn a u).trans zero).trans ((eqn a x).trans hz).symm)).trans
            hd.localInverse_apply_image),
          clock, ((eqn a x).trans hz) ▸
            time.differentiableAt.comp _ hd.to_localInverse.differentiableAt,
          hd.eventually_left_inverse.mono fun u hu =>
            (congrArg clock (eqn a u)).symm.trans (congrArg time hu)⟩⟩,
    fun hz => by
      have g := surj hz
      have eG := funext (eqn a)
      rw [eG] at g
      exact ⟨eG ▸ (show ContDiffAt ℝ ∞ (fun q => F (q, a)) x from smoothF), g⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- On a frozen source the original projected tangent plane supplies exactly
the same velocities after displacement, even at the cutoff boundary (F l.587–601). -/
private theorem FlagFamily.frozen_projected_derivative (A : FlagFamily M)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (a : P)
    {s : ℝ} {p : M} (flat : SameJetAt ℝ 1 (s, A.embed s p) (b ∘ e) (fun _ => 0)) :
    mvfderiv 𝓘(ℝ, FlagSourcePlane) (fun u =>
      (A.embed s u + projectedPolynomialMotion e b a (s, A.embed s u)).1) p =
      mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.projection s) p := by
  let u := projectedPolynomialMotion e b a
  have zero : fderiv ℝ u (s, A.embed s p) = 0 :=
    ((sameJetAt_projectedPolynomialMotion hb e a flat).fderiv_eq le_rfl).trans (by simp)
  let φ := chartAt FlagSourcePlane p
  let g (v : FlagSourcePlane) := A.embed s (φ.symm v)
  have smooth : ContDiffAt ℝ ∞ g (φ p) :=
    ((contDiffOn_family_chart A.smooth p).contDiffAt
      ((isOpen_univ.prod φ.open_target).mem_nhds
        (show (s, φ p) ∈ univ ×ˢ φ.target from ⟨trivial, mem_chart_target _ _⟩))).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  have hg := (smooth.differentiableAt (by simp)).hasFDerivAt
  have du : HasFDerivAt (𝕜 := ℝ) u 0 (s, g (φ p)) := by
    rw [show g (φ p) = A.embed s p from congrArg (A.embed s) (φ.left_inv (mem_chart_source _ _))]
    exact zero ▸ ((smooth_projected_motion e hb a).differentiable (by simp) _).hasFDerivAt
  have motion := du.comp (φ p) ((hasFDerivAt_const s _).prodMk hg)
  have lift := (hg.add motion).fst
  rw [← fderiv_comp_chartAt_symm, ← fderiv_comp_chartAt_symm]
  exact lift.fderiv.trans (by simpa only [zero_comp, add_zero] using
    (hg.fst.fderiv.symm.trans (show fderiv ℝ (fun x => (g x).1) (φ p) =
    fderiv ℝ (A.projection s ∘ φ.symm) (φ p) from rfl)))

set_option maxHeartbeats 600000 in
-- Elaboration transfers the varying tuple of finite source charts to the physical product.
/-- Full derivative rank at each incidence in the standard source charts,
including rows supplied by the tangents of frozen sheets (F l.587–601). -/
theorem FlagFamily.ae_rank_projected_values_with_tangents (A : FlagFamily M)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (budget : Fintype.card J ≤ d + 1) (L : (J → FlagProjectionSpace) →L[ℝ] R) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ (s : ℝ) (x : J → M), Injective x →
      (∀ i, x i ∈ A.core) → (∀ y, ∃ w, L w = y ∧ ∀ i, b (e (s, A.embed s (x i))) = 0 →
        w i ∈ (mvfderiv 𝓘(ℝ, FlagSourcePlane) (fun u =>
          (A.embed s u + projectedPolynomialMotion e b a (s, A.embed s u)).1) (x i)).range) →
      let G (q : ℝ × (J → M)) := L (fun i =>
        let y := A.embed q.1 (q.2 i)
        (y + projectedPolynomialMotion e b a (q.1, y)).1)
      ProjectionFiberRegular G Prod.fst (s, x) (1 + 2 * Fintype.card J) ∧
        (G (s, x) = 0 → Surjective (fderiv ℝ (G ∘ ProjectionRank.back x)
          (ProjectionRank.coords x (s, x)))) := by
  classical
  let c := chartAt FlagSourcePlane (M := M)
  obtain ⟨t, _, cover⟩ := A.compact_core.elim_nhds_subcover (fun p => (c p).source)
    (fun p _ => (c p).open_source.mem_nhds (mem_chart_source _ _))
  let B := ℝ × (J → FlagSourcePlane)
  let src (j : J → t) (q : B) (i : J) := (c (j i)).symm (q.2 i)
  let z (j : J → t) (q : B) (i : J) := (q.1, A.embed q.1 (src j q i))
  let film (a : P) (s : ℝ) (u : M) :=
    (A.embed s u + projectedPolynomialMotion e b a (s, A.embed s u)).1
  let U (j : J → t) := {p : B × P | (∀ i, p.1.2 i ∈ (c (j i)).target) ∧
    Injective (src j p.1) ∧ ∀ y, ∃ w, L w = y ∧ ∀ i, b (e (z j p.1 i)) = 0 →
      w i ∈ (mvfderiv 𝓘(ℝ, FlagSourcePlane) (film p.2 p.1.1) (src j p.1 i)).range}
  have smooth (j : J → t) (p : B × P) (hq : p ∈ U j) (i : J) :
      ContDiffAt ℝ ∞ (z j · i) p.1 :=
    let q := p.1
    let φ := c (j i)
    have ho := isOpen_univ.prod φ.open_target
    have hc := (contDiffOn_family_chart A.smooth (j i : M)).contDiffAt
      (ho.mem_nhds (show (q.1, q.2 i) ∈ univ ×ˢ φ.target from ⟨trivial, hq.1 i⟩))
    contDiffAt_fst.prodMk (hc.comp q (contDiffAt_fst.prodMk
      ((proj (R := ℝ) (φ := fun _ : J => FlagSourcePlane) i).contDiff.contDiffAt.comp q
        contDiffAt_snd)))
  have hdim : Module.finrank ℝ B = 1 + 2 * Fintype.card J := by
    simp [B, FlagSourcePlane, Module.finrank_prod, Module.finrank_pi_fintype, Nat.mul_comm]
  have allCharts := ae_all_iff.mpr fun j : J → t => ae_regular_on_chart e hb budget L (fst ℝ ℝ _)
    (z j) (U j) (smooth j)
    (fun q hq _ _ h => hq.2.1 ((A.embedding q.1.1).injective (congrArg Prod.snd h)))
    (fun p hp y => by
      obtain ⟨w, hw, off⟩ := hp.2.2 y
      have vel (i : J) : ∃ v : FlagSourcePlane, b (e (z j p.1 i)) = 0 →
          fderiv ℝ (film p.2 p.1.1 ∘ (c (j i)).symm) (p.1.2 i) v = w i := by
        by_cases hi : b (e (z j p.1 i)) = 0
        · have member := off i hi
          have hs := (c (j i)).map_target (hp.1 i)
          have rangeEq := range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source
            (I := 𝓘(ℝ, FlagSourcePlane)) (f := film p.2 p.1.1) (a := (j i : M)) (x := src j p.1 i)
            (show src j p.1 i ∈ (extChartAt 𝓘(ℝ, FlagSourcePlane) (j i : M)).source from by
              simpa only [extChartAt_source] using hs)
          rw [rangeEq] at member
          obtain ⟨v, hv⟩ := member
          exact ⟨v, fun _ => by simpa [src, c, (c (j i)).right_inv (hp.1 i)] using hv⟩
        · exact ⟨0, fun h => (hi h).elim⟩
      choose v hv using vel
      refine ⟨(0, v), w, hw, fun i hi => ?_⟩
      let F (q : B) := ((z j q i).2 + projectedPolynomialMotion e b p.2 (z j q i)).1
      have hz := (smooth j p hp i).differentiableAt (by simp)
      have motion := (smooth_projected_motion e hb p.2).differentiable (by simp)
      have hF : DifferentiableAt ℝ F p.1 := (hz.snd.add ((motion _).comp _ hz)).fst
      let sheet := film p.2 p.1.1 ∘ (c (j i)).symm
      have hE : ContDiffAt ℝ ∞ (fun u => A.embed p.1.1 ((c (j i)).symm u)) (p.1.2 i) :=
        ((contDiffOn_family_chart A.smooth (j i : M)).contDiffAt
          ((isOpen_univ.prod (c (j i)).open_target).mem_nhds
            (show (p.1.1, p.1.2 i) ∈ univ ×ˢ (c (j i)).target from ⟨trivial, hp.1 i⟩))).comp _
            (contDiffAt_const.prodMk contDiffAt_id)
      have base := hE.differentiableAt (by simp)
      have sheetDiff : DifferentiableAt ℝ sheet (p.1.2 i) :=
        (base.add ((motion _).comp _ ((differentiableAt_const _).prodMk base))).fst
      have chain := sheetDiff.hasFDerivAt.comp p.1.2
        (proj (R := ℝ) (φ := fun _ : J => FlagSourcePlane) i).hasFDerivAt
      have eq := (fderiv_slice_right hF).symm.trans chain.fderiv
      exact (hv i hi).symm.trans (DFunLike.congr_fun eq v).symm)
  exact allCharts.mono fun a ha s x inj core active =>
    let pick i := mem_iUnion₂.mp (cover (core i))
    let j : J → t := fun i => ⟨(pick i).choose, (pick i).choose_spec.choose⟩
    have mem (i) : x i ∈ (c (j i)).source := (pick i).choose_spec.choose_spec
    let q : B := (s, fun i => c (j i) (x i))
    have eqSrc : src j q = x := funext fun i => (c (j i)).left_inv (mem i)
    have hu : (q, a) ∈ U j := ⟨fun i => (c (j i)).map_source (mem i), eqSrc.symm ▸ inj,
      by
        intro y
        obtain ⟨w, hw, off⟩ := active y
        exact ⟨w, hw, fun i => by
          change b (e (s, A.embed s (src j q i))) = 0 →
            w i ∈ (mvfderiv 𝓘(ℝ, FlagSourcePlane) (film a s) (src j q i)).range
          rw [eqSrc]
          exact off i⟩⟩
    let coords (v : ℝ × (J → M)) : B := (v.1, fun i => c (j i) (v.2 i))
    have tend (i : J) : ContinuousAt (fun v : ℝ × (J → M) => v.2 i) (s, x) :=
      (continuous_apply i).continuousAt.comp continuousAt_snd
    have hc : ContinuousAt coords (s, x) := continuousAt_fst.prodMk (continuousAt_pi.mpr
      fun i => (show ContinuousAt (fun v : ℝ × (J → M) => c (j i) (v.2 i)) (s, x) from
        ((c (j i)).continuousAt (mem i)).comp (f := fun v : ℝ × (J → M) => v.2 i) (tend i)))
    have back : ∀ᶠ v : ℝ × (J → M) in 𝓝 (s, x), src j (coords v) = v.2 :=
      (Filter.eventually_all.mpr fun i => (tend i).eventually
        ((c (j i)).eventually_left_inverse (mem i))).mono fun _ hi => funext hi
    ⟨hdim ▸ (ha j q hu).1.of_chart (chart := coords) (back := fun w => (w.1, src j w)) hc
      (back.mono fun _ he => Prod.ext rfl he)
      (back.mono fun v he => congrArg (fun y : J → M => L (fun i =>
        (A.embed v.1 (y i) + projectedPolynomialMotion e b a (v.1, A.embed v.1 (y i))).1)) he)
      (fun _ => rfl),
      fun hz => by
        let G (v : ℝ × (J → M)) := L (fun i => film a v.1 (v.2 i))
        let j' : J → M := fun i => j i
        have he : (G ∘ ProjectionRank.back j') q = 0 := by
          change G (s, src j q) = 0
          rw [eqSrc]
          exact hz
        have rank := (ha j q hu).2 he
        exact ProjectionRank.of_chart (s := s) (x := x) (j := j') (f := G) mem rank.1 rank.2⟩

/-- Dimension and isolation for linear equations on the projected
positions with both active and frozen sheets (F l.587–601). -/
theorem FlagFamily.ae_regular_projected_values_with_tangents (A : FlagFamily M)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (budget : Fintype.card J ≤ d + 1) (L : (J → FlagProjectionSpace) →L[ℝ] R) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ (s : ℝ) (x : J → M), Injective x →
      (∀ i, x i ∈ A.core) → (∀ y, ∃ w, L w = y ∧ ∀ i, b (e (s, A.embed s (x i))) = 0 →
        w i ∈ (mvfderiv 𝓘(ℝ, FlagSourcePlane) (fun u =>
          (A.embed s u + projectedPolynomialMotion e b a (s, A.embed s u)).1) (x i)).range) →
      ProjectionFiberRegular (fun q : ℝ × (J → M) => L (fun i =>
        let y := A.embed q.1 (q.2 i)
        (y + projectedPolynomialMotion e b a (q.1, y)).1)) Prod.fst (s, x)
          (1 + 2 * Fintype.card J) :=
  (A.ae_rank_projected_values_with_tangents e hb budget L).mono
    fun _ h s x inj core lift => (h s x inj core lift).1

/-- F l.599–601. Active values alone suffice when all residual rows can be
lifted with zero frozen velocity. -/
theorem FlagFamily.ae_regular_projected_values (A : FlagFamily M)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (budget : Fintype.card J ≤ d + 1) (L : (J → FlagProjectionSpace) →L[ℝ] R) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ (s : ℝ) (x : J → M), Injective x →
      (∀ i, x i ∈ A.core) → (∀ y, ∃ w, L w = y ∧ ∀ i, b (e (s, A.embed s (x i))) = 0 → w i = 0) →
      ProjectionFiberRegular (fun q : ℝ × (J → M) => L (fun i =>
        let y := A.embed q.1 (q.2 i)
        (y + projectedPolynomialMotion e b a (q.1, y)).1)) Prod.fst (s, x)
          (1 + 2 * Fintype.card J) :=
  (A.ae_regular_projected_values_with_tangents e hb budget L).mono fun _ h s x inj core lift =>
    h s x inj core fun y =>
      let ⟨w, hw, off⟩ := lift y
      ⟨w, hw, fun i hi => (off i hi).symm ▸ Submodule.zero_mem _⟩

/-- The two still coordinates and physical height in the chosen flag. -/
def flagCoordinate : Fin 3 → FlagProjectionSpace →L[ℝ] ℝ :=
  ![fst ℝ ℝ _, (fst ℝ ℝ ℝ).comp (snd ℝ ℝ _), (snd ℝ ℝ ℝ).comp (snd ℝ ℝ _)]

/-- For each coordinate choose an anchor for each source. Idempotence means
all members of a block use the same anchor. Different coordinates can use
different blocks, as when imposing a height tie at distant sites (F l.599–601). -/
abbrev ProjectionAnchors (k : ℕ) := Fin 3 → Fin k → Fin k

/-- One scalar difference for each non-anchor, with no row for the anchor itself. -/
abbrev ProjectionAnchors.Row {k : ℕ} (g : ProjectionAnchors k) :=
  {p : Fin 3 × Fin k // g p.1 p.2 ≠ p.2}

/-- Differences of the measured coordinates against their chosen anchors. -/
def projectionRows {k : ℕ} (g : ProjectionAnchors k) :
    (Fin k → FlagProjectionSpace) →L[ℝ] (g.Row → ℝ) :=
  let val (i : Fin k) := proj (R := ℝ) (φ := fun _ : Fin k => FlagProjectionSpace) i
  pi fun p => (flagCoordinate p.val.1).comp (val p.val.2 - val (g p.val.1 p.val.2))

/-- Lift partition rows by prescribing each non-anchor coordinate separately (F l.599–601). -/
theorem ProjectionAnchors.exists_row_lift {k : ℕ} (g : ProjectionAnchors k)
    (hg : ∀ j i, g j (g j i) = g j i) (y : g.Row → ℝ) :
    ∃ w, projectionRows g w = y ∧ ∀ i, (∀ j, g j i = i) → w i = 0 :=
  let read (j : Fin 3) (i : Fin k) := if h : g j i ≠ i then y ⟨(j, i), h⟩ else 0
  let w (i : Fin k) : FlagProjectionSpace := (read 0 i, read 1 i, read 2 i)
  have coord (j : Fin 3) (i : Fin k) : flagCoordinate j (w i) = read j i := by
    fin_cases j <;> rfl
  ⟨w, funext fun p => by
      simp [projectionRows, coord, read, p.property, hg _ _],
    fun i h => by simp [w, read, h]⟩

/-- Regularity of all coordinate partitions on the physical core, through the
interpolation degree budget. Frozen sources may serve as anchors. At equality
of dimensions the *ordered configuration* is isolated in the full continuation. -/
def RegularProjectionTies (project : ℝ → M → FlagProjectionSpace) (core : Set M)
    (active : ℝ → M → Prop) (d : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → k ≤ d + 1 → ∀ (g : ProjectionAnchors k), (∀ j i, g j (g j i) = g j i) →
    ∀ (s : ℝ) (x : Fin k → M), Injective x → (∀ i, x i ∈ core) →
    (∀ j i, g j i ≠ i → active s (x i)) →
    ProjectionFiberRegular (fun q : ℝ × (Fin k → M) =>
      projectionRows g (fun i => project q.1 (q.2 i)))
      Prod.fst (s, x) (1 + 2 * k)

/-- F l.587–601. A normal row may be reached using the physical tangent plane of
any frozen slot. On active slots the entire projected value can vary. -/
def RegularProjectionTiesWithTangents (project : ℝ → M → FlagProjectionSpace) (core : Set M)
    (active : ℝ → M → Prop) (d : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → k ≤ d + 1 → ∀ (g : ProjectionAnchors k),
    ∀ (s : ℝ) (x : Fin k → M), Injective x → (∀ i, x i ∈ core) →
    (∀ y, ∃ w, projectionRows g w = y ∧ ∀ i, ¬active s (x i) →
      w i ∈ (mvfderiv 𝓘(ℝ, FlagSourcePlane) (project s) (x i)).range) →
    ProjectionFiberRegular (fun q : ℝ × (Fin k → M) =>
      projectionRows g (fun i => project q.1 (q.2 i))) Prod.fst (s, x) (1 + 2 * k)

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- Non-anchor active slots alone can also supply all rows (F l.599–601). -/
theorem RegularProjectionTiesWithTangents.toRegularProjectionTies
    {project : ℝ → M → FlagProjectionSpace} {core : Set M} {active : ℝ → M → Prop}
    {d : ℕ} (h : RegularProjectionTiesWithTangents project core active d) :
    RegularProjectionTies project core active d := fun k hk budget g hg s x inj hc ha =>
  h k hk budget g s x inj hc fun y =>
    let ⟨w, hw, off⟩ := g.exists_row_lift hg y
    ⟨w, hw, fun i hi => (off i (fun j => by_contra fun hn => hi (ha j i hn))).symm ▸
      Submodule.zero_mem _⟩

/-- All partitions that can use frozen sheet tangents pass at almost every
common coefficient, simultaneously over the compact core (F l.587–601). -/
theorem FlagFamily.ae_regularProjectionTiesWithTangents (A : FlagFamily M)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {b : E → ℝ} (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ a : P ∂Measure.addHaar,
      RegularProjectionTiesWithTangents (fun s p =>
        (A.embed s p + projectedPolynomialMotion e b a (s, A.embed s p)).1)
        A.core (fun s p => b (e (s, A.embed s p)) ≠ 0) d :=
  ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => ae_all_iff.mpr fun budget =>
    ae_all_iff.mpr fun (g : ProjectionAnchors k) =>
      haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (A.ae_regular_projected_values_with_tangents e hb (d := d)
        (by simpa using budget) (projectionRows g)).mono
        fun a ha s x inj core lift => by
          simpa only [Fintype.card_fin] using ha s x inj core (fun y =>
            let ⟨w, hw, off⟩ := lift y
            ⟨w, hw, fun i hi => off i (not_not_intro hi)⟩)

/-- F l.587–601. All coordinate partitions, with varying arity, are tested on
one coefficient. This includes height ties across distant sites, equality of
full projections within a site, and overlaps of such tests. -/
theorem FlagFamily.ae_regularProjectionTies (A : FlagFamily M)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {b : E → ℝ} (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ a : P ∂Measure.addHaar,
      RegularProjectionTies (fun s p =>
        (A.embed s p + projectedPolynomialMotion e b a (s, A.embed s p)).1)
        A.core (fun s p => b (e (s, A.embed s p)) ≠ 0) d :=
  (A.ae_regularProjectionTiesWithTangents e hb).mono fun _ h => h.toRegularProjectionTies

/-- A further full-measure coefficient test can be imposed on the very same
relative embedding as the countable jet and projection tests (F l.587–601). -/
theorem FlagFamily.exists_relative_family_regularProjectionTiesWithTangents_and
    {I : Type*} [Countable I] (A : FlagFamily M) {r : ℕ} (C : I → FlagJetChart ι r d 3)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation)
    (extra : (E → ℝ) → P → Prop)
    (he : ∀ b, ContDiff ℝ ∞ b → support (b ∘ e) = W → ∀ᵐ a ∂Measure.addHaar, extra b a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : E → ℝ) (a : P) (A' : FlagFamily M), extra b a ∧
      (∀ i, IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a) ∧
      RegularProjectionTiesWithTangents A'.projection A'.core (fun s p => (s, A.embed s p) ∈ W) d ∧
      (∀ s p, (s, A.embed s p) ∉ W →
        mvfderiv 𝓘(ℝ, FlagSourcePlane) (A'.projection s) p =
          mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.projection s) p) ∧
      (∀ k ≤ 5, ∀ z, ‖iteratedFDeriv ℝ k (projectedPolynomialMotion e b a) z‖ < ε) ∧
      A'.core = A.core ∧
      (∀ s p, A'.embed s p = A.embed s p + projectedPolynomialMotion e b a (s, A.embed s p)) ∧
      (∀ s p, (s, A.embed s p) ∉ W → A'.embed s p = A.embed s p) ∧
      ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧ ∀ s ∈ T, A'.embed s = A.embed s := by
  let test b := {a : P | extra b a ∧
    (∀ i, IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a) ∧
    RegularProjectionTiesWithTangents (fun s p =>
      (A.embed s p + projectedPolynomialMotion e b a (s, A.embed s p)).1)
      A.core (fun s p => (s, A.embed s p) ∈ W) d ∧
    ∀ s p, (s, A.embed s p) ∉ W →
      mvfderiv 𝓘(ℝ, FlagSourcePlane) (fun u =>
        (A.embed s u + projectedPolynomialMotion e b a (s, A.embed s u)).1) p =
        mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.projection s) p}
  have good b (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = W)
      (flat : ∀ q ∉ W, ∀ n : ℕ, SameJetAt ℝ n q (b ∘ e) (fun _ => 0)) : ∀ᵐ a ∂Measure.addHaar,
      a ∈ test b :=
    ((he b hb hs).and ((FlagJetChart.ae_regular_atlas C e hb hs hW hR).and
      (show ∀ᵐ a : P ∂Measure.addHaar, _ from by
        simpa only [← hs, mem_support, comp_apply] using
          A.ae_regularProjectionTiesWithTangents (d := d) e hb))).mono fun a h =>
      ⟨h.1, h.2.1, h.2.2, fun s p hp => A.frozen_projected_derivative e hb a (flat _ hp 1)⟩
  obtain ⟨b, a, A', h, geom⟩ := A.exists_relative_polynomial_family e ho hc hend test
    good hε
  have eqn : A'.projection = fun s p =>
      (A.embed s p + projectedPolynomialMotion e b a (s, A.embed s p)).1 :=
    funext fun s => funext fun p => congrArg Prod.fst (geom.2.2.1 s p)
  exact ⟨b, a, A', h.1, h.2.1, eqn.symm ▸ geom.2.1.symm ▸ h.2.2.1, eqn.symm ▸ h.2.2.2, geom⟩

/-- The countable jet atlas and all coordinate-partition tests hold on one
displaced embedding. Each actual value test is derived from source charts;
only the extra atlas uses the supplied independent-jet ranks (F l.587–601). -/
theorem FlagFamily.exists_relative_family_regularProjectionTiesWithTangents
    {I : Type*} [Countable I] (A : FlagFamily M) {r : ℕ} (C : I → FlagJetChart ι r d 3)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : E → ℝ) (a : P) (A' : FlagFamily M),
      (∀ i, IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a) ∧
      RegularProjectionTiesWithTangents A'.projection A'.core (fun s p => (s, A.embed s p) ∈ W) d ∧
      (∀ s p, (s, A.embed s p) ∉ W →
        mvfderiv 𝓘(ℝ, FlagSourcePlane) (A'.projection s) p =
          mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.projection s) p) ∧
      (∀ k ≤ 5, ∀ z, ‖iteratedFDeriv ℝ k (projectedPolynomialMotion e b a) z‖ < ε) ∧
      A'.core = A.core ∧
      (∀ s p, A'.embed s p = A.embed s p + projectedPolynomialMotion e b a (s, A.embed s p)) ∧
      (∀ s p, (s, A.embed s p) ∉ W → A'.embed s p = A.embed s p) ∧
      ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧ ∀ s ∈ T, A'.embed s = A.embed s :=
  let ⟨b, a, A', _, h⟩ := A.exists_relative_family_regularProjectionTiesWithTangents_and
    C e ho hc hend hW hR (fun _ _ => True)
    (fun _ _ _ => Filter.Eventually.of_forall fun _ => trivial) hε
  ⟨b, a, A', h⟩

/-- The countable jet atlas and all coordinate-partition tests hold on one
displaced embedding. Each actual value test is derived from source charts;
only the extra atlas uses the supplied independent-jet ranks (F l.587–601). -/
theorem FlagFamily.exists_relative_family_regularProjectionTies
    {I : Type*} [Countable I] (A : FlagFamily M) {r : ℕ} (C : I → FlagJetChart ι r d 3)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : E → ℝ) (a : P) (A' : FlagFamily M),
      (∀ i, IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a) ∧
      RegularProjectionTies A'.projection A'.core (fun s p => (s, A.embed s p) ∈ W) d ∧
      (∀ k ≤ 5, ∀ z, ‖iteratedFDeriv ℝ k (projectedPolynomialMotion e b a) z‖ < ε) ∧
      A'.core = A.core ∧
      (∀ s p, A'.embed s p = A.embed s p + projectedPolynomialMotion e b a (s, A.embed s p)) ∧
      (∀ s p, (s, A.embed s p) ∉ W → A'.embed s p = A.embed s p) ∧
      ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧ ∀ s ∈ T, A'.embed s = A.embed s :=
  let ⟨b, a, A', charts, ties, _, geom⟩ :=
    A.exists_relative_family_regularProjectionTiesWithTangents C e ho hc hend hW hR hε
  ⟨b, a, A', charts, ties.toRegularProjectionTies, geom⟩

namespace ProjectionAnchors

/-- The kernel consists exactly of the requested physical coordinate equalities. -/
theorem rows_eq_zero_iff {k : ℕ} (g : ProjectionAnchors k) (v : Fin k → FlagProjectionSpace) :
    projectionRows g v = 0 ↔ ∀ j i, flagCoordinate j (v i) = flagCoordinate j (v (g j i)) :=
  ⟨fun h j i => if he : g j i = i then congrArg (fun k => flagCoordinate j (v k)) he.symm
    else sub_eq_zero.mp
    (show flagCoordinate j (v i) - flagCoordinate j (v (g j i)) = 0 from by
      simpa [projectionRows] using congrFun h ⟨(j, i), he⟩),
    fun h => funext fun p => by simp [projectionRows, h p.val.1 p.val.2]⟩

/-- The two groups of four may be at different movie heights (two MM10s). -/
def twoQuadruples : ProjectionAnchors 8 := fun _ i => if i < 4 then 0 else 4

/-- Two triples at the same movie height. The still coordinates can differ. -/
def tiedTriples : ProjectionAnchors 6 := fun j i => if j = 2 ∨ i < 3 then 0 else 3

/-- Two exchanges of disjoint pairs of triples at arbitrary heights. -/
def twoTripleExchanges : ProjectionAnchors 12 := fun j i =>
  if j = 2 then (if i < 6 then 0 else 6)
  else if i < 3 then 0 else if i < 6 then 3 else if i < 9 then 6 else 9

/-- Three distinct triple sites tied at one height. This is the shared-site
case for two exchanges. Listing the common triple once is essential. -/
def threeTiedTriples : ProjectionAnchors 9 := fun j i =>
  if j = 2 ∨ i < 3 then 0 else if i < 6 then 3 else 6

/-- One MM10 simultaneous with an exchange of two distant triples. -/
def quadrupleAndExchange : ProjectionAnchors 10 := fun j i =>
  if i < 4 then 0 else if j = 2 ∨ i < 7 then 4 else 7

end ProjectionAnchors

namespace RegularProjectionTies

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

variable {A : FlagFamily M} {active : ℝ → M → Prop} {d : ℕ}

/-- A partition with excess rows cannot occur on the measured family (F l.599–601). -/
theorem exclude (h : RegularProjectionTies A.projection A.core active d)
    {k : ℕ} (hk : 0 < k) (budget : k ≤ d + 1)
    (g : ProjectionAnchors k) (hg : ∀ j i, g j (g j i) = g j i)
    (excess : 1 + 2 * k < Fintype.card g.Row) {s : ℝ} {x : Fin k → M}
    (inj : Injective x) (core : ∀ i, x i ∈ A.core) (movable : ∀ j i, g j i ≠ i → active s (x i)) :
    projectionRows g (fun i => A.projection s (x i)) ≠ 0 := fun zero =>
  (not_le.mpr excess) (by simpa only [Module.finrank_fintype_fun_eq_card] using
    (h k hk budget g hg s x inj core movable zero).1)

/-- Two disjoint quadruples cannot occur at one outer time, even at different
heights. Slot 0 or 4 can be a protected sheet in its group (F l.599–601). -/
theorem no_two_quadruples (h : RegularProjectionTies A.projection A.core active d)
    (budget : 8 ≤ d + 1) {s : ℝ} {x : Fin 8 → M}
    (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (movable : ∀ i, i ≠ 0 → i ≠ 4 → active s (x i))
    (incident : ∀ i, A.projection s (x i) = A.projection s (x (if i < 4 then 0 else 4))) :
    False :=
  h.exclude (by decide) budget .twoQuadruples (by decide) (by decide) inj core
    (fun _ i hi => movable i (fun eq => hi (eq ▸ rfl)) (fun eq => hi (eq ▸ rfl)))
    ((ProjectionAnchors.rows_eq_zero_iff _ _).mpr fun j i =>
      congrArg (flagCoordinate j) (incident i))

/-- Five distinct active sources cannot project to a single point on the
selected physical family (F l.599–601). Source zero may be protected. -/
theorem no_five_at_one_site (h : RegularProjectionTies A.projection A.core active d)
    (budget : 5 ≤ d + 1) {s : ℝ} {x : Fin 5 → M} (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (movable : ∀ i, i ≠ 0 → active s (x i))
    (hit : ∀ i, A.projection s (x i) = A.projection s (x 0)) :
    False :=
  h.exclude (g := fun _ _ => 0) (by decide) budget (fun _ _ => rfl) (by decide) inj core
    (fun _ _ hi => movable _ hi.symm) ((ProjectionAnchors.rows_eq_zero_iff _ _).mpr
      fun c i => congrArg (flagCoordinate c) (hit i))

/-- At a common outer time two active quadruples have the same unordered
sources. Disjoint groups violate the joint row bound. An overlap in different
source sets produces an actual quintuple on their common projection (F l.599–601). -/
theorem quadruple_sources_eq (h : RegularProjectionTies A.projection A.core active d)
    (budget : 8 ≤ d + 1) {s : ℝ} {x y : Fin 4 → M} (hx : (s, x) ∈ A.multiple 4)
    (hy : (s, y) ∈ A.multiple 4) (cx : ∀ i, x i ∈ A.core) (cy : ∀ i, y i ∈ A.core)
    (ax : ∀ i, active s (x i)) (ay : ∀ i, active s (y i)) : range x = range y := by
  classical
  have common : A.projection s (x 0) = A.projection s (y 0) :=
    by_contra fun ne =>
      let u := Fin.append x y
      have dis : Injective u := Fin.append_injective_iff.mpr ⟨hx.1, hy.1, fun i j eq =>
        ne ((hx.2 0 i).trans ((congrArg (A.projection s) eq).trans (hy.2 j 0)))⟩
      have core : ∀ i, u i ∈ A.core := Fin.addCases
        (fun i => by simpa only [u, Fin.append_left] using cx i)
        (fun i => by simpa only [u, Fin.append_right] using cy i)
      have act : ∀ i, active s (u i) := Fin.addCases
        (fun i => by simpa only [u, Fin.append_left] using ax i)
        (fun i => by simpa only [u, Fin.append_right] using ay i)
      have first : u 0 = x 0 := rfl
      have second : u 4 = y 0 := rfl
      have rightIndex : ∀ i : Fin 4, ¬ Fin.natAdd 4 i < 4 := by decide
      h.no_two_quadruples budget dis core (fun i _ _ => act i) (fun i =>
        Fin.addCases (m := 4) (n := 4) (motive := fun i =>
          A.projection s (u i) = A.projection s (u (if i < 4 then 0 else 4)))
          (fun j => by simpa only [ite_eq_left (show Fin.castAdd 4 j < 4 from j.isLt), first,
            u, Fin.append_left] using hx.2 j 0)
          (fun j => by simpa only [ite_eq_right (rightIndex j), second,
            u, Fin.append_right] using hy.2 j 0) i)
  have sub : range y ⊆ range x := fun _ ⟨j, hj⟩ => hj ▸ by_contra fun out =>
    let w := Fin.cons (y j) x
    have core : ∀ i, w i ∈ A.core := Fin.cases (cy j) cx
    have act : ∀ i, active s (w i) := Fin.cases (ay j) ax
    h.no_five_at_one_site (by omega) (Fin.cons_injective_of_injective out hx.1) core
      (fun i _ => act i) (Fin.cases rfl (fun i => (hx.2 i 0).trans (common.trans (hy.2 0 j))))
  exact (eq_of_subset_of_ncard_le sub (by
    simp only [ncard_range_of_injective hx.1, ncard_range_of_injective hy.1, le_refl])
    (finite_range x)).symm

/-- The separation assertion of GM.3 restricted to measured all-active MM10
events on the compact core. Reordering the four participating sheets leaves
the exceptional point unchanged (F l.599–601). -/
theorem quadruple_eq_of_time_eq (h : RegularProjectionTies A.projection A.core active d)
    (budget : 8 ≤ d + 1) {p q : ExceptionalPoint A} (hp : p.kind = .quadruple)
    (hq : q.kind = .quadruple) (time : p.parameter = q.parameter)
    (ap : ∀ i ∈ p.sources, active p.parameter i) (aq : ∀ i ∈ q.sources, active q.parameter i) :
    p = q := by
  obtain ⟨⟨s, height, sources, nonempty, core, heights⟩, interval, kind, evt⟩ := p
  obtain ⟨⟨t, height', sources', _, core', heights'⟩, _, kind', evt'⟩ := q
  change kind = .quadruple at hp
  change kind' = .quadruple at hq
  change s = t at time
  subst kind kind' t
  obtain ⟨⟨⟨sx, x⟩, hx⟩, ex, lx, _⟩ := evt
  obtain ⟨⟨⟨sy, y⟩, hy⟩, ey, ly, _⟩ := evt'
  change sx = s at ex
  change sy = s at ey
  have sxset : (sources : Set M) = range x := lx.1
  have syset : (sources' : Set M) = range y := ly.1
  have xin (i) : x i ∈ (sources : Set M) := sxset.symm ▸ mem_range_self i
  have yin (i) : y i ∈ (sources' : Set M) := syset.symm ▸ mem_range_self i
  have rangeEq := h.quadruple_sources_eq (s := s) (x := x) (y := y) budget (ex ▸ hx) (ey ▸ hy)
    (fun i => core (xin i)) (fun i => core' (yin i))
    (fun i => ap _ (xin i)) (fun i => aq _ (yin i))
  have sets : sources = sources' := Finset.coe_injective (sxset.trans (rangeEq.trans syset.symm))
  subst sources'
  obtain ⟨i, hi⟩ := nonempty
  have hh := (heights i hi).symm.trans (heights' i hi)
  cases hh
  rfl

/-- At a tie of two distinct triple sites, the simultaneous vertical and
horizontal incidences isolate the actual ordered tuple in the full source
product. All nearby ordered tuples are tested, including other core cuts
and choices of the neighbourhoods of the two sites (F l.599–601). -/
theorem isolated_triple_exchange (h : RegularProjectionTies A.projection A.core active d)
    (budget : 6 ≤ d + 1) {s : ℝ} {x : Fin 6 → M} (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (movable : ∀ i, i ≠ 0 → active s (x i)) :
    let eqn (z : ℝ × (Fin 6 → M)) := projectionRows .tiedTriples (fun i => A.projection z.1 (z.2 i))
    eqn (s, x) = 0 → ∀ᶠ z in 𝓝 (s, x), eqn z = 0 → z = (s, x) := fun zero =>
  ((h 6 (by decide) budget .tiedTriples (by decide) s x inj core
    (fun j i hi => movable i (fun eq => hi (eq ▸
      show ProjectionAnchors.tiedTriples j 0 = 0 by simp [ProjectionAnchors.tiedTriples]))) zero).2
    (by rw [Module.finrank_fintype_fun_eq_card]; decide)).1

private def tripleGapRows : ℝ →L[ℝ] (ProjectionAnchors.tiedTriples.Row → ℝ) :=
  pi fun p => if p.val.1 = 2 ∧ 3 ≤ p.val.2 then ContinuousLinearMap.id ℝ ℝ else 0

private theorem triple_rows (u v : FlagProjectionSpace) :
    projectionRows .tiedTriples (fun i => if i < 3 then u else v) =
      tripleGapRows (v.2.2 - u.2.2) := by
  funext ⟨⟨j, i⟩, hi⟩
  by_cases hj : j = 2 <;> by_cases hl : i < 3 <;>
    simp [projectionRows, ProjectionAnchors.tiedTriples, tripleGapRows, hj, hl,
      not_lt.mp, not_le_of_gt, flagCoordinate]

/-- On two continued triples on the selected family, the physical height
difference has a simple zero. Only continuity of the source tracks and
differentiability of their scalar height difference are used. This supplies
the transverse height test for an R3–R3 exchange (F l.599–601). -/
theorem transverse_triple_exchange (h : RegularProjectionTies A.projection A.core active d)
    (budget : 6 ≤ d + 1) {s : ℝ} (x : ℝ → Fin 6 → M) (cont : ContinuousAt x s)
    (inj : Injective (x s)) (core : ∀ i, x s i ∈ A.core) (movable : ∀ i, i ≠ 0 → active s (x s i))
    (triples : ∀ᶠ t in 𝓝 s, ∀ i, A.projection t (x t i) =
      if i < 3 then A.projection t (x t 0) else A.projection t (x t 3)) :
    let gap t := A.height t (x t 3) - A.height t (x t 0)
    gap s = 0 → DifferentiableAt ℝ gap s → deriv gap s ≠ 0 := by
  let gap t := A.height t (x t 3) - A.height t (x t 0)
  let eqn (z : ℝ × (Fin 6 → M)) := projectionRows .tiedTriples (fun i => A.projection z.1 (z.2 i))
  have measured : ∀ᶠ t in 𝓝 s, eqn (t, x t) = tripleGapRows (gap t) :=
    triples.mono fun t ht => (congrArg (projectionRows .tiedTriples) (funext ht)).trans
      (triple_rows _ _)
  change gap s = 0 → DifferentiableAt ℝ gap s → deriv gap s ≠ 0
  intro zero smooth
  have reg := h 6 (by decide) budget .tiedTriples (by decide) s (x s) inj core
    (fun j i hi => movable i (fun eq => hi (eq ▸
      show ProjectionAnchors.tiedTriples j 0 = 0 by simp [ProjectionAnchors.tiedTriples])))
    (measured.self_of_nhds.trans ((congrArg tripleGapRows zero).trans tripleGapRows.map_zero))
  obtain ⟨clock, derivClock, reads⟩ := (reg.2
    (by rw [Module.finrank_fintype_fun_eq_card]; decide)).2
  let read := clock ∘ tripleGapRows
  have inverse : read ∘ gap =ᶠ[𝓝 s] id :=
    (((continuousAt_id.prodMk cont).eventually reads).and measured).mono fun _ ⟨hc, hm⟩ =>
      (congrArg clock hm).symm.trans hc
  have hd : DifferentiableAt ℝ read (gap s) :=
    (((congrArg tripleGapRows zero).trans tripleGapRows.map_zero).symm ▸ derivClock).comp
      (gap s) tripleGapRows.differentiableAt
  exact fun hz => one_ne_zero ((deriv_id s).symm.trans (inverse.deriv_eq.symm.trans
    ((deriv_comp s hd smooth).trans (by rw [hz, mul_zero]))))

/-- The source counts for overlaps of pure triple exchanges. All three are
excluded by `exclude` on their respective active configurations (F l.599–601). -/
theorem excess_simultaneous_triple_sites :
    1 + 2 * 9 < Fintype.card ProjectionAnchors.threeTiedTriples.Row ∧
    1 + 2 * 10 < Fintype.card ProjectionAnchors.quadrupleAndExchange.Row ∧
    1 + 2 * 12 < Fintype.card ProjectionAnchors.twoTripleExchanges.Row := by decide

end RegularProjectionTies

end ExoticS4.Movie
