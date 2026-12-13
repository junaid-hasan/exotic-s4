module

public import ExoticS4.Lib.Movie.MixedFlagSites
public import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Morse height on physical endpoint perturbations

F l.587–601. Almost every common polynomial displacement makes the actual
source height Morse at the active points of either endpoint. The ambient
polynomial can be sampled at a fixed time tag to give the same spatial
map at both ends.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EndpointMorseHeight

open Function Set Filter MeasureTheory TauCeti
open scoped ContDiff Manifold Topology

local notation "V" => FlagSourcePlane
local notation "Ambient" => FlagAmbientSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {ι : Type*} [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

/-- Height of the actual spatial polynomial displacement at a prescribed
slice (F l.587–598). The tag identifies the coefficient slice. -/
def height (F : FlagFamily M) (s tag : ℝ) (e : (ℝ × Ambient) ≃L[ℝ] E)
    (b : E → ℝ) (a : P) (p : M) : ℝ :=
  F.height s p + flagPolynomialEval d b (e (tag, F.embed s p)) (a 2)

private theorem local_morse (F : FlagFamily M) (s tag : ℝ) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (budget : 1 ≤ d) (j : M) :
    ∃ U ∈ 𝓝 j, ∀ᵐ a : P ∂Measure.addHaar, ∀ p ∈ U, b (e (tag, F.embed s p)) ≠ 0 →
      p ∈ criticalPoints 𝓘(ℝ, V) (height F s tag e b a) →
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, V) (height F s tag e b a) p :=
  let c := chartAt V j
  let f := F.embed s ∘ c.symm
  have sf : ContDiffOn ℝ ∞ f c.target := fun v hv =>
    have h := (contDiffOn_family_chart F.smooth j).contDiffAt
      ((isOpen_univ.prod c.open_target).mem_nhds (x := (s,v)) ⟨trivial,hv⟩)
    (h.comp (f := fun u : V => (s,u)) v (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have src := mem_chart_source V j
  let ⟨g, sg, _, agree⟩ := exists_contDiff_extension_near_compact sf c.open_target
    (isCompact_singleton (x := c j)) (singleton_subset_iff.mpr (c.map_source src))
  let ⟨O, sub, op, center⟩ := mem_nhds_iff.mp (agree (c j) (mem_singleton _))
  let track (v : V) := e (tag, g v)
  let H (v : V) := (g v).1.2.2
  let active := {v : V | v ∈ O ∧ v ∈ c.target ∧ b (track v) ≠ 0}
  have st : ContDiff ℝ ∞ track := e.contDiff.comp (contDiff_const.prodMk sg)
  have immersed (v : V) (hv : v ∈ active) : Injective (fderiv ℝ track v) :=
    have same : g =ᶠ[𝓝 v] f := (op.eventually_mem hv.1).mono fun _ hu => sub hu
    have inj := same.fderiv_eq (𝕜 := ℝ) ▸ F.injective_embed_in_readingChart s j v hv.2.1
    have D := e.hasFDerivAt.comp v ((hasFDerivAt_const tag v).prodMk
      (sg.differentiable (by simp) v).hasFDerivAt)
    D.fderiv.symm ▸ fun _ _ eq => inj (congrArg Prod.snd (e.injective eq))
  let pre := c.source ∩ c ⁻¹' O
  have near : pre ∈ 𝓝 j := inter_mem (c.open_source.mem_nhds src)
    ((c.continuousAt src).preimage_mem_nhds (op.mem_nhds center))
  ⟨pre, near, (ae_morse_flagPolynomial_on_immersedSource budget (2 : Fin 3) hb
    st sg.fst.snd.snd active immersed (fun _ hv => hv.2.2)).mono fun a good p hp act crit =>
    let x := c p
    have eqn : (fun v => H v + flagPolynomialEval d b (track v) (a 2)) =ᶠ[𝓝 x]
        (height F s tag e b a) ∘ c.symm :=
      (op.eventually_mem hp.2).mono fun v hv => congrArg
        (fun y : Ambient => y.1.2.2 + flagPolynomialEval d b (e (tag,y)) (a 2)) (sub hv)
    have gx : g x = F.embed s p := (sub hp.2).trans (congrArg (F.embed s) (c.left_inv hp.1))
    have hx : x ∈ active := ⟨hp.2, c.map_source hp.1, by simpa only [track, gx] using act⟩
    have loc := isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
      (I := 𝓘(ℝ, V)) (f := height F s tag e b a)
      (IsManifold.chart_mem_maximalAtlas j) hp.1
    have zero := (mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
      (I := 𝓘(ℝ, V)) (IsManifold.chart_mem_maximalAtlas j) hp.1).mp
      (mem_criticalPoints.mp crit)
    loc.mpr ((hasNondegenerateCriticalPointsOn_iff.mp good hx
      ((eqn.fderiv_eq (𝕜 := ℝ)).trans zero)).congr_of_eventuallyEq eqn)⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
private theorem smooth_height (F : FlagFamily M) (s tag : ℝ) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (a : P) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ (height F s tag e b a) :=
  have sf := F.smooth.comp (f := fun p : M => (s, p)) (contMDiff_const.prodMk contMDiff_id)
  have pol := ((contDiff_flagPolynomialEval d hb).clm_apply (contDiff_const (c := a 2))).comp
    (e.contDiff.comp (contDiff_const.prodMk contDiff_id))
  (contDiff_fst.snd.snd.contMDiff.comp sf).add (pol.contMDiff.comp sf)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
private theorem frozen_jet (F : FlagFamily M) (s tag : ℝ) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (a : P) (p : M)
    (flat : SameJetAt ℝ 2 (e (tag, F.embed s p)) b (fun _ => 0)) :
    let c := chartAt V p
    SameJetAt ℝ 2 (c p) (height F s tag e b a ∘ c.symm) (F.height s ∘ c.symm) :=
  let c := chartAt V p
  let x := c p
  let f := F.embed s ∘ c.symm
  let z (u : V) := e (tag, f u)
  have sf : ContDiffAt ℝ 2 f x := ((F.smooth.contMDiffAt.comp (f := fun u : M => (s,u)) p
    (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt_comp_chartAt_symm).of_le (by simp)
  have sz : ContDiffAt ℝ 2 z x := e.contDiff.contDiffAt.comp x (contDiffAt_const.prodMk sf)
  have center : z x = e (tag, F.embed s p) :=
    congrArg (fun y => e (tag, F.embed s y)) (c.left_inv (mem_chart_source V p))
  let raw (u : V) := flagPolynomialEval d (fun _ => 1) (z u) (a 2)
  let scale (q : V × ℝ) := (f q.1).1.2.2 + q.2 * raw q.1
  have sr : ContDiffAt ℝ 2 raw x :=
    ((contDiff_flagPolynomialEval d contDiff_const).of_le (by simp)).contDiffAt.comp x sz
      |>.clm_apply contDiffAt_const
  have sc : ContDiffAt ℝ 2 scale (x, b (z x)) :=
    (sf.fst.snd.snd.comp (f := Prod.fst) (x, b (z x)) contDiffAt_fst).add
      (contDiffAt_snd.mul (sr.comp (f := Prod.fst) (x, b (z x)) contDiffAt_fst))
  have hj := (show SameJetAt ℝ 2 (z x) b (fun _ => 0) from center.symm ▸ flat).coordChange
    (h := z) (a := scale) (hb.of_le (by simp)).contDiffAt contDiffAt_const sz sc
  by simpa [scale, raw, z, f, height, FlagFamily.height, FlagFamily.projection, flagPolynomialEval,
    Function.comp_def] using hj

/-- The actual displaced height is Morse on the compact core for almost every
polynomial coefficient. At the protected frontier only the original height
needs to be Morse, and the cutoff must have zero two-jet (F l.596–601). -/
theorem ae_morseOn (F : FlagFamily M) (s tag : ℝ) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (budget : 1 ≤ d)
    (flat : ∀ p ∈ F.core, b (e (tag, F.embed s p)) = 0 →
      SameJetAt ℝ 2 (e (tag, F.embed s p)) b (fun _ => 0))
    (frozen : IsMorseOn 𝓘(ℝ, V) (F.height s) {p ∈ F.core | b (e (tag, F.embed s p)) = 0}) :
    ∀ᵐ a : P ∂Measure.addHaar, IsMorseOn 𝓘(ℝ, V) (height F s tag e b a) F.core := by
  classical
  choose U near good using local_morse F s tag e hb budget
  obtain ⟨T, _, cover⟩ := F.compact_core.elim_nhds_subcover U (fun p _ => near p)
  exact (ae_all_iff.mpr (fun j : T => good j)).mono fun a ha =>
    (isMorseOn_iff_criticalPoints).mpr ⟨(smooth_height F s tag e hb a).contMDiffOn,
      fun p hp crit => by
        by_cases off : b (e (tag, F.embed s p)) = 0
        · let c := chartAt V p
          let x := c p
          have hj := frozen_jet F s tag e hb a p (flat p hp off)
          have zero := (mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
            (I := 𝓘(ℝ, V)) (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source V p)).mp
            (mem_criticalPoints.mp crit)
          have old : p ∈ criticalPoints 𝓘(ℝ, V) (F.height s) := mem_criticalPoints.mpr
            ((mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
              (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source V p)).mpr
                ((hj.fderiv_eq (by decide)).symm.trans zero))
          have key := (isMorseOn_iff_criticalPoints.mp frozen).2 p ⟨hp,off⟩ old
          rw [isManifoldNondegenerateCriticalPoint_iff, extChartAt_model_symm_eq_chartAt_symm,
            extChartAt_model_apply_eq_chartAt_apply] at key ⊢
          exact ⟨((smooth_height F s tag e hb a).contMDiffAt.contDiffAt_comp_chartAt_symm).of_le
            (by simp), zero, (hj.fderiv.fderiv_eq le_rfl).symm ▸ key.isInvertible⟩
        · obtain ⟨j, hj, mem⟩ := mem_iUnion₂.mp (cover hp)
          exact ha ⟨j,hj⟩ p mem off crit⟩

/-- Morse height gives the isolated-critical-point field of an ordinary slice,
also at a point of the boundary of the compact core (F l.587–601). -/
theorem isolated_height_critical {F : FlagFamily M} {s : ℝ}
    (morse : IsMorseOn 𝓘(ℝ, V) (F.height s) F.core) {p : M} (hp : p ∈ F.core)
    (crit : F.IsHeightCritical s p) :
    ∀ᶠ q in 𝓝 p, F.IsHeightCritical s q → q = p := by
  have nondeg := (isMorseOn_iff_criticalPoints.mp morse).2 p hp
    (mem_criticalPoints_iff_mfderiv_eq_zero.mpr crit)
  filter_upwards [eventually_nhdsWithin_iff.mp nondeg.eventually_notMem_criticalPoints]
    with q h hq
  exact by_contra fun ne => h ne (mem_criticalPoints_iff_mfderiv_eq_zero.mpr hq)

/-- On a surface every Morse point has one of the two signatures
used by the flag classification (F l.587–601). -/
theorem signature {f : V → ℝ} {x : V} (nd : IsNondegenerateCriticalPoint f x) :
    FlagDefinite f x ∨ FlagIndefinite f x := by
  let Q := hessianQuadraticForm f x
  have rad : Q.radical = ⊥ := nd.hessianQuadraticForm_nondegenerate.radical_eq_bot
  have diag (v : V) : flagHessian f x v = Q v := by
    simp [flagHessian, iteratedFDeriv_two_apply, Q, hessianQuadraticForm_apply]
  by_cases neg : ∃ v, Q v < 0
  · by_cases pos : ∃ v, 0 < Q v
    · exact Or.inr (by simpa only [FlagIndefinite, diag] using And.intro neg pos)
    · have weak : ∀ v, 0 ≤ (-Q) v := fun v => by simpa using le_of_not_gt (fun h => pos ⟨v,h⟩)
      have strong := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot (-Q)).mpr
        ⟨(QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mp weak, by simpa using rad⟩
      exact Or.inl (Or.inr fun v hv => by simpa [diag] using strong v hv)
  · have weak : ∀ v, 0 ≤ Q v := fun v => le_of_not_gt (fun h => neg ⟨v,h⟩)
    have strong := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q).mpr
      ⟨(QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mp weak, rad⟩
    exact Or.inl (Or.inl fun v hv => (diag v).symm ▸ strong v hv)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
/-- Away from the branch locus a Morse critical point is an ordinary
singleton, with definite or indefinite Hessian in the physical source chart
(F l.587–601). -/
theorem regularSingle_of_morse {F : FlagFamily M} {s : ℝ}
    (morse : IsMorseOn 𝓘(ℝ, V) (F.height s) F.core) {p : M} (hp : p ∈ F.core)
    (crit : F.IsHeightCritical s p) (imm : ¬F.IsBranch s p) :
    FlagConfiguration.regularSingle (A := F) s p := by
  have key := (isMorseOn_iff_criticalPoints.mp morse).2 p hp
    (mem_criticalPoints_iff_mfderiv_eq_zero.mpr crit)
  rw [isManifoldNondegenerateCriticalPoint_iff, extChartAt_model_symm_eq_chartAt_symm,
    extChartAt_model_apply_eq_chartAt_apply] at key
  exact Or.inl ⟨crit, imm, signature key⟩

end ExoticS4.Movie.EndpointMorseHeight
