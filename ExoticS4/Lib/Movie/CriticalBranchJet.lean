module

public import ExoticS4.Lib.Movie.FlagSourceJetTransversality
public import ExoticS4.Lib.Movie.FlagGeneric
public import ExoticS4.Lib.Movie.EndpointWhitney
public import ExoticS4.Lib.Movie.MixedFlagSites
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# The height Hessian along a projected branch kernel

F l.587–601. On an immersed movie chart an active polynomial moves all
three projected coordinates. The height-critical, projected-kernel and
null-curvature equations have five independent rows on outer time, two
source coordinates and one slope.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.CriticalBranchJet

open Filter Function MeasureTheory Set TauCeti ContinuousLinearMap
open scoped ContDiff Topology Manifold

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "X" => (S × ℝ)
local notation "J" => SymmetricJet ℝ S ℝ 2
local notation "Z" => (Fin 1 → Fin 3 → J)
local notation "Y" => (V × V × ℝ)
private abbrev Raw := (n : Fin 3) → S [×n.val]→L[ℝ] ℝ

private def dir (swap : Bool) (t : ℝ) : S := (0, if swap then (t,1) else (1,t))

private def jetEval (n : Fin 3) (v : S) : J →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ _ ℝ (fun _ : Fin n.val => v)).comp
    ((proj (R := ℝ) (φ := fun i : Fin 3 => S [×i.val]→L[ℝ] ℝ) n).comp
      (SymmetricJet.toJets ℝ S ℝ 2))

private def rows (v : S) : Z →L[ℝ] Y :=
  let read (i n : Fin 3) (w : S) := (jetEval n w).comp
    ((proj (R := ℝ) (φ := fun _ : Fin 3 => J) i).comp (proj (0 : Fin 1)))
  ((read 0 1 v).prod (read 1 1 v)).prod
    (((read 2 1 (0,1,0)).prod (read 2 1 (0,0,1))).prod (read 2 2 v))

private def spatialX : S →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (snd ℝ ℝ V)
private def spatialY : S →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ V)

private def prescribe (L U : S →L[ℝ] ℝ) (q : ℝ) : J :=
  let lin := (continuousMultilinearCurryFin1 ℝ S ℝ).symm L
  let quad := (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 2 ℝ).compContinuousLinearMap (fun _ => U)
  symmetrizeJets ℝ S ℝ 2 ((Pi.single (1 : Fin 3) lin + Pi.single (2 : Fin 3) (q • quad)) : Raw)

private theorem prescribed_first (L U : S →L[ℝ] ℝ) (q : ℝ) (w : S) :
    jetEval 1 w (prescribe L U q) = L w := by
  change SymmetricJet.toJets ℝ S ℝ 2 (prescribe L U q) 1 (fun _ => w) = _
  simp [prescribe, toJets_symmetrizeJets_apply]

private theorem prescribed_second (L U : S →L[ℝ] ℝ) (q : ℝ) (w : S) (h : U w = 1) :
    jetEval 2 w (prescribe L U q) = q := by
  change SymmetricJet.toJets ℝ S ℝ 2 (prescribe L U q) 2 (fun _ => w) = _
  simp [prescribe, toJets_symmetrizeJets_apply, h]

private theorem onto_rows (swap : Bool) (t : ℝ) : Surjective (rows (dir swap t)) := by
  let U := if swap then spatialY else spatialX
  have unit : U (dir swap t) = 1 := by cases swap <;> rfl
  rintro ⟨⟨x,y⟩,⟨u,v⟩,q⟩
  let H := u • spatialX + v • spatialY
  refine ⟨fun _ => ![prescribe (x • U) U 0, prescribe (y • U) U 0, prescribe H U q], ?_⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) ?_)
  · exact (prescribed_first (x • U) U 0 _).trans (by simp [unit])
  · exact (prescribed_first (y • U) U 0 _).trans (by simp [unit])
  · exact (prescribed_first H U q _).trans (by simp [H, spatialX, spatialY])
  · exact (prescribed_first H U q _).trans (by simp [H, spatialX, spatialY])
  · exact prescribed_second H U q _ unit

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

private theorem smooth_first {z : T} {F : T → S [×1]→L[ℝ] ℝ} {v : T → S}
    (hF : ContDiffAt ℝ ∞ F z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun w => F w (fun _ => v w)) z := by
  let C := (continuousMultilinearCurryFin1 ℝ S ℝ).toContinuousLinearEquiv
  have h := (C.contDiff.contDiffAt.comp z hF).clm_apply hv
  simpa only [C, comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    continuousMultilinearCurryFin1_apply, Fin.snoc_zero] using h

private theorem smooth_second {z : T} {F : T → S [×2]→L[ℝ] ℝ} {v : T → S}
    (hF : ContDiffAt ℝ ∞ F z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun w => F w (fun _ => v w)) z := by
  let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => S) ℝ).toContinuousLinearEquiv
  have h := smooth_first ((C.contDiff.contDiffAt.comp z hF).clm_apply hv) hv
  simpa only [C, comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    continuousMultilinearCurryLeftEquiv_apply,
    show ∀ w : S, Fin.cons w (fun _ : Fin 1 => w) = (fun _ : Fin 2 => w) from
      fun w => Fin.cons_self_tail (fun _ : Fin 2 => w)] using h

private def baseRows (f : Fin 3 → S → ℝ) (swap : Bool) (x : X) : Y :=
  let d (i : Fin 3) (n : ℕ) (w : S) := iteratedFDeriv ℝ n (f i) x.1 (fun _ => w)
  ((d 0 1 (dir swap x.2), d 1 1 (dir swap x.2)),
    (d 2 1 (0,1,0), d 2 1 (0,0,1)), d 2 2 (dir swap x.2))

private theorem smooth_R {f : Fin 3 → S → ℝ} (swap : Bool) (p : X × Z)
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) p.1.1) : ContDiffAt ℝ ∞
      (fun z : X × Z => baseRows f swap z.1 + rows (dir swap z.1.2) z.2) p := by
  have hdir : ContDiffAt ℝ ∞ (fun z : X × Z => dir swap z.1.2) p := by
    cases swap <;> simp only [dir, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have dif (i : Fin 3) (n : Fin 3) : ContDiffAt ℝ ∞
      (fun z : X × Z => iteratedFDeriv ℝ n.val (f i) z.1.1) p :=
    ((hf i).iteratedFDeriv_right (by simp)).comp p contDiffAt_fst.fst
  have jet (i n : Fin 3) : ContDiffAt ℝ ∞
      (fun z : X × Z => SymmetricJet.toJets ℝ S ℝ 2 (z.2 0 i) n) p :=
    ((proj (R := ℝ) (φ := fun k : Fin 3 => S [×k.val]→L[ℝ] ℝ) n).comp
      ((SymmetricJet.toJets ℝ S ℝ 2).comp ((proj (R := ℝ) (φ := fun _ : Fin 3 => J) i).comp
        (proj (R := ℝ) (φ := fun _ : Fin 1 => Fin 3 → J) 0)))).contDiff.contDiffAt.comp p
        contDiffAt_snd
  exact (((smooth_first (dif 0 1) hdir).prodMk (smooth_first (dif 1 1) hdir)).prodMk
    (((smooth_first (dif 2 1) contDiffAt_const).prodMk (smooth_first (dif 2 1)
      contDiffAt_const)).prodMk
      (smooth_second (dif 2 2) hdir))).add
    (((smooth_first (jet 0 1) hdir).prodMk (smooth_first (jet 1 1) hdir)).prodMk
      (((smooth_first (jet 2 1) contDiffAt_const).prodMk (smooth_first (jet 2 1)
        contDiffAt_const)).prodMk (smooth_second (jet 2 2) hdir)))

variable {ι : Type*} [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

/-- The three actual projected coordinate functions on the immersed source
track after the common polynomial displacement (F l.587–601). -/
def perturbed (f : Fin 3 → S → ℝ) (e : S → E) (b : E → ℝ) (a : P) (j : Fin 3) : S → ℝ :=
  f j + fun x => flagPolynomialEval d b (e x) (a j)

private theorem ae_no_slope_zero (f : Fin 3 → S → ℝ) (e : S → E) {b : E → ℝ}
    (hb : ContDiff ℝ ∞ b) (budget : 2 ≤ d) (U : Set S)
    (he : ∀ x ∈ U, ContDiffAt ℝ ∞ e x) (hf : ∀ x ∈ U, ∀ j, ContDiffAt ℝ ∞ (f j) x)
    (hi : ∀ x ∈ U, Injective (fderiv ℝ e x)) (active : ∀ x ∈ U, b (e x) ≠ 0) (sw : Bool) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ x : X, x.1 ∈ U →
      baseRows (perturbed f e b a) sw x ≠ 0 := by
  let R (z : X × Z) := baseRows f sw z.1 + rows (dir sw z.1.2) z.2
  let track (_ : Fin 1) := e
  let nodes (x : X) (_ : Fin 1) := x.1
  let D := {z : X × P | z.1.1 ∈ U}
  have reg := ae_regular_flagSourceEquation (k := 0) (r := 2) (by simpa using budget)
    hb track nodes R D (fun _ _ _ => contDiffAt_fst) (fun _ hz _ => he _ hz)
    (fun _ hz _ => hi _ hz) (fun _ _ i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm)
    (fun _ hz _ => active _ hz) (fun z hz _ => by
      let y := flagSourcePullback 2 track (nodes z.1)
        (flagConfigurationJets 2 d b (fun _ : Fin 1 => e z.1.1) z.2)
      let w := (z.1, y)
      have smooth : ContDiffAt ℝ ∞ R w := smooth_R sw w (hf _ hz)
      refine ⟨smooth, ?_⟩
      let L := rows (dir sw z.1.2)
      have dRight : HasFDerivAt (fun v => R (z.1,v)) L y :=
        L.hasFDerivAt.const_add (baseRows f sw z.1)
      have slice := fderiv_slice_right (smooth.differentiableAt (by simp))
      exact Surjective.of_comp (g := inr ℝ X Z) (show Surjective ((fderiv ℝ R w).comp (inr ℝ X Z))
        from slice ▸ dRight.fderiv.symm ▸ onto_rows sw z.1.2))
  apply reg.mono
  intro a good x hx zero
  let jets := flagSourcePullback 2 track (nodes x)
    (flagConfigurationJets 2 d b (fun _ : Fin 1 => e x.1) a)
  have eqn (i : Fin 3) (n : Fin 3) (v : S) :
      iteratedFDeriv ℝ n.val (perturbed f e b a i) x.1 (fun _ => v) =
        iteratedFDeriv ℝ n.val (f i) x.1 (fun _ => v) + jetEval n v (jets 0 i) := by
    have pol := ((contDiff_flagPolynomialEval d hb).contDiffAt.comp _ (he _ hx)).clm_apply
      (contDiffAt_const (c := a i))
    have sum := iteratedFDeriv_add_apply ((hf _ hx i).of_le (by simp : (n.val : ℕ∞ω) ≤ ∞))
      (pol.of_le (by simp : (n.val : ℕ∞ω) ≤ ∞))
    have read := congrFun (flagSourcePullback_derivatives (r := 2) track (nodes x)
      hb a 0 i (he _ hx)) n
    exact (congrArg (fun m : S [×n.val]→L[ℝ] ℝ => m (fun _ => v)) sum).trans
      (congrArg (_ + ·) (congrArg (fun m : S [×n.val]→L[ℝ] ℝ => m (fun _ => v)) read).symm)
  have hit : R (x, jets) = 0 :=
    (Prod.ext (Prod.ext (eqn 0 1 _) (eqn 1 1 _)) (Prod.ext (Prod.ext (eqn 2 1 _) (eqn 2 1 _))
      (eqn 2 2 _)) : baseRows (perturbed f e b a) sw x = R (x,jets)).symm.trans zero
  have onto := (isRegularParameterOn_iff.mp good) x (show (x,a) ∈ D from hx) hit
  have dim := LinearMap.finrank_le_finrank_of_surjective (f := _) onto
  norm_num [FlagSourcePlane, Module.finrank_prod] at dim

/-- In physical spacetime chart coordinates, every nonzero pure spatial
projection kernel at a height critical point is non-null for the height
Hessian (F l.599–601, MM12/13). -/
def KernelRegular (g : Fin 3 → S → ℝ) (x : S) : Prop :=
  (∀ v : V, fderiv ℝ (g 2) x (0,v) = 0) → ∀ v : V, v ≠ 0 →
    (∀ i : Fin 3, fderiv ℝ (g i) x (0,v) = 0) →
      iteratedFDeriv ℝ 2 (g 2) x (fun _ => (0,v)) ≠ 0

/-- Degree two suffices to achieve the actual non-null kernel Hessian on
the entire active immersed source chart. No moving critical or branch
tracks need be supplied (F l.587–601). -/
theorem ae_kernelRegular (f : Fin 3 → S → ℝ) (e : S → E) {b : E → ℝ}
    (hb : ContDiff ℝ ∞ b) (budget : 2 ≤ d) (U : Set S)
    (he : ∀ x ∈ U, ContDiffAt ℝ ∞ e x) (hf : ∀ x ∈ U, ∀ j, ContDiffAt ℝ ∞ (f j) x)
    (hi : ∀ x ∈ U, Injective (fderiv ℝ e x)) (active : ∀ x ∈ U, b (e x) ≠ 0) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ x ∈ U, KernelRegular (perturbed f e b a) x := by
  have allSlopes := ae_all_iff.mpr fun sw => ae_no_slope_zero f e hb budget U he hf hi active sw
  apply allSlopes.mono
  intro a ha x hx gradient v hv kernel zero
  let g := perturbed f e b a
  have normalized : ∃ (sw : Bool) (t c : ℝ), dir sw t = c • ((0,v) : S) := by
    by_cases h : v.1 = 0
    · have hv₂ : v.2 ≠ 0 := fun hz => hv (Prod.ext h hz)
      exact ⟨true, 0, v.2⁻¹, by ext <;> simp [dir,h,hv₂]⟩
    · exact ⟨false, v.1⁻¹ * v.2, v.1⁻¹, by ext <;> simp [dir,h]⟩
  obtain ⟨sw,t,c,eq⟩ := normalized
  apply ha sw (x,t) hx
  have slope (j : Fin 3) : fderiv ℝ (g j) x (dir sw t) = 0 := by
    rw [eq, map_smul, kernel, smul_zero]
  have hess : iteratedFDeriv ℝ 2 (g 2) x (fun _ => dir sw t) = 0 := by
    rw [eq, ContinuousMultilinearMap.map_smul_univ _ (fun _ => c) (fun _ => (0,v)), zero, smul_zero]
  exact Prod.ext (Prod.ext ((iteratedFDeriv_one_apply _).trans (slope 0))
    ((iteratedFDeriv_one_apply _).trans (slope 1)))
    (Prod.ext (Prod.ext ((iteratedFDeriv_one_apply _).trans (gradient (1,0)))
      ((iteratedFDeriv_one_apply _).trans (gradient (0,1)))) hess)

-- On a time slice the joint Hessian on two pure spatial directions is the spatial Hessian.
private def spatialRegular (f : Fin 3 → V → ℝ) (x : V) : Prop :=
  fderiv ℝ (f 2) x = 0 → ∀ v : V, v ≠ 0 → (∀ i, fderiv ℝ (f i) x v = 0) →
    fderiv ℝ (fderiv ℝ (f 2)) x v v ≠ 0

private theorem spatial_iff {g : Fin 3 → S → ℝ} {x : S} (hg : ∀ i, ContDiffAt ℝ ∞ (g i) x) :
    KernelRegular g x ↔ spatialRegular (fun i w => g i (x.1,w)) x.2 := by
  have d (i : Fin 3) (v : V) : fderiv ℝ (fun w => g i (x.1,w)) x.2 v =
      fderiv ℝ (g i) x (0,v) := DFunLike.congr_fun (fderiv_slice_right
        ((hg i).differentiableAt (by simp))) v
  have hess (v : V) : fderiv ℝ (fderiv ℝ (fun w => g 2 (x.1,w))) x.2 v v =
      iteratedFDeriv ℝ 2 (g 2) x (fun _ => (0,v)) := by
    simpa only [iteratedFDeriv_two_apply] using
      fderiv_fderiv_slice_right_apply ((hg 2).of_le (by simp)) v v
  constructor
  · intro reg grad v nz ker h
    exact reg (fun w => (d 2 w).symm.trans (DFunLike.congr_fun grad w)) v nz
      (fun i => (d i v).symm.trans (ker i)) ((hess v).symm.trans h)
  · intro reg grad v nz ker h
    exact reg (ContinuousLinearMap.ext fun w => (d 2 w).trans (grad w)) v nz
      (fun i => (d i v).trans (ker i)) ((hess v).trans h)

private theorem spatial_pullback {f g : Fin 3 → V → ℝ} {φ : V → V} {x : V}
    (hg : ∀ i, ContDiffAt ℝ ∞ (g i) (φ x)) (hφ : ContDiffAt ℝ ∞ φ x)
    (inv : Bijective (fderiv ℝ φ x)) (agree : ∀ i, f i =ᶠ[𝓝 x] g i ∘ φ)
    (reg : spatialRegular g (φ x)) : spatialRegular f x := by
  intro grad v nz ker zero
  let D := fderiv ℝ φ x
  have col (i : Fin 3) (w : V) : fderiv ℝ (f i) x w = fderiv ℝ (g i) (φ x) (D w) :=
    DFunLike.congr_fun (((agree i).fderiv_eq (𝕜 := ℝ)).trans
      (fderiv_comp x ((hg i).differentiableAt (by simp)) (hφ.differentiableAt (by simp)))) w
  have cg : fderiv ℝ (g 2) (φ x) = 0 := ContinuousLinearMap.ext fun w => by
    obtain ⟨u, rfl⟩ := inv.2 w
    exact (col 2 u).symm.trans (DFunLike.congr_fun grad u)
  have hess := fderiv_fderiv_comp_apply_of_fderiv_eq_zero ((hg 2).of_le (by simp))
    (hφ.of_le (by simp)) cg v v
  have same := (agree 2).fderiv (𝕜 := ℝ) |>.fderiv_eq (𝕜 := ℝ)
  exact reg cg (D v) (fun hz => nz (inv.1 (hz.trans (map_zero D).symm)))
    (fun i => (col i v).symm.trans (ker i))
    (hess.symm.trans ((DFunLike.congr_fun (DFunLike.congr_fun same v) v).symm.trans zero))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

theorem transition_bijective {j k p : M} (hj : p ∈ (chartAt V j).source)
    (hk : p ∈ (chartAt V k).source) :
    Bijective (fderiv ℝ (chartAt V k ∘ (chartAt V j).symm) (chartAt V j p)) := by
  let c := chartAt V (M := M)
  let φ := c k ∘ (c j).symm
  let ψ := c j ∘ (c k).symm
  let x := c j p
  have atx : φ x = c k p := congrArg (c k) ((c j).left_inv hj)
  have hφ := EndpointWhitney.smooth_reading_transition hj hk
  have hψ := EndpointWhitney.smooth_reading_transition hk hj
  have germ : ψ ∘ φ =ᶠ[𝓝 x] id :=
    (EndpointWhitney.reading_chart_germ (c j) hj hk).symm.trans
      ((c j).eventually_right_inverse ((c j).map_source hj))
  have d := fderiv_comp (𝕜 := ℝ) (g := ψ) (f := φ) x (atx ▸ hψ.differentiableAt (by simp))
    (hφ.differentiableAt (by simp))
  have eq := d.symm.trans ((germ.fderiv_eq (𝕜 := ℝ)).trans fderiv_fun_id)
  have inj : Injective (fderiv ℝ φ x) :=
    (show LeftInverse (fderiv ℝ ψ (φ x)) (fderiv ℝ φ x) from DFunLike.congr_fun eq).injective
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ φ x).toLinearMap) rfl).mp inj⟩

private theorem chart_transfer (f : Fin 3 → ℝ → M → ℝ) {j p : M}
    (mem : p ∈ (chartAt V j).source) (s : ℝ)
    (smooth : ∀ (l : M), p ∈ (chartAt V l).source → ∀ i, ContDiffAt ℝ ∞
      (fun z : S => f i z.1 ((chartAt V l).symm z.2)) (s,chartAt V l p))
    (h : KernelRegular (fun i (z : S) => f i z.1 ((chartAt V j).symm z.2)) (s,chartAt V j p)) :
    KernelRegular (fun i (z : S) => f i z.1 ((chartAt V p).symm z.2)) (s,chartAt V p p) := by
  have self := mem_chart_source V p
  let φ := chartAt V j ∘ (chartAt V p).symm
  let x := chartAt V p p
  have atx : φ x = chartAt V j p := congrArg (chartAt V j) ((chartAt V p).left_inv self)
  apply (spatial_iff (smooth p self)).mpr
  apply spatial_pullback (g := fun i w => f i s ((chartAt V j).symm w)) (φ := φ)
  · intro i
    rw [atx]
    exact (smooth j mem i).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  · exact EndpointWhitney.smooth_reading_transition self mem
  · exact transition_bijective self mem
  · exact fun i => EndpointWhitney.reading_chart_germ (f i s) self mem
  · exact atx ▸ (spatial_iff (smooth j mem)).mp h

/-- The physical projection coordinates after the supported motion, before
selecting a coefficient small enough to retain an embedding (F l.587–601). -/
def coordinates (F : FlagFamily M) (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E)
    (b : E → ℝ) (a : P) (i : Fin 3) (s : ℝ) (p : M) : ℝ :=
  flagCoordinate i (F.projection s p) + flagPolynomialEval d b (e (s, F.embed s p)) (a i)

/-- On the whole active core, one coefficient passes the non-null height
Hessian test in the preferred chart at every source (F l.587–601). -/
theorem ae_preferred_kernel (F : FlagFamily M) (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (budget : 2 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ s (p : M), p ∈ F.core → b (e (s,F.embed s p)) ≠ 0 →
      KernelRegular (fun i (z : S) => coordinates F e b a i z.1 ((chartAt V p).symm z.2))
        (s,chartAt V p p) := by
  classical
  let c := chartAt V (M := M)
  obtain ⟨T, _, cover⟩ := F.compact_core.elim_nhds_subcover (fun p => (c p).source)
    (fun p _ => (c p).open_source.mem_nhds (mem_chart_source _ _))
  let film (j : M) (z : S) := F.embed z.1 ((c j).symm z.2)
  let track (j : M) (z : S) := e (z.1,film j z)
  let f (j : M) (i : Fin 3) (z : S) := flagCoordinate i (film j z).1
  let U (j : M) := {z : S | z.2 ∈ (c j).target ∧ b (track j z) ≠ 0}
  have smooth (j : M) (z : S) (hz : z.2 ∈ (c j).target) :
      ContDiffAt ℝ ∞ (track j) z ∧ ∀ i, ContDiffAt ℝ ∞ (f j i) z := by
    have h := (contDiffOn_family_chart F.smooth j).contDiffAt
      ((isOpen_univ.prod (c j).open_target).mem_nhds (x := z) ⟨trivial,hz⟩)
    exact ⟨e.contDiff.contDiffAt.comp z (contDiffAt_fst.prodMk h),
      fun i => (flagCoordinate i).contDiff.contDiffAt.comp z h.fst⟩
  have allCharts := ae_all_iff.mpr fun j : T => ae_kernelRegular (f j) (track j) hb budget (U j)
    (fun z hz => (smooth j z hz.1).1) (fun z hz => (smooth j z hz.1).2)
    (fun z hz => MixedFlagSites.immersed_track F j e z hz.1) (fun _ hz => hz.2)
  exact allCharts.mono fun a ha s p core active => by
    obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp (cover core)
    apply chart_transfer (coordinates F e b a) mem
    · intro l hl i
      obtain ⟨he,hf⟩ := smooth l (s,c l p) ((c l).map_source hl)
      exact (hf i).add (((contDiff_flagPolynomialEval d hb).contDiffAt.comp _ he).clm_apply
        (contDiffAt_const (c := a i)))
    · exact ha ⟨j,hj⟩ (s,c j p) ⟨(c j).map_source mem, by
        simpa only [track,film,(c j).left_inv mem] using active⟩

open MixedFlagSites

/-- A single small relative motion passes the actual MM12/13 non-null kernel Hessian,
the mixed-site and critical-height comparisons, and the supplied regular atlas (F l.587–601). -/
theorem exists_relative_kernel_family
    {I : Type*} [Countable I] (F : FlagFamily M) {r : ℕ} (C : I → FlagJetChart ι r d 3)
    (budget : 7 ≤ d) (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : E → ℝ) (a : P) (F' : FlagFamily M),
      (∀ s p, p ∈ F'.core → (s, F.embed s p) ∈ W → F'.IsHeightCritical s p →
        F'.MorseBranchKernelRegular s p) ∧
      MixedComparisons F'.projection F'.core (fun s p => (s, F.embed s p) ∈ W) d ∧
      CriticalHeightComparisons F'.height F'.core (fun s p => (s, F.embed s p) ∈ W) ∧
      (∀ i, IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a) ∧
      RegularProjectionTiesWithTangents F'.projection F'.core (fun s p => (s, F.embed s p) ∈ W) d ∧
      (∀ s p, (s, F.embed s p) ∉ W →
        mvfderiv 𝓘(ℝ, FlagSourcePlane) (F'.projection s) p =
          mvfderiv 𝓘(ℝ, FlagSourcePlane) (F.projection s) p) ∧
      (∀ k ≤ 5, ∀ z, ‖iteratedFDeriv ℝ k (projectedPolynomialMotion e b a) z‖ < ε) ∧
      F'.core = F.core ∧
      (∀ s p, F'.embed s p = F.embed s p + projectedPolynomialMotion e b a (s, F.embed s p)) ∧
      (∀ s p, (s, F.embed s p) ∉ W → F'.embed s p = F.embed s p) ∧
      ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧ ∀ s ∈ T, F'.embed s = F.embed s := by
  let kernel b (a : P) := ∀ s (p : M), p ∈ F.core → (s, F.embed s p) ∈ W →
    KernelRegular (fun i (z : S) => coordinates F e b a i z.1 ((chartAt V p).symm z.2))
      (s,chartAt V p p)
  let extra b (a : P) := kernel b a ∧ MixedComparisons (displaced F e b a) F.core
    (fun s p => (s, F.embed s p) ∈ W) d ∧ CriticalHeightComparisons (fun s p =>
    F.height s p + flagPolynomialEval d b (e (s, F.embed s p)) (a 2)) F.core
    (fun s p => (s, F.embed s p) ∈ W)
  obtain ⟨b, a, F', crit, atlas, proj, frozen, geom⟩ :=
    F.exists_relative_family_regularProjectionTiesWithTangents_and C e ho hc hend hW hR extra
      (fun b hb hs => by
        simpa only [extra, kernel, ← hs, mem_support, comp_apply] using
          (ae_preferred_kernel F e hb (by omega)).and
            ((ae_mixedComparisons F e hb).and (F.ae_criticalHeightComparisons e hb budget))) hε
  have heq : F'.height = fun s p => F.height s p +
      flagPolynomialEval d b (e (s, F.embed s p)) (a 2) := by
    funext s p
    simp [FlagFamily.height, FlagFamily.projection, geom.2.2.1, projectedPolynomialMotion,
      Fin.sum_univ_three]
  have peq : F'.projection = displaced F e b a :=
    funext fun s => funext fun p => congrArg Prod.fst (geom.2.2.1 s p)
  refine ⟨b, a, F', ?_, peq.symm ▸ geom.2.1.symm ▸ crit.2.1,
    heq.symm ▸ geom.2.1.symm ▸ crit.2.2, atlas, proj, frozen, geom⟩
  intro s p core act critical
  let chart := chartAt V p
  let film (z : S) := F'.projection z.1 (chart.symm z.2)
  let x := (s,chart p)
  have eqn (i : Fin 3) : (fun z : S => coordinates F e b a i z.1 (chart.symm z.2)) =
      flagCoordinate i ∘ film := by
    funext z
    cases i using Fin.cases with
    | zero => simp [film, coordinates, FlagFamily.projection, geom.2.2.1,
        projectedPolynomialMotion, flagCoordinate, Fin.sum_univ_three]
    | succ i => fin_cases i <;> simp [film, coordinates, FlagFamily.projection,
        geom.2.2.1, projectedPolynomialMotion, flagCoordinate, Fin.sum_univ_three]
  have reg : KernelRegular (fun i => flagCoordinate i ∘ film) x :=
    (funext eqn) ▸ crit.1 s p (geom.2.1 ▸ core) act
  have smooth : ContDiffAt ℝ ∞ film x := ((contDiffOn_family_chart F'.smooth p).contDiffAt
    ((isOpen_univ.prod chart.open_target).mem_nhds (x := x) ⟨trivial,mem_chart_target _ _⟩)).fst
  have height := (flagCoordinate 2).contDiff.contDiffAt.comp x smooth
  have dh : fderiv ℝ (F'.height s ∘ chart.symm) x.2 = 0 :=
    fderiv_comp_chartAt_symm.trans (mvfderiv_eq_zero_iff.mpr critical)
  have grad (v : V) : fderiv ℝ (flagCoordinate 2 ∘ film) x (0,v) = 0 :=
    (DFunLike.congr_fun (fderiv_slice_right (height.differentiableAt (by simp))) v).symm.trans
      (DFunLike.congr_fun dh v)
  intro v unit ker
  exact reg grad v (fun z => by simp [z] at unit) (fun i => by
    change fderiv ℝ (flagCoordinate i ∘ film) x (0,v) = 0
    rw [fderiv_comp x (flagCoordinate i).differentiableAt (smooth.differentiableAt (by simp)),
      (flagCoordinate i).fderiv]
    exact (congrArg (flagCoordinate i) ker).trans (map_zero _))

end ExoticS4.Movie.CriticalBranchJet
