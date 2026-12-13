module

public import ExoticS4.Lib.Movie.DistantCriticalHeights
public import ExoticS4.Lib.Movie.ExtraSheetCollision
public import ExoticS4.Lib.Movie.FlagSourceJetTransversality

/-!
# Mixed critical, projected and branch sites on a common perturbation

F l.587–601. The coefficient acts on the three physical projected
coordinates. The normalized kernel direction at a branch counts as one
configuration variable. Different sites can share physical height while
their projected positions are independent.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MixedFlagSites

open Function Set Filter MeasureTheory TauCeti ContinuousLinearMap
open scoped ContDiff Manifold Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
local notation "Jet" => SymmetricJet ℝ S ℝ 1
local notation "Sheet" => ExtraSheetCollision.SheetJet

variable {ι : Type*} [Fintype ι] {k d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)
local notation "J" => Fin (k + 1)

private def slope (v : S) : Jet →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp
    ((continuousMultilinearCurryFin1 ℝ S ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((proj (R := ℝ) (φ := fun n : Fin 2 => S [×n.val]→L[ℝ] ℝ) 1).comp
        (SymmetricJet.toJets ℝ S ℝ 1)))

private def three (L : Jet →L[ℝ] ℝ) : (Fin 3 → Jet) →L[ℝ] Q :=
  let pr (i : Fin 3) := proj (R := ℝ) (φ := fun _ : Fin 3 => Jet) i
  (L.comp (pr 0)).prod ((L.comp (pr 1)).prod (L.comp (pr 2)))

private def decode : (Fin 3 → Jet) →L[ℝ] Sheet :=
  (three (SymmetricJet.valueL ℝ S ℝ 1)).prod
    ((three (slope (0, 1, 0))).prod (three (slope (0, 0, 1))))

private def sample (f : S → Q) (z : S) : Sheet :=
  (f z, fderiv ℝ f z (0, 1, 0), fderiv ℝ f z (0, 0, 1))

private theorem decoded_affine (a u v : ℝ) :
    ∃ j : Jet, SymmetricJet.valueL ℝ S ℝ 1 j = a ∧
      slope (0, 1, 0) j = u ∧ slope (0, 0, 1) j = v :=
  let L : S →L[ℝ] ℝ := (u • fst ℝ ℝ ℝ + v • snd ℝ ℝ ℝ).comp (snd ℝ ℝ V)
  let f (z : S) := a + L z
  have smooth : ContDiff ℝ ∞ f := contDiff_const.add L.contDiff
  let j := SymmetricJet.mk (fun n : Fin 2 => iteratedFDeriv ℝ n.val f 0)
    (iteratedFDeriv_mem_symmetricJets smooth.contDiffAt (by simp))
  have eval (w : S) : slope w j = L w := by
    simp [slope, j, SymmetricJet.toJets_mk, continuousMultilinearCurryFin1_apply,
      iteratedFDeriv_one_apply, show fderiv ℝ f 0 = L from (L.hasFDerivAt.const_add a).fderiv]
  ⟨j, by simp [j, SymmetricJet.valueL_apply, SymmetricJet.toJets_mk, f],
    (eval _).trans (by simp [L]), (eval _).trans (by simp [L])⟩

private theorem onto_decode : Surjective decode := fun ⟨a, u, v⟩ =>
  let ⟨i, ai, ui, vi⟩ := decoded_affine a.1 u.1 v.1
  let ⟨j, aj, uj, vj⟩ := decoded_affine a.2.1 u.2.1 v.2.1
  let ⟨l, al, ul, vl⟩ := decoded_affine a.2.2 u.2.2 v.2.2
  ⟨![i,j,l], Prod.ext (Prod.ext ai (Prod.ext aj al))
    (Prod.ext (Prod.ext ui (Prod.ext uj ul)) (Prod.ext vi (Prod.ext vj vl)))⟩

private def decoded : (J → Fin 3 → Jet) →L[ℝ] (J → Sheet) :=
  pi fun i => decode.comp (proj i)

private theorem onto_decoded : Surjective (decoded (k := k)) := fun y =>
  ⟨fun i => (onto_decode (y i)).choose, funext fun i => (onto_decode (y i)).choose_spec⟩

private theorem smooth_sample {f : S → Q} {z : S} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (sample f) z :=
  hf.prodMk (((hf.fderiv_right (by simp)).clm_apply contDiffAt_const).prodMk
    ((hf.fderiv_right (by simp)).clm_apply contDiffAt_const))

private def perturbed (track : S → E) (f : S → Q) (b : E → ℝ) (a : P) (z : S) : Q :=
  let v := flagPolynomialEval d b (track z)
  f z + (v (a 0), v (a 1), v (a 2))

private theorem sample_eq (track : J → S → E) (p : J → S) (f : J → S → Q)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (a : P) (i : J)
    (he : ContDiffAt ℝ ∞ (track i) (p i)) (hf : ContDiffAt ℝ ∞ (f i) (p i)) :
    sample (perturbed (track i) (f i) b a) (p i) = sample (f i) (p i) +
      decoded (flagSourcePullback 1 track p
        (flagConfigurationJets 1 d b (fun i => track i (p i)) a)) i := by
  let jets := flagSourcePullback 1 track p (flagConfigurationJets 1 d b (fun i => track i (p i)) a)
  let g (j : Fin 3) (z : S) := flagPolynomialEval d b (track i z) (a j)
  have hg j : DifferentiableAt ℝ (g j) (p i) :=
    (((contDiff_flagPolynomialEval d hb).contDiffAt.comp _ he).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have values (j) : g j (p i) = SymmetricJet.valueL ℝ S ℝ 1 (jets i j) :=
    (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := g j) (x := p i) (m := 0)).symm.trans
      ((congrArg (fun L : S [×0]→L[ℝ] ℝ => L 0)
        (congrFun (flagSourcePullback_derivatives (r := 1) track p hb a i j he) 0)).symm.trans
        (SymmetricJet.valueL_apply ..).symm)
  have cols j (w : S) : fderiv ℝ (g j) (p i) w = slope w (jets i j) :=
    (iteratedFDeriv_one_apply _).symm.trans
      (congrArg (fun L : S [×1]→L[ℝ] ℝ => L (fun _ => w))
        (congrFun (flagSourcePullback_derivatives (r := 1) track p hb a i j he) 1)).symm
  have D := (hf.differentiableAt (by simp)).hasFDerivAt.add
    ((hg 0).hasFDerivAt.prodMk ((hg 1).hasFDerivAt.prodMk (hg 2).hasFDerivAt))
  have col (w : S) : fderiv ℝ (perturbed (track i) (f i) b a) (p i) w = fderiv ℝ (f i) (p i) w +
      three (slope w) (jets i) :=
    (DFunLike.congr_fun D.fderiv w).trans
      (congrArg (fderiv ℝ (f i) (p i) w + ·) (Prod.ext (cols 0 w) (Prod.ext (cols 1 w) (cols 2 w))))
  exact Prod.ext (congrArg (f i (p i) + ·) (Prod.ext (values 0) (Prod.ext (values 1) (values 2))))
    (Prod.ext (col _) (col _))

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem ae_site_rows (track : J → S → E) (f : J → S → Q) (p : X → J → S)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (budget : 1 + 2 * k ≤ d)
    (U : Set X)
    (near : ∀ x ∈ U, ∀ᶠ q in 𝓝 x, ∀ i, ContDiffAt ℝ ∞ (track i) (p q i) ∧
      ContDiffAt ℝ ∞ (f i) (p q i)) (L : X → (J → Sheet) →L[ℝ] Y)
    (hn : ∀ x ∈ U, ∀ i, ContDiffAt ℝ ∞ (p · i) x)
    (he : ∀ x ∈ U, ∀ i, ContDiffAt ℝ ∞ (track i) (p x i))
    (hf : ∀ x ∈ U, ∀ i, ContDiffAt ℝ ∞ (f i) (p x i))
    (hi : ∀ x ∈ U, ∀ i, Injective (fderiv ℝ (track i) (p x i)))
    (distinct : ∀ x ∈ U, Injective (fun i => track i (p x i)))
    (active : ∀ x ∈ U, ∀ i, b (track i (p x i)) ≠ 0)
    (smoothL : ∀ x ∈ U, ∀ j, ContDiffAt ℝ ∞ (fun z : X × (J → Sheet) => L z.1 z.2) (x, j))
    (onto : ∀ x ∈ U, Surjective (L x)) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ x ∈ U,
      let row := fun q => L q (fun i => sample (perturbed (track i) (f i) b a) (p q i))
      row x = 0 → Surjective (fderiv ℝ row x) := by
  let base (x : X) (i : J) := sample (f i) (p x i)
  let R (z : X × (J → Fin 3 → Jet)) := L z.1 (base z.1 + decoded z.2)
  have sb (x : X) (hx : x ∈ U) : ContDiffAt ℝ ∞ base x :=
    contDiffAt_pi.mpr fun i => (smooth_sample (f := f i) (hf x hx i)).comp
      (f := fun q => p q i) x (hn x hx i)
  have sr (z : X × (J → Fin 3 → Jet)) (hz : z.1 ∈ U) : ContDiffAt ℝ ∞ R z :=
    (smoothL _ hz _).comp (g := fun w : X × (J → Sheet) => L w.1 w.2) z (contDiffAt_fst.prodMk
      (((sb _ hz).comp z contDiffAt_fst).add (decoded.contDiff.contDiffAt.comp z contDiffAt_snd)))
  have full (z : X × (J → Fin 3 → Jet)) (hz : z.1 ∈ U) : Surjective (fderiv ℝ R z) :=
    let T := (L z.1).comp decoded
    have eqn : (fun a => R (z.1,a)) = fun a => L z.1 (base z.1) + T a :=
      funext fun a => (L z.1).map_add _ _
    have slice := fderiv_slice_right ((sr z hz).differentiableAt (by simp))
    have eqD := (congrArg (fun h => fderiv ℝ h z.2) eqn).trans
      (T.hasFDerivAt.const_add _).fderiv
    Surjective.of_comp (g := inr ℝ X (J → Fin 3 → Jet)) (show Surjective
      ((fderiv ℝ R z).comp (inr ℝ X _)) from slice ▸ eqD.symm ▸ (onto _ hz).comp onto_decoded)
  have reg := ae_regular_flagSourceEquation budget hb track p R (U ×ˢ univ)
    (fun z hz => hn z.1 hz.1) (fun z hz => he z.1 hz.1) (fun z hz => hi z.1 hz.1)
    (fun z hz => distinct z.1 hz.1) (fun z hz => active z.1 hz.1)
    (fun z hz _ => ⟨sr _ hz.1, full _ hz.1⟩)
  exact reg.mono fun a ha x hx hz => by
    let F (q : X × P) := R (q.1, flagSourcePullback 1 track (p q.1)
      (flagConfigurationJets 1 d b (fun i => track i (p q.1 i)) q.2))
    let actual (q : X) := L q (fun i => sample (perturbed (track i) (f i) b a) (p q i))
    have eqn : actual =ᶠ[𝓝 x] fun q => F (q,a) :=
      (near x hx).mono fun q hq => congrArg (L q)
        (funext fun i => sample_eq track (p q) f hb a i (hq i).1 (hq i).2)
    have zero : F (x,a) = 0 := eqn.self_of_nhds.symm.trans hz
    have onto := (isRegularParameterOn_iff.mp ha) x ⟨hx,trivial⟩ zero
    have ds := ha.differentiableAt (x := x) ⟨hx,trivial⟩ zero
    exact (eqn.fderiv_eq (𝕜 := ℝ)).symm ▸ (fderiv_slice_left ds).symm ▸ onto

variable {nB nH : ℕ}

private def valRow (i : J) : (J → Sheet) →L[ℝ] Q := (fst ℝ Q _).comp (proj i)
private def dxRow (i : J) : (J → Sheet) →L[ℝ] Q :=
  (fst ℝ Q Q).comp ((snd ℝ Q _).comp (proj i))
private def dyRow (i : J) : (J → Sheet) →L[ℝ] Q :=
  (snd ℝ Q Q).comp ((snd ℝ Q _).comp (proj i))

private def mixedRows (L : (J → Q) →L[ℝ] Y) (mark : (Fin nB ⊕ Fin nH) ↪ J)
    (swap : Fin nB → Bool) (slope : Fin nB → ℝ) :
    (J → Sheet) →L[ℝ] (Y × (Fin nB → Q) × (Fin nH → V)) :=
  let br (i : Fin nB) :=
    let j := mark (.inl i)
    if swap i then dyRow j + slope i • dxRow j else dxRow j + slope i • dyRow j
  let cr (i : Fin nH) :=
    let j := mark (.inr i)
    ((flagCoordinate 2).comp (dxRow j)).prod ((flagCoordinate 2).comp (dyRow j))
  (L.comp (pi valRow)).prod ((pi br).prod (pi cr))

omit [FiniteDimensional ℝ Y] in
private theorem onto_mixedRows {L : (J → Q) →L[ℝ] Y} (hL : Surjective L)
    (mark : (Fin nB ⊕ Fin nH) ↪ J) (swap : Fin nB → Bool) (sl : Fin nB → ℝ) :
    Surjective (mixedRows L mark swap sl) := fun ⟨rhs, br, cr⟩ =>
  let ⟨values, hv⟩ := hL rhs
  let desired : Fin nB ⊕ Fin nH → Q × Q :=
    Sum.elim (fun i => if swap i then (0, br i) else (br i, 0))
      (fun i => ((0, 0, (cr i).1), (0, 0, (cr i).2)))
  let col := extend mark desired (fun _ => 0)
  have eqn (i) : col (mark i) = desired i := mark.injective.extend_apply _ _ i
  let jets (i : J) : Sheet := (values i, col i)
  ⟨jets, Prod.ext hv (Prod.ext (funext fun i => by
    cases hs : swap i <;> simp [mixedRows, dxRow, dyRow, hs, jets, eqn, desired])
    (funext fun i => by
      change ((col (mark (.inr i))).1.2.2, (col (mark (.inr i))).2.2.2) = _
      rw [eqn]; rfl))⟩

omit [FiniteDimensional ℝ Y] in
private theorem smooth_mixedRows (L : (J → Q) →L[ℝ] Y) (mark : (Fin nB ⊕ Fin nH) ↪ J)
    (swap : Fin nB → Bool) : ContDiff ℝ ∞
      (fun z : (Fin nB → ℝ) × (J → Sheet) => mixedRows L mark swap z.1 z.2) := by
  let vs := pi (valRow (k := k))
  have value : ContDiff ℝ ∞ (fun z : (Fin nB → ℝ) × (J → Sheet) => L (vs z.2)) :=
    (L.comp vs).contDiff.comp contDiff_snd
  refine value.prodMk ((contDiff_pi.mpr fun i : Fin nB => ?_).prodMk
    ((pi (fun i : Fin nH => ((flagCoordinate 2).comp (dxRow (mark (.inr i)))).prod
      ((flagCoordinate 2).comp (dyRow (mark (.inr i)))))).contDiff.comp contDiff_snd))
  change ContDiff ℝ ∞ (fun z : (Fin nB → ℝ) × (J → Sheet) =>
    (if swap i then dyRow (mark (.inl i)) + z.1 i • dxRow (mark (.inl i))
      else dxRow (mark (.inl i)) + z.1 i • dyRow (mark (.inl i))) z.2)
  cases swap i
  · simp only [Bool.false_eq_true, ↓reduceIte, add_apply, smul_apply]
    fun_prop
  · simp only [↓reduceIte, add_apply, smul_apply]
    fun_prop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

private theorem chart_noninjective {f : M → Q} {j p : M} (mem : p ∈ (chartAt V j).source)
    (br : ¬Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Q) f p)) :
    ¬Injective (fderiv ℝ (f ∘ (chartAt V j).symm) (chartAt V j p)) := fun inj =>
  let D := mvfderiv 𝓘(ℝ, V) f p
  have eq := readingChart_derivative_range f j p mem
  have rank : Module.finrank ℝ D.range = Module.finrank ℝ V :=
    eq ▸ LinearMap.finrank_range_of_inj (f := (fderiv ℝ _ _).toLinearMap) inj
  have dim := D.toLinearMap.finrank_range_add_finrank_ker
  have zero : Module.finrank ℝ D.ker = 0 := by
    change Module.finrank ℝ D.range + Module.finrank ℝ D.ker = Module.finrank ℝ V at dim
    rw [rank] at dim
    omega
  br (injective_mvfderiv_iff.mp (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)))

private theorem chart_critical {f : M → ℝ} {j p : M} (mem : p ∈ (chartAt V j).source)
    (cr : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f p = 0) :
    fderiv ℝ (f ∘ (chartAt V j).symm) (chartAt V j p) = 0 := by
  have eq := readingChart_derivative_range f j p mem
  rw [mvfderiv_eq_zero_iff.mpr cr, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero] at eq
  exact ContinuousLinearMap.coe_injective (LinearMap.range_eq_bot.mp eq.symm)

/-- The spacetime lift of every active source chart is immersed (F l.587–601). -/
theorem immersed_track (F : FlagFamily M) (j : M) (e : (ℝ × A) ≃L[ℝ] E)
    (z : S) (hz : z.2 ∈ (chartAt V j).target) :
    Injective (fderiv ℝ (fun q : S => e (q.1, F.embed q.1 ((chartAt V j).symm q.2))) z) :=
  let f (q : S) := F.embed q.1 ((chartAt V j).symm q.2)
  have df : DifferentiableAt ℝ f z := ((contDiffOn_family_chart F.smooth j).contDiffAt
    ((isOpen_univ.prod (chartAt V j).open_target).mem_nhds ⟨trivial,hz⟩)).differentiableAt (by simp)
  have d := e.hasFDerivAt.comp z (hasFDerivAt_fst.prodMk df.hasFDerivAt)
  (show fderiv ℝ (fun q : S => e (q.1, f q)) z = _ from d.fderiv).symm ▸
    (injective_iff_map_eq_zero _).mpr fun v hv =>
      have zero : (v.1, fderiv ℝ f z v) = (0 : ℝ × A) := e.injective (hv.trans e.map_zero.symm)
      have first : v.1 = 0 := congrArg Prod.fst zero
      have spatial : fderiv ℝ (fun w => f (z.1, w)) z.2 v.2 = 0 :=
        (DFunLike.congr_fun (fderiv_slice_right df) v.2).trans
          ((congrArg (fderiv ℝ f z) (Prod.ext first.symm rfl : (0, v.2) = v)).trans
            (congrArg Prod.snd zero))
      Prod.ext first ((F.injective_embed_in_readingChart z.1 j z.2 hz)
        (spatial.trans (map_zero _).symm))

/-- At a time selected with `timeDim` real parameters, bound the number of
independent rows on distinct physical sources. The position rows may
compare different sites and tie heights across them. Each marked branch or
height-critical point costs two further independent conditions (F l.599–601). -/
def MixedSiteBoundAt (timeDim : ℕ) (project : M → Q) (core : Set M)
    (active : M → Prop)
    (L : (J → Q) →L[ℝ] Y) (mark : (Fin nB ⊕ Fin nH) ↪ J) : Prop :=
  ∀ (x : J → M), Injective x → (∀ i, x i ∈ core) → (∀ i, active (x i)) →
    (∀ i, ¬Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Q) project (x (mark (.inl i))))) →
    (∀ i, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun w => (project w).2.2) (x (mark (.inr i))) = 0) →
    L (project ∘ x) = 0 → Module.finrank ℝ Y + 2 * (nB + nH) ≤ timeDim + 2 * (k + 1)

/-- A dimension bound on distinct physical sources. The position rows may
compare different sites and tie heights across them. Each marked branch or
height-critical point costs two further independent conditions (F l.599–601). -/
def MixedSiteBound (project : ℝ → M → Q) (core : Set M) (active : ℝ → M → Prop)
    (L : (J → Q) →L[ℝ] Y) (mark : (Fin nB ⊕ Fin nH) ↪ J) : Prop :=
  ∀ s, MixedSiteBoundAt 1 (project s) core (active s) L mark

/-- The projection of the actual polynomially displaced embedding (F l.587–601). -/
def displaced (F : FlagFamily M) (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E)
    (b : E → ℝ) (a : P) (s : ℝ) (p : M) : Q :=
  (F.embed s p + projectedPolynomialMotion e b a (s, F.embed s p)).1

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
private theorem physical_in_chart (F : FlagFamily M) (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E)
    (b : E → ℝ) (a : P) (j : M) (q : S) :
    let f := fun z : S => F.embed z.1 ((chartAt V j).symm z.2)
    perturbed (fun z => e (z.1, f z)) (fun z => (f z).1) b a q =
      displaced F e b a q.1 ((chartAt V j).symm q.2) := by
  simp [perturbed, displaced, projectedPolynomialMotion, Fin.sum_univ_three]

/-- Full rank for a smooth family of surjective linear equations on
the projected positions and the two spatial columns, in arbitrary source
charts of the same physical family (F l.587–601). -/
theorem ae_spatial_jet_rows (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (budget : 1 + 2 * k ≤ d)
    (j : J → M) (node : X → J → S) (hn : ∀ i, ContDiff ℝ ∞ (node · i)) (U : Set X)
    (mem : ∀ x ∈ U, ∀ i, (node x i).2 ∈ (chartAt V (j i)).target)
    (inj : ∀ x ∈ U, Injective (fun i =>
      ((node x i).1, (chartAt V (j i)).symm (node x i).2)))
    (active : ∀ x ∈ U, ∀ i, b (e ((node x i).1, F.embed (node x i).1
      ((chartAt V (j i)).symm (node x i).2))) ≠ 0)
    (L : X → (J → Sheet) →L[ℝ] Y)
    (smoothL : ∀ x ∈ U, ∀ v, ContDiffAt ℝ ∞ (fun z : X × (J → Sheet) => L z.1 z.2) (x, v))
    (onto : ∀ x ∈ U, Surjective (L x)) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ x ∈ U,
      let row := fun q => L q (fun i =>
        let g (z : S) := displaced F e b a z.1 ((chartAt V (j i)).symm z.2)
        (g (node q i), fderiv ℝ g (node q i) (0, 1, 0), fderiv ℝ g (node q i) (0, 0, 1)))
      row x = 0 → Surjective (fderiv ℝ row x) := by
  let film (i : J) (z : S) := F.embed z.1 ((chartAt V (j i)).symm z.2)
  let track (i : J) (z : S) := e (z.1, film i z)
  let f (i : J) (z : S) := (film i z).1
  have smooth (i : J) (z : S) (hz : z.2 ∈ (chartAt V (j i)).target) :
      ContDiffAt ℝ ∞ (track i) z ∧ ContDiffAt ℝ ∞ (f i) z := by
    have h := (contDiffOn_family_chart F.smooth (j i)).contDiffAt
      ((isOpen_univ.prod (chartAt V (j i)).open_target).mem_nhds (x := z) ⟨trivial, hz⟩)
    exact ⟨e.contDiff.contDiffAt.comp _ (contDiffAt_fst.prodMk h), h.fst⟩
  have near (x : X) (hx : x ∈ U) : ∀ᶠ q in 𝓝 x, ∀ i,
      ContDiffAt ℝ ∞ (track i) (node q i) ∧ ContDiffAt ℝ ∞ (f i) (node q i) :=
    eventually_all.mpr fun i => ((hn i).continuous.snd.continuousAt.eventually_mem
      ((chartAt V (j i)).open_target.mem_nhds (mem x hx i))).mono fun _ h => smooth i _ h
  have distinct (x : X) (hx : x ∈ U) : Injective (fun i => track i (node x i)) := by
    intro i l h
    have he := e.injective h
    have ht : (node x i).1 = (node x l).1 := congrArg (Prod.fst : ℝ × A → ℝ) he
    have hp : F.embed (node x i).1 ((chartAt V (j i)).symm (node x i).2) =
        F.embed (node x l).1 ((chartAt V (j l)).symm (node x l).2) := congrArg Prod.snd he
    rw [ht] at hp
    exact inj _ hx (Prod.ext ht ((F.embedding _).injective hp))
  have h := ae_site_rows track f node hb budget U near L (fun _ _ i => (hn i).contDiffAt)
    (fun x hx i => (smooth i _ (mem x hx i)).1) (fun x hx i => (smooth i _ (mem x hx i)).2)
    (fun x hx i => immersed_track F (j i) e _ (mem x hx i)) distinct active smoothL onto
  filter_upwards [h] with a ha
  have hg (i : J) : perturbed (track i) (f i) b a =
      fun z : S => displaced F e b a z.1 ((chartAt V (j i)).symm z.2) :=
    funext fun z => physical_in_chart F e b a (j i) z
  simpa only [hg, sample] using ha

private theorem normalized_kernel (D : V →L[ℝ] Q) (h : ¬Injective D) :
    ∃ t : ℝ, ∃ swap : Bool, (if swap then D (0,1) + t • D (1,0)
      else D (1,0) + t • D (0,1)) = 0 := by
  obtain ⟨t, ht | ht⟩ := (ExtraSheetCollision.not_injective_iff_direction_zero D).mp h
  · exact ⟨t, false, by simpa [← map_smul, ← map_add] using ht⟩
  · exact ⟨t, true, by simpa [← map_smul, ← map_add] using ht⟩

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

local notation "Conf" => (U × (J → V) × (Fin nB → ℝ))

set_option maxHeartbeats 1600000 in
-- Finite chart choices for all physical sites and the two branch slope charts.
private theorem ae_mixedSiteBound_clock (clock : U → ℝ) (hc : ContDiff ℝ ∞ clock)
    (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (budget : 1 + 2 * k ≤ d)
    (L : (J → Q) →L[ℝ] Y) (onto : Surjective L)
    (mark : (Fin nB ⊕ Fin nH) ↪ J) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ τ, MixedSiteBoundAt (Module.finrank ℝ U)
      (displaced F e b a (clock τ)) F.core
      (fun p => b (e (clock τ, F.embed (clock τ) p)) ≠ 0) L mark := by
  classical
  let c := chartAt V (M := M)
  obtain ⟨T, _, cover⟩ := F.compact_core.elim_nhds_subcover (fun p => (c p).source)
    (fun p _ => (c p).open_source.mem_nhds (mem_chart_source _ _))
  let node (q : Conf) (i : J) : S := (clock q.1, q.2.1 i)
  let src (j : J → T) (q : Conf) (i : J) := (c (j i)).symm (q.2.1 i)
  let film (j : J → T) (i : J) (q : S) := F.embed q.1 ((c (j i)).symm q.2)
  let z (j : J → T) (i : J) (q : S) := e (q.1, film j i q)
  let f (j : J → T) (i : J) (q : S) := (film j i q).1
  let U (j : J → T) := {q : Conf | (∀ i, q.2.1 i ∈ (c (j i)).target) ∧ Injective (src j q) ∧
    ∀ i, b (z j i (node q i)) ≠ 0}
  have nodes (i : J) : ContDiff ℝ ∞ (fun q : Conf => node q i) :=
    (hc.comp contDiff_fst).prodMk
      (((proj (R := ℝ) (φ := fun _ : J => V) i).contDiff).comp contDiff_snd.fst)
  have smooth (j : J → T) (i : J) (q : S) (hq : q.2 ∈ (c (j i)).target) :
      ContDiffAt ℝ ∞ (z j i) q ∧ ContDiffAt ℝ ∞ (f j i) q := by
    have h := (contDiffOn_family_chart F.smooth (j i : M)).contDiffAt
      ((isOpen_univ.prod (c (j i)).open_target).mem_nhds (x := q) ⟨trivial,hq⟩)
    exact ⟨e.contDiff.contDiffAt.comp _ (contDiffAt_fst.prodMk h), h.fst⟩
  let row (j : J → T) (a : P) (sw : Fin nB → Bool) (q : Conf) :=
    mixedRows L mark sw q.2.2 (fun i => sample (perturbed (z j i) (f j i) b a) (node q i))
  have allCharts : ∀ᵐ a : P ∂Measure.addHaar, ∀ j sw, ∀ q ∈ U j, row j a sw q = 0 →
      Surjective (fderiv ℝ (row j a sw) q) := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun sw => ?_
    let arg (w : Conf × (J → Sheet)) := (w.1.2.2, w.2)
    have sg : ContDiff ℝ ∞ arg := contDiff_fst.snd.snd.prodMk contDiff_snd
    have h := ae_spatial_jet_rows F e hb budget (fun i => j i) node nodes (U j)
      (fun _ h => h.1) (fun _ h _ _ he => h.2.1 (congrArg Prod.snd he)) (fun _ h => h.2.2)
      (fun q => mixedRows L mark sw q.2.2)
      (fun _ _ _ => ((smooth_mixedRows L mark sw).comp (f := arg) sg).contDiffAt)
      (fun _ _ => onto_mixedRows onto mark _ _)
    filter_upwards [h] with a ha
    have hg (i : J) : perturbed (z j i) (f j i) b a =
        fun q : S => displaced F e b a q.1 ((c (j i)).symm q.2) :=
      funext fun q => physical_in_chart F e b a (j i) q
    simpa only [row, hg, sample] using ha
  exact allCharts.mono fun a ha τ x inj core act br cr tie => by
    let s := clock τ
    let pick i := mem_iUnion₂.mp (cover (core i))
    let j : J → T := fun i => ⟨(pick i).choose, (pick i).choose_spec.choose⟩
    have mem (i) : x i ∈ (c (j i)).source := (pick i).choose_spec.choose_spec
    let v (i : J) := c (j i) (x i)
    let g (i : J) := perturbed (z j i) (f j i) b a
    let D (i : J) := fderiv ℝ (fun w => g i (s,w)) (v i)
    have eqn (i : J) : (fun w => g i (s,w)) = displaced F e b a s ∘ (c (j i)).symm :=
      funext fun w => physical_in_chart F e b a (j i) (s,w)
    have directions := (fun i : Fin nB =>
      normalized_kernel (D (mark (.inl i))) (by
        dsimp only [D]
        rw [eqn]
        exact chart_noninjective (mem _) (br i)))
    choose sl swap ker using directions
    let q : Conf := (τ,v,sl)
    have back : src j q = x := funext fun i => (c (j i)).left_inv (mem i)
    have hq : q ∈ U j := ⟨fun i => (c (j i)).map_source (mem i), back.symm ▸ inj,
      fun i => by simpa only [z, film, node, q, v, (c (j i)).left_inv (mem i)] using act i⟩
    have ds (i : J) : DifferentiableAt ℝ (g i) (node q i) := by
      obtain ⟨hz, hf⟩ := smooth j i (node q i) (hq.1 i)
      have hc (l : Fin 3) := (((contDiff_flagPolynomialEval d hb).contDiffAt.comp _ hz).clm_apply
        (contDiffAt_const (c := a l))).differentiableAt (by simp)
      exact (hf.differentiableAt (by simp)).add ((hc 0).prodMk ((hc 1).prodMk (hc 2)))
    have col (i : J) (u : V) : fderiv ℝ (g i) (node q i) (0,u) = D i u :=
      (DFunLike.congr_fun (fderiv_slice_right (ds i)) u).symm
    have pos (i : J) : g i (node q i) = displaced F e b a s (x i) :=
      (congrFun (eqn i) (v i)).trans (congrArg _ ((c (j i)).left_inv (mem i)))
    have zero : mixedRows L mark swap sl (fun i => sample (g i) (node q i)) = 0 := by
      refine Prod.ext ((congrArg L (funext pos)).trans tie) (Prod.ext (funext fun i => ?_)
        (funext fun i => ?_))
      · cases hs : swap i <;>
          simpa [mixedRows, hs, dxRow, dyRow, sample, col] using ker i
      · let l := mark (.inr i)
        have hs : DifferentiableAt ℝ (fun w => g l (s,w)) (v l) :=
          (ds l).comp (f := fun w : V => (s,w)) (v l)
            ((hasFDerivAt_const s (v l)).prodMk (hasFDerivAt_id (v l))).differentiableAt
        have hc := chart_critical (f := fun p => (displaced F e b a s p).2.2) (mem l) (cr i)
        have eqh : (fun w => (g l (s,w)).2.2) =
            (fun p => (displaced F e b a s p).2.2) ∘ (c (j l)).symm :=
          funext fun w => congrArg (fun u : Q => u.2.2) (congrFun (eqn l) w)
        have dh := hs.hasFDerivAt.snd.snd.fderiv
        rw [eqh, hc] at dh
        have cz (u : V) : ((D l u).2).2 = 0 := (DFunLike.congr_fun dh u).symm
        change ((fderiv ℝ (g l) (node q l) (0,(1,0))).2.2,
          (fderiv ℝ (g l) (node q l) (0,(0,1))).2.2) = 0
        rw [col, col, cz, cz]
        rfl
    have rank := ha j swap q hq zero
    have dim := LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℝ _ q).toLinearMap) rank
    simp [FlagProjectionSpace, FlagSourcePlane, Module.finrank_prod,
      Module.finrank_pi_fintype] at dim
    omega

/-- Almost every common coefficient satisfies the mixed dimension bound everywhere
on the active compact core for the specified physical rows (F l.587–601). -/
theorem ae_mixedSiteBound (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (budget : 1 + 2 * k ≤ d)
    (L : (J → Q) →L[ℝ] Y) (onto : Surjective L)
    (mark : (Fin nB ⊕ Fin nH) ↪ J) :
    ∀ᵐ a : P ∂Measure.addHaar, MixedSiteBound (displaced F e b a) F.core
      (fun s p => b (e (s, F.embed s p)) ≠ 0) L mark := by
  simpa [MixedSiteBound] using
    ae_mixedSiteBound_clock (U := ℝ) id contDiff_id F e hb budget L onto mark

/-- At a prescribed time the same position, critical and branch tests have only
two source coordinates per sheet. A kernel direction still costs one slope
variable. In particular a fourth sheet cannot coincide generically at a fixed
time, although quadruples can occur in the interior of a movie (F l.596–601). -/
theorem ae_mixedSiteBound_at_time (s : ℝ) (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (budget : 1 + 2 * k ≤ d)
    (L : (J → Q) →L[ℝ] Y) (onto : Surjective L) (mark : (Fin nB ⊕ Fin nH) ↪ J) :
    ∀ᵐ a : P ∂Measure.addHaar, MixedSiteBoundAt 0 (displaced F e b a s) F.core
      (fun p => b (e (s, F.embed s p)) ≠ 0) L mark :=
  (ae_mixedSiteBound_clock (U := Fin 0 → ℝ) (fun _ => s) contDiff_const
    F e hb budget L onto mark).mono
    fun _ h => by simpa using h 0

private def criticalBranchRows (sw : Bool) (t : ℝ) :
    (Fin 1 → Sheet) →L[ℝ] (V × V) :=
  let dx := dxRow (k := 0) 0
  let dy := dyRow (k := 0) 0
  let dir := if sw then dy + t • dx else dx + t • dy
  (((flagCoordinate 0).comp dir).prod ((flagCoordinate 1).comp dir)).prod
    (((flagCoordinate 2).comp dx).prod ((flagCoordinate 2).comp dy))

private theorem onto_criticalBranchRows (sw : Bool) (t : ℝ) :
    Surjective (criticalBranchRows sw t) := by
  rintro ⟨⟨a,b⟩,u,v⟩
  cases sw
  · exact ⟨fun _ => (0, (a,b,u), (0,0,v)), by
      simp [criticalBranchRows, dxRow, dyRow, flagCoordinate]⟩
  · exact ⟨fun _ => (0, (0,0,u), (a,b,v)), by
      simp [criticalBranchRows, dxRow, dyRow, flagCoordinate]⟩

/-- At a prescribed time a height-critical source cannot also be a projection
branch on the active core for almost every physical coefficient (F l.596–601).
The two planar derivatives along a kernel direction and the two height
derivatives give four independent rows against two source variables and one slope. -/
theorem ae_no_criticalBranch_at_time (s : ℝ) (F : FlagFamily M)
    (e : (ℝ × A) ≃L[ℝ] E) {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (budget : 1 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ p ∈ F.core, b (e (s, F.embed s p)) ≠ 0 →
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ) (fun q => (displaced F e b a s q).2.2) p = 0 →
      Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Q) (displaced F e b a s) p) := by
  classical
  let c := chartAt V (M := M)
  obtain ⟨T, _, cover⟩ := F.compact_core.elim_nhds_subcover (fun p => (c p).source)
    (fun p _ => (c p).open_source.mem_nhds (mem_chart_source _ _))
  let film (j : M) (z : S) := F.embed z.1 ((c j).symm z.2)
  let track (j : M) (z : S) := e (z.1, film j z)
  let f (j : M) (z : S) := (film j z).1
  let node (x : V × ℝ) := (s,x.1)
  let U (j : M) := {x : V × ℝ | x.1 ∈ (c j).target ∧ b (track j (node x)) ≠ 0}
  have smooth (j : M) (z : S) (hz : z.2 ∈ (c j).target) :
      ContDiffAt ℝ ∞ (track j) z ∧ ContDiffAt ℝ ∞ (f j) z := by
    have h := (contDiffOn_family_chart F.smooth j).contDiffAt
      ((isOpen_univ.prod (c j).open_target).mem_nhds (x := z) ⟨trivial,hz⟩)
    exact ⟨e.contDiff.contDiffAt.comp z (contDiffAt_fst.prodMk h), h.fst⟩
  let g (j : M) (a : P) := perturbed (track j) (f j) b a
  let row (j : M) (a : P) (sw : Bool) (x : V × ℝ) :=
    criticalBranchRows sw x.2 (fun _ => sample (g j a) (node x))
  have allCharts : ∀ᵐ a : P ∂Measure.addHaar, ∀ (j : T) sw, ∀ x ∈ U j, row j a sw x ≠ 0 := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun sw => ?_
    have reg := ae_site_rows (fun _ : Fin 1 => track j) (fun _ => f j) (fun x _ => node x)
      hb (k := 0) (d := d) (by simpa using budget) (U j)
      (fun x hx => (continuous_fst.continuousAt.eventually_mem
        ((c j).open_target.mem_nhds hx.1)).mono fun _ h _ => smooth j _ h)
      (fun x => criticalBranchRows sw x.2) (fun _ _ _ => contDiffAt_const.prodMk contDiffAt_fst)
      (fun x hx _ => (smooth j _ hx.1).1) (fun x hx _ => (smooth j _ hx.1).2)
      (fun x hx _ => immersed_track F j e _ hx.1) (fun _ _ _ _ _ => Fin.eq_of_val_eq (by omega))
      (fun _ hx _ => hx.2) (fun x hx v => by
        cases sw <;> simp only [criticalBranchRows, Bool.false_eq_true, ↓reduceIte,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply] <;>
            fun_prop) (fun x _ => onto_criticalBranchRows sw x.2)
    exact reg.mono fun a ha x hx zero => by
      have dim := LinearMap.finrank_le_finrank_of_surjective (f := _) (ha x hx zero)
      norm_num [FlagSourcePlane, Module.finrank_prod] at dim
  exact allCharts.mono fun a ha p core act grad => by
    by_contra noninj
    obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp (cover core)
    let v := c j p
    let D := fderiv ℝ (fun w => g j a (s,w)) v
    have agree : (fun w => g j a (s,w)) = displaced F e b a s ∘ (c j).symm :=
      funext fun w => physical_in_chart F e b a j (s,w)
    obtain ⟨t,sw,ker⟩ := normalized_kernel D (by
      dsimp only [D]
      rw [agree]
      exact chart_noninjective mem noninj)
    have hv := (c j).map_source mem
    have hx : (v,t) ∈ U j := ⟨hv, by simpa [node,track,film,v,(c j).left_inv mem] using act⟩
    apply ha ⟨j,hj⟩ sw (v,t) hx
    obtain ⟨hz,hf⟩ := smooth j (s,v) hv
    have sa (i : Fin 3) := (((contDiff_flagPolynomialEval d hb).contDiffAt.comp _ hz).clm_apply
      (contDiffAt_const (c := a i))).differentiableAt (by simp)
    have ds : DifferentiableAt ℝ (g j a) (s,v) :=
      (hf.differentiableAt (by simp)).add ((sa 0).prodMk ((sa 1).prodMk (sa 2)))
    have col (u : V) : fderiv ℝ (g j a) (s,v) (0,u) = D u :=
      (DFunLike.congr_fun (fderiv_slice_right ds) u).symm
    have hgrad : fderiv ℝ (fun w => (g j a (s,w)).2.2) v = 0 := by
      change fderiv ℝ ((fun y : Q => y.2.2) ∘ fun w => g j a (s,w)) v = 0
      rw [agree]
      exact chart_critical mem grad
    have ds' := ds.comp v (f := fun w : V => (s,w))
      ((hasFDerivAt_const s v).prodMk (hasFDerivAt_id v)).differentiableAt
    have dz (u : V) : (D u).2.2 = 0 := by
      have h := (flagCoordinate 2).hasFDerivAt.comp v ds'.hasFDerivAt
      exact (DFunLike.congr_fun (h.fderiv.symm.trans hgrad) u)
    change criticalBranchRows sw t (fun _ => sample (g j a) (s,v)) = 0
    have eqSample : sample (g j a) (s,v) = (g j a (s,v), D (1,0), D (0,1)) :=
      Prod.ext rfl (Prod.ext (col _) (col _))
    rw [eqSample]
    cases sw <;> refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (dz _) (dz _)) <;>
      first
      | simpa [criticalBranchRows, dxRow, dyRow] using congrArg (flagCoordinate 0) ker
      | simpa [criticalBranchRows, dxRow, dyRow] using congrArg (flagCoordinate 1) ker

/-- All coordinate partitions and disjoint critical/branch markings within the
interpolation budget, tested on one family (F l.599–601). -/
def MixedComparisons (project : ℝ → M → Q) (core : Set M)
    (active : ℝ → M → Prop) (d : ℕ) : Prop :=
  ∀ k : ℕ, 1 + 2 * k ≤ d → ∀ nB nH : ℕ, ∀ (g : ProjectionAnchors (k+1)),
    (∀ j i, g j (g j i) = g j i) → ∀ mark : (Fin nB ⊕ Fin nH) ↪ Fin (k+1),
    MixedSiteBound project core active (projectionRows g) mark

private def tripleWithTwoHeights : ProjectionAnchors 5 :=
  ![![0,0,0,3,4], ![0,0,0,3,4], ![0,0,0,0,0]]

private def branchAndCritical : (Fin 1 ⊕ Fin 1) ↪ Fin 5 where
  toFun := Sum.elim (fun _ => 4) (fun _ => 3)
  inj' := by decide

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
/-- A projection triple, a distant height critical point, and a distant branch cannot
all share one height on five distinct active sources of the same slice (F l.599–601). -/
theorem MixedComparisons.no_triple_critical_branch {F : FlagFamily M} {active : ℝ → M → Prop}
    (h : MixedComparisons F.projection F.core active d) (budget : 9 ≤ d)
    (s : ℝ) (x : Fin 5 → M) (inj : Injective x) (core : ∀ i, x i ∈ F.core)
    (act : ∀ i, active s (x i)) (tr₁ : F.projection s (x 1) = F.projection s (x 0))
    (tr₂ : F.projection s (x 2) = F.projection s (x 0))
    (cr : F.IsHeightCritical s (x 3)) (br : F.IsBranch s (x 4))
    (hc : F.height s (x 3) = F.height s (x 0)) (hb : F.height s (x 4) = F.height s (x 0)) :
    False := by
  have rows : projectionRows tripleWithTwoHeights (F.projection s ∘ x) = 0 := by
    funext p
    rcases p with ⟨⟨j,i⟩, hne⟩
    change flagCoordinate j (F.projection s (x i) -
      F.projection s (x (tripleWithTwoHeights j i))) = 0
    fin_cases j <;> fin_cases i <;>
      simp_all [tripleWithTwoHeights, flagCoordinate, FlagFamily.height]
  have bound := h 4 budget 1 1 tripleWithTwoHeights (by decide) branchAndCritical s x
    inj core act (fun _ => br) (fun _ => cr) rows
  have count : Fintype.card tripleWithTwoHeights.Row = 8 := by decide
  simp [count] at bound

/-- The exceptional coefficient sets for all the mixed partitions have null
union, including partitions with separate projected sites (F l.599–601). -/
theorem ae_mixedComparisons (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ a : P ∂Measure.addHaar, MixedComparisons (displaced F e b a) F.core
      (fun s p => b (e (s, F.embed s p)) ≠ 0) d :=
  ae_all_iff.mpr fun _k => ae_all_iff.mpr fun budget => ae_all_iff.mpr fun _nB =>
    ae_all_iff.mpr fun _nH => ae_all_iff.mpr fun g => ae_all_iff.mpr fun idem =>
    ae_all_iff.mpr fun mark => ae_mixedSiteBound F e hb budget (projectionRows g)
      (fun y => let ⟨w, hw, _⟩ := g.exists_row_lift idem y; ⟨w, hw⟩) mark

/-- A single relative family attains the mixed active-site bounds, the physical
critical-height comparisons, the frozen-tangent position tests, and a supplied
countable atlas of regular jet equations (F l.587–601). -/
theorem exists_relative_family_mixedComparisons
    {I : Type*} [Countable I] (F : FlagFamily M) {r : ℕ} (C : I → FlagJetChart ι r d 3)
    (budget : 7 ≤ d) (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : E → ℝ) (a : P) (F' : FlagFamily M),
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
  let extra b (a : P) := MixedComparisons (displaced F e b a) F.core
    (fun s p => (s, F.embed s p) ∈ W) d ∧ CriticalHeightComparisons (fun s p =>
    F.height s p + flagPolynomialEval d b (e (s, F.embed s p)) (a 2)) F.core
    (fun s p => (s, F.embed s p) ∈ W)
  obtain ⟨b, a, F', crit, atlas, proj, frozen, geom⟩ :=
    F.exists_relative_family_regularProjectionTiesWithTangents_and C e ho hc hend hW hR extra
      (fun b hb hs => by
        simpa only [extra, ← hs, mem_support, comp_apply] using
          (ae_mixedComparisons F e hb).and (F.ae_criticalHeightComparisons e hb budget)) hε
  have heq : F'.height = fun s p => F.height s p +
      flagPolynomialEval d b (e (s, F.embed s p)) (a 2) := by
    funext s p
    simp [FlagFamily.height, FlagFamily.projection, geom.2.2.1, projectedPolynomialMotion,
      Fin.sum_univ_three]
  have peq : F'.projection = displaced F e b a :=
    funext fun s => funext fun p => congrArg Prod.fst (geom.2.2.1 s p)
  exact ⟨b, a, F', peq.symm ▸ geom.2.1.symm ▸ crit.1,
    heq.symm ▸ geom.2.1.symm ▸ crit.2, atlas, proj, frozen, geom⟩

end ExoticS4.Movie.MixedFlagSites
