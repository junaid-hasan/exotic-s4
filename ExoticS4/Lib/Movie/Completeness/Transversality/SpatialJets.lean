module

public import ExoticS4.Lib.Movie.CriticalBranchJet
public import ExoticS4.Lib.Movie.FlagMorseSheet
public import ExoticS4.Lib.Movie.Completeness.Transversality.MultiplePoints

/-! # Spatial jet interpolation and changes of source coordinates (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SpatialJets

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)

/-! ## Prescribing the projected spatial jets of a supported perturbation -/

section

variable {ι : Type*} [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {r : ℕ}

/-- Interpolate on the source by extending each germ along a local retraction
of its immersed track. The same coefficients serve the whole tuple (F l.587–601). -/
theorem scalar_interpolation (track : J → X → E) (x : J → X)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : r + (r + 1) * k ≤ d)
    (smooth : ∀ i, ContDiffAt ℝ ∞ (track i) (x i))
    (imm : ∀ i, Injective (fderiv ℝ (track i) (x i)))
    (distinct : Injective (fun i => track i (x i)))
    (active : ∀ i, b (track i (x i)) ≠ 0)
    (g : J → X → ℝ) (hg : ∀ i, ContDiffAt ℝ ∞ (g i) (x i)) :
    ∃ a : FlagPolynomialCoefficients ι d, ∀ i,
      SameJetAt ℝ r (x i) (fun u => flagPolynomialEval d b (track i u) a) (g i) := by
  choose ρ hρ ret using fun i => exists_smooth_local_leftInverse (smooth i) (imm i)
  have ext (i : J) : ContDiffAt ℝ r (g i ∘ ρ i) (track i (x i)) := by
    have eqn : ρ i (track i (x i)) = x i := (ret i).self_of_nhds
    exact ((show ContDiffAt ℝ ∞ (g i) (ρ i (track i (x i))) from eqn.symm ▸ hg i).comp
      _ (hρ i)).of_le (by simp)
  obtain ⟨a, ha⟩ := exists_flagPolynomialEval_sameJets hd _ distinct (hb.of_le (by simp))
    active _ ext
  refine ⟨a, fun i => ?_⟩
  have h := (smooth i).of_le (show (r : ℕ∞ω) ≤ ∞ by simp)
  have hf : ContDiff ℝ r (fun v => flagPolynomialEval d b v a) :=
    ((contDiff_flagPolynomialEval d hb).clm_apply contDiff_const).of_le (by simp)
  exact ((SameJetAt.refl (track i) _).comp (ha i) h h hf.contDiffAt (ext i)).congr
    (EventuallyEq.refl _ _) ((ret i).mono fun _ hu => congrArg (g i) hu)

/-- The projected part of a polynomial displacement in source coordinates. -/
def variation (track : X → E) (b : E → ℝ) (a : P) (x : X) : Q :=
  let v := flagPolynomialEval d b (track x)
  (v (a 0), v (a 1), v (a 2))

omit [FiniteDimensional ℝ X] in
theorem smooth_variation {track : X → E} {b : E → ℝ} {x : X}
    (ht : ContDiffAt ℝ ∞ track x) (hb : ContDiff ℝ ∞ b) (a : P) :
    ContDiffAt ℝ ∞ (variation track b a) x := by
  have h (i : Fin 3) := ((contDiff_flagPolynomialEval d hb).contDiffAt.comp _ ht).clm_apply
    (contDiffAt_const (c := a i))
  exact (h 0).prodMk ((h 1).prodMk (h 2))

/-- In all three projected coordinates, through the prescribed order (F l.587–601). -/
theorem interpolation (track : J → X → E) (x : J → X)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : r + (r + 1) * k ≤ d)
    (smooth : ∀ i, ContDiffAt ℝ ∞ (track i) (x i))
    (imm : ∀ i, Injective (fderiv ℝ (track i) (x i)))
    (distinct : Injective (fun i => track i (x i)))
    (active : ∀ i, b (track i (x i)) ≠ 0)
    (g : J → X → Q) (hg : ∀ i, ContDiffAt ℝ ∞ (g i) (x i)) :
    ∃ a : P, ∀ i, SameJetAt ℝ r (x i) (variation (track i) b a) (g i) := by
  have h := scalar_interpolation track x hb hd smooth imm distinct active
  obtain ⟨a, ha⟩ := h (fun i z => (g i z).1) fun i => (hg i).fst
  obtain ⟨u, hu⟩ := h (fun i z => (g i z).2.1) fun i => (hg i).snd.fst
  obtain ⟨v, hv⟩ := h (fun i z => (g i z).2.2) fun i => (hg i).snd.snd
  refine ⟨![a, u, v], fun i => ?_⟩
  have h₁ := (smooth_variation (smooth i) hb ![a, u, v]).of_le (show (r : ℕ∞ω) ≤ ∞ by simp)
  have h₂ := (hg i).of_le (show (r : ℕ∞ω) ≤ ∞ by simp)
  exact (ha i).prodMk ((hu i).prodMk (hv i) h₁.snd.fst h₂.snd.fst h₁.snd.snd h₂.snd.snd)
    h₁.fst h₂.fst h₁.snd h₂.snd

end

/-! ## The spatial second jet in source coordinates -/

section

/-- Value, spatial derivative and spatial second derivative (F l.587–601). -/
abbrev Jet := Q × (V →L[ℝ] Q) × (V →L[ℝ] V →L[ℝ] Q)

/-- The value and the first two spatial derivatives (F l.587–601). -/
def jet (f : V → Q) (x : V) : Jet :=
  (f x, fderiv ℝ f x, fderiv ℝ (fderiv ℝ f) x)

/-- The second derivative is symmetric in the two spatial variables. -/
def Symmetric (j : Jet) : Prop := ∀ v w : V, j.2.2 v w = j.2.2 w v

theorem jet_eq {f g : V → Q} {x : V} (h : SameJetAt ℝ 2 x f g) :
    jet f x = jet g x :=
  Prod.ext h.apply_eq (Prod.ext (h.fderiv_eq (by decide)) (h.fderiv.fderiv_eq le_rfl))

theorem jet_add_smul {f g : V → Q} {x : V}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (t : ℝ) :
    jet (f + t • g) x = jet f x + t • jet g x := by
  have h : fderiv ℝ (f + t • g) =ᶠ[𝓝 x] (fderiv ℝ f + t • fderiv ℝ g) := by
    filter_upwards [(hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
      (hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with y h₁ h₂
    exact ((h₁.differentiableAt (by simp)).hasFDerivAt.add
      ((h₂.differentiableAt (by simp)).hasFDerivAt.const_smul t)).fderiv
  have df := (hf.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).differentiableAt (by simp)
  have dg := (hg.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).differentiableAt (by simp)
  exact Prod.ext rfl (Prod.ext h.self_of_nhds (h.fderiv_eq.trans
    (df.hasFDerivAt.add (dg.hasFDerivAt.const_smul t)).fderiv))

/-- A quadratic polynomial realizes every symmetric jet (F l.587–601). -/
theorem realize (j : Jet) (h : Symmetric j) (x : V) :
    ∃ g : V → Q, ContDiff ℝ ∞ g ∧ jet g x = j := by
  rcases j with ⟨a, D, H⟩
  let g (u : V) := a + D (u - x) + (2 : ℝ)⁻¹ • H (u - x) (u - x)
  have dg (u : V) : HasFDerivAt g (D + H (u - x)) u := by
    have hu := (hasFDerivAt_id (𝕜 := ℝ) u).sub_const x
    have eqn := ((D.hasFDerivAt.comp u hu).const_add a).add
      ((H.hasFDerivAt_of_bilinear hu hu).const_smul ((2 : ℝ)⁻¹))
    convert eqn using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      change D v + H (u - x) v = D v + (2 : ℝ)⁻¹ • (H (u - x) v + H v (u - x))
      rw [show H v (u - x) = H (u - x) v from h _ _, ← two_smul ℝ,
        inv_smul_smul₀ (two_ne_zero' ℝ)]
  have de : fderiv ℝ g = fun u => D + H (u - x) := funext fun u => (dg u).fderiv
  refine ⟨g, by unfold g; fun_prop, Prod.ext (by simp [jet, g]) (Prod.ext ?_ ?_)⟩
  · simp [jet, de]
  · exact (congrArg (fun f => fderiv ℝ f x) de).trans
      ((H.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x)).const_add D).fderiv

end

/-! ## Spatial second jets of the actual projected family -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open MixedFlagSites

/-- The spatial two-jet of the sheet in the chosen coordinate chart (F l.587–601). -/
def atChart (f : ℝ → M → Q) (j : M) (s : ℝ) (x : V) : Jet :=
  jet (f s ∘ (chartAt V j).symm) x

/-- Time and ambient position of a point in source coordinates (F l.587–601). -/
def track (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E) (j : M) (s : ℝ) (x : V) :=
  e (s, F.embed s ((chartAt V j).symm x))

theorem chart_smooth (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    (j : M) (s : ℝ) {x : V} (hx : x ∈ (chartAt V j).target) :
    ContDiffAt ℝ ∞ (track F e j s) x ∧
    ContDiffAt ℝ ∞ (F.projection s ∘ (chartAt V j).symm) x ∧
    Injective (fderiv ℝ (track F e j s) x) := by
  have h := (contDiffOn_family_chart F.smooth j).contDiffAt
    ((isOpen_univ.prod (chartAt V j).open_target).mem_nhds (x := (s, x)) ⟨trivial, hx⟩)
  have h₁ := e.contDiff.contDiffAt.comp (s, x) (contDiffAt_fst.prodMk h)
  have h₂ : ContDiffAt ℝ ∞ (fun u : V => (s, u)) x := contDiffAt_const.prodMk contDiffAt_id
  refine ⟨h₁.comp _ h₂, h.fst.comp _ h₂, ?_⟩
  have hs : fderiv ℝ (track F e j s) x = _ := fderiv_slice_right
    (h₁.differentiableAt (by simp))
  rw [hs]
  exact (immersed_track F j e (s, x) hx).comp fun u v h => congrArg Prod.snd h

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem projected (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    (j : M) (s : ℝ) (b : E → ℝ) (a : P) :
    displaced F e b a s ∘ (chartAt V j).symm =
      F.projection s ∘ (chartAt V j).symm + variation (track F e j s) b a := by
  ext x
  all_goals simp [displaced, projectedPolynomialMotion, Fin.sum_univ_three, variation, track,
    FlagFamily.projection]

/-- Each prescribed collection of symmetric variations is the derivative of
one straight line in the shared space of coefficients (F l.587–601). -/
theorem realize_curve (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : 2 + 3 * k ≤ d)
    (j : J → M) (s : ℝ) (x : J → V)
    (mem : ∀ i, x i ∈ (chartAt V (j i)).target)
    (inj : Injective (fun i => (chartAt V (j i)).symm (x i)))
    (active : ∀ i, b (track F e (j i) s (x i)) ≠ 0)
    (v : J → Jet) (hv : ∀ i, Symmetric (v i)) :
    ∃ c : P, ∀ (a : P) (t : ℝ) (i : J),
      atChart (displaced F e b (a + t • c)) (j i) s (x i) =
        atChart (displaced F e b a) (j i) s (x i) + t • v i := by
  let T (i : J) := track F e (j i) s
  have smooth (i) := chart_smooth F e (j i) s (mem i)
  have hi : Injective (fun i => T i (x i)) :=
    fun _ _ h => inj ((F.embedding s).injective (congrArg Prod.snd (e.injective h)))
  choose g hg eqn using fun i => realize (v i) (hv i) (x i)
  obtain ⟨c, hc⟩ := interpolation T x hb (r := 2) hd (fun i => (smooth i).1)
    (fun i => (smooth i).2.2) hi active g (fun i => (hg i).contDiffAt)
  refine ⟨c, fun a t i => ?_⟩
  have affine : variation (T i) b (a + t • c) =
      variation (T i) b a + t • variation (T i) b c := by
    ext u <;> simp [variation]
  have hm := (smooth i).2.1.add (smooth_variation (smooth i).1 hb a)
  unfold atChart
  rw [projected, projected, affine, ← add_assoc, ← eqn i, ← jet_eq (hc i)]
  exact jet_add_smul hm (smooth_variation (smooth i).1 hb c) t

end

/-! ## Smoothness of the moving spatial jets -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open MixedFlagSites

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ X] in
theorem smooth_jet {g : X → V → Q} {w : X → V} {x : X}
    (hg : ContDiffAt ℝ ∞ (uncurry g) (x, w x)) (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun q => jet (g q) (w q)) x := by
  have h : ContDiffAt ℝ ∞ (uncurry (fun q => fderiv ℝ (g q))) (x, w x) := by
    have h₀ : ContDiffAt ℝ ∞ (uncurry (fun q : X × V => g q.1)) ((x, w x), w x) :=
      hg.comp (g := uncurry g) (f := fun z : (X × V) × V => (z.1.1, z.2)) ((x, w x), w x)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact h₀.fderiv (f := fun q : X × V => g q.1) contDiffAt_snd (by simp)
  exact (hg.comp x (contDiffAt_id.prodMk hw)).prodMk
    ((hg.fderiv hw (by simp)).prodMk (h.fderiv hw (by simp)))

omit [FiniteDimensional ℝ X] in
theorem smooth_displaced (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (j : M)
    {s : X → ℝ} {w : X → V} {a : X → P} {x : X}
    (hs : ContDiffAt ℝ ∞ s x)
    (ha : ContDiffAt ℝ ∞ a x) (mem : w x ∈ (chartAt V j).target) :
    ContDiffAt ℝ ∞ (fun q : X × V =>
      displaced F e b (a q.1) (s q.1) ((chartAt V j).symm q.2)) (x, w x) := by
  let z := (x, w x)
  let T (q : X × V) := F.embed (s q.1) ((chartAt V j).symm q.2)
  have st := hs.comp (f := Prod.fst) z contDiffAt_fst
  have hf := (contDiffOn_family_chart F.smooth j).contDiffAt
    ((isOpen_univ.prod (chartAt V j).open_target).mem_nhds (x := (s x, w x))
      ⟨trivial, mem⟩)
  have h : ContDiffAt ℝ ∞ T z := hf.comp
    (g := fun u : S => F.embed u.1 ((chartAt V j).symm u.2))
    (f := fun q : X × V => (s q.1, q.2)) z (st.prodMk contDiffAt_snd)
  have hv := (contDiff_flagPolynomialEval d hb).contDiffAt.comp z
    (e.contDiff.contDiffAt.comp z (st.prodMk h))
  have ha' (i : Fin 3) := hv.clm_apply
    ((contDiffAt_apply ℝ _ i _).comp z (ha.comp (f := Prod.fst) z contDiffAt_fst))
  change ContDiffAt ℝ ∞ (fun q : X × V =>
    (displaced F e b (a q.1) (s q.1) ∘ (chartAt V j).symm) q.2) _
  simp only [projected]
  exact h.fst.add ((ha' 0).prodMk ((ha' 1).prodMk (ha' 2)))

omit [FiniteDimensional ℝ X] in
theorem smooth_chart (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (j : M)
    {s : X → ℝ} {w : X → V} {a : X → P} {x : X}
    (hs : ContDiffAt ℝ ∞ s x) (hw : ContDiffAt ℝ ∞ w x)
    (ha : ContDiffAt ℝ ∞ a x) (mem : w x ∈ (chartAt V j).target) :
    ContDiffAt ℝ ∞ (fun q => atChart (displaced F e b (a q)) j (s q) (w q)) x := by
  exact smooth_jet (g := fun q => displaced F e b (a q) (s q) ∘ (chartAt V j).symm)
    (smooth_displaced F e hb j (w := w) hs ha mem) hw

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem onto_of_curves {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X × Z → Y} {x : X × Z} (h : DifferentiableAt ℝ f x)
    (lift : ∀ y, ∃ v : Z, HasDerivAt (fun t : ℝ => f (x.1, x.2 + t • v)) y 0) :
    Surjective (fderiv ℝ f x) := by
  intro y
  obtain ⟨v, hv⟩ := lift y
  have h₁ : HasDerivAt (fun t : ℝ => x.2 + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x.2
  have h₂ : HasFDerivAt f (fderiv ℝ f x) (x.1, x.2 + (0 : ℝ) • v) := by
    simpa using h.hasFDerivAt
  exact ⟨(0, v), (h₂.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const _ x.1).prodMk h₁)).unique hv⟩

end

/-! ## Relative transversality for equations on the projected spatial two-jets -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open MixedFlagSites

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Transversality on arbitrary configuration charts. The hypotheses on the
rows use only variations with symmetric Hessian (F l.587–601). -/
theorem ae_rank (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : 2 + 3 * k ≤ d)
    (j : J → M) (s : X → ℝ) (w : X → J → V)
    (hs : ContDiff ℝ ∞ s) (hw : ∀ i, ContDiff ℝ ∞ (w · i)) (U : Set X)
    (mem : ∀ x ∈ U, ∀ i, w x i ∈ (chartAt V (j i)).target)
    (inj : ∀ x ∈ U, Injective fun i => (chartAt V (j i)).symm (w x i))
    (active : ∀ x ∈ U, ∀ i, b (track F e (j i) (s x) (w x i)) ≠ 0)
    (R : X → (J → Jet) → Y)
    (smooth : ∀ x ∈ U, ∀ v, ContDiffAt ℝ ∞ (uncurry R) (x, v))
    (lift : ∀ x ∈ U, ∀ v, R x v = 0 → ∀ y, ∃ u : J → Jet, (∀ i, Symmetric (u i)) ∧
      HasDerivAt (fun t : ℝ => R x (v + t • u)) y 0) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ x ∈ U,
      let row := fun q => R q (fun i =>
        atChart (displaced F e b a) (j i) (s q) (w q i))
      row x = 0 → Surjective (fderiv ℝ row x) := by
  let Z (p : X × P) (i : J) := atChart (displaced F e b p.2) (j i) (s p.1) (w p.1 i)
  let H (p : X × P) := R p.1 (Z p)
  have hH (p : X × P) (hp : p.1 ∈ U) : ContDiffAt ℝ ∞ H p := by
    have hz : ContDiffAt ℝ ∞ Z p := contDiffAt_pi.mpr fun i =>
      smooth_chart F e hb (j i) (hs.comp contDiff_fst).contDiffAt
        ((hw i).comp contDiff_fst).contDiffAt contDiffAt_snd (mem _ hp i)
    exact (smooth _ hp (Z p)).comp (g := uncurry R) p (contDiffAt_fst.prodMk hz)
  have full (p : X × P) (hp : p.1 ∈ U) (zero : H p = 0) :
      Surjective (fderiv ℝ H p) := by
    apply onto_of_curves ((hH p hp).differentiableAt (by simp))
    intro y
    obtain ⟨u, hu, hy⟩ := lift p.1 hp (Z p) zero y
    obtain ⟨c, hc⟩ := realize_curve F e hb hd j _ _ (mem _ hp)
      (inj _ hp) (active _ hp) u hu
    have eqn : (fun t : ℝ => H (p.1, p.2 + t • c)) = fun t : ℝ => R p.1 (Z p + t • u) :=
      funext fun t => congrArg (R p.1) (funext (hc p.2 t))
    exact ⟨c, eqn.symm ▸ hy⟩
  have reg := ae_isRegularParameterOn Measure.addHaar (f := H) (U := U ×ˢ univ) (c := 0)
    (n := ∞) (fun p hp _ => hH p hp.1) (fun p hp => full p hp.1) (by simp)
  exact reg.mono fun a ha x hx hzero =>
    (fderiv_slice_left ((hH (x, a) hx).differentiableAt (by simp))).symm ▸
      (isRegularParameterOn_iff.mp ha) x ⟨hx, trivial⟩ hzero

end

/-! ## Regularity throughout a finite atlas covering the compact band -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Jets of a tuple of sheets in local coordinates (F l.587–601). -/
def sample (B : FlagFamily M) (j : J → M) (q : ℝ × (J → V)) (i : J) :=
  atChart B.projection (j i) q.1 (q.2 i)

/-- Time and chosen coordinates of a tuple of marked sources (F l.587–601). -/
def center (j x : J → M) (s : ℝ) : ℝ × (J → V) :=
  (s, fun i => chartAt V (j i) (x i))

/-- The fixed finite collection of source charts used for all active tests. -/
def cover (F : FlagFamily M) : Finset M :=
  (F.compact_core.elim_nhds_subcover (fun p => (chartAt V p).source)
    (fun p _ => (chartAt V p).open_source.mem_nhds (mem_chart_source _ _))).choose

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem covers (F : FlagFamily M) {p : M} (hp : p ∈ F.core) :
    ∃ j ∈ cover F, p ∈ (chartAt V j).source := by
  have hc := (F.compact_core.elim_nhds_subcover (fun p => (chartAt V p).source)
    (fun p _ => (chartAt V p).open_source.mem_nhds (mem_chart_source _ _))).choose_spec.2
  obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp (hc hp)
  exact ⟨i, hi, he⟩

/-- One set of coefficients treats every active configuration and every
value of the auxiliary variables. The local coordinates witnessing the
rank are independent of the auxiliary variables (F l.587–601). -/
theorem ae_rank_cover (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : 2 + 3 * k ≤ d)
    (G : Set X) (R : X → (J → Jet) → Y)
    (smooth : ContDiff ℝ ∞ (uncurry R))
    (lift : ∀ x ∈ G, ∀ v, R x v = 0 → ∀ y, ∃ u : J → Jet, (∀ i, Symmetric (u i)) ∧
      HasDerivAt (fun t : ℝ => R x (v + t • u)) y 0) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
      let B := F.displace _ hu.smooth hu.spatial
      ∀ s (x : J → M), Injective x → (∀ i, x i ∈ F.core) →
        (∀ i, b (e (s, F.embed s (x i))) ≠ 0) →
        ∀ j : J → M, (∀ i, j i ∈ cover F) → (∀ i, x i ∈ (chartAt V (j i)).source) →
         ∀ u ∈ G,
          let row (q : (ℝ × (J → V)) × X) := R q.2 (sample B j q.1)
          row (center j x s, u) = 0 → Surjective (fderiv ℝ row (center j x s, u)) := by
  classical
  let c := chartAt V (M := M)
  let T := cover F
  let C := (ℝ × (J → V)) × X
  let src (j : J → T) (q : C) (i : J) := (c (j i)).symm (q.1.2 i)
  let W (j : J → T) := {q : C | (∀ i, q.1.2 i ∈ (c (j i)).target) ∧
    Injective (src j q) ∧ (∀ i, b (e (q.1.1, F.embed q.1.1 (src j q i))) ≠ 0) ∧ q.2 ∈ G}
  have hw (i : J) : ContDiff ℝ ∞ (fun q : C => q.1.2 i) :=
    (proj (R := ℝ) (φ := fun _ : J => V) i).contDiff.comp contDiff_fst.snd
  have ha := ae_all_iff.mpr fun j : J → T =>
    ae_rank F e hb hd (fun i => j i) (fun q : C => q.1.1) (fun q => q.1.2)
      contDiff_fst.fst hw (W j) (fun _ h => h.1) (fun _ h => h.2.1)
      (fun _ h => h.2.2.1) (fun q => R q.2)
      (fun _ _ _ => (smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt)
      (fun _ h => lift _ h.2.2.2)
  filter_upwards [ha] with a h
  intro hu B s x inj _ act l hj mem u hG
  let j : J → T := fun i => ⟨l i, hj i⟩
  let q : C := (center (fun i => (j i : M)) x s, u)
  have back : src j q = x := funext fun i => (c (j i)).left_inv (mem i)
  have hq : q ∈ W j := ⟨fun i => (c (j i)).map_source (mem i), back.symm ▸ inj,
    by rw [back]; exact act, hG⟩
  exact h j q hq

/-- One set of coefficients treats every active configuration and every
value of the auxiliary variables. The local coordinates witnessing the
rank are independent of the auxiliary variables (F l.587–601). -/
theorem ae_rank_atlas (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : 2 + 3 * k ≤ d)
    (G : Set X) (R : X → (J → Jet) → Y)
    (smooth : ContDiff ℝ ∞ (uncurry R))
    (lift : ∀ x ∈ G, ∀ v, R x v = 0 → ∀ y, ∃ u : J → Jet, (∀ i, Symmetric (u i)) ∧
      HasDerivAt (fun t : ℝ => R x (v + t • u)) y 0) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
      let B := F.displace _ hu.smooth hu.spatial
      ∀ s (x : J → M), Injective x → (∀ i, x i ∈ F.core) →
        (∀ i, b (e (s, F.embed s (x i))) ≠ 0) →
        ∃ j : J → M, (∀ i, x i ∈ (chartAt V (j i)).source) ∧ ∀ u ∈ G,
          let row (q : (ℝ × (J → V)) × X) := R q.2 (sample B j q.1)
          row (center j x s, u) = 0 → Surjective (fderiv ℝ row (center j x s, u)) := by
  filter_upwards [ae_rank_cover F e hb hd G R smooth lift] with a h
  intro hu B s x inj core act
  choose j hj mem using fun i => covers F (core i)
  exact ⟨j, mem, h hu s x inj core act j hj mem⟩

end

/-! ## Avoiding higher-order equations with a free direction -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open MixedFlagSites

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The target values are attained by lines of symmetric jet variations. -/
def FullRows (G : Set X) (R : X → (J → Jet) → Y) : Prop :=
  ∀ x ∈ G, ∀ v, R x v = 0 → ∀ y, ∃ u : J → Jet, (∀ i, Symmetric (u i)) ∧
    ∀ t : ℝ, R x (v + t • u) = t • y

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem FullRows.lift {G : Set X} {R : X → (J → Jet) → Y} (h : FullRows G R)
    (x : X) (hx : x ∈ G) (v : J → Jet) (hz : R x v = 0) (y : Y) :
    ∃ u : J → Jet, (∀ i, Symmetric (u i)) ∧ HasDerivAt (fun t : ℝ => R x (v + t • u)) y 0 := by
  obtain ⟨u, hu, he⟩ := h x hx v hz y
  refine ⟨u, hu, ?_⟩
  rw [funext he]
  simpa using (hasDerivAt_id' (0 : ℝ)).smul_const y

/-- At equality of dimensions, a regular level cannot contain a straight
line of nonconstant auxiliary data, e.g. the rescalings of a distinguished
tangent direction (F l.587–601). -/
theorem ae_avoid (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : 2 + 3 * k ≤ d)
    (G : Set X) (R : X → (J → Jet) → Y)
    (smooth : ContDiff ℝ ∞ (uncurry R))
    (full : FullRows G R)
    (scale : ∀ u ∈ G, ∀ v, R u v = 0 → ∃ w : X, w ≠ 0 ∧ ∀ t : ℝ, R (u + t • w) v = 0)
    (dim : 1 + (k + 1) * 2 + Module.finrank ℝ X ≤ Module.finrank ℝ Y) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
      let B := F.displace _ hu.smooth hu.spatial
      ∀ s (x : J → M), Injective x → (∀ i, x i ∈ F.core) →
        (∀ i, b (e (s, F.embed s (x i))) ≠ 0) →
        ∃ j : J → M, (∀ i, x i ∈ (chartAt V (j i)).source) ∧ ∀ u ∈ G,
          R u (sample B j (center j x s)) ≠ 0 := by
  filter_upwards [ae_rank_atlas F e hb hd G R smooth full.lift] with a h
  intro hu B s x inj core act
  obtain ⟨j, mem, rank⟩ := h hu s x inj core act
  refine ⟨j, mem, fun u hG hz => ?_⟩
  obtain ⟨w, hw, line⟩ := scale u hG _ hz
  let C := ℝ × (J → V)
  have hv : (0, w) ≠ (0 : C × X) := fun he => hw (congrArg Prod.snd he)
  have he (t : ℝ) : R (u + t • w)
      (sample B j (center j x s + t • (0 : C))) = 0 := by
    rw [smul_zero, add_zero]
    exact line t
  have bound := dim_of_line (rank u hG hz) hv he
  simp only [FlagSourcePlane, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at bound
  omega

end

end ExoticS4.Movie.SpatialJets

namespace ExoticS4.Movie.SpatialJets

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

/-! ## Rank at a zero under a change of coordinates -/

section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [FiniteDimensional ℝ X] in
/-- Extra variables and an output change fixing zero cannot create full rank
for a singular equation of the same codimension (F l.587–601). -/
theorem rank_of_change {x : X} {g : X → Z} {f : Z → Y} {R : X → Y → Y} {h : X → Y}
    (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f (g x)) (hz : f (g x) = 0)
    (hR : DifferentiableAt ℝ (uncurry R) (x, 0)) (h0 : ∀ q, R q 0 = 0)
    (he : h =ᶠ[𝓝 x] fun q => R q (f (g q)))
    (hr : Surjective (fderiv ℝ h x)) :
    Surjective (fderiv ℝ f (g x)) := by
  let L := fderiv ℝ (uncurry R) (x, 0)
  have vanish (v : X) : L (v, 0) = 0 := by
    have e₀ : (fun u => R u 0) = fun _ => (0 : Y) := funext h0
    have d := fderiv_slice_left hR
    change fderiv ℝ (fun u => R u 0) x = _ at d
    rw [e₀, (hasFDerivAt_const (0 : Y) x).fderiv] at d
    exact DFunLike.congr_fun d.symm v
  have atg : DifferentiableAt ℝ (uncurry R) (x, f (g x)) := hz.symm ▸ hR
  have chain := atg.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (hf.hasFDerivAt.comp x hg.hasFDerivAt))
  let T := L.comp (inr ℝ X Y)
  have eqn (v : X) : fderiv ℝ h x v = T (fderiv ℝ f (g x) (fderiv ℝ g x v)) := by
    rw [he.fderiv_eq]
    have hd := DFunLike.congr_fun chain.fderiv v
    change _ = fderiv ℝ (uncurry R) (x, f (g x)) (v, fderiv ℝ f (g x) (fderiv ℝ g x v)) at hd
    rw [hz] at hd
    exact hd.trans (by
      change L (v, _) = L (0, fderiv ℝ f (g x) (fderiv ℝ g x v))
      simpa only [Prod.mk_add_mk, add_zero, zero_add, vanish] using
        L.map_add (v, 0) (0, fderiv ℝ f (g x) (fderiv ℝ g x v)))
  have onto : Surjective T := fun y =>
    let ⟨v, hv⟩ := hr y
    ⟨_, (eqn v).symm.trans hv⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := T.toLinearMap) rfl).mpr onto
  exact fun y =>
    let ⟨v, hv⟩ := hr (T y)
    ⟨_, inj ((eqn v).symm.trans hv)⟩

end

/-! ## Changing coordinates at a critical source -/

section

local notation "c" => chartAt V (M := M)

/-- Physical height, the last of the three projection coordinates. -/
def ht : Q →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ V)

theorem smooth_projection (B : FlagFamily M) (j : M) (s : ℝ) {u : V}
    (hu : u ∈ (c j).target) : ContDiffAt ℝ ∞ (B.projection s ∘ (c j).symm) u :=
  ((contDiffOn_family_chart B.smooth j).contDiffAt
    ((isOpen_univ.prod (c j).open_target).mem_nhds (x := (s, u)) ⟨trivial, hu⟩)).fst.comp
    u (contDiffAt_const.prodMk contDiffAt_id)

theorem grad (B : FlagFamily M) (j : M) (s : ℝ) {u : V} (hu : u ∈ (c j).target) :
    fderiv ℝ (B.heightInChart j s) u =
      ht.comp (atChart B.projection j s u).2.1 :=
  ht.fderiv_comp_left ((smooth_projection B j s hu).differentiableAt (by simp))

theorem hess (ℓ : Q →L[ℝ] ℝ) (B : FlagFamily M) (j : M) (s : ℝ) {u : V}
    (hu : u ∈ (c j).target) (v w : V) :
    fderiv ℝ (fderiv ℝ (ℓ ∘ (B.projection s ∘ (c j).symm))) u v w =
      ℓ ((atChart B.projection j s u).2.2 v w) := by
  let f := B.projection s ∘ (c j).symm
  have h := ℓ.iteratedFDeriv_comp_left (smooth_projection B j s hu) (i := 2) (by simp)
  have d := congrArg (fun L : V [×2]→L[ℝ] ℝ => L ![v, w]) h
  change iteratedFDeriv ℝ 2 (ℓ ∘ f) u ![v, w] = ℓ (iteratedFDeriv ℝ 2 f u ![v, w]) at d
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at d
  exact d

variable {j p : M} {B : FlagFamily M} {s : ℝ}

theorem critical (hj : p ∈ (c j).source) (hc : B.IsHeightCritical s p) :
    ht.comp (atChart B.projection j s (c j p)).2.1 = 0 := by
  rw [← grad _ _ _ ((c j).map_source hj), B.heightInChart_fderiv_eq_zero_iff _ _
    ((c j).map_source hj), (c j).left_inv hj]
  exact hc

theorem first_change (B : FlagFamily M) (s : ℝ) (hj : p ∈ (c j).source) (v : V) :
    B.projectedTangent s p v =
      (atChart B.projection j s (c j p)).2.1
        (fderiv ℝ (c j ∘ (c p).symm) (c p p) v) := by
  have h := mem_chart_source V p
  have e : (c j ∘ (c p).symm) (c p p) = c j p := congrArg (c j) ((c p).left_inv h)
  have d := fderiv_comp (𝕜 := ℝ) (g := B.projection s ∘ (c j).symm)
    (f := c j ∘ (c p).symm) (c p p)
    (e.symm ▸ (smooth_projection B j s ((c j).map_source hj)).differentiableAt (by simp))
    ((EndpointWhitney.smooth_reading_transition h hj).differentiableAt (by simp))
  rw [e] at d
  unfold FlagFamily.projectedTangent
  rw [← fderiv_comp_chartAt_symm]
  have germ := EndpointWhitney.reading_chart_germ (B.projection s) h hj
  exact DFunLike.congr_fun (germ.fderiv_eq.trans d) v

theorem second_change (hj : p ∈ (c j).source) {ℓ : Q →L[ℝ] ℝ}
    (hc : ℓ.comp (atChart B.projection j s (c j p)).2.1 = 0) (v w : V) :
    let L := fderiv ℝ (c j ∘ (c p).symm) (c p p)
    fderiv ℝ (fderiv ℝ (ℓ ∘ (B.projection s ∘ (c p).symm))) (c p p) v w =
      ℓ ((atChart B.projection j s (c j p)).2.2 (L v) (L w)) := by
  have h := mem_chart_source V p
  let φ := c j ∘ (c p).symm
  have e : φ (c p p) = c j p := congrArg (c j) ((c p).left_inv h)
  have h₂ : ContDiffAt ℝ 2 (ℓ ∘ (B.projection s ∘ (c j).symm)) (φ (c p p)) := by
    rw [e]
    exact (ℓ.contDiff.contDiffAt.comp _
      (smooth_projection B j s ((c j).map_source hj))).of_le (by simp)
  have zero : fderiv ℝ (ℓ ∘ (B.projection s ∘ (c j).symm)) (φ (c p p)) = 0 := by
    rw [e]
    exact (ℓ.fderiv_comp_left ((smooth_projection B j s
      ((c j).map_source hj)).differentiableAt (by simp))).trans hc
  have d := fderiv_fderiv_comp_apply_of_fderiv_eq_zero h₂
    ((EndpointWhitney.smooth_reading_transition h hj).of_le (by simp)) zero v w
  rw [e, hess ℓ _ _ _ ((c j).map_source hj)] at d
  have germ : ℓ ∘ (B.projection s ∘ (c p).symm) =ᶠ[𝓝 (c p p)]
      ℓ ∘ (B.projection s ∘ (c j).symm) ∘ φ :=
    EndpointWhitney.reading_chart_germ (ℓ ∘ B.projection s) h hj
  have same := (germ.sameJetAt (n := 2) (𝕜 := ℝ)).fderiv.fderiv_eq le_rfl
  exact (DFunLike.congr_fun (DFunLike.congr_fun same v) w).trans d

end

end ExoticS4.Movie.SpatialJets
