module

public import ExoticS4.Lib.Movie.Completeness.Branches.Boundary

/-! # Transversality of signed and spatial jets (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchJet

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "Ambient" => FlagAmbientSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets MixedFlagSites

local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "T" => (S × ℝ)
local notation "W" => (V × ℝ)
local notation "Dir" => (ℝ × W)
variable {f : S → Q} {b : Bool} {x : T} {n : Cov} {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {l : ℕ}
local notation "Data" => (ℝ × W × W)
local notation "Values" => (Fin 6 → Q)
local notation "Info" => (Jet × Values)

/-! ## Simultaneous variations of the signed and spatial jets -/

section

theorem realize_observed (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 5 + 6 * k ≤ d)
    (j : J → M) (s : ℝ) (x : J → V)
    (mem : ∀ i, x i ∈ (c (j i)).target)
    (inj : Injective (fun i => (c (j i)).symm (x i)))
    (active : ∀ i, cut (track F e (j i) s (x i)) ≠ 0)
    (b : J → Bool) (u : J → Data) (v : J → Info)
    (hv : ∀ i, Available (b i) (u i) (x i) (v i)) :
    ∃ l : P, ∀ (a : P) (t : ℝ) (i : J),
      observe (b i) (u i) (x i) (displaced F e cut (a + t • l) s ∘ (c (j i)).symm) =
        observe (b i) (u i) (x i) (displaced F e cut a s ∘ (c (j i)).symm) + t • v i := by
  let tr (i : J) := track F e (j i) s
  have smooth (i) := chart_smooth F e (j i) s (mem i)
  have hi : Injective (fun i => tr i (x i)) :=
    fun _ _ h => inj ((F.embedding s).injective (congrArg Prod.snd (e.injective h)))
  choose g hg he using hv
  obtain ⟨l, hl⟩ := interpolation tr x hb (r := 5) hd (fun i => (smooth i).1)
    (fun i => (smooth i).2.2) hi active g hg
  refine ⟨l, fun a t i => ?_⟩
  have affine : variation (tr i) cut (a + t • l) =
      variation (tr i) cut a + t • variation (tr i) cut l := by
    ext v <;> simp [variation]
  have hm := (smooth i).2.1.add (smooth_variation (smooth i).1 hb a)
  have hs := smooth_variation (smooth i).1 hb l
  rw [projected, projected, affine, ← add_assoc, ← he i, ← observe_eq hs (hg i) (hl i)]
  exact observe_affine hm hs _ _ _

end

/-! ## Transversality for combinations of signed and spatial jets -/

section

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- Independent variations of the equations at every zero by smooth germs (F l.587–601). -/
def Sufficient (b : J → Bool) (u : X → J → Data)
    (G : Set X) (R : X → (J → Info) → Y) : Prop :=
  ∀ x ∈ G, ∀ v, R x v = 0 → ∀ y : Y, ∀ z : J → V, ∃ w : J → Info,
    (∀ i, Available (b i) (u x i) (z i) (w i)) ∧ ∀ t : ℝ, R x (v + t • w) = t • y

/-- Spatial jets and signed derivatives at all marked sources (F l.587–601). -/
def observations (B : FlagFamily M) (j : J → M) (b : J → Bool) (u : J → Data)
    (s : ℝ) (z : J → V) (i : J) : Info :=
  observe (b i) (u i) (z i) (B.projection s ∘ (c (j i)).symm)

theorem ae_observed (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 5 + 6 * k ≤ d)
    (s : X → ℝ) (z : X → J → V) (hs : ContDiff ℝ ∞ s) (hz : ∀ i, ContDiff ℝ ∞ (z · i))
    (b : J → Bool) (u : X → J → Data) (hu : ∀ i, ContDiff ℝ ∞ (u · i))
    (G : Set X) (R : X → (J → Info) → Y)
    (smooth : ContDiff ℝ ∞ (uncurry R)) (lift : Sufficient b u G R) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ h : RelativeDisplacement (projectedPolynomialMotion e cut a),
      let B := F.displace _ h.smooth h.spatial
      ∀ j : J → M, (∀ i, j i ∈ SpatialJets.cover F) → ∀ x ∈ G,
        (∀ i, z x i ∈ (c (j i)).target) →
        Injective (fun i => (c (j i)).symm (z x i)) →
        (∀ i, cut (track F e (j i) (s x) (z x i)) ≠ 0) →
        let row (q : X) := R q (observations B j b (u q) (s q) (z q))
        row x = 0 → Surjective (fderiv ℝ row x) := by
  classical
  let U (j : J → M) := {x : X | x ∈ G ∧ (∀ i, z x i ∈ (c (j i)).target) ∧
    Injective (fun i => (c (j i)).symm (z x i)) ∧
    (∀ i, cut (track F e (j i) (s x) (z x i)) ≠ 0)}
  let D (j : J → M) (p : X × P) (i : J) :=
    observe (b i) (u p.1 i) (z p.1 i) (displaced F e cut p.2 (s p.1) ∘ (c (j i)).symm)
  let H (j : J → M) (p : X × P) := R p.1 (D j p)
  have hH (j : J → M) (p : X × P) (hp : p.1 ∈ U j) : ContDiffAt ℝ ∞ (H j) p := by
    have hD : ContDiffAt ℝ ∞ (D j) p := by
      refine contDiffAt_pi.mpr fun i => smooth_observe
        (g := fun q : (X × P) × V => displaced F e cut q.1.2 (s q.1.1) ((c (j i)).symm q.2))
        ?_ ((hz i).comp contDiff_fst).contDiffAt ((hu i).comp contDiff_fst).contDiffAt (b i)
      exact smooth_displaced F e hb (j i) (w := fun q : X × P => z q.1 i)
        (hs.comp contDiff_fst).contDiffAt contDiffAt_snd (hp.2.1 i)
    exact smooth.contDiffAt.comp (g := uncurry R) p (contDiffAt_fst.prodMk hD)
  have full (j : J → M) (p : X × P) (hp : p.1 ∈ U j) (zero : H j p = 0) :
      Surjective (fderiv ℝ (H j) p) := by
    apply onto_of_curves ((hH j p hp).differentiableAt (by simp))
    intro y
    obtain ⟨w, hw, hy⟩ := lift p.1 hp.1 (D j p) zero y (z p.1)
    obtain ⟨l, hl⟩ := realize_observed F e hb hd j _ _ hp.2.1 hp.2.2.1 hp.2.2.2 b _ w hw
    have he (t : ℝ) : H j (p.1, p.2 + t • l) = t • y :=
      (congrArg (R p.1) (funext (hl p.2 t))).trans (hy t)
    refine ⟨l, ?_⟩
    rw [funext he]
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const y
  have reg (j : J → M) := ae_isRegularParameterOn Measure.addHaar (f := H j)
    (U := U j ×ˢ univ) («c» := 0) (n := ∞) (fun p hp _ => hH j p hp.1)
    (fun p hp => full j p hp.1) (by simp)
  filter_upwards [ae_all_iff.mpr fun l : J → SpatialJets.cover F =>
    reg (fun i => l i)] with a ha
  intro h B j hj x hG mem inj act
  have hx : x ∈ U j := ⟨hG, mem, inj, act⟩
  have hr := isRegularParameterOn_iff.mp (ha fun i => ⟨j i, hj i⟩) x ⟨hx, trivial⟩
  intro row hz
  exact (fderiv_slice_left ((hH j (x, a) hx).differentiableAt (by simp))).symm ▸ hr hz

end

/-! ## Single-site transversality for a signed branch -/

section

/-- Evaluation of a single system of signed arc equations (F l.587–601). -/
def arcRow (b : Bool) (u : X → Data) (R : X → Info → Y)
    (B : FlagFamily M) (j : M) (q : S × X) : Y :=
  R q.2 (observe b (u q.2) q.1.2 (B.projection q.1.1 ∘ (c j).symm))

/-- Independent variations of a single system of arc equations (F l.587–601). -/
def ArcFull (b : Bool) (u : X → Data) (R : X → Info → Y) : Prop :=
  ∀ x v, R x v = 0 → ∀ (y : Y) (z : V), ∃ w : Info,
    Available b (u x) z w ∧ ∀ t : ℝ, R x (v + t • w) = t • y

theorem ae_arc [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 5 ≤ d)
    {b : Bool} {u : X → Data} (hu : ContDiff ℝ ∞ u)
    {R : X → Info → Y} (hr : ContDiff ℝ ∞ (uncurry R)) (lift : ArcFull b u R) :
    ∀ᵐ a : P ∂Measure.addHaar, InAtlas F e cut a fun B j z =>
      ∀ x, arcRow b u R B j (z, x) = 0 → Surjective (fderiv ℝ (arcRow b u R B j) (z, x)) := by
  let L (q : S × X) (v : Fin 1 → Info) := R q.2 (v 0)
  have hL : ContDiff ℝ ∞ (uncurry L) :=
    hr.comp (contDiff_fst.snd.prodMk ((contDiff_apply ℝ _ 0).comp contDiff_snd))
  have h : Sufficient (k := 0) (fun _ => b) (fun q : S × X => fun _ => u q.2) univ L := by
    intro q _ v hv y z
    obtain ⟨w, hw, he⟩ := lift _ _ hv y (z 0)
    exact ⟨fun _ => w, fun i => by rw [show i = 0 by omega]; exact hw, he⟩
  filter_upwards [ae_observed F e hb (k := 0) hd (fun q : S × X => q.1.1)
    (fun q => fun _ => q.1.2) contDiff_fst.fst (fun _ => contDiff_fst.snd)
    _ _ (fun _ => hu.comp contDiff_snd) _ _ hL h] with a ha
  intro hv B s p _ act j hj hm x hz
  exact ha hv (fun _ => j) (fun _ => hj) ((s, c j p), x) trivial
    (fun _ => (c j).map_source hm) (fun _ _ _ => by omega)
    (fun _ => by simpa only [track, (c j).left_inv hm] using act) hz

end

/-! ## The third and fifth jets testing horizontal branches -/

section

local notation "Low" => (Q × Q × ℝ)
local notation "High" => (Low × Q × ℝ)

/-- The first and third projection derivatives and second height derivative (F l.587–601). -/
def low (v : Info) : Low := (v.2 1, v.2 3, ht (v.2 2))

/-- The lower equations together with the fifth projection and fourth height derivatives (F
l.587–601). -/
def high (v : Info) : High := (low v, v.2 5, ht (v.2 4))

/-- Arc data with vanishing fourth derivative of midpoint and slope (F l.587–601). -/
def lower (x : Dir) : Data := (x.1, x.2, 0)

theorem smooth_lower : ContDiff ℝ ∞ lower :=
  contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)

theorem smooth_low : ContDiff ℝ ∞ low := by unfold low; fun_prop

theorem smooth_high : ContDiff ℝ ∞ high :=
  smooth_low.prodMk (by fun_prop)

theorem high_available (b : Bool) (x : Data) (z : V) (y : High) :
    ∃ w : Info, Available b x z w ∧ high w = y := by
  let a : Q := (0, 0, y.1.2.2)
  let v : Q := (0, 0, y.2.2)
  obtain ⟨w, hw, he⟩ := available_values b x z ![0, y.1.1, a, y.1.2.1, v, y.2.1]
  exact ⟨w, hw, by unfold high low; rw [he]; rfl⟩

theorem low_affine (v w : Info) (t : ℝ) : low (v + t • w) = low v + t • low w :=
  Prod.ext rfl (Prod.ext rfl (show ht (v.2 2 + t • w.2 2) = _ by rw [map_add, map_smul]; rfl))

theorem high_affine (v w : Info) (t : ℝ) : high (v + t • w) = high v + t • high w :=
  Prod.ext (low_affine v w t) (Prod.ext rfl
    (show ht (v.2 4 + t • w.2 4) = _ by rw [map_add, map_smul]; rfl))

theorem low_full (b : Bool) : ArcFull b lower (fun _ => low) := by
  intro x v hv y z
  dsimp only at hv
  obtain ⟨w, hw, h⟩ := high_available b (lower x) z (y, 0)
  have e : low w = y := congrArg Prod.fst h
  exact ⟨w, hw, fun t => by dsimp only; rw [low_affine, hv, e, zero_add]⟩

theorem high_full (b : Bool) : ArcFull b id (fun _ => high) := by
  intro x v hv y z
  dsimp only at hv
  obtain ⟨w, hw, h⟩ := high_available b x z y
  exact ⟨w, hw, fun t => by dsimp only; rw [high_affine, hv, h, zero_add]⟩

/-- The lower horizontal branch equations on the actual projection (F l.587–601). -/
def LocusLow (B : FlagFamily M) (j : M) (b : Bool) := arcRow b lower (fun _ => low) B j
/-- The extended horizontal branch equations on the actual projection (F l.587–601). -/
def LocusHigh (B : FlagFamily M) (j : M) (b : Bool) := arcRow b id (fun _ => high) B j

/-- Regularity of the lower system and exclusion of a higher degeneracy (F l.587–601). -/
structure HorizontalTest (B : FlagFamily M) (j : M) (z : S) : Prop where
  simple : ∀ b u, LocusLow B j b (z, u) = 0 → Injective (fderiv ℝ (LocusLow B j b) (z, u))
  inward : ∀ b u, LocusHigh B j b (z, u) ≠ 0

theorem ae_horizontal (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 5 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, InAtlas F e cut a HorizontalTest := by
  filter_upwards [ae_all_iff.mpr fun b => ae_arc F e hb hd (R := fun _ => low)
    smooth_lower
    (smooth_low.comp contDiff_snd) (low_full b), ae_all_iff.mpr fun b =>
    ae_arc F e hb hd (R := fun _ => high) contDiff_id
      (smooth_high.comp contDiff_snd) (high_full b)] with a hl hh
  intro hu B s p hp act j hj hm
  constructor
  · intro b u hz
    exact ((isInvertible_iff_surjective_of_finrank_eq
      (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod])).mpr
        (hl b hu s p hp act j hj hm u hz)).injective
  · intro b u hz
    have hr : Surjective (fderiv ℝ (LocusHigh B j b) ((s, c j p), u)) :=
      hh b hu s p hp act j hj hm u hz
    have bound := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ (LocusHigh B j b) ((s, c j p), u)).toLinearMap) hr
    simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod] at bound

end

/-! ## A fixed-time third-jet obstruction at a boundary fold -/

section

/-- A boundary tangent with normalized spatial component (F l.587–601). -/
def tangentDir (l : Bool) (x : V) : W := (dir l x.1, x.2)

/-- The branch equation, time-critical tangent equation and third odd derivative (F l.587–601). -/
def wall (b l : Bool) (x : Dir × V) (v : Info) : Q × Q × Q :=
  (raw b x.1.1 v.1, rate b x.1.1 (tangentDir l x.2) v.1, v.2 3)

/-- Arc data for the boundary fold equations (F l.587–601). -/
def wallData (x : Dir × V) : Data := (x.1.1, x.1.2, 0)

theorem smooth_wall (b l : Bool) : ContDiff ℝ ∞ (uncurry (wall b l)) := by
  unfold uncurry wall raw rate tangentDir dir
  fun_prop

theorem smooth_wallData : ContDiff ℝ ∞ wallData := by unfold wallData; fun_prop

theorem wall_full (b l : Bool) : ArcFull b wallData (wall b l) := by
  intro x v hz y z
  obtain ⟨j, hj, hr, ht⟩ := lift_rate b x.1.1 (tangentDir l x.2) (dir_ne _ _) (y.1, y.2.1)
  obtain ⟨w, hw, h₁, h₂⟩ := available_third b (wallData x) z j hj y.2.2
  have he : wall b l x w = y := by
    unfold wall
    rw [h₁, h₂]
    exact Prod.ext hr (Prod.ext ht rfl)
  refine ⟨w, hw, fun t => ?_⟩
  have h : wall b l x (v + t • w) = wall b l x v + t • wall b l x w := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change (v.1.2.1 + t • w.1.2.1) (dir b x.1.1) = _
      rw [add_apply, smul_apply]
      rfl
    · let u := tangentDir l x.2
      change (v.1.2.2 + t • w.1.2.2) u.1 (dir b x.1.1) +
        u.2 • (v.1.2.1 + t • w.1.2.1) (basis (!b)) =
        rate b x.1.1 u v.1 + t • rate b x.1.1 u w.1
      unfold rate
      rw [add_apply, add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_add,
        smul_comm u.2 t, add_add_add_comm, smul_add]
  rw [h, hz, he, zero_add]

/-- The boundary fold equations on the projected family (F l.587–601). -/
def wallMap (B : FlagFamily M) (j : M) (b l : Bool) :=
  arcRow b wallData (wall b l) B j

/-- The extended boundary fold equations have injective derivative at their zeros (F l.587–601).
-/
def FoldTest (B : FlagFamily M) (j : M) (z : S) : Prop :=
  ∀ b l x, wallMap B j b l (z, x) = 0 → Injective (fderiv ℝ (wallMap B j b l) (z, x))

theorem ae_fold (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 5 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, InAtlas F e cut a FoldTest := by
  filter_upwards [ae_all_iff.mpr fun b => ae_all_iff.mpr fun l =>
    ae_arc F e hb hd smooth_wallData (smooth_wall b l) (wall_full b l)] with a ha
  intro hu B s p hp act j hj hm b l u hz
  exact ((isInvertible_iff_surjective_of_finrank_eq
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod])).mpr
      (ha b l hu s p hp act j hj hm u hz)).injective

end

end ExoticS4.Movie.BranchJet

namespace ExoticS4.Movie.BranchJet

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest FlagFamily

local notation "T" => (S × ℝ)
local notation "W" => (V × ℝ)
variable {f : S → Q} {b : Bool} {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)

/-! ## Passing from even midpoint jets to signed projection jets -/

section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {m l : ℕ}

theorem composition {g h : ℝ → X} {f : X → Y} (he : SameJetAt ℝ m 0 g h)
    (hg : ContDiffAt ℝ ∞ g 0) (hh : ContDiffAt ℝ ∞ h 0) (hf : ContDiffAt ℝ ∞ f (g 0)) :
    SameJetAt ℝ m 0 (f ∘ g) (f ∘ h) :=
  he.comp (SameJetAt.refl f _) (hg.of_le (by simp)) (hh.of_le (by simp))
    (hf.of_le (by simp)) (by rw [← he.apply_eq]; exact hf.of_le (by simp))

theorem product {g h : ℝ → X} {u v : ℝ → Y} (he : SameJetAt ℝ m 0 g h)
    (hv : SameJetAt ℝ m 0 u v) (hg : ContDiffAt ℝ ∞ g 0) (hh : ContDiffAt ℝ ∞ h 0)
    (hu : ContDiffAt ℝ ∞ u 0) (hw : ContDiffAt ℝ ∞ v 0) :
    SameJetAt ℝ m 0 (fun t => (g t, u t)) (fun t => (h t, v t)) :=
  he.prodMk hv (hg.of_le (by simp)) (hh.of_le (by simp))
    (hu.of_le (by simp)) (hw.of_le (by simp))

/-- An arc in the source with prescribed time, midpoint and separation (F l.587–601). -/
def placed (b : Bool) (τ : ℝ → ℝ) (g : ℝ → W) (t : ℝ) : S := (τ t, shift b (g t, t))

theorem signed_jets {τ : ℝ → ℝ} {g : ℝ → W} {w a : W}
    (ht : ContDiffAt ℝ ∞ τ 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hτ : SameJetAt ℝ m 0 τ (fun _ => τ 0)) (he : (fun t => g (-t)) =ᶠ[𝓝 0] g)
    (h₂ : iteratedDeriv 2 g 0 = w) (h₄ : 4 ≤ m → iteratedDeriv 4 g 0 = a)
    (hm : m ≤ 5) (b : Bool) {f : S → Q} (hf : ContDiffAt ℝ ∞ f (τ 0, (g 0).1)) :
    ∀ i ≤ m, coeff i b (g 0).2 w a (g 0).1 (fun z => f (τ 0, z)) =
      iteratedDeriv i (f ∘ placed b τ g) 0 := by
  have hv := same_evenArc he rfl h₂ h₄ hm
  have hw := composition (product hv (SameJetAt.refl id _) hg
    (smooth_evenArc _ _ _).contDiffAt contDiffAt_id contDiffAt_id) (hg.prodMk contDiffAt_id)
    ((smooth_evenArc _ _ _).contDiffAt.prodMk contDiffAt_id) (smooth_shift b).contDiffAt
  have h₀ : placed b τ g 0 = (τ 0, (g 0).1) := by simp [placed, shift]
  have h := product hτ hw ht contDiffAt_const
    ((smooth_shift b).contDiffAt.comp 0 (hg.prodMk contDiffAt_id))
    ((smooth_shift b).contDiffAt.comp 0 ((smooth_evenArc _ _ _).contDiffAt.prodMk contDiffAt_id))
  have h' := composition h (ht.prodMk ((smooth_shift b).contDiffAt.comp 0
      (hg.prodMk contDiffAt_id)))
    (contDiffAt_const.prodMk (smooth_arc b (g 0).1 (g 0).2 w a).contDiffAt)
    (show ContDiffAt ℝ ∞ f (placed b τ g 0) by rwa [h₀])
  exact curve_jets.mp h'.symm

theorem deriv_two (g : ℝ → X) : iteratedDeriv 2 g 0 = acc g 0 1 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply, acc, map_zero, add_zero]

end

/-! ## Recovering signed projection jets on the original surface -/

section

namespace Resolved

variable (R : Resolved B s p j b r)

/-- Projection to the midpoint and slope coordinates (F l.587–601). -/
def forgetTime : T →L[ℝ] W := ((snd ℝ ℝ V).comp (fst ℝ S ℝ)).prod (snd ℝ S ℝ)

/-- Outer time along the resolved graph (F l.587–601). -/
def parameter := time ∘ R.graph.g
/-- Midpoint and slope along the resolved graph (F l.587–601). -/
def midpoint := forgetTime ∘ R.graph.g

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
@[simp] theorem parameter_zero : R.parameter 0 = s := by
  rw [parameter, Function.comp_apply, R.graph.center]
  rfl

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
@[simp] theorem midpoint_zero : R.midpoint 0 = (c j p, r) := by
  rw [midpoint, Function.comp_apply, R.graph.center]
  rfl

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem smooth_midpoint : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ R.midpoint z :=
  R.graph.smooth.mono fun _ h => forgetTime.contDiff.contDiffAt.comp _ h

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem smooth_parameter : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ R.parameter z :=
  R.graph.smooth.mono fun _ h => time.contDiff.contDiffAt.comp _ h

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem signed_time : R.parameter =ᶠ[𝓝 0] R.chart.reduced.time ∘ squareSep := by
  filter_upwards [R.chart.realizes, R.formula] with z hz he
  exact (congrArg Prod.fst he).symm.trans hz.1

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem signed_height :
    R.chart.reduced.height ∘ squareSep =ᶠ[𝓝 0] ht ∘ R.γ ∘ squareSep := by
  filter_upwards [R.chart.realizes, R.projects.2] with z hz he
  exact hz.2.symm.trans (congrArg ht he.symm)

/-- Time and position of the first ordered source (F l.587–601). -/
def located (z : V) : S := (R.parameter z, shift b (R.midpoint z, z.2))

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem signed_projection :
    Confluence.position B j ∘ R.located =ᶠ[𝓝 0] R.γ ∘ squareSep := by
  have h : (R.chart.signed.chart 0).val.2 0 ∈ (c j).source := by
    rw [R.chart.signed.centered]
    exact R.mem
  have hc := ((continuous_apply (0 : Fin 2)).comp
    (continuous_snd.comp continuous_subtypeVal)).continuousAt.comp
    (R.chart.signed.chart.continuousAt R.chart.signed.zero_mem)
  filter_upwards [R.projects.2, R.formula, hc.eventually_mem ((c j).open_source.mem_nhds h)]
    with z hz he hm
  have h₁ : R.chart.signed.time z = R.parameter z := congrArg Prod.fst he
  have h₂ : c j ((R.chart.signed.chart z).val.2 0) = shift b (R.midpoint z, z.2) :=
    congrArg (fun q => q.2 0) he
  have h₃ : (c j).symm (shift b (R.midpoint z, z.2)) = (R.chart.signed.chart z).val.2 0 :=
    (congrArg (c j).symm h₂.symm).trans ((c j).left_inv hm)
  change B.projection (R.parameter z) ((c j).symm (shift b (R.midpoint z, z.2))) = _
  rw [h₃, ← h₁]
  exact hz.symm

end Resolved

end

/-! ## Even paths through the signed resolution -/

section

namespace Resolved

variable (R : Resolved B s p j b r)

/-- Smoothness and chart membership for the resolved graph near the diagonal (F l.587–601). -/
structure Ready (R : Resolved B s p j b r) (z : V) : Prop where
  parameter : ContDiffAt ℝ ∞ R.parameter z
  midpoint : ContDiffAt ℝ ∞ R.midpoint z
  even : R.midpoint ∘ flip =ᶠ[𝓝 z] R.midpoint
  mem : (R.midpoint z).1 ∈ (c j).target
  projection : Confluence.position B j ∘ R.located =ᶠ[𝓝 z] R.γ ∘ squareSep

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem ready : ∀ᶠ z in 𝓝 0, R.Ready z := by
  have he : R.midpoint ∘ flip =ᶠ[𝓝 0] R.midpoint :=
    (R.graph.even R.smooth).mono fun _ h => congrArg forgetTime h
  have hm : (R.midpoint 0).1 ∈ (c j).target := by
    rw [midpoint_zero]
    exact (c j).map_source R.mem
  filter_upwards [R.smooth_parameter, R.smooth_midpoint, he.eventually_nhds,
    R.smooth_midpoint.self_of_nhds.continuousAt.fst.eventually_mem
      ((c j).open_target.mem_nhds hm), R.signed_projection.eventually_nhds] with z ht hg he hm hp
  exact ⟨ht, hg, he, hm, hp⟩

/-- Signed derivatives based at the resolved midpoint and slope (F l.587–601). -/
def vector (R : Resolved B s p j b r) (z : V) (w a : W) : Fin 6 → Q :=
  (observe b ((R.midpoint z).2, w, a) (R.midpoint z).1
    (B.projection (R.parameter z) ∘ (c j).symm)).2

variable {R} {η : ℝ → V} {m : ℕ}

theorem path_jets (h : R.Ready (η 0)) (hη : ContDiffAt ℝ ∞ η 0)
    (hev : ∀ t, η (-t) = flip (η t)) (hs : ∀ t, (η t).2 = t)
    (hτ : SameJetAt ℝ m 0 (R.parameter ∘ η) (fun _ => R.parameter (η 0)))
    {w a : W} (h₂ : iteratedDeriv 2 (R.midpoint ∘ η) 0 = w)
    (h₄ : 4 ≤ m → iteratedDeriv 4 (R.midpoint ∘ η) 0 = a) (hm : m ≤ 5)
    (i : Fin 6) (hi : i.val ≤ m) :
    R.vector (η 0) w a i = iteratedDeriv i (R.γ ∘ squareSep ∘ η) 0 := by
  have he : (fun t => R.midpoint (η (-t))) =ᶠ[𝓝 0] R.midpoint ∘ η := by
    filter_upwards [hη.continuousAt.tendsto.eventually h.even] with t ht
    rw [hev]
    exact ht
  have hp : ContDiffAt ℝ ∞ (Confluence.position B j)
      (R.parameter (η 0), (R.midpoint (η 0)).1) :=
    (contDiffOn_family_chart B.smooth j).fst.contDiffAt
      ((isOpen_univ.prod (c j).open_target).mem_nhds ⟨trivial, h.mem⟩)
  have hj := signed_jets (h.parameter.comp _ hη) (h.midpoint.comp _ hη)
    hτ he h₂ h₄ hm b hp i hi
  have eq : placed b (R.parameter ∘ η) (R.midpoint ∘ η) = R.located ∘ η := by
    funext t
    simp [placed, located, hs]
  rw [eq] at hj
  exact hj.trans ((h.projection.comp_tendsto hη.continuousAt.tendsto).iteratedDeriv_eq i)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem path_odd (hev : ∀ t, η (-t) = flip (η t)) (hm : Odd m) :
    iteratedDeriv m (R.γ ∘ squareSep ∘ η) 0 = 0 := by
  apply even_jet _ hm
  exact Eventually.of_forall fun t => by simp [hev, flip, squareSep]

end Resolved

end

/-! ## Bending the transverse parameter by a quadratic term -/

section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {l : ℕ}

theorem still {f : X → Y} {g : ℝ → X} (hi : Injective (fderiv ℝ f (g 0)))
    (hg : DifferentiableAt ℝ g 0) (he : f ∘ g =ᶠ[𝓝 0] fun _ => 0) :
    fderiv ℝ g 0 1 = 0 := by
  apply hi
  rw [map_zero]
  by_cases hf : DifferentiableAt ℝ f (g 0)
  · have h := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ hf hg, fderiv_fun_const] at h
    exact DFunLike.congr_fun h 1
  · rw [fderiv_zero_of_not_differentiableAt hf, zero_apply]

/-- A path tangent to the separation axis with prescribed boundary acceleration (F l.587–601). -/
def bend (a : ℝ) (t : ℝ) : V := (term 2 a t, t)

@[simp] theorem bend_zero (a : ℝ) : bend a 0 = 0 := by simp [bend, term, Prod.mk_zero_zero]

theorem bend_even (a t : ℝ) : bend a (-t) = flip (bend a t) := by simp [bend, term, flip]

theorem smooth_bend (a : ℝ) : ContDiff ℝ ∞ (bend a) := (smooth_term _ _).prodMk contDiff_id

theorem bend_velocity (a : ℝ) : fderiv ℝ (bend a) 0 1 = north := by
  have hd := ((smooth_term 2 a).differentiable (by simp) 0).hasDerivAt
  have e := jet_term 2 1 a
  rw [iteratedDeriv_one, ite_eq_right (by decide)] at e
  have h := hd.prodMk (hasDerivAt_id' (0 : ℝ))
  rw [e] at h
  exact h.deriv

theorem bend_second (a : ℝ) : acc (bend a) 0 1 0 = a • east := by
  have h := jet_term 2 2 a
  rw [deriv_two, ite_eq_left rfl] at h
  rw [show bend a = fun z => (term 2 a z, id z) by rfl,
    acc_prod (smooth_term _ _).contDiffAt contDiffAt_id, acc_id, h]
  ext <;> simp

theorem bend_acc {g : V → X} (hg : ContDiffAt ℝ ∞ g 0) (a : ℝ) :
    iteratedDeriv 2 (g ∘ bend a) 0 =
      acc g 0 north 0 + a • fderiv ℝ g 0 east := by
  have h : ContDiffAt ℝ ∞ g (bend a 0) := by rwa [bend_zero]
  rw [deriv_two, acc_comp (smooth_bend a).contDiffAt h, bend_zero, bend_velocity, bend_second]
  simp only [acc, map_smul, map_zero, add_zero]

end

end ExoticS4.Movie.BranchJet
