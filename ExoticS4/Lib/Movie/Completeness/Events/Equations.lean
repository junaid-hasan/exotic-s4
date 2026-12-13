module

public import ExoticS4.Lib.Movie.Completeness.Branches.Passage

/-! # Simultaneous incidence equations and continuation (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
local notation "Ambient" => FlagAmbientSpace
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily

local notation "W" => (V × ℝ)

open BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m l : ℕ}
local notation "Data" => (ℝ × W × W)
local notation "Values" => (Fin 6 → Q)
local notation "Info" => (Jet × Values)

/-! ## Jet equations with a distinguished movie height -/

section

/-- A system of equations for an event at distinct source points. The
distinguished sheet gives the value used to compare heights at different
events. Variations must prescribe this height independently of the equations
(F l.587–601). -/
structure Test where
  /-- Marked source indices. -/
  I : Type
  [fin : Fintype I]
  /-- Distinguished sheet used to compare heights. -/
  base : I
  /-- Auxiliary variables for the incidence conditions. -/
  U : Type
  [ug : NormedAddCommGroup U]
  [us : NormedSpace ℝ U]
  [uf : FiniteDimensional ℝ U]
  /-- Target space of the equations. -/
  Y : Type
  [yg : NormedAddCommGroup Y]
  [ys : NormedSpace ℝ Y]
  [yf : FiniteDimensional ℝ Y]
  /-- The coordinate used to normalize a kernel direction. -/
  axis : I → Bool
  /-- The signed arc used for the higher derivatives at a branch. -/
  arc : U → I → Data
  /-- Admissible values of the auxiliary variables. -/
  domain : Set U
  /-- The equations on the derivative data. -/
  rows : U → (I → Info) → Y
  smooth_arc : ∀ i, ContDiff ℝ ∞ (arc · i)
  smooth_rows : ContDiff ℝ ∞ (uncurry rows)
  lift : ∀ u ∈ domain, ∀ (v : I → Info) (z : I → V) (y : Y) (h : ℝ),
    rows u v = 0 → ∃ w : I → Info,
    (∀ i, Available (axis i) (arc u i) (z i) (w i)) ∧ ht (w base).1.1 = h ∧
    ∀ t : ℝ, rows u (v + t • w) = rows u v + t • y

attribute [instance] Test.fin Test.ug Test.us Test.uf Test.yg Test.ys Test.yf

namespace Test

variable (D : Test)

/-- Spatial coordinates of the marked points and auxiliary variables (F l.587–601). -/
abbrev Space := (D.I → V) × D.U

/-- All variables including outer time (F l.587–601). -/
abbrev Config := ℝ × D.Space

/-- Number of marked sources (F l.587–601). -/
def size := Fintype.card D.I

/-- Excess of equations over the number of variables at fixed time (F l.587–601). -/
def Count (d : ℕ) : Prop := Module.finrank ℝ D.Y = Module.finrank ℝ D.Space + d

/-- Derivatives of the projected sheet at a marked source (F l.587–601). -/
def sampleAt (B : FlagFamily M) (j : D.I → M) (q : D.Config) (i : D.I) :=
  observe (D.axis i) (D.arc q.2.2 i) (q.2.1 i) (B.projection q.1 ∘ (c (j i)).symm)

/-- The equations on the projected family (F l.587–601). -/
def equation (B : FlagFamily M) (j : D.I → M) (q : D.Config) :=
  D.rows q.2.2 (D.sampleAt B j q)

/-- Height of the distinguished source (F l.587–601). -/
def height (B : FlagFamily M) (j : D.I → M) (q : D.Config) :=
  B.height q.1 ((c (j D.base)).symm (q.2.1 D.base))

/-- Coordinates of a choice of charts, points, time and auxiliary variables (F l.587–601). -/
def atSite (j x : D.I → M) (s : ℝ) (u : D.U) : D.Config :=
  (s, (fun i => c (j i) (x i)), u)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem height_at (B : FlagFamily M) (s : ℝ) (u : D.U)
    {j x : D.I → M} (hm : ∀ i, x i ∈ (c (j i)).source) :
    D.height B j (D.atSite j x s u) = B.height s (x D.base) := by
  simp only [height, atSite, (c _).left_inv (hm _)]

theorem size_pos : 0 < D.size := @Fintype.card_pos D.I _ ⟨D.base⟩

theorem dimension : Module.finrank ℝ D.Space = D.size * 2 + Module.finrank ℝ D.U := by
  simp [Space, size, FlagSourcePlane, Module.finrank_prod, Module.finrank_pi_fintype]

end Test

end

/-! ## Regularity of an event equation at all active sites -/

section

namespace Test

variable (D : Test)

/-- The equations are regular at every active incidence in the chosen atlas (F l.587–601). -/
def Regular (B : FlagFamily M) (atlas : Finset M) (active : ℝ → M → Prop) : Prop :=
  ∀ (j x : D.I → M) (s : ℝ) (u : D.U), (∀ i, j i ∈ atlas) →
    (∀ i, x i ∈ (c (j i)).source) → Injective x → (∀ i, active s (x i)) → u ∈ D.domain →
    D.equation B j (D.atSite j x s u) = 0 →
      Surjective (fderiv ℝ (D.equation B j) (D.atSite j x s u))

theorem ae_regular (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 6 * D.size ≤ d + 1) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ hu : RelativeDisplacement (projectedPolynomialMotion e cut a),
      D.Regular (F.displace _ hu.smooth hu.spatial) (SpatialJets.cover F)
        (fun s p => cut (e (s, F.embed s p)) ≠ 0) := by
  let k := D.size - 1
  have ek : D.size = k + 1 := by have := D.size_pos; omega
  let τ : D.I ≃ Fin (k + 1) := Fintype.equivFinOfCardEq ek
  let R (q : D.Config) (v : Fin (k + 1) → Info) := D.rows q.2.2 (v ∘ τ)
  let b := D.axis ∘ τ.symm
  let u (q : D.Config) := D.arc q.2.2 ∘ τ.symm
  let z (q : D.Config) := q.2.1 ∘ τ.symm
  have hr : ContDiff ℝ ∞ (uncurry R) := by
    have hv : ContDiff ℝ ∞ (fun p : D.Config × (Fin (k + 1) → Info) => p.2 ∘ τ) :=
      contDiff_pi.mpr fun i => (contDiff_apply ℝ _ (τ i)).comp contDiff_snd
    exact D.smooth_rows.comp (contDiff_fst.snd.snd.prodMk hv)
  have h : Sufficient b u {q : D.Config | q.2.2 ∈ D.domain} R := by
    intro q hq v hz y w
    obtain ⟨l, hl, _, he⟩ := D.lift q.2.2 hq (v ∘ τ) (w ∘ τ) y 0 hz
    refine ⟨l ∘ τ.symm, fun i => ?_, fun t => ?_⟩
    · simpa only [b, u, Function.comp_apply, Equiv.apply_symm_apply] using hl (τ.symm i)
    · have e₀ : (v + t • (l ∘ τ.symm)) ∘ τ = v ∘ τ + t • l := by
        funext i
        simp
      unfold R
      rw [e₀, he, show D.rows q.2.2 (v ∘ τ) = 0 from hz, zero_add]
  have hw (i) : ContDiff ℝ ∞ (z · i) :=
    (contDiff_apply ℝ _ (τ.symm i)).comp contDiff_snd.fst
  have hu (i) : ContDiff ℝ ∞ (u · i) := (D.smooth_arc (τ.symm i)).comp contDiff_snd.snd
  filter_upwards [ae_observed F e hb (k := k) (d := d) (by omega) Prod.fst z contDiff_fst hw
    b u hu _ R hr h] with a ha
  intro hv j x s w hj hm hi ha' hw hz
  let p := D.atSite j x s w
  let l := j ∘ τ.symm
  let B := F.displace _ hv.smooth hv.spatial
  have h₀ (i) : (c (l i)).symm (z p i) = x (τ.symm i) :=
    (c (l i)).left_inv (hm _)
  have he : (fun q : D.Config => R q (observations B l b (u q) q.1 (z q))) =
      D.equation B j := by
    funext q
    apply congrArg (D.rows q.2.2)
    funext i
    simp only [observations, sampleAt, b, u, z, l, Function.comp_apply, Equiv.symm_apply_apply]
  have H := ha hv l (fun _ => hj _) p hw (fun _ => (c _).map_source (hm _))
    (fun i j hij => τ.symm.injective (hi ((h₀ i).symm.trans (hij.trans (h₀ j)))))
    (fun i => by unfold track; rw [h₀]; exact ha' _)
  rw [he] at H
  exact H hz

end Test

end

/-! ## Simultaneous events and equality of their heights -/

section

namespace Test

variable (D : Test)
variable (L : Test) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- Simultaneous equations with a linear constraint on the height difference (F l.587–601). -/
def pairRows (π : ℝ →L[ℝ] A) (u : D.U × L.U) (v : D.I ⊕ L.I → Info) :=
  (D.rows u.1 (v ∘ Sum.inl), L.rows u.2 (v ∘ Sum.inr),
    π (ht (v (.inl D.base)).1.1 - ht (v (.inr L.base)).1.1))

/-- The combined test on two disjoint groups of sources (F l.587–601). -/
def pair (π : ℝ →L[ℝ] A) (hp : Surjective π) : Test where
  I := D.I ⊕ L.I
  base := .inl D.base
  U := D.U × L.U
  Y := D.Y × L.Y × A
  axis := Sum.elim D.axis L.axis
  arc u := Sum.elim (D.arc u.1) (L.arc u.2)
  domain := D.domain ×ˢ L.domain
  rows := D.pairRows L π
  smooth_arc := by
    rintro (i | i)
    · exact (D.smooth_arc i).comp contDiff_fst
    · exact (L.smooth_arc i).comp contDiff_snd
  smooth_rows := by
    let Z₀ := (D.U × L.U) × (D.I ⊕ L.I → Info)
    have h (i) : ContDiff ℝ ∞ (fun x : Z₀ => x.2 i) :=
      (contDiff_apply ℝ _ i).comp contDiff_snd
    have hl : ContDiff ℝ ∞ (fun x : Z₀ => x.2 ∘ Sum.inl) :=
      contDiff_pi.mpr fun i => h (.inl i)
    have hr : ContDiff ℝ ∞ (fun x : Z₀ => x.2 ∘ Sum.inr) :=
      contDiff_pi.mpr fun i => h (.inr i)
    exact (D.smooth_rows.comp (contDiff_fst.fst.prodMk hl)).prodMk
      ((L.smooth_rows.comp (contDiff_fst.snd.prodMk hr)).prodMk
        (π.contDiff.comp ((ht.contDiff.comp (h (.inl D.base)).fst.fst).sub
          (ht.contDiff.comp (h (.inr L.base)).fst.fst))))
  lift := by
    intro u hu v z y a hz
    obtain ⟨b, hb⟩ := hp y.2.2
    obtain ⟨w, hw, ew, fw⟩ := D.lift u.1 hu.1 (v ∘ Sum.inl) (z ∘ Sum.inl) y.1 a
      (congrArg Prod.fst hz)
    obtain ⟨l, hl, el, fl⟩ := L.lift u.2 hu.2 (v ∘ Sum.inr) (z ∘ Sum.inr) y.2.1 (a-b)
      (congrArg (fun z => z.2.1) hz)
    refine ⟨Sum.elim w l, ?_, ew, fun t => ?_⟩
    · rintro (i | i)
      · exact hw i
      · exact hl i
    refine Prod.ext (fw t) (Prod.ext (fl t) ?_)
    change π (ht ((v (.inl D.base)).1.1 + t • (w D.base).1.1) -
      ht ((v (.inr L.base)).1.1 + t • (l L.base).1.1)) =
      π (ht (v (.inl D.base)).1.1 - ht (v (.inr L.base)).1.1) + t • y.2.2
    rw [map_add, map_add, map_smul, map_smul, ew, el, add_sub_add_comm, ← smul_sub, sub_sub_cancel,
      map_add, map_smul, hb]

/-- Simultaneous events (F l.587–601). -/
def append := D.pair L (0 : ℝ →L[ℝ] Fin 0 → ℝ) (fun _ => ⟨0, Subsingleton.elim _ _⟩)

/-- Simultaneous events at a common height (F l.587–601). -/
def tie := D.pair L (ContinuousLinearMap.id ℝ ℝ) surjective_id

theorem size_pair (π : ℝ →L[ℝ] A) (hp : Surjective π) :
    (D.pair L π hp).size = D.size + L.size := by exact Fintype.card_sum

theorem count_pair (π : ℝ →L[ℝ] A) (hp : Surjective π)
    (hd : D.Count m) (hl : L.Count l) :
    (D.pair L π hp).Count (m + l + Module.finrank ℝ A) := by
  unfold Count at *
  rw [dimension] at hd hl ⊢
  rw [size_pair]
  change Module.finrank ℝ (D.Y × L.Y × A) = _ + Module.finrank ℝ (D.U × L.U) + _
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, hd, hl]
  omega

variable {D L}

theorem Count.append (hd : D.Count m) (hl : L.Count l) :
    (D.append L).Count (m + l) := by
  simpa only [Test.append, Module.finrank_pi, Fintype.card_fin, Nat.add_zero] using
    count_pair D L (0 : ℝ →L[ℝ] Fin 0 → ℝ) (fun _ => ⟨0, Subsingleton.elim _ _⟩) hd hl

theorem Count.tie (hd : D.Count m) (hl : L.Count l) : (D.tie L).Count (m + l + 1) := by
  simpa only [Test.tie, Module.finrank_self] using
    count_pair D L (ContinuousLinearMap.id ℝ ℝ) surjective_id hd hl

end Test

end

/-! ## Marked solutions of the event equations -/

section

namespace Test

variable (D : Test)

/-- A zero of the equations at an active configuration of distinct points (F l.587–601). -/
structure Witness (B : FlagFamily M) (atlas : Finset M) (active : ℝ → M → Prop) (s : ℝ) where
  /-- Source chart centers. -/
  j : D.I → M
  /-- Points on the surface. -/
  x : D.I → M
  /-- Additional unknowns in the equations. -/
  u : D.U
  member : ∀ i, j i ∈ atlas
  source : ∀ i, x i ∈ (chartAt V (j i)).source
  injective : Injective x
  moving : ∀ i, active s (x i)
  domain : u ∈ D.domain
  zero : D.equation B j (D.atSite j x s u) = 0

variable {D L : Test} {atlas : Finset M} {active : ℝ → M → Prop}

namespace Witness

variable (a : D.Witness B atlas active s) (b : L.Witness B atlas active s)

/-- The height recorded by a solution (F l.587–601). -/
def value := B.height s (a.x D.base)

/-- The solution in coordinates (F l.587–601). -/
def point := D.atSite a.j a.x s a.u

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem height : D.height B a.j a.point = a.value := D.height_at B s a.u a.source

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem surjective (hr : D.Regular B atlas active) :
    Surjective (fderiv ℝ (D.equation B a.j) a.point) :=
  hr _ _ _ _ a.member a.source a.injective a.moving a.domain a.zero

include a in
omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem bound (hr : D.Regular B atlas active) (hd : D.Count m) : m ≤ 1 := by
  have h := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ (D.equation B a.j) a.point).toLinearMap) (a.surjective hr)
  have ed : Module.finrank ℝ D.Config = 1 + Module.finrank ℝ D.Space := by
    simp [Config, Module.finrank_prod]
  rw [hd, ed] at h
  omega

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem unique (hr : D.Regular B atlas active) (hd : D.Count 1) :
    Injective (fderiv ℝ (D.equation B a.j) a.point) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (D.equation B a.j) a.point).toLinearMap) _).mpr (a.surjective hr)
  have ed : Module.finrank ℝ D.Config = 1 + Module.finrank ℝ D.Space := by
    simp [Config, Module.finrank_prod]
  rw [hd, ed, Nat.add_comm]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- The joint solution for two disjoint sets of sources (F l.587–601). -/
def combine (π : ℝ →L[ℝ] A) (hp : Surjective π) (hd : Disjoint (range a.x) (range b.x))
    (he : π (a.value - b.value) = 0) : (D.pair L π hp).Witness B atlas active s where
  j := Sum.elim a.j b.j
  x := Sum.elim a.x b.x
  u := (a.u, b.u)
  member := by
    rintro (i | i)
    · exact a.member i
    · exact b.member i
  source := by
    rintro (i | i)
    · exact a.source i
    · exact b.source i
  injective := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (a.injective h)
    · exact (Set.disjoint_left.mp hd ⟨i, rfl⟩ ⟨j, h.symm⟩).elim
    · exact (Set.disjoint_left.mp hd ⟨j, rfl⟩ ⟨i, h⟩).elim
    · exact congrArg Sum.inr (b.injective h)
  moving := by
    rintro (i | i)
    · exact a.moving i
    · exact b.moving i
  domain := ⟨a.domain, b.domain⟩
  zero := by
    refine Prod.ext a.zero (Prod.ext b.zero ?_)
    change π (D.height B a.j a.point - L.height B b.j b.point) = 0
    rwa [a.height, b.height]

end Witness

end Test

end

end ExoticS4.Movie.EventEquations

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : ℕ}

/-! ## Smoothness and persistence of regular solutions -/

section

namespace Test

variable (D : Test)

theorem sample_smooth (B : FlagFamily M) (j : D.I → M) {q : D.Config}
    (hm : ∀ i, q.2.1 i ∈ (c (j i)).target) :
    ContDiffAt ℝ ∞ (D.sampleAt B j) q := by
  apply contDiffAt_pi.mpr
  intro i
  have h := ((contDiffOn_family_chart B.smooth (j i)).contDiffAt
    ((isOpen_univ.prod (c (j i)).open_target).mem_nhds (x := (q.1, q.2.1 i))
      ⟨trivial, hm i⟩)).fst
  exact smooth_observe (g := fun x : D.Config × V => B.projection x.1.1 ((c (j i)).symm x.2))
    (z := fun q => q.2.1 i) (u := fun q => D.arc q.2.2 i)
    (h.comp (q, q.2.1 i) (f := fun x => (x.1.1, x.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    ((contDiff_apply ℝ _ i).contDiffAt.comp q contDiffAt_snd.fst)
    ((D.smooth_arc i).contDiffAt.comp q contDiffAt_snd.snd) (D.axis i)

variable {D : Test} {atlas : Finset M} {active : ℝ → M → Prop}

namespace Witness

variable (a : D.Witness B atlas active s)

theorem smooth_sample : ContDiffAt ℝ ∞ (D.sampleAt B a.j) a.point :=
  D.sample_smooth B _ fun i => (c _).map_source (a.source i)

theorem smooth : ContDiffAt ℝ ∞ (D.equation B a.j) a.point :=
  D.smooth_rows.contDiffAt.comp a.point (contDiffAt_snd.snd.prodMk a.smooth_sample)

theorem smooth_height : ContDiffAt ℝ ∞ (D.height B a.j) a.point :=
  (contDiffAt_pi.mp a.smooth_sample D.base).fst.fst.snd.snd

/-- The solutions are regular with outer time held fixed (F l.587–601). -/
def Simple : Prop :=
  ∀ v : D.Space, fderiv ℝ (D.equation B a.j) a.point (0, v) = 0 → v = 0

/-- A smooth local continuation through solutions of the equations (F l.587–601). -/
structure Curve where
  /-- Source and auxiliary coordinates as functions of outer time. -/
  path : ℝ → D.Space
  center : path s = a.point.2
  smooth : ContDiffAt ℝ ∞ path s
  zero : ∀ᶠ t in 𝓝 s, D.equation B a.j (t, path t) = 0

theorem curve (hd : D.Count 0) (hs : a.Simple) : Nonempty a.Curve := by
  have he : Module.finrank ℝ D.Space = Module.finrank ℝ D.Y := by rw [hd, Nat.add_zero]
  have h : ((fderiv ℝ (D.equation B a.j) a.point).comp (inr ℝ ℝ D.Space)).IsInvertible := by
    refine (isInvertible_iff_injective_of_finrank_eq he).mpr ?_
    intro v w hw
    exact sub_eq_zero.mp (hs (v-w) (by
      rw [show ((0, v-w) : D.Config) = (0, v) - (0, w) by simp, map_sub]
      exact sub_eq_zero.mpr hw))
  have ha := a.smooth
  refine ⟨ha.implicitFunction (by simp) h, ha.implicitFunction_apply_self (by simp) h,
    ha.contDiffAt_implicitFunction (by simp) h, ?_⟩
  exact (ha.eventually_apply_implicitFunction (by simp) h).mono fun _ he => he.trans a.zero

end Witness

end Test

end

/-! ## Transverse interchange of critical levels -/

section

namespace Test

variable (D : Test)
variable {D L : Test} {atlas : Finset M} {active : ℝ → M → Prop} {a : D.Witness B atlas active s}
  {b : L.Witness B atlas active s}

namespace Witness.Curve

variable (f : a.Curve) (g : b.Curve)

/-- The critical level along a continuation (F l.587–601). -/
def level (t : ℝ) := D.height B a.j (t, f.path t)

theorem smooth_level : ContDiffAt ℝ ∞ f.level s := by
  have he : ContDiffAt ℝ ∞ (D.height B a.j) (s, f.path s) := by
    rw [f.center]
    exact a.smooth_height
  exact he.comp s (contDiffAt_id.prodMk f.smooth)

/-- The two paths with a common outer time (F l.587–601). -/
def both (t : ℝ) : (D.tie L).Config :=
  (t, Sum.elim (f.path t).1 (g.path t).1, (f.path t).2, (g.path t).2)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem smooth_both : ContDiffAt ℝ ∞ (f.both g) s := by
  have h : ContDiffAt ℝ ∞
      (fun t => Sum.elim (f.path t).1 (g.path t).1 : ℝ → D.I ⊕ L.I → V) s := by
    apply contDiffAt_pi.mpr
    rintro (i | i)
    · exact contDiffAt_pi.mp f.smooth.fst i
    · exact contDiffAt_pi.mp g.smooth.fst i
  exact contDiffAt_id.prodMk (h.prodMk (f.smooth.snd.prodMk g.smooth.snd))

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem regular_both : deriv (f.both g) s ≠ 0 := by
  intro he
  have h := (ContinuousLinearMap.fst ℝ ℝ (D.tie L).Space).hasFDerivAt.comp_hasDerivAt s
    (((f.smooth_both g).differentiableAt (by simp)).hasDerivAt)
  have hh : deriv (id : ℝ → ℝ) s = 0 := h.deriv.trans (by rw [he, map_zero])
  exact one_ne_zero ((deriv_id s).symm.trans hh)

theorem different (hd : D.Count 0) (hl : L.Count 0) (hr : (D.tie L).Regular B atlas active)
    (hj : Disjoint (range a.x) (range b.x)) (he : a.value = b.value) :
    deriv f.level s ≠ deriv g.level s := by
  let w : (D.tie L).Witness B atlas active s :=
    a.combine b (ContinuousLinearMap.id ℝ ℝ) surjective_id hj (sub_eq_zero.mpr he)
  have hw : f.both g s = w.point := by
    rw [both, f.center, g.center]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    cases i <;> rfl
  have hs : DifferentiableAt ℝ ((D.tie L).equation B w.j) (f.both g s) :=
    hw.symm ▸ (w.smooth.differentiableAt (by simp))
  have h₀ := hs.hasFDerivAt.comp_hasDerivAt s
    ((f.smooth_both g).differentiableAt (by simp)).hasDerivAt
  have H : (D.tie L).equation B w.j ∘ f.both g =ᶠ[𝓝 s]
      fun t => ((0 : D.Y), (0 : L.Y), f.level t - g.level t) := by
    filter_upwards [f.zero, g.zero] with t hf hg
    exact Prod.ext hf (Prod.ext hg rfl)
  intro e
  have h₁ := (((f.smooth_level.differentiableAt (by simp)).hasDerivAt).sub
    ((g.smooth_level.differentiableAt (by simp)).hasDerivAt))
  have h₂ := ((hasDerivAt_const s (0 : D.Y)).prodMk
    ((hasDerivAt_const s (0 : L.Y)).prodMk h₁)).congr_of_eventuallyEq H
  have h₃ := h₀.unique h₂
  rw [hw, e, sub_self] at h₃
  apply f.regular_both g
  apply w.unique hr (hd.tie hl)
  rw [map_zero]
  exact h₃

end Witness.Curve

end Test

end

/-! ## Continuation on the source manifold -/

section

namespace Test

variable (D : Test)
variable {D : Test} {atlas : Finset M} {active : ℝ → M → Prop} {a : D.Witness B atlas active s}

namespace Witness.Curve

variable (f : a.Curve)

/-- Points of the continued multiple locus in the source manifold (F l.587–601). -/
def points (t : ℝ) (i : D.I) := (c (a.j i)).symm ((f.path t).1 i)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem points_eq : f.points s = a.x := by
  funext i
  rw [points, f.center]
  exact (c _).left_inv (a.source i)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem nearby (ho : IsOpen {p : ℝ × M | active p.1 p.2}) (hu : IsOpen D.domain) :
    ∀ᶠ t in 𝓝 s, ∃ v : D.Witness B atlas active t, v.x = f.points t ∧ v.value = f.level t := by
  let _ : T2Space M := (B.embedding 0).t2Space
  have hp (i) : ContinuousAt (fun t => (f.path t).1 i) s :=
    (contDiffAt_pi.mp f.smooth.fst i).continuousAt
  have hm (i) : (f.path s).1 i ∈ (c (a.j i)).target := by
    rw [f.center]
    exact (c _).map_source (a.source i)
  have hc (i) : ContinuousAt (fun t => f.points t i) s :=
    ((c (a.j i)).symm.continuousAt (hm i)).comp (f := fun t => (f.path t).1 i) (hp i)
  have ha (i) : ∀ᶠ t in 𝓝 s, active t (f.points t i) := by
    have he : (s, f.points s i) ∈ {p : ℝ × M | active p.1 p.2} := by
      rw [f.points_eq]
      exact a.moving i
    exact (continuousAt_id.prodMk (hc i)).eventually_mem (ho.mem_nhds he)
  have hh : ∀ᶠ t in 𝓝 s, ∀ i j, i ≠ j → f.points t i ≠ f.points t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ he => (he h).elim
    have hv : f.points s i ≠ f.points s j := by rw [f.points_eq]; exact a.injective.ne h
    have hn : IsOpen {p : M × M | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
    exact (((hc i).prodMk (hc j)).eventually_mem
      (hn.mem_nhds (x := (f.points s i, f.points s j)) hv)).mono fun _ ht _ => ht
  have hv : (f.path s).2 ∈ D.domain := by rw [f.center]; exact a.domain
  filter_upwards [f.zero, hh, eventually_all.mpr ha, f.smooth.snd.continuousAt.eventually_mem
    (hu.mem_nhds hv), eventually_all.mpr fun i => (hp i).eventually_mem
      ((c _).open_target.mem_nhds (hm i))] with t hz hi ha' hu' hm'
  refine ⟨⟨a.j, f.points t, (f.path t).2, a.member, fun i => (c _).map_target (hm' i),
    fun i j h => by_contra fun hn => hi i j hn h, ha', hu', ?_⟩, rfl, rfl⟩
  have he : D.atSite a.j (f.points t) t (f.path t).2 = (t, f.path t) :=
    Prod.ext rfl (Prod.ext (funext fun i => (c _).right_inv (hm' i)) rfl)
  rwa [he]

end Witness.Curve

end Test

end

end ExoticS4.Movie.EventEquations
