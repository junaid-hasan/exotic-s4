module

public import ExoticS4.Lib.Movie.Completeness.Events.Separation
public import ExoticS4.Lib.Movie.BranchCollisionLimits
public import ExoticS4.Lib.Movie.FlagDiagonalFiniteness

/-! # A common limiting process for moving configurations (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Height and time rank tests at limits of arbitrary events -/

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open FlagFamily

variable {B : FlagFamily M} {s : ℝ} {p : M} {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals EventEquations

variable {G : Setup B}

/-- The rank tests are needed at the limiting slice even when that slice
already contains an exceptional event (F l.587–601). -/
structure Control (G : Setup B) : Prop where
  height : ∀ s p, G.active s p → B.IsHeightCritical s p →
    BirthDeath.MorseHeight B s p ∨ B.IsHeightBirthDeath s p
  double : ∀ q : B.multiple 2, (∀ i, G.active q.val.1 (q.val.2 i)) →
    TimeRank B q ∧ ExtremumRank B q (Embedding.refl (Fin 2)) ∧ HeightCusp.Folds B q ∧
      (¬B.IsRegularMultipleAtTime q.val.1 q.val.2 →
        ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i) ∧ ¬B.IsHeightCritical q.val.1 (q.val.2 i))
  triple : ∀ q : B.multiple 3, (∀ i, G.active q.val.1 (q.val.2 i)) →
    TimeRank B q ∧ NoHorizontal B q ∧
      (∀ i, ¬B.IsBranch q.val.1 (q.val.2 i) ∧ ¬B.IsHeightCritical q.val.1 (q.val.2 i)) ∧
      (∀ f : Fin 2 ↪ Fin 3, B.IsRegularMultipleAtTime q.val.1 (q.val.2 ∘ f))

end ExoticS4.Movie.EventLimits

/-! ## All rank tests on the limiting slice -/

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

open EventEquations EventLimits FlagNormals MixedFlagSites

theorem Window.ae_control {ι : Type*} [Fintype ι] {d : ℕ} (hd : 71 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        ∃ G : Setup ((ofIsotopy Φ h).perturb hu).family,
          G.moving = w.Moving ∧ G.Transverse ∧ Control G := by
  let F := (ofIsotopy Φ h).family
  filter_upwards [w.ae_transverse hd e hb hs, BirthDeath.ae_classify F e hb (d := d) (by omega),
    ae_timeRank F e hb (k := 1) (d := d) (by omega),
    ae_timeRank F e hb (k := 2) (d := d) (by omega),
    ae_extremumRank F e hb (k := 1) (d := d) (by omega),
    HeightCusp.ae_folds F e hb (d := d) (by omega),
    Confluence.ae_pair F e hb (d := d) (by omega),
    ae_triple_fold F e hb (d := d) (by omega), ae_no_horizontal_direction F e hb (k := 2)
      (l := 2) (d := d) (by omega) (Embedding.refl _) le_rfl]
    with a ht hh h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro hu hf
  obtain ⟨G, hm, _, hr⟩ := ht hu hf
  have active (s p) (hp : G.active s p) : (s, F.embed s p) ∈ support (b ∘ e) := by
    rw [hs]
    have hi := Ioo_subset_Icc_self (G.interior _ _ hp)
    apply (w.moving_iff hu hf hi (G.core _ _ hp)).mp
    rwa [Setup.active, hm] at hp
  refine ⟨G, hm, hr, ?_, ?_, ?_⟩
  · exact fun s p hp => hh hu s p (G.core _ _ hp) (active _ _ hp)
  · intro q ha
    have hc (i) := G.core _ _ (ha i)
    have hx (i) := active _ _ (ha i)
    exact ⟨h₁ hu q hc hx, h₃ hu q hc hx _, h₄ hu q hc hx, fun h => (h₅ hu q hc hx h).1⟩
  · intro q ha
    have hc (i) := G.core _ _ (ha i)
    have hx (i) := active _ _ (ha i)
    obtain ⟨hi, hp, _⟩ := h₆ hu q hc hx
    exact ⟨h₂ hu q hc hx, h₇ hu q hc hx, hi, hp⟩

end ExoticS4.Movie.SmoothDiagramMovie.Motion

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {j p : M}
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## Accumulating incidences on the compact core -/

section

/-- An accumulation of outer times, with one ultrafilter for all
participating sheets and all choices of local coordinates (F l.587–601). -/
structure Approach (G : Setup B) where
  transverse : G.Transverse
  controls : Control G
  protected_charts : ProtectedBranches B G.moving
  /-- The same limiting process is used throughout the comparison. -/
  along : Ultrafilter ℕ
  /-- Times of the approaching events. -/
  time : ℕ → ℝ
  /-- Their limiting outer time. -/
  t : ℝ
  interval : t ∈ Icc (0 : ℝ) 1
  tends : Tendsto time along (𝓝 t)
  avoids : ∀ᶠ n in along, time n ≠ t

theorem choose_near {α : Type*} {l : Filter ℕ} [l.NeBot] {Pred : ℕ → α → Prop}
    (h : ∀ᶠ n in l, ∃ x, Pred n x) : ∃ f : ℕ → α, ∀ᶠ n in l, Pred n (f n) := by
  classical
  obtain ⟨_, x, _⟩ := h.exists
  let f n := if hn : ∃ y, Pred n y then hn.choose else x
  exact ⟨f, h.mono fun n hn => by simpa [f, hn] using hn.choose_spec⟩

theorem compact_limit {α : Type*} [TopologicalSpace α] {K : Set α}
    (hk : IsCompact K) {l : Ultrafilter ℕ} {x : ℕ → α}
    (h : ∀ᶠ n in l, x n ∈ K) : ∃ y ∈ K, Tendsto x l (𝓝 y) :=
  hk.ultrafilter_le_nhds (l.map x) (le_principal_iff.mpr h)

namespace Approach

variable (A : Approach G)

/-- One marked sheet in a convergent configuration. Distinct sheets
are allowed to have the same centre (F l.587–601). -/
structure Sheet where
  /-- Approaching source points. -/
  point : ℕ → M
  /-- Limit in the original continued surface. -/
  center : M
  core : center ∈ B.core
  tends : Tendsto point A.along (𝓝 center)

theorem lift {x : ℕ → M} (hx : ∀ᶠ n in A.along, x n ∈ B.core) :
    ∃ p : A.Sheet, p.point = x := by
  obtain ⟨y, hy, h⟩ := compact_limit B.compact_core hx
  exact ⟨⟨x, y, hy, h⟩, rfl⟩

theorem no_injective_limit {F : X → Y} {x : ℕ → X} {y : X}
    (h : Tendsto x A.along (𝓝 y)) (hs : ContDiffAt ℝ ∞ F y)
    (hi : Injective (fderiv ℝ F y)) (he : ∀ᶠ n in A.along, F (x n) = F y)
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] :
    ∀ᶠ n in A.along, x n = y := by
  obtain ⟨ρ, _, hr⟩ := exists_smooth_local_leftInverse hs hi
  filter_upwards [h.eventually hr, he] with n hn en
  exact hn.symm.trans ((congrArg ρ en).trans hr.eq_of_nhds)

theorem escapes {D : Test} (a : G.At D A.t)
    (hd : D.Count 1) (hr : G.Regular D) {x : ℕ → D.Space}
    (hx : Tendsto x A.along (𝓝 a.point.2))
    (he : ∀ᶠ n in A.along, D.equation B a.j (A.time n, x n) = 0) : False := by
  have ht : Tendsto (fun n => (A.time n, x n)) A.along (𝓝 a.point) :=
    A.tends.prodMk_nhds hx
  have h := A.no_injective_limit ht a.smooth (a.unique hr hd)
    (he.mono fun _ h => h.trans a.zero.symm)
  obtain ⟨n, hn, he⟩ := (A.avoids.and h).exists
  exact hn (congrArg Prod.fst he)

end Approach

end

/-! ## Convergent solutions in fixed local charts -/

section

namespace Approach

variable {A : Approach G} {D : Test}

namespace Sheet

variable (p : A.Sheet)

theorem proj : Tendsto (fun n => B.projection (A.time n) (p.point n)) A.along
    (𝓝 (B.projection A.t p.center)) :=
  B.smooth.continuous.fst.continuousAt.tendsto.comp (A.tends.prodMk_nhds p.tends)

theorem height : Tendsto (fun n => B.height (A.time n) (p.point n)) A.along
    (𝓝 (B.height A.t p.center)) := (continuous_snd.snd.tendsto _).comp p.proj

theorem source (h : p.center ∈ (c j).source) : ∀ᶠ n in A.along, p.point n ∈ (c j).source :=
  p.tends.eventually_mem ((c j).open_source.mem_nhds h)

theorem chart (h : p.center ∈ (c j).source) :
    Tendsto (fun n => c j (p.point n)) A.along (𝓝 (c j p.center)) :=
  ((c j).continuousAt h).tendsto.comp p.tends

end Sheet

/-- Solutions with fixed chart choices and a limit still in the domain
of the equations. The limiting sources must remain distinct (F l.587–601). -/
structure Track (A : Approach G) (D : Test) where
  /-- Each participating sheet together with its limit. -/
  x : D.I → A.Sheet
  /-- Chart choices valid at the limit. -/
  j : D.I → M
  /-- Auxiliary unknowns along the sequence. -/
  data : ℕ → D.U
  /-- Limiting auxiliary variables. -/
  u : D.U
  tends : Tendsto data A.along (𝓝 u)
  member : ∀ i, j i ∈ G.atlas
  source : ∀ i, (x i).center ∈ (chartAt V (j i)).source
  injective : Injective (fun i => (x i).center)
  moving : ∀ i, G.active A.t (x i).center
  domain : u ∈ D.domain
  zero : ∀ᶠ n in A.along,
    D.equation B j (D.atSite j (fun i => (x i).point n) (A.time n) (data n)) = 0

namespace Track

variable (a : A.Track D)

/-- A convergent sequence in the full configuration space (F l.587–601). -/
def coordinates (n : ℕ) :=
  D.atSite a.j (fun i => (a.x i).point n) (A.time n) (a.data n)

theorem convergence :
    Tendsto a.coordinates A.along (𝓝 (D.atSite a.j (fun i => (a.x i).center) A.t a.u)) :=
  A.tends.prodMk_nhds ((tendsto_pi_nhds.mpr fun i => (a.x i).chart (a.source i)).prodMk_nhds
    a.tends)

theorem solution :
    D.equation B a.j (D.atSite a.j (fun i => (a.x i).center) A.t a.u) = 0 := by
  let q := D.atSite a.j (fun i => (a.x i).center) A.t a.u
  have hs : ContDiffAt ℝ ∞ (D.equation B a.j) q := D.smooth_rows.contDiffAt.comp q
    (contDiffAt_snd.snd.prodMk (D.sample_smooth B a.j fun i => (c _).map_source (a.source i)))
  exact tendsto_nhds_unique ((hs.continuousAt.tendsto.comp a.convergence).congr' a.zero)
    tendsto_const_nhds

/-- The actual limiting solution, including the zero equation (F l.587–601). -/
def limit : G.At D A.t :=
  ⟨a.j, fun i => (a.x i).center, a.u, a.member, a.source, a.injective,
    a.moving, a.domain, a.solution⟩

include a in
theorem exclude (hd : D.Count 1) (hr : G.Regular D) : False :=
  A.escapes a.limit hd hr (x := fun n => (a.coordinates n).2)
    ((continuous_snd.tendsto _).comp a.convergence) a.zero

theorem nearby_source :
    ∀ᶠ n in A.along, ∀ i, (a.x i).point n ∈ (c (a.j i)).source :=
  eventually_all.mpr fun i => (a.x i).source (a.source i)

end Track

end Approach

end

/-! ## Extra sheets and equal heights along a convergent solution -/

section

namespace Approach

variable {A : Approach G} {D L : Test} {a b : A.Sheet}

/-- Equal projection along the approaching configurations (F l.587–601). -/
def Same (a b : A.Sheet) : Prop :=
  ∀ᶠ n in A.along, B.projection (A.time n) (a.point n) = B.projection (A.time n) (b.point n)

/-- Equal physical movie height along the approaching configurations (F l.587–601). -/
def Tie (a b : A.Sheet) : Prop :=
  ∀ᶠ n in A.along, B.height (A.time n) (a.point n) = B.height (A.time n) (b.point n)

theorem Same.limit (h : Same a b) :
    B.projection A.t a.center = B.projection A.t b.center :=
  tendsto_nhds_unique (a.proj.congr' h) b.proj

theorem Same.tie (h : Same a b) : Tie a b := h.mono fun _ h => congrArg ht h

theorem Tie.limit (h : Tie a b) : B.height A.t a.center = B.height A.t b.center :=
  tendsto_nhds_unique (a.height.congr' h) b.height

theorem Tie.moving (h : Tie a b) (ha : G.active A.t a.center) : G.active A.t b.center := by
  unfold Setup.active
  rw [← h.limit]
  exact ha

theorem Track.extra (u : A.Track D) (he : Same (u.x D.base) b)
    (hn : b.center ∉ range (fun i => (u.x i).center)) : Nonempty (A.Track D.more) := by
  obtain ⟨j, hj, hm⟩ := G.covers _ b.core
  let x (i : Option D.I) := i.elim b u.x
  let l (i : Option D.I) := i.elim j u.j
  have hi : Injective fun i => (x i).center := by
    intro i k h
    cases i <;> cases k
    · rfl
    · exact (hn ⟨_, h.symm⟩).elim
    · exact (hn ⟨_, h⟩).elim
    · exact congrArg some (u.injective h)
  refine ⟨⟨x, l, u.data, u.u, u.tends, ?_, ?_, hi, ?_, u.domain, ?_⟩⟩
  · rintro (_ | i)
    · exact hj
    · exact u.member i
  · rintro (_ | i)
    · exact hm
    · exact u.source i
  · rintro (_ | i)
    · exact he.tie.moving (u.moving D.base)
    · exact u.moving i
  · filter_upwards [u.zero, u.nearby_source, b.source hm, he] with n hz hv hb hh
    refine Prod.ext hz ?_
    change B.projection (A.time n) ((c j).symm (c j (b.point n))) - B.projection (A.time n)
      ((c (u.j D.base)).symm (c (u.j D.base) ((u.x D.base).point n))) = 0
    rw [(c _).left_inv hb, (c _).left_inv (hv _)]
    exact sub_eq_zero.mpr hh.symm

theorem Track.tied (u : A.Track D) (v : A.Track L) (he : Tie (u.x D.base) (v.x L.base))
    (hn : Disjoint (range fun i => (u.x i).center) (range fun i => (v.x i).center)) :
    Nonempty (A.Track (D.tie L)) := by
  refine ⟨⟨Sum.elim u.x v.x, Sum.elim u.j v.j, fun n => (u.data n, v.data n), (u.u, v.u),
    u.tends.prodMk_nhds v.tends, ?_, ?_, ?_, ?_, ⟨u.domain, v.domain⟩, ?_⟩⟩
  · rintro (i | i)
    · exact u.member i
    · exact v.member i
  · rintro (i | i)
    · exact u.source i
    · exact v.source i
  · rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (u.injective h)
    · exact (disjoint_left.mp hn ⟨i, rfl⟩ ⟨j, h.symm⟩).elim
    · exact (disjoint_left.mp hn ⟨j, rfl⟩ ⟨i, h⟩).elim
    · exact congrArg Sum.inr (v.injective h)
  · rintro (i | i)
    · exact u.moving i
    · exact v.moving i
  · filter_upwards [u.zero, v.zero, u.nearby_source, v.nearby_source, he] with n hu hv h₁ h₂ hh
    refine Prod.ext hu (Prod.ext hv ?_)
    change D.height B u.j (u.coordinates n) - L.height B v.j (v.coordinates n) = 0
    rw [coordinates, coordinates, D.height_at B _ _ h₁, L.height_at B _ _ h₂]
    exact sub_eq_zero.mpr hh

end Approach

end

/-! ## Support restrictions for ordinary sites with a regular limit -/

section

namespace Approach

variable {A : Approach G}
local notation "Nil" => (Fin 0 → ℝ)
variable {a b d : A.Sheet} {U U' : Set M}

/-- The marked site has a convergent realization in the joint equations.
The first sheet is singled out for height comparisons (F l.587–601). -/
def Fits (a : A.Sheet) (U : Set M) : Prop :=
  ∃ (i : Kind) (u : A.Track i.test), u.x i.test.base = a ∧
    range (fun j => (u.x j).center) = U

theorem Fits.site (h : Fits a U) : G.OrdinarySite A.t U := by
  obtain ⟨i, u, _, he⟩ := h
  exact ⟨i, u.limit, he⟩

theorem Fits.full (h : Fits a U) (he : Same a b) : b.center ∈ U := by
  by_contra hn
  obtain ⟨i, u, rfl, rfl⟩ := h
  obtain ⟨w⟩ := u.extra he hn
  exact w.exclude (LocalKind.count (.extra i)) (A.transverse.regular (.inl (.extra i)))

theorem Fits.meets (h : Fits a U) (h' : Fits b U') (he : Tie a b) :
    ¬Disjoint U U' := by
  intro hn
  obtain ⟨i, u, rfl, rfl⟩ := h
  obtain ⟨j, v, rfl, rfl⟩ := h'
  obtain ⟨w⟩ := u.tied v he hn
  exact w.exclude (i.count.tie j.count) (A.transverse.regular (.inr (i, j)))

theorem Fits.moving (h : Fits a U) : G.active A.t a.center := by
  obtain ⟨i, u, rfl, _⟩ := h
  exact u.moving i.test.base

theorem same_refl (a : A.Sheet) : Same a a := Eventually.of_forall fun _ => rfl

theorem Same.symm (h : Same a b) : Same b a := h.mono fun _ h => h.symm

theorem Same.trans (h : Same a b) (h' : Same b d) : Same a d :=
  (h.and h').mono fun _ h => h.1.trans h.2

theorem Tie.symm (h : Tie a b) : Tie b a := h.mono fun _ h => h.symm

theorem Tie.trans (h : Tie a b) (h' : Tie b d) : Tie a d :=
  (h.and h').mono fun _ h => h.1.trans h.2

theorem fits_critical (ha : G.active A.t a.center)
    (hc : ∀ᶠ n in A.along, B.IsHeightCritical (A.time n) (a.point n)) : Fits a {a.center} := by
  obtain ⟨j, hj, hm⟩ := G.covers _ a.core
  have hz : ∀ᶠ n in A.along, ht.comp (slope B j (A.time n, c j (a.point n))) = 0 :=
    ((a.source hm).and hc).mono fun _ h => SpatialJets.critical h.1 h.2
  let u : A.Track critical := ⟨fun _ => a, fun _ => j, fun _ => (0 : Nil), 0, tendsto_const_nhds,
    fun _ => hj, fun _ => hm, fun (i l : Fin 1) _ => Subsingleton.elim i l,
    fun _ => ha, mem_univ _, hz⟩
  exact ⟨.morse, u, rfl, (Setup.range_one (fun _ => a.center)).symm⟩

theorem fits_triple {x : Fin 3 → A.Sheet} (hi : Injective fun i => (x i).center)
    (hp : ∀ i j, Same (x i) (x j)) (ha : G.active A.t (x 0).center) :
    Fits (x 0) (range fun i => (x i).center) := by
  choose j hj hm using fun i => G.covers _ (x i).core
  have hs := eventually_all.mpr fun i => (x i).source (hm i)
  have he := eventually_all.mpr fun i => eventually_all.mpr fun l => hp i l
  refine ⟨.triple, ⟨x, j, fun _ => (0 : Nil), 0, tendsto_const_nhds, hj, hm, hi,
    fun i => (hp 0 i).tie.moving ha, mem_univ _, ?_⟩, rfl, rfl⟩
  filter_upwards [hs, he] with n hn h
  exact (Setup.zero_iff (k := 2) (x := fun i => (x i).point n) (j := j) hn).mpr h

end Approach

end

end ExoticS4.Movie.EventLimits
