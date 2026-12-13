module

public import ExoticS4.Lib.Movie.Completeness.Transversality.MultiplePoints

/-! # Relative projection transversality (F l.587–601). -/

@[expose] public noncomputable section

/-! ## An active region away from the time and height ends -/

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M} (D : Motion m n)

open Metric

local notation "V" => FlagAmbientSpace

/-- A box in space-time containing the moving part of the compact band.
Its boundary in height is strictly inside a collar already fixed by the
initial ambient motion (F l.587–601). -/
structure Window (D : Motion m n) where
  /-- Half of a common collar width. -/
  δ : ℝ
  pos : 0 < δ
  fixed : ∀ (s : I) p, D.family.height s p ≤ 2 * δ ∨ 1 - 2 * δ ≤ D.family.height s p →
    D.family.embed s p = m.surface.embed p
  /-- Radius of a ball containing the compact track. -/
  radius : ℝ
  inside : ∀ (s : I) p, p ∈ D.family.core → (s.val, D.family.embed s p) ∈ ball (0 : ℝ × V) radius

theorem exists_window : Nonempty D.Window := by
  obtain ⟨ε, hε, -, hf⟩ := D.collars
  let track (z : ℝ × M) := (z.1, D.family.embed z.1 z.2)
  have hc : IsCompact (track '' (Icc (0 : ℝ) 1 ×ˢ D.family.core)) :=
    (isCompact_Icc.prod D.family.compact_core).image
      (continuous_fst.prodMk D.family.smooth.continuous)
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball 0
  refine ⟨ε / 2, by positivity, ?_, R, fun s p hp => hR ⟨(s, p), ⟨s.property, hp⟩, rfl⟩⟩
  intro s p hp
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hp
  exact hf s s p hp

namespace Window

variable {D} (w : D.Window)

/-- The outer parameter may move only on the middle half of its interval. -/
def region : Set (ℝ × V) :=
  (Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ {x : V | x.1.2.2 ∈ Ioo w.δ (1 - w.δ)}) ∩
    ball (0 : ℝ × V) w.radius

theorem isOpen_region : IsOpen w.region :=
  (isOpen_Ioo.prod (isOpen_Ioo.preimage
    (show Continuous (fun x : V => x.1.2.2) by fun_prop))).inter isOpen_ball

theorem compact : IsCompact (closure w.region) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    ((closure_mono inter_subset_right).trans closure_ball_subset_closedBall)

theorem ends : closure w.region ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set V) := by
  have he : w.region ⊆ Icc (1 / 4 : ℝ) (3 / 4) ×ˢ (univ : Set V) :=
    fun _ h => ⟨Ioo_subset_Icc_self h.1.1, trivial⟩
  intro q hq
  have hx := (closure_minimal he (isClosed_Icc.prod isClosed_univ) hq).1
  exact ⟨⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩, trivial⟩

theorem mem_region {s : I} {p : M} (hp : p ∈ D.family.core) :
    (s.val, D.family.embed s p) ∈ w.region ↔
      s.val ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ D.family.height s p ∈ Ioo w.δ (1 - w.δ) :=
  ⟨fun h => h.1, fun h => ⟨h, w.inside s p hp⟩⟩

end Window

end ExoticS4.Movie.SmoothDiagramMovie.Motion

/-! ## One supported displacement satisfying simultaneous almost-everywhere tests -/

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion.Window

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M}

open MeasureTheory

local notation "V" => FlagAmbientSpace
variable {D : Motion m n} (w : D.Window)

/-- All derivatives vanish at a protected point, even on the boundary
of the active region (F l.587–601). -/
def FlatOff (u : ℝ × V → V) : Prop :=
  ∀ q ∉ w.region, ∀ k : ℕ, SameJetAt ℝ k q u (fun _ => 0)

variable {ι : Type*} [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => Fin 3 → FlagPolynomialCoefficients ι d

/-- Select a physical ambient perturbation. The test may impose further
incidence and jet conditions on the same perturbed family (F l.587–601). -/
theorem exists_displacement (e : (ℝ × V) ≃L[ℝ] E) (test : (ℝ × V → V) → Prop)
    (good : ∀ b, ContDiff ℝ ∞ b → support (b ∘ e) = w.region →
      ∀ᵐ a : P ∂Measure.addHaar, test (projectedPolynomialMotion e b a)) :
    ∃ u : ℝ × V → V, RelativeDisplacement u ∧ w.FlatOff u ∧ test u := by
  obtain ⟨f, hf, smooth, flat⟩ := exists_flat_flag_cutoff w.isOpen_region
  let b := f ∘ e.symm
  have heq : b ∘ e = f := funext fun q => congrArg f (e.symm_apply_apply q)
  have hs : support (b ∘ e) = w.region := heq ▸ hf
  have hb : ContDiff ℝ ∞ b := smooth.comp e.symm.contDiff
  have hc : tsupport (b ∘ e) = closure w.region := congrArg closure hs
  let v : Fin 3 → V := ![((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 1), 0)]
  obtain ⟨a, ha, hsup, hsmall, Φ, hΦ, -, hsm⟩ := exists_small_relative_flagPolynomial e v hb
    (show IsCompact (tsupport (b ∘ e)) from hc.symm ▸ w.compact) (hc.symm ▸ w.ends)
    (fun _ : Unit => {a : P | test (projectedPolynomialMotion e b a)})
    (fun _ => good b hb hs) (by norm_num : (0 : ℝ) < 1 / 2)
  let u := projectedPolynomialMotion e b a
  have hu : (fun q : ℝ × V => Φ q.1 q.2 - q.2) = u :=
    funext fun q => (congrArg (· - q.2) (hΦ q.1 q.2)).trans (add_sub_cancel_left _ _)
  have hflat : w.FlatOff u := fun q hq k =>
    sameJetAt_projectedPolynomialMotion hb e a (heq.symm ▸ flat q hq k)
  have hz (q : ℝ × V) (hq : q ∉ w.region) : u q = 0 := (hflat q hq 0).apply_eq
  refine ⟨u, ⟨hu ▸ hsm.sub contDiff_snd, ?_, ?_, ?_, ?_, w.δ, w.pos, ?_⟩, hflat, ha ()⟩
  · intro q
    rw [← norm_iteratedFDeriv_one]
    exact (hsmall 1 (by norm_num) q).le
  · exact w.compact.of_isClosed_subset isClosed_closure (hc ▸ hsup)
  · exact fun x => hz (0, x) fun hm => (by norm_num : ¬ (1 / 4 : ℝ) < 0) hm.1.1.1
  · exact fun x => hz (1, x) fun hm => (by norm_num : ¬ (1 : ℝ) < 3 / 4) hm.1.1.2
  · exact fun s x hx => hz (s, x) fun h =>
      hx.elim (not_le.mpr h.1.2.1) (not_le.mpr h.1.2.2)

/-- Five real coordinates, including the common outer time. -/
def euclidean : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [Module.finrank_prod, FlagAmbientSpace, FlagProjectionSpace])

end ExoticS4.Movie.SmoothDiagramMovie.Motion.Window

/-! ## Coinciding projections in the protected region -/

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion.Window

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M}

open MeasureTheory

local notation "V" => FlagAmbientSpace
variable {D : Motion m n} (w : D.Window) {u : ℝ × V → V} {s : I} {p : M}

/-- A protected point of the original movie does not move (F l.587–601). -/
theorem unchanged (hu : RelativeDisplacement u) (hf : w.FlatOff u)
    (h : (s.val, D.family.embed s p) ∉ w.region) :
    (D.perturb hu).family.embed s p = D.family.embed s p :=
  (congrArg (D.family.embed s p + ·) ((hf _ h 0).apply_eq)).trans (add_zero _)

/-- A protected point of the displaced movie was fixed by the motion.
This uses injectivity of the ambient diffeomorphism (F l.587–601). -/
theorem unchanged_of_image (hu : RelativeDisplacement u) (hf : w.FlatOff u)
    (h : (s.val, (D.perturb hu).family.embed s p) ∉ w.region) :
    (D.perturb hu).family.embed s p = D.family.embed s p := by
  obtain ⟨φ, hφ⟩ := hu.spatial s
  apply φ.injective
  change φ ((D.perturb hu).family.embed s p) = φ (D.family.embed s p)
  rw [hφ]
  exact (congrArg ((D.perturb hu).family.embed s p + ·) ((hf _ h 0).apply_eq)).trans
    (add_zero _)

/-- The active condition is determined by common time and *displaced*
height on the band. Every sheet of a projection incidence therefore
has the same status (F l.587–601). -/
theorem active_iff (hu : RelativeDisplacement u) (hf : w.FlatOff u) (hp : p ∈ D.family.core) :
    (s.val, D.family.embed s p) ∈ w.region ↔
      s.val ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧
      (D.perturb hu).family.height s p ∈ Ioo w.δ (1 - w.δ) := by
  constructor
  · intro h
    have hi : (s.val, (D.perturb hu).family.embed s p) ∈ w.region := by
      by_contra he
      exact he ((w.unchanged_of_image hu hf he).symm ▸ h)
    exact hi.1
  · intro h
    by_contra he
    apply he
    have hh := h.2
    unfold FlagFamily.height FlagFamily.projection at hh
    rw [w.unchanged hu hf he] at hh
    exact (w.mem_region hp).mpr ⟨h.1, hh⟩

theorem fixed_germ (h : D.family.height s p ∉ Ioo w.δ (1 - w.δ)) :
    D.family.embed s =ᶠ[𝓝 p] m.surface.embed := by
  have hc : Continuous (D.family.height s) :=
    ((D.family.embedding s).continuous.fst.snd.snd)
  have hp := w.pos
  have hh : D.family.height s p ∈ Iio (2 * w.δ) ∪ Ioi (1 - 2 * w.δ) := by
    simp only [mem_union, mem_Iio, mem_Ioi]
    simp only [mem_Ioo, not_and, not_lt] at h
    by_cases ht : w.δ < D.family.height s p
    · right
      linarith [h ht]
    · left
      linarith
  filter_upwards [hc.continuousAt.eventually
    ((isOpen_Iio.union isOpen_Ioi).eventually_mem hh)] with q hq
  exact w.fixed s q (hq.imp (fun h => le_of_lt h) (fun h => le_of_lt h))

end ExoticS4.Movie.SmoothDiagramMovie.Motion.Window

/-! ## Full projection rank on all protected configurations -/

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M}
local notation "V" => FlagAmbientSpace
variable {Φ : Diffeotopy 𝓘(ℝ, V) ∞ V} {h : m.surface.RealizesIsotopyRelEnds n.surface Φ}
variable (w : (ofIsotopy Φ h).Window)

theorem continuedFamily_left {t : ℝ} (ht : t ≤ 1 / 4) :
    (continuedFamily Φ m).embed t = m.surface.embed := by
  funext p
  simp only [continuedFamily, collaredSmoothTransitionUnit_eq_zero_of_le ht,
    Diffeotopy.timeSlice_apply, Diffeotopy.apply_zero]

theorem continuedFamily_right {t : ℝ} (ht : 3 / 4 ≤ t) :
    (continuedFamily Φ m).embed t = Φ.final ∘ m.surface.embed := by
  funext p
  simp only [continuedFamily, collaredSmoothTransitionUnit_eq_one_of_ge ht,
    Diffeotopy.final_def, comp_apply]

/-- At a protected coincidence the continued family already has full
fixed-time rank. At physical collars use the germs of the original embedding.
At the final parameter end use the identified carrier only in the interior of
the band (F l.587–601). -/
theorem Window.fixed_tangents (s : I) {k : ℕ} {x : Fin (k + 1) → M}
    (hx : Injective x) (hc : ∀ i, x i ∈ (ofIsotopy Φ h).family.core)
    (hp : ∀ i j, (ofIsotopy Φ h).family.projection s (x i) =
      (ofIsotopy Φ h).family.projection s (x j))
    (hf : ∀ i, (s.val, (ofIsotopy Φ h).family.embed s (x i)) ∉ w.region) :
    (ofIsotopy Φ h).family.OrdinaryTangents s x := by
  by_cases hi : (ofIsotopy Φ h).family.height s (x 0) ∈ Ioo w.δ (1 - w.δ)
  · have ht : s.val ∉ Ioo (1 / 4 : ℝ) (3 / 4) :=
      fun h' => hf 0 ((w.mem_region (hc 0)).mpr ⟨h', hi⟩)
    by_cases he : s.val ≤ 1 / 4
    · exact FlagFamily.ordinaryTangents_of_germs m hx hp hc
        fun _ => EventuallyEq.of_eq (continuedFamily_left he)
    · have he' : 3 / 4 ≤ s.val := le_of_not_gt fun hl => ht ⟨lt_of_not_ge he, hl⟩
      have heq : (ofIsotopy Φ h).family.embed s '' (ofIsotopy Φ h).family.core =
          n.surface.carrier := by
        change (continuedFamily Φ m).embed s '' m.surface.band = _
        rw [continuedFamily_right he', h.2.2, SmoothMovieSurface.carrier, image_image]
        rfl
      refine FlagFamily.ordinaryTangents_of_carrier n hx hp hc heq fun i => ?_
      unfold FlagFamily.height
      rw [hp i 0]
      exact ⟨w.pos.trans hi.1, hi.2.trans (sub_lt_self _ w.pos)⟩
  · refine FlagFamily.ordinaryTangents_of_germs m hx hp hc fun i => w.fixed_germ ?_
    unfold FlagFamily.height
    rw [hp i 0]
    exact hi

/-- Flatness of the cutoff transfers all protected rows, including those
right at its boundary, to the perturbed family (F l.587–601). -/
theorem Window.protected_tangents {u : ℝ × V → V} (hu : RelativeDisplacement u) (hf : w.FlatOff u)
    (s : I) {k : ℕ} {x : Fin (k + 1) → M}
    (hx : Injective x) (hc : ∀ i, x i ∈ (ofIsotopy Φ h).family.core)
    (hp : ∀ i j, ((ofIsotopy Φ h).perturb hu).family.projection s (x i) =
      ((ofIsotopy Φ h).perturb hu).family.projection s (x j))
    (ho : ∀ i, (s.val, (ofIsotopy Φ h).family.embed s (x i)) ∉ w.region) :
    ((ofIsotopy Φ h).perturb hu).family.OrdinaryTangents s x := by
  have he (i) := congrArg Prod.fst (w.unchanged hu hf (ho i))
  have hp' (i j) : (ofIsotopy Φ h).family.projection s (x i) =
      (ofIsotopy Φ h).family.projection s (x j) :=
    (he i).symm.trans ((hp i j).trans (he j))
  obtain ⟨l, y, hy, inj, pr, hT⟩ := w.fixed_tangents s hx hc hp' ho
  refine ⟨l, y, hy, inj, pr, fun i v => ?_⟩
  obtain ⟨z, hz⟩ := hT i v
  exact ⟨z, (DFunLike.congr_fun (FlagFamily.tangentMap_flat hu (hf _ (ho i) 1)) z).trans hz⟩

end ExoticS4.Movie.SmoothDiagramMovie.Motion

/-! ## Projection incidence rank throughout a relative isotopy -/

namespace ExoticS4.Movie

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open TauCeti MeasureTheory
open scoped unitInterval

/-- Rank of the difference equations through five sheets, before using
dimension to exclude quintuple points (F l.587–601). -/
def FlagFamily.MultipleRank (A : FlagFamily M) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ q : A.multiple (k + 1),
    q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) → A.IsRegularMultiple q

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
theorem FlagFamily.MultipleRank.no_quintuple {A : FlagFamily M} (h : A.MultipleRank)
    (q : A.multiple 5) (hs : q.val.1 ∈ Icc (0 : ℝ) 1) :
    ¬∀ i, q.val.2 i ∈ A.core :=
  fun hc => A.not_isRegularMultiple_of_four_le (k := 4) le_rfl q
    (h 4 (by decide) le_rfl q hs hc)

namespace SmoothDiagramMovie.Motion

local notation "V" => FlagAmbientSpace
variable {m n : SmoothDiagramMovie M} {Φ : Diffeotopy 𝓘(ℝ, V) ∞ V}
  {h : m.surface.RealizesIsotopyRelEnds n.surface Φ} (w : (ofIsotopy Φ h).Window)

/-- Every sheet is active, or the tangent planes of the coincidence
come from an ordinary endpoint (F l.587–601). -/
theorem Window.active_or_ordinaryTangents {u : ℝ × V → V} (hu : RelativeDisplacement u)
    (hf : w.FlatOff u) {k : ℕ}
    (q : ((ofIsotopy Φ h).perturb hu).family.multiple (k + 1))
    (ht : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ (ofIsotopy Φ h).family.core) :
    (∀ i, (q.val.1, (ofIsotopy Φ h).family.embed q.val.1 (q.val.2 i)) ∈ w.region) ∨
      ((ofIsotopy Φ h).perturb hu).family.OrdinaryTangents q.val.1 q.val.2 := by
  let s : I := ⟨q.val.1, ht⟩
  apply or_iff_not_imp_left.mpr
  intro hot
  apply w.protected_tangents hu hf s q.property.1 hc q.property.2
  intro i hi
  apply hot
  intro j
  rw [w.active_iff hu hf (s := s) (hc j)]
  have hh := (w.active_iff hu hf (s := s) (hc i)).mp hi
  refine ⟨hh.1, ?_⟩
  have he := congrArg (fun z : FlagProjectionSpace => z.2.2) (q.property.2 i j)
  change ((ofIsotopy Φ h).perturb hu).family.height s (q.val.2 i) =
    ((ofIsotopy Φ h).perturb hu).family.height s (q.val.2 j) at he
  exact he ▸ hh.2

/-- Every sheet is active, or the whole coincidence is transverse even
with time fixed (F l.587–601). -/
theorem Window.active_or_fixedRank {u : ℝ × V → V} (hu : RelativeDisplacement u)
    (hf : w.FlatOff u) {k : ℕ} (hk : 1 ≤ k)
    (q : ((ofIsotopy Φ h).perturb hu).family.multiple (k + 1))
    (ht : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ (ofIsotopy Φ h).family.core) :
    (∀ i, (q.val.1, (ofIsotopy Φ h).family.embed q.val.1 (q.val.2 i)) ∈ w.region) ∨
      ((ofIsotopy Φ h).perturb hu).family.IsRegularMultipleAtTime q.val.1 q.val.2 := by
  exact (w.active_or_ordinaryTangents hu hf q ht hc).imp_right fun h => h.fixed_rank hk

/-- Combine the moving and protected equations using equality of physical
heights at a coincidence. This is a full-measure condition on the common
space-time polynomial, compatible with further jet conditions (F l.587–601). -/
theorem Window.ae_multipleRank {ι : Type*} [Fintype ι] {d : ℕ} (hd : 4 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        ((ofIsotopy Φ h).perturb hu).family.MultipleRank := by
  let D := ofIsotopy Φ h
  filter_upwards [D.family.ae_active_multiple (d := d) e hb hs] with a ha
  intro hu hf k hk hk' q ht hc
  rcases w.active_or_fixedRank hu hf hk q ht hc with hot | hr
  · exact ha hu k (hk'.trans hd) q hc hot
  · exact hr.isRegularMultiple

end SmoothDiagramMovie.Motion

end ExoticS4.Movie

/-! ## Relative projection transversality for a smooth movie isotopy -/

namespace ExoticS4.Movie

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open TauCeti MeasureTheory MixedFlagSites

/-- The seven projection incidence conditions from `FlagGeneric` that
concern rank, double and triple charts, and the crossing requirements
at triple folds and quadruple points (F l.587–601). -/
def FlagFamily.TransverseMultiples (A : FlagFamily M) : Prop :=
  (∀ q : A.multiple 2, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
    Nonempty (FlagStratumChart (A.multiple 2) q FlagSourcePlane)) ∧
  (∀ q : A.multiple 3, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
    Nonempty (FlagStratumChart (A.multiple 3) q ℝ)) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ q : A.multiple (k + 1),
    q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) → A.IsRegularMultiple q) ∧
  (∀ q : A.multiple 4, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
    ∀ i : Fin 3 ↪ Fin 4, A.IsRegularTripleAtTime q.val.1 (q.val.2 ∘ i)) ∧
  (∀ q : A.multiple 4, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
    ∀ i : Fin 2 ↪ Fin 4, A.IsTransverseStillPair q.val.1 (q.val.2 ∘ i)) ∧
  (∀ q : A.multiple 5, q.val.1 ∈ Icc (0 : ℝ) 1 → ¬∀ i, q.val.2 i ∈ A.core) ∧
  (∀ q : A.multiple 3, q.val.1 ∈ Icc (0 : ℝ) 1 → (∀ i, q.val.2 i ∈ A.core) →
    ∀ d : FlagStratumChart (A.multiple 3) q ℝ, deriv d.time 0 = 0 →
      ∀ pair : Fin 2 ↪ Fin 3, A.IsTransverseStillPair q.val.1 (q.val.2 ∘ pair))

namespace SmoothDiagramMovie.Motion

local notation "V" => FlagAmbientSpace
variable {m n : SmoothDiagramMovie M} {Φ : Diffeotopy 𝓘(ℝ, V) ∞ V}
  {h : m.surface.RealizesIsotopyRelEnds n.surface Φ} (w : (ofIsotopy Φ h).Window)

/-- The full-measure conclusion can be intersected with further
transversality tests on the identical displacement (F l.587–601). -/
theorem Window.ae_transverseMultiples {ι : Type*} [Fintype ι] {d : ℕ} (hd : 7 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        ((ofIsotopy Φ h).perturb hu).family.TransverseMultiples := by
  let F := (ofIsotopy Φ h).family
  filter_upwards [w.ae_multipleRank (d := d) (by omega) e hb hs, ae_quadruple F e hb hd,
    ae_triple_fold F e hb (d := d) (by omega)] with a hm hq ht
  intro hu hf
  let B := ((ofIsotopy Φ h).perturb hu).family
  have hr := hm hu hf
  have quad (q : B.multiple 4) (hs' : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ B.core) :
      (∀ i : Fin 3 ↪ Fin 4, B.IsRegularTripleAtTime q.val.1 (q.val.2 ∘ i)) ∧
      (∀ i : Fin 2 ↪ Fin 4, B.IsTransverseStillPair q.val.1 (q.val.2 ∘ i)) := by
    rcases w.active_or_fixedRank hu hf (k := 3) (by decide) q hs' hc with ha | he
    · exact hq hu q hc fun i => show _ ∈ support (b ∘ e) from hs.symm ▸ ha i
    · exact (FlagFamily.quadruple_not_regular_at_time _ he).elim
  refine ⟨fun q ht hc => (hr 1 le_rfl (by decide) q ht hc).double_chart,
    fun q ht hc => (hr 2 (by decide) (by decide) q ht hc).triple_chart,
    fun k h₁ h₂ => hr k h₁ (by omega), fun q ht hc => (quad q ht hc).1,
    fun q ht hc => (quad q ht hc).2, hr.no_quintuple, ?_⟩
  intro q hs' hc c he
  rcases w.active_or_fixedRank hu hf (k := 2) (by decide) q hs' hc with ha | hr'
  · exact (ht hu q hc (fun i => show _ ∈ support (b ∘ e) from hs.symm ▸ ha i)).2.2 c he
  · exact (FlagFamily.triple_time_regular hr' c he).elim

end SmoothDiagramMovie.Motion

end ExoticS4.Movie
