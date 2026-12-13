module

public import ExoticS4.Lib.Movie.Completeness.Endpoints.Whitney
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Lifting a planar displacement to a relative motion (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "Ambient" => FlagAmbientSpace
local notation "S" => (ℝ × V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {s t : ℝ}
  {y : M}

open SpatialJets FlagFamily BranchJet FlagConfiguration CriticalProjection
open scoped unitInterval

variable {m : SmoothDiagramMovie M}

open scoped NNReal

local notation "U" => (V × Ambient)
local notation "A4" => (ℝ × Ambient)

/-! ## Small translations with a prescribed ambient cutoff -/

section

/-- Insert a planar translation with zero height and depth components (F l.587–601). -/
def horizontal : V →L[ℝ] Ambient :=
  ((fst ℝ ℝ ℝ).prod ((snd ℝ ℝ ℝ).prod 0)).prod 0

theorem vertical_horizontal (z : V) : verticalPlane (horizontal z) = 0 := rfl

theorem norm_horizontal (z : V) : ‖horizontal z‖ = ‖z‖ := by
  simp [horizontal, Prod.norm_def]

theorem small_multiple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ δ : ℝ, 0 < δ ∧ LipschitzWith (1 / 2 : ℝ≥0) (fun x => δ • f x) := by
  obtain ⟨k, hk⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  let δ : ℝ := 1 / (2 * (k + (1 : ℝ)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : δ * (k : ℝ) ≤ 1 / 2 := by
    unfold δ
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨δ, hδ, lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hδ.le, ← dist_eq_norm]
  push_cast
  exact (mul_le_mul_of_nonneg_left (hk.dist_le_mul x y) hδ.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu dist_nonneg)

/-- Translation by a planar vector times a fixed ambient cutoff, with
inverse smooth in the translation vector (F l.587–601). -/
structure Translation (β : Ambient → ℝ) where
  /-- A permissible size of the translation vector. -/
  radius : ℝ
  pos : 0 < radius
  /-- The inverse operation evaluated at the same translation vector. -/
  undo : U → Ambient
  smooth : ContDiff ℝ ∞ undo
  left : ∀ v, ‖v‖ < radius → ∀ x, undo (v, x + β x • horizontal v) = x
  right : ∀ v, ‖v‖ < radius → ∀ x, undo (v, x) + β (undo (v, x)) • horizontal v = x

theorem exists_translation {β : Ambient → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hc : HasCompactSupport β) : Nonempty (Translation β) := by
  obtain ⟨η, hη, _, he, hk, _⟩ :=
    (isCompact_closedBall (0 : V) 1).exists_contDiff_cutoff_eventuallyEq_one
      isOpen_univ (subset_univ _)
  let f (w : U) : U := (0, η w.1 • β w.2 • horizontal w.1)
  have hs : ContDiff ℝ ∞ f := contDiff_const.prodMk ((hη.comp contDiff_fst).smul
    ((hβ.comp contDiff_snd).smul (horizontal.contDiff.comp contDiff_fst)))
  have ht : HasCompactSupport f := by
    apply HasCompactSupport.intro (hk.isCompact.prod hc.isCompact)
    intro w hw
    simp only [mem_prod, not_and_or] at hw
    rcases hw with h | h <;> simp [f, image_eq_zero_of_notMem_tsupport h]
  obtain ⟨δ, hδ, hl⟩ := small_multiple hs ht
  have hm : ContDiff ℝ ∞ (fun x => δ • f x) := by fun_prop
  let e := hl.idAddDiffeomorph (by norm_num) hm (by simp)
  have hf : ⇑e = fun w => w + δ • f w :=
    LipschitzWith.coe_idAddDiffeomorph _ _ _ _
  have hfst (w : U) : (e w).1 = w.1 := by
    rw [hf]
    change w.1 + δ • (0 : V) = _
    rw [smul_zero, add_zero]
  have ha (v : V) (hv : ‖v‖ < δ) (x : Ambient) :
      e (δ⁻¹ • v, x) = (δ⁻¹ • v, x + β x • horizontal v) := by
    have hh : δ⁻¹ • v ∈ Metric.closedBall (0 : V) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le,
        inv_mul_le_iff₀ hδ, mul_one]
      exact hv.le
    refine Prod.ext (hfst _) ?_
    rw [hf]
    change x + δ • η (δ⁻¹ • v) • β x • horizontal (δ⁻¹ • v) = _
    rw [(he _ hh).self_of_nhds, one_smul, smul_comm δ, ← map_smul, smul_inv_smul₀ hδ.ne']
  refine ⟨⟨δ, hδ, fun w => (e.symm (δ⁻¹ • w.1, w.2)).2,
    (e.symm.contDiff.comp (f := fun w : U => (δ⁻¹ • w.1, w.2)) (by fun_prop)).snd,
    fun v hv x => ?_, fun v hv x => ?_⟩⟩
  · rw [← ha v hv, e.symm_apply_apply]
  · let w := e.symm (δ⁻¹ • v, x)
    have hh : (δ⁻¹ • v, w.2) = w := Prod.ext
      ((congrArg Prod.fst (e.apply_symm_apply (δ⁻¹ • v, x))).symm.trans (hfst w)) rfl
    have hy := ha v hv w.2
    rw [hh] at hy
    exact congrArg Prod.snd (hy.symm.trans (e.apply_symm_apply _))

end

/-! ## A planar displacement depending on time, height and depth -/

section

/-- The planar displacement is constant on each height and depth plane
up to multiplication by a fixed smooth cutoff (F l.587–601). -/
structure Shift where
  /-- A compactly supported spatial cutoff. -/
  cutoff : Ambient → ℝ
  smooth_cutoff : ContDiff ℝ ∞ cutoff
  compact : HasCompactSupport cutoff
  /-- The joint inverse for small translations. -/
  translation : Translation cutoff
  /-- The translation as a function of time, height and depth. -/
  vector : S → V
  smooth : ContDiff ℝ ∞ vector
  small : ∀ z, ‖vector z‖ < translation.radius
  zero : ∀ z, vector (0, z) = 0

namespace Shift

variable (a : Shift)

/-- Evaluation of the vector before applying the spatial cutoff (F l.587–601). -/
def val (z : A4) : V := a.vector (z.1, verticalPlane z.2)

/-- The ambient displacement (F l.587–601). -/
def move (z : A4) : Ambient := a.cutoff z.2 • horizontal (a.val z)

/-- Inverse at the unchanged height and depth (F l.587–601). -/
def undo (z : A4) : Ambient := a.translation.undo (a.val z, z.2)

theorem smooth_move : ContDiff ℝ ∞ a.move := by
  have hv := a.smooth
  have hc := a.smooth_cutoff
  unfold move val
  fun_prop

theorem smooth_undo : ContDiff ℝ ∞ a.undo :=
  a.translation.smooth.comp ((a.smooth.comp (contDiff_fst.prodMk
    (verticalPlane.contDiff.comp contDiff_snd))).prodMk contDiff_snd)

theorem unchanged (z : A4) :
    verticalPlane (z.2 + a.move z) = verticalPlane z.2 := by
  rw [move, map_add, map_smul, vertical_horizontal, smul_zero, add_zero]

theorem left (t : ℝ) (x : Ambient) : a.undo (t, x + a.move (t, x)) = x := by
  change a.translation.undo (a.vector (t, verticalPlane (x + a.move (t, x))), _) = _
  rw [a.unchanged (t, x)]
  exact a.translation.left _ (a.small _) _

theorem right (t : ℝ) (x : Ambient) : a.undo (t, x) + a.move (t, a.undo (t, x)) = x := by
  have hh : a.undo (t, x) + a.cutoff (a.undo (t, x)) • horizontal (a.val (t, x)) = x :=
    a.translation.right _ (a.small _) _
  have he := congrArg verticalPlane hh
  rw [map_add, map_smul, vertical_horizontal, smul_zero, add_zero] at he
  change _ + a.cutoff _ • horizontal (a.vector (t, verticalPlane (a.undo (t, x)))) = _
  rw [he]
  exact hh

theorem spatial (t : ℝ) :
    ∃ φ : Ambient ≃ₘ^∞⟮𝓘(ℝ, Ambient), 𝓘(ℝ, Ambient)⟯ Ambient,
      ⇑φ = fun x => x + a.move (t, x) := by
  refine ⟨{
    toFun := fun x => x + a.move (t, x)
    invFun := fun x => a.undo (t, x)
    left_inv := a.left t
    right_inv := a.right t
    contMDiff_toFun := (contDiff_id.add
      (a.smooth_move.comp (contDiff_const.prodMk contDiff_id))).contMDiff
    contMDiff_invFun := (a.smooth_undo.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  }, rfl⟩

end Shift

end

/-! ## The ambient isotopy for a planar displacement -/

section

namespace Shift

variable (a : Shift)

/-- The smooth motion in ambient four-space, retaining both height
and depth. No smallness of derivatives in these directions is needed (F l.587–601). -/
def motion : Diffeotopy 𝓘(ℝ, Ambient) ∞ Ambient :=
  have hinc : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Ambient)) 𝓘(ℝ, A4) ∞
      (fun q : I × Ambient => ((q.1 : ℝ), q.2)) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd
  { toDiffeomorph :=
      { toFun := fun q => (q.1, q.2 + a.move (q.1, q.2))
        invFun := fun q => (q.1, a.undo (q.1, q.2))
        left_inv := fun q => Prod.ext rfl (a.left _ q.2)
        right_inv := fun q => Prod.ext rfl (a.right _ q.2)
        contMDiff_toFun := contMDiff_fst.prodMk
          (contMDiff_snd.add (a.smooth_move.contMDiff.comp hinc))
        contMDiff_invFun := contMDiff_fst.prodMk (a.smooth_undo.contMDiff.comp hinc) }
    fst_apply _ := rfl
    snd_apply_zero' x := by
      change x + a.cutoff x • horizontal (a.vector (0, verticalPlane x)) = x
      rw [a.zero, map_zero, smul_zero, add_zero] }

/-- The same motion on the actual surface (F l.587–601). -/
def family (m : SmoothDiagramMovie M) : FlagFamily M :=
  m.surface.stationary.displace a.move a.smooth_move a.spatial

theorem family_embed (m : SmoothDiagramMovie M) (s : ℝ) (x : M) :
    (a.family m).embed s x = m.surface.embed x + a.move (s, m.surface.embed x) := rfl

theorem fixed_height (m : SmoothDiagramMovie M) :
    (a.family m).height = m.surface.stationary.height :=
  funext fun s => funext fun x => congrArg Prod.fst (a.unchanged (s, m.surface.embed x))

theorem support (t : ℝ) (x : Ambient) (h : x ∉ tsupport a.cutoff) :
    a.move (t, x) = 0 := by
  change a.cutoff x • _ = _
  rw [image_eq_zero_of_notMem_tsupport h, zero_smul]

theorem outside (u : I) (x : Ambient) (hx : x ∉ tsupport a.cutoff) :
    a.motion (u, x) = x :=
  (congrArg (x + ·) (a.support u x hx)).trans (add_zero _)

end Shift

end

end ExoticS4.Movie.BranchEnd

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "Ambient" => FlagAmbientSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B C : FlagFamily M} {s t : ℝ} {j p y : M} {b : Bool}

open SpatialJets FlagFamily BranchJet FlagConfiguration CriticalProjection FrozenSheets
open scoped unitInterval

variable {m : SmoothDiagramMovie M}

/-! ## Localizing an incidence-preserving change of projection -/

section

/-- All sheets meeting a moving germ are in one height and depth chart,
both before and after the change of projection (F l.587–601). -/
structure Patch (d : Graph m p) (B : FlagFamily M) where
  /-- The part on which we compare the two planar maps. -/
  domain : Set V
  valid : ∀ z ∈ domain, d.Valid z ∧ d.source (d.lift z) = z
  original : Kink (d.planar m.surface.stationary 0) domain
  changed : ∀ s, Kink (d.planar B s) domain
  core : B.core = m.surface.band
  height : B.height = m.surface.stationary.height
  sheets : ∀ s x, (B.embed s =ᶠ[𝓝 x] m.surface.embed) ∨
    ∀ y, m.surface.projection x = m.surface.projection y ∨ B.projection s x = B.projection s y →
      ∃ z ∈ domain, d.lift z = y

namespace Patch

variable {d : Graph m p} (a : Patch d B)

theorem related (s : ℝ) {z w : V} (hz : z ∈ a.domain) (hw : w ∈ a.domain) :
    B.projection s (d.lift z) = B.projection s (d.lift w) ↔ Related z w :=
  (d.same_iff B s (congrFun a.height s) (a.valid _ hz).1 (a.valid _ hw).1).symm.trans
    ((a.changed s).same _ hz _ hw)

theorem compare (s : ℝ) {z w : V} (hz : z ∈ a.domain) (hw : w ∈ a.domain) :
    m.surface.projection (d.lift z) = m.surface.projection (d.lift w) ↔
      B.projection s (d.lift z) = B.projection s (d.lift w) :=
  (d.same_iff m.surface.stationary 0 rfl (a.valid _ hz).1 (a.valid _ hw).1).symm.trans
    ((a.original.same _ hz _ hw).trans (a.related s hz hw).symm)

include a

theorem same (s : ℝ) (x y : M) :
    m.surface.projection x = m.surface.projection y ↔ B.projection s x = B.projection s y := by
  by_cases hh : m.surface.projection x = m.surface.projection y ∨
      B.projection s x = B.projection s y
  · rcases a.sheets s x with hx | hx
    · rcases a.sheets s y with hy | hy
      · unfold FlagFamily.projection
        rw [hx.eq_of_nhds, hy.eq_of_nhds]
        rfl
      obtain ⟨z, hz, rfl⟩ := hy x (hh.imp Eq.symm Eq.symm)
      obtain ⟨w, hw, rfl⟩ := hy y (.inl rfl)
      exact a.compare s hz hw
    · obtain ⟨w, hw, rfl⟩ := hx y hh
      obtain ⟨z, hz, rfl⟩ := hx x (.inl rfl)
      exact a.compare s hz hw
  exact iff_of_false (fun h => hh (.inl h)) (fun h => hh (.inr h))

theorem incidence : Incidence m.surface.stationary B := by
  refine ⟨a.core.symm, a.height.symm, a.same, ?_⟩
  intro s x _
  rcases a.sheets s x with h | h
  · obtain ⟨u⟩ := model_of_germ (B := B) (s := s) (C := m.surface.stationary) (t := s) h
    obtain ⟨v⟩ := model_of_germ (C := B) (t := s) (B := m.surface.stationary) (s := s) h.symm
    exact ⟨model_branch v, model_branch u⟩
  obtain ⟨z, hz, rfl⟩ := h x (.inl rfl)
  exact ((a.valid _ hz).1.branch_iff (B := m.surface.stationary) (s := 0) rfl).trans
    ((a.original.branch _ hz).trans (((a.valid _ hz).1.branch_iff (congrFun a.height s)).trans
      ((a.changed s).branch _ hz)).symm)

theorem other (x : M) (hb : m.surface.stationary.IsBranch 0 x) (hne : x ≠ p) :
    B.embed 1 =ᶠ[𝓝 x] m.surface.embed := by
  rcases a.sheets 1 x with h | h
  · exact h
  obtain ⟨z, hz, rfl⟩ := h x (.inl rfl)
  have he := (a.original.branch z hz).mp
    (((a.valid _ hz).1.branch_iff (B := m.surface.stationary) (s := 0) rfl).mp hb)
  exact (hne (he ▸ d.origin)).elim

end Patch

end

/-! ## Multiple point rank on and off the changed patch -/

section

namespace Patch

variable {d : Graph m p} (a : Patch d B)

theorem rank_here (s : ℝ) (k : ℕ) (hk : 1 ≤ k) (h₂ : k ≤ 2) (x : Fin (k + 1) → M)
    (hi : Injective x) (he : ∀ i j, B.projection s (x i) = B.projection s (x j))
    (hx : ∀ i, ∃ z ∈ a.domain, d.lift z = x i) :
    B.IsRegularMultipleAtTime s x := by
  choose z hz ht using hx
  have hj : Injective z := fun i j h => hi ((ht i).symm.trans ((congrArg d.lift h).trans (ht j)))
  have hr (i j) : Related (z i) (z j) := (a.related s (hz i) (hz j)).mp (by rw [ht, ht, he])
  interval_cases k
  · have hn := mt (@hj 0 1) (by decide)
    exact (a.valid _ (hz 0)).1.rank_of_crossing (a.valid _ (hz 1)).1 (congrFun a.height s)
      ((a.changed s).cross _ (hz 0) _ (hz 1) hn (hr 0 1)) (ht _).symm (ht _).symm
  · obtain ⟨u, hu, h₁⟩ := (hr 0 1).resolve_left (mt (@hj 0 1) (by decide))
    obtain ⟨v, hv, h₂⟩ := (hr 0 2).resolve_left (mt (@hj 0 2) (by decide))
    have he : u = v := congrArg Prod.snd (hu.symm.trans hv)
    rw [he] at h₁
    exact (show (1 : Fin 3) ≠ 2 from by decide) (hj (h₁.trans h₂.symm)) |>.elim

include a

theorem rank (s : ℝ) (k : ℕ) (hk : 1 ≤ k) (h₂ : k ≤ 2) (q : B.multiple (k + 1))
    (ht : q.val.1 = s) (hc : ∀ i, q.val.2 i ∈ B.core) :
    B.IsRegularMultipleAtTime s q.val.2 := by
  subst s
  by_cases ha : ∀ i, B.embed q.val.1 =ᶠ[𝓝 (q.val.2 i)] m.surface.embed
  · refine OrdinaryTangents.fixed_rank ?_ hk
    apply ordinaryTangents_of_movie m q.property.1 q.property.2
      (fun i => a.core.subset (hc i)) (fun i => (ha i).eq_of_nhds)
    intro i v
    obtain ⟨u⟩ := model_of_germ (B := B) (s := q.val.1) (C := m.surface.stationary)
      (t := 0) (ha i)
    exact ⟨_, DFunLike.congr_fun u.tangent v⟩
  push Not at ha
  obtain ⟨i, hi⟩ := ha
  apply a.rank_here _ k hk h₂ _ q.property.1 q.property.2
  exact fun j => (a.sheets _ (q.val.2 i)).resolve_left hi _ (.inr (q.property.2 i j))

omit a in
theorem resolution {b : Shift} (g : Patch d (b.family m))
    (h : Strong (d.planar (b.family m) 1))
    (hc : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ tsupport b.cutoff, ε < x.1.2.2 ∧ x.1.2.2 < 1 - ε) :
    ∃ D : Deformation m, Resolves D p := by
  obtain ⟨ε, hε, hc⟩ := hc
  have he (u : I) (x : Ambient) (hx : x.1.2.2 ≤ ε ∨ 1 - ε ≤ x.1.2.2) : b.motion (u, x) = x := by
    exact b.outside _ _ fun hm => hx.elim (not_le.mpr (hc x hm).1) (not_le.mpr (hc x hm).2)
  let D : Deformation m :=
    ⟨b.family m, g.incidence, fun s _ => g.rank s, b.motion, ⟨ε, hε, he⟩,
      ⟨tsupport b.cutoff, b.compact, b.outside⟩,
      fun u x => (b.motion.timeSlice_apply u (m.surface.embed x)).symm⟩
  exact ⟨D, d.whitney (congrFun g.height 1) h, fun x _ => g.other x⟩

end Patch

end

end ExoticS4.Movie.BranchEnd

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
local notation "Ambient" => FlagAmbientSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B : FlagFamily M} {s : ℝ} {j p y : M}

open SpatialJets FlagFamily BranchJet FlagConfiguration ProjectionRank
open scoped unitInterval

variable {m : SmoothDiagramMovie M}

/-! ## Separation from the rest of the projected surface -/

section

namespace Graph

variable (d : Graph m p) {z : V}

theorem solo (hp : p ∈ m.surface.band) (hb : m.surface.stationary.IsBranch 0 p)
    (hx : y ∈ m.surface.band) (he : m.surface.projection y = m.surface.projection p) :
    y = p := by
  by_contra hn
  let B := m.surface.stationary
  have hq : (0, ![p, y]) ∈ B.multiple 2 := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hn h.symm).elim
      · exact (hn h).elim
      · rfl
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact he.symm
    · exact he
    · rfl
  have hc : ∀ i, (![p, y] : Fin 2 → M) i ∈ B.core := by
    intro i
    fin_cases i
    · exact hp
    · exact hx
  exact (m.generic.double ⟨_, hq⟩ rfl hc).1 0 |>.1 hb

theorem separated (hp : m.surface.height p ∈ Ioo (0 : ℝ) 1)
    (hb : m.surface.stationary.IsBranch 0 p) {A : Set V} (ha : A ∈ 𝓝 0) :
    ∃ ρ > 0, ∀ y, dist (m.surface.projection y) (m.surface.projection p) < ρ →
      ∃ z ∈ A, d.lift z = y := by
  let N := {x | ∃ z ∈ A, d.lift z = x}
  have hn : N ∈ 𝓝 p := by
    filter_upwards [d.near.eventually (show ∀ᶠ z in 𝓝 0, z ∈ A from ha), d.left] with x hx he
    exact ⟨_, hx, he⟩
  let K := m.surface.band ∩ (interior N)ᶜ
  have hk : IsCompact K := m.surface.compact_band.inter_right isOpen_interior.isClosed_compl
  have hs : Continuous m.surface.projection := m.surface.smooth.continuous.fst
  have he : m.surface.projection p ∉ m.surface.projection '' K := by
    rintro ⟨x, hx, hx'⟩
    have e := solo (Ioo_subset_Icc_self hp) hb hx.1 hx'
    exact hx.2 (e.symm ▸ mem_interior_iff_mem_nhds.mpr hn)
  have hu : ∀ᶠ q in 𝓝 (m.surface.projection p),
      q ∉ m.surface.projection '' K ∧ ht q ∈ Ioo (0 : ℝ) 1 :=
    ((hk.image hs).isClosed.isOpen_compl.eventually_mem he).and
      (ht.continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem hp))
  obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨ρ, hρ, fun y hy => ?_⟩
  obtain ⟨hy₁, hy₂⟩ := h (show m.surface.projection y ∈ Metric.ball _ _ from hy)
  apply interior_subset (s := N)
  by_contra hx
  exact hy₁ ⟨y, ⟨Ioo_subset_Icc_self hy₂, hx⟩, rfl⟩

theorem smooth_source (hp : m.surface.height p ∈ Ioo (0 : ℝ) 1) :
    ∃ k : V → V, ContDiff ℝ ∞ k ∧ ∀ᶠ z in 𝓝 0, k (d.layout z) = z := by
  obtain ⟨O, hO, ho, hx⟩ := mem_nhds_iff.mp (d.coords.smooth_back (d.layout_smooth hp))
  have h : ContDiffOn ℝ ∞ d.coords.back O := fun _ ht => (hO ht).contDiffWithinAt
  obtain ⟨k, hk, _, he⟩ := exists_contDiff_extension_near_compact h ho isCompact_singleton
    (singleton_subset_iff.mpr hx)
  refine ⟨k, hk, ?_⟩
  filter_upwards [d.coords.tends.eventually (he _ rfl), d.coords.left] with z ha hb
  exact ha.trans hb

end Graph

end

/-! ## An ambient cutoff inside the projection neighborhood -/

section

/-- An ambient cutoff near an interior branch, confined away from both
end levels and away from the unrelated sheets (F l.587–601). -/
structure Cutoff (m : SmoothDiagramMovie M) (p : M) (ρ : ℝ) where
  /-- The spatial weight. -/
  val : Ambient → ℝ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val
  bounds : ∀ x, val x ∈ Icc (0 : ℝ) 1
  plateau : ∀ᶠ x in 𝓝 (m.surface.embed p), val x = 1
  near : ∀ x ∈ tsupport val, dist x.1 (m.surface.projection p) < ρ / 2
  collars : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ tsupport val, ε < x.1.2.2 ∧ x.1.2.2 < 1 - ε

theorem exists_cutoff (hp : m.surface.height p ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hr : 0 < ρ) :
    Nonempty (Cutoff m p ρ) := by
  let ε := min (m.surface.height p) (1 - m.surface.height p) / 2
  have hε : 0 < ε := half_pos (lt_min hp.1 (sub_pos.mpr hp.2))
  let O := {x : Ambient | dist x.1 (m.surface.projection p) < ρ / 2 ∧
    ε < x.1.2.2 ∧ x.1.2.2 < 1 - ε}
  have ho : IsOpen O :=
    ((show IsOpen (Metric.ball (m.surface.projection p) (ρ / 2)) from Metric.isOpen_ball).preimage
      (show Continuous (Prod.fst : Ambient → Q) from continuous_fst)).inter
      ((show IsOpen (Ioo ε (1 - ε)) from isOpen_Ioo).preimage
        (show Continuous (fun z : Ambient => z.1.2.2) from continuous_fst.snd.snd))
  have hx : m.surface.embed p ∈ O := by
    change dist (m.surface.projection p) (m.surface.projection p) < ρ / 2 ∧
      ε < m.surface.height p ∧ m.surface.height p < 1 - ε
    rw [dist_self]
    refine ⟨half_pos hr, ?_, ?_⟩
    · exact (half_lt_self (lt_min hp.1 (sub_pos.mpr hp.2))).trans_le (min_le_left _ _)
    · rw [lt_sub_comm]
      exact (half_lt_self (lt_min hp.1 (sub_pos.mpr hp.2))).trans_le (min_le_right _ _)
  obtain ⟨β, hβ, h₁, h₂, h₃, h₄⟩ := (isCompact_singleton (x := m.surface.embed p))
    |>.exists_contDiff_cutoff_eventuallyEq_one ho (singleton_subset_iff.mpr hx)
  exact ⟨⟨β, hβ, h₃, fun x => h₁ (mem_range_self x), h₂ _ rfl, fun _ h => (h₄ h).1,
    ⟨ε, hε, fun _ h => (h₄ h).2⟩⟩⟩

theorem Shift.distance (a : Shift) (h : ∀ x, a.cutoff x ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (m : SmoothDiagramMovie M) (x : M) :
    dist ((a.family m).projection s x) (m.surface.projection x) ≤
      ‖a.val (s, m.surface.embed x)‖ := by
  let y := m.surface.embed x
  have h₁ : dist ((a.family m).embed s x) y ≤ ‖a.val (s, y)‖ := by
    rw [a.family_embed]
    change dist (y + a.cutoff y • horizontal (a.val (s, y))) y ≤ _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_horizontal, Real.norm_of_nonneg (h y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h y).2
  rw [Prod.dist_eq] at h₁
  exact (le_max_left _ _).trans h₁

end

end ExoticS4.Movie.BranchEnd

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {s t : ℝ}
  {p y : M} {b : Bool} {r : ℝ}

open SpatialJets FlagFamily BranchJet FlagConfiguration CriticalProjection
open scoped unitInterval

variable {m : SmoothDiagramMovie M}

/-! ## Lifting the planar resolution to the original surface -/

section

namespace Graph

variable (d : Graph m p) {ρ : ℝ} {A : Set V}

theorem plateau (b : Cutoff m p ρ) :
    ∃ ε > 0, ∀ z : V, ‖z‖ < ε → b.val (m.surface.embed (d.lift z)) = 1 := by
  have ht := d.tends.eventually (m.surface.smooth.continuous.continuousAt.eventually b.plateau)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨δ, hδ, fun z hz => h (show z ∈ Metric.ball 0 δ from by simpa using hz)⟩

theorem all_sheets (a : Shift) (b : Cutoff m p ρ) (he : a.cutoff = b.val)
    (hρ : ∀ y, dist (m.surface.projection y) (m.surface.projection p) < ρ →
      ∃ z ∈ A, d.lift z = y)
    (hr : ∀ z, ‖a.vector z‖ < ρ / 2) (s : ℝ) (x : M) :
    ((a.family m).embed s =ᶠ[𝓝 x] m.surface.embed) ∨
    ∀ y, m.surface.projection x = m.surface.projection y ∨
      (a.family m).projection s x = (a.family m).projection s y → ∃ z ∈ A, d.lift z = y := by
  by_cases hx : m.surface.embed x ∈ tsupport a.cutoff
  · right
    intro y hy
    apply hρ
    rw [he] at hx
    have h₁ : dist (m.surface.projection x) (m.surface.projection p) < ρ / 2 := b.near _ hx
    have hr' := lt_of_le_of_lt dist_nonneg h₁
    rcases hy with hy | hy
    · rw [← hy]
      linarith
    by_cases hz : m.surface.embed y ∈ tsupport a.cutoff
    · rw [he] at hz
      have h₂ : dist (m.surface.projection y) (m.surface.projection p) < ρ / 2 := b.near _ hz
      linarith
    have h₂ : (a.family m).projection s y = m.surface.projection y := by
      change ((a.family m).embed s y).1 = _
      rw [a.family_embed, a.support _ _ hz, add_zero]
      rfl
    rw [← h₂, ← hy]
    refine (dist_triangle _ (m.surface.projection x) _).trans_lt ?_
    have h₃ := a.distance (by rw [he]; exact b.bounds) s m x
    exact (add_lt_add (h₃.trans_lt (hr _)) h₁).trans_eq (add_halves _)
  · left
    filter_upwards [m.surface.smooth.continuous.continuousAt.eventually
      ((isClosed_tsupport a.cutoff).isOpen_compl.eventually_mem hx)] with y hy
    rw [a.family_embed, a.support _ _ hy, add_zero]

theorem move_at {a : Shift} {ε : ℝ} {f : V → V} {D : Set V} (r : Resolution f D ε)
    (hk : ∀ z ∈ A, verticalPlane (m.surface.embed (d.lift z)) = d.layout z)
    (he : ∀ s z, z ∈ A → a.vector (s, d.layout z) = r.add s z)
    (hb : ∀ z, ‖z‖ < ε → a.cutoff (m.surface.embed (d.lift z)) = 1)
    (s : ℝ) (z : V) (hz : z ∈ A) :
    d.planar (a.family m) s z = (d.planar m.surface.stationary 0 + r.add s) z := by
  let x := m.surface.embed (d.lift z)
  have h₁ : a.val (s, x) = r.add s z := (congrArg (fun u => a.vector (s, u)) (hk z hz)).trans
    (he s z hz)
  have h₂ : a.cutoff x • horizontal (a.val (s, x)) = horizontal (r.add s z) := by
    rw [h₁]
    by_cases hu : ‖z‖ < ε
    · rw [show a.cutoff x = 1 from hb z hu, one_smul]
    · rw [r.support _ _ (not_lt.mp hu), map_zero, smul_zero]
  change plane (x + a.cutoff x • horizontal (a.val (s, x))).1 = plane x.1 + r.add s z
  rw [h₂, Prod.fst_add, map_add]
  rfl

end Graph

end

/-! ## Reduction of movie comparison to planar resolution -/

section

theorem Graph.resolve (d : Graph m p) (h : PlanarResolution)
    (hp : m.surface.height p ∈ Ioo (0 : ℝ) 1)
    (hb : m.surface.stationary.IsBranch 0 p) : ∃ D : Deformation m, Resolves D p := by
  obtain ⟨O, hO, ho⟩ := d.kink hp hb
  obtain ⟨D, hD, hr⟩ := h _ ⟨O, hO, ho⟩
  obtain ⟨k, hk, he⟩ := d.smooth_source hp
  have h₁ := d.valid.and (d.source_lift.and (d.right.and he))
  obtain ⟨A, ha, hA, ha₀⟩ := mem_nhds_iff.mp (inter_mem hO (inter_mem hD h₁))
  have ha' : A ∈ 𝓝 0 := hA.mem_nhds ha₀
  obtain ⟨ρ, hρ, hs⟩ := d.separated hp hb ha'
  obtain ⟨b⟩ := exists_cutoff hp hρ
  obtain ⟨t⟩ := exists_translation b.smooth b.compact
  obtain ⟨δ, hδ, hp'⟩ := d.plateau b
  let ε := min t.radius (min (ρ / 2) δ)
  have hε : 0 < ε := lt_min t.pos (lt_min (half_pos hρ) hδ)
  have h₂ : ε ≤ t.radius := min_le_left _ _
  have h₃ : ε ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r⟩ := hr ε hε
  let a : Shift := ⟨b.val, b.smooth, b.compact, t, fun z => r.add z.1 (k z.2),
    r.smooth.comp (contDiff_fst.prodMk (hk.comp contDiff_snd)),
    fun _ => (r.small _ _).trans_le h₂, fun _ => r.zero _⟩
  have h₅ (s : ℝ) (z) (hz : z ∈ A) :
      d.planar (a.family m) s =ᶠ[𝓝 z] d.planar m.surface.stationary 0 + r.add s := by
    filter_upwards [hA.eventually_mem hz] with y hy
    apply d.move_at (a := a) (A := A) r _ _ _ s y hy
    · exact fun _ h => (ha h).2.2.2.2.1
    · intro u v hv
      exact congrArg (r.add u) (ha hv).2.2.2.2.2
    · exact fun z h => hp' z (h.trans_le h₄)
  let g : Patch d (a.family m) := {
    domain := A
    valid := fun _ hx => ⟨(ha hx).2.2.1, (ha hx).2.2.2.1⟩
    original := ho.congr (fun _ hx => (ha hx).1) fun _ _ => EventuallyEq.rfl
    changed := fun s => (r.ordinary s).congr (fun _ hx => (ha hx).2.1) (h₅ s)
    core := rfl
    height := a.fixed_height m
    sheets := d.all_sheets a b rfl hs fun _ => (r.small _ _).trans_le h₃ }
  exact Patch.resolution g (r.final.congr (h₅ 1 0 ha₀)) b.collars

theorem PlanarResolution.resolvable (h : PlanarResolution) : Resolvable M := by
  intro m p hp
  obtain ⟨d⟩ := exists_graph hp.1 hp.2.2.1
  exact d.resolve h hp.2.1 hp.2.2.1

theorem PlanarResolution.complete (h : PlanarResolution) :
    SmoothDiagramMovie.Complete (M := M) :=
  h.resolvable.complete

end

end ExoticS4.Movie.BranchEnd
