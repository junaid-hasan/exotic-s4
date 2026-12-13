module

public import ExoticS4.Lib.Movie.Completeness.Endpoints.Stationary

/-! # Relative general position at transverse ends (F l.587–601). -/

@[expose] public noncomputable section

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

open BranchEnd FrozenSheets FlagFamily

/-! ## Choosing physical collar widths clear of all branches -/

section

/-- The two transition heights avoid the branch values of the stationary
movie. No restriction is made on branches at height zero or one (F l.587–601). -/
def Window.Clear {D : Motion m n} (w : D.Window) : Prop :=
  ∀ p ∈ m.surface.band, m.surface.stationary.IsBranch 0 p →
    m.surface.height p ≠ w.δ ∧ m.surface.height p ≠ 1 - w.δ

theorem clear_window (D : Motion m n) : ∃ w : D.Window, w.Clear := by
  obtain ⟨w⟩ := D.exists_window
  have hf := (finite_branches m).image m.surface.height
  obtain ⟨δ, hδ, hn⟩ := (Set.Ioo_infinite w.pos).exists_notMem_finite
    (hf.union (hf.image (fun t => 1 - t)))
  have ha : ∀ (s : I) p, D.family.height s p ≤ 2 * δ ∨ 1 - 2 * δ ≤ D.family.height s p →
      D.family.embed s p = m.surface.embed p := by
    intro s p hp
    apply w.fixed
    rcases hp with h | h
    · exact .inl (by linarith [hδ.2])
    · exact .inr (by linarith [hδ.2])
  refine ⟨⟨δ, hδ.1, ha, w.radius, w.inside⟩, ?_⟩
  intro p hp hb
  exact ⟨fun he => hn (.inl ⟨p, ⟨hp, hb⟩, he⟩),
    fun he => hn (.inr ⟨_, ⟨p, ⟨hp, hb⟩, rfl⟩,
      by change m.surface.height p = 1 - δ at he; linarith⟩)⟩

end

/-! ## The whole space-time germ on a protected physical collar -/

section

variable {u : ℝ × V → V} {s : ℝ} {p : M} (hu : RelativeDisplacement u) (hf : w.FlatOff u)

theorem Window.extended_fixed (s : ℝ) (p : M)
    (ht : (ofIsotopy Φ h).family.height s p ≤ 2 * w.δ ∨
      1 - 2 * w.δ ≤ (ofIsotopy Φ h).family.height s p) :
    (ofIsotopy Φ h).family.embed s p = m.surface.embed p := by
  by_cases hs : s ≤ 1 / 4
  · exact congrFun (continuedFamily_left hs) p
  by_cases hs' : 3 / 4 ≤ s
  · have he : (ofIsotopy Φ h).family.embed s = (ofIsotopy Φ h).family.embed (1 : I) :=
      (continuedFamily_right hs').trans (continuedFamily_right (by norm_num)).symm
    unfold height projection at ht
    rw [he] at ht ⊢
    exact w.fixed 1 p ht
  exact w.fixed ⟨s, by constructor <;> linarith⟩ p ht

include hf

theorem Window.exactly (ht : (s, (ofIsotopy Φ h).family.embed s p) ∉ w.region) :
    ((ofIsotopy Φ h).perturb hu).family.embed s p = (ofIsotopy Φ h).family.embed s p :=
  (congrArg ((ofIsotopy Φ h).family.embed s p + ·) ((hf _ ht 0).apply_eq)).trans (add_zero _)

theorem Window.collar_germ
    (ht : (ofIsotopy Φ h).family.height s p < w.δ ∨
      1 - w.δ < (ofIsotopy Φ h).family.height s p) :
    ∀ᶠ z : ℝ × M in 𝓝 (s, p),
      m.surface.embed z.2 = ((ofIsotopy Φ h).perturb hu).family.embed z.1 z.2 := by
  have hc : Continuous (uncurry (ofIsotopy Φ h).family.height) :=
    (ofIsotopy Φ h).family.smooth.continuous.fst.snd.snd
  have hh : (ofIsotopy Φ h).family.height s p ∈ Iio w.δ ∪ Ioi (1 - w.δ) := ht
  filter_upwards [hc.continuousAt.eventually
    ((isOpen_Iio.union isOpen_Ioi).eventually_mem hh)] with z hz
  change (ofIsotopy Φ h).family.height z.1 z.2 < w.δ ∨
    1 - w.δ < (ofIsotopy Φ h).family.height z.1 z.2 at hz
  have hn : (z.1, (ofIsotopy Φ h).family.embed z.1 z.2) ∉ w.region := by
    intro hm
    have hm' : (ofIsotopy Φ h).family.height z.1 z.2 ∈ Ioo w.δ (1 - w.δ) := hm.1.2
    exact hz.elim (fun h => (not_lt_of_ge h.le) hm'.1) (fun h => (not_lt_of_ge h.le) hm'.2)
  rw [w.exactly hu hf hn]
  exact (w.extended_fixed _ _ (hz.imp (fun h => by linarith [w.pos])
    (fun h => by linarith [w.pos]))).symm

end

/-! ## Survival of ordinary branch charts on the protected part -/

section

variable {u : ℝ × V → V} {s : ℝ} {p : M} (hu : RelativeDisplacement u) (hf : w.FlatOff u)

include hf

theorem Window.collar_signed (hw : w.Clear) {s : I}
    (hp : p ∈ m.surface.band)
    (hb : ((ofIsotopy Φ h).perturb hu).family.IsBranch s p)
    (ht : (ofIsotopy Φ h).family.height s p ∉ Ioo w.δ (1 - w.δ)) :
    Signed ((ofIsotopy Φ h).perturb hu).family s p := by
  have ho : (s.val, (ofIsotopy Φ h).family.embed s p) ∉ w.region := fun h => ht h.1.2
  obtain ⟨a⟩ := model_of_germ (B := (ofIsotopy Φ h).family) (C := m.surface.stationary)
    (t := 0) (w.fixed_germ ht)
  obtain ⟨b⟩ := a.displace hu (hf _ ho)
  have ha := model_branch b hb
  obtain ⟨h₁, h₂⟩ := hw p hp ha
  have he : (ofIsotopy Φ h).family.height s p = m.surface.height p :=
    congrArg (fun z : V => z.1.2.2) a.value
  have hlt : (ofIsotopy Φ h).family.height s p < w.δ ∨
      1 - w.δ < (ofIsotopy Φ h).family.height s p := by
    by_contra! hn
    exact ht ⟨lt_of_le_of_ne hn.1 (fun e => h₁ (he.symm.trans e.symm)),
      lt_of_le_of_ne hn.2 (fun e => h₂ (he.symm.trans e))⟩
  exact (of_stationary m hp ha s).congr (w.collar_germ hu hf hlt)

theorem Window.protected (hw : w.Clear)
    (hl : Stable (ofIsotopy Φ h).family 0) (hr : Stable (ofIsotopy Φ h).family 1) :
    ProtectedBranches ((ofIsotopy Φ h).perturb hu).family w.Moving := by
  intro s hs p hp hb hn
  let F := (ofIsotopy Φ h).family
  let C := ((ofIsotopy Φ h).perturb hu).family
  have hu' : (s, F.embed s p) ∉ w.region :=
    mt (w.moving_iff hu hf hs hp).mpr hn
  by_cases ht : F.height s p ∈ Ioo w.δ (1 - w.δ)
  · have ht' : s ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun h => hu'
      ((w.mem_region (s := ⟨s, hs⟩) hp).mpr ⟨h, ht⟩)
    have eq : C.embed s = F.embed s :=
      funext fun p => w.exactly hu hf (fun h => ht' h.1.1)
    have hi : C.height s p ∈ Ioo (0 : ℝ) 1 := by
      rw [height, projection, eq]
      exact ⟨w.pos.trans ht.1, ht.2.trans (sub_lt_self _ w.pos)⟩
    by_cases he : s ≤ 1 / 4
    · have h₀ : F.embed s = F.embed 0 :=
        (continuedFamily_left he).trans (continuedFamily_left (by norm_num)).symm
      exact hl.transfer (C := C) hp (eq.trans h₀) rfl hi hb
    · have h₁ : F.embed s = F.embed 1 := (continuedFamily_right
        (le_of_not_gt fun h => ht' ⟨lt_of_not_ge he, h⟩)).trans
          (continuedFamily_right (by norm_num)).symm
      exact hr.transfer (C := C) hp (eq.trans h₁) rfl hi hb
  · exact w.collar_signed hu hf hw (s := ⟨s, hs⟩) hp hb ht

end

/-! ## Relative genericity with ordinary spatially transverse ends -/

section

/-- Relative general position with the spatial kernel equations regular
at interior branches of the two end embeddings. Branches on physical
end levels need only their ordinary signed charts (F l.587–601). -/
theorem perturbation_of_stable (h : m.surface.RealizesIsotopyRelEnds n.surface Φ)
    (hl : Stable (ofIsotopy Φ h).family 0) (hr : Stable (ofIsotopy Φ h).family 1) :
    (ofIsotopy Φ h).AdmitsGenericPerturbation := by
  obtain ⟨w, hw⟩ := clear_window (ofIsotopy Φ h)
  obtain ⟨u, hu, hf, hg⟩ := w.exists_off_branches
  exact ⟨u, hu, hg (w.protected hu hf hw hl hr)⟩

end

end ExoticS4.Movie.SmoothDiagramMovie.Motion

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "Ambient" => FlagAmbientSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B C : FlagFamily M} {s t : ℝ} {p y : M} {b : Bool} {r : ℝ}
local notation "c" => chartAt V (M := M)

open SpatialJets FlagFamily BranchJet FlagConfiguration CriticalProjection FrozenSheets

/-! ## Whitney transversality expressed in the source chart -/

section

/-- The differential of the kernel equation modulo the tangent line
is injective. This is the spatial Whitney test at a branch (F l.587–601). -/
def Whitney (B : FlagFamily M) (s : ℝ) (p : M) : Prop :=
  ∀ v : V, v ≠ 0 → B.projectedTangent s p v = 0 →
    ∀ w u, second B s p w v + B.projectedTangent s p u = 0 → w = 0

theorem Whitney.fixed (h : Whitney B s p) (hb : B.IsBranch s p) : FixedRank B s p := by
  have hm := mem_chart_source V p
  obtain ⟨b, r, hz⟩ := kernel_dir (slope_singular hm hb)
  refine ⟨p, hm, b, r, hz, ?_⟩
  have hr : Injective (fderiv ℝ (BranchJet.fixed B p b s) (c p p, r)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rw [fixed_derivative _ _ _ _ _ (mem_chart_target V p), ContinuousLinearMap.comp_apply,
      boundary_rate B p b (mem_chart_target V p)] at hx
    change second B s p x.1 (dir b r) + x.2 • slope B p (s, c p p) (basis (!b)) = 0 at hx
    have hn := other_ne (slope_ne B s hm) hz
    rw [slope_center] at hz hx hn
    have hw := h _ (dir_ne b r) hz x.1 (x.2 • basis (!b)) (by rw [map_smul]; exact hx)
    rw [hw, map_zero, zero_apply, zero_add] at hx
    exact Prod.ext hw ((smul_eq_zero.mp hx).resolve_right hn)
  exact ((isInvertible_iff_injective_of_finrank_eq
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod])).mpr hr).surjective

theorem Whitney.transport (a : Model B s p C t y) (h : Whitney C t y) : Whitney B s p := by
  intro v hv hz w u hu
  have hl : Surjective a.linear := a.invertible.surjective
  obtain ⟨v, rfl⟩ := hl v
  obtain ⟨w, rfl⟩ := hl w
  have hs : ContDiffAt ℝ ∞ (B.projection s ∘ (c p).symm) (a.change (c y y)) := by
    rw [a.center]
    exact (B.smooth_sheetAt s p).fst
  have he := TauCeti.fderiv_fderiv_comp_apply (hs.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp))
    (a.smooth.of_le (by simp)) w v
  rw [a.center, (a.projected_jets 2).fderiv.fderiv_eq le_rfl, fderiv_comp_chartAt_symm] at he
  let z := fderiv ℝ (fderiv ℝ a.change) (c y y) w v
  have he' : second C t y w v =
      second B s p (a.linear w) (a.linear v) + B.projectedTangent s p z := he
  obtain ⟨x, hx⟩ := hl (u - z)
  have hw : w = 0 := by
    apply h v (fun e => hv (by rw [e, map_zero])) ((a.projected_linear v).symm.trans hz) w x
    rw [he', ← a.projected_linear, hx, map_sub]
    rw [add_assoc, add_sub_cancel]
    exact hu
  rw [hw, map_zero]

end

/-! ## Local source parametrizations of an interior point of the common carrier -/

section

section

variable [Nonempty M]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem recover (hm : ∀ᶠ x in 𝓝 p, B.embed s x ∈ range (C.embed t)) :
    ∀ᶠ x in 𝓝 p, ContinuousAt (invFun (C.embed t) ∘ B.embed s) x ∧
      C.embed t (invFun (C.embed t) (B.embed s x)) = B.embed s x := by
  have he : C.embed t ∘ (invFun (C.embed t) ∘ B.embed s) =ᶠ[𝓝 p] B.embed s :=
    hm.mono fun _ h => invFun_eq h
  filter_upwards [he.eventuallyEq_nhds] with x hx
  exact ⟨(C.embedding t).isInducing.continuousAt_iff.mpr
    ((B.embedding s).continuous.continuousAt.congr hx.symm), hx.eq_of_nhds⟩

end

theorem carrier_match (he : B.embed s p = C.embed t y)
    (h₁ : ∀ᶠ x in 𝓝 p, B.embed s x ∈ range (C.embed t))
    (h₂ : ∀ᶠ x in 𝓝 y, C.embed t x ∈ range (B.embed s)) :
    Nonempty (Match (C.freeze t) (B.freeze s) 0 y p) := by
  let : Nonempty M := ⟨p⟩
  let f := invFun (B.embed s) ∘ C.embed t
  let g := invFun (C.embed t) ∘ B.embed s
  have hf : ∀ᶠ x in 𝓝 y, ContinuousAt f x ∧ B.embed s (f x) = C.embed t x := recover h₂
  have hg : ∀ᶠ x in 𝓝 p, ContinuousAt g x ∧ C.embed t (g x) = B.embed s x := recover h₁
  have h₀ : f y = p := (B.embedding s).injective (hf.self_of_nhds.2.trans he.symm)
  have ht : Tendsto (c y).symm (𝓝 (c y y)) (𝓝 y) := by
    simpa only [(c y).left_inv (mem_chart_source V y)] using
      ((c y).symm.continuousAt (mem_chart_target V y)).tendsto
  obtain ⟨φ, hφ, h₃, h₄⟩ := exists_sheetChange he (ht.eventually h₂)
  let a : Model B s p C t y := ⟨φ, hφ, h₃, fun _ => h₄.sameJetAt⟩
  refine ⟨⟨f, g, h₀, ?_, ?_, φ, hφ, a.invertible.injective, ?_, ?_, ?_⟩⟩
  · filter_upwards [hf] with x hx
    refine ⟨hx.1, ?_⟩
    change invFun _ (B.embed s (f x)) = x
    rw [hx.2, leftInverse_invFun (C.embedding t).injective x]
  · filter_upwards [hg] with x hx
    refine ⟨hx.1, ?_⟩
    change invFun _ (C.embed t (g x)) = x
    rw [hx.2, leftInverse_invFun (B.embedding s).injective x]
  · have h₅ : Tendsto (φ ∘ c y) (𝓝 y) (𝓝 (c p p)) := by
      rw [← h₃]
      exact hφ.continuousAt.tendsto.comp ((c y).continuousAt (mem_chart_source _ _)).tendsto
    filter_upwards [hf, ((c y).continuousAt (mem_chart_source V y)).eventually h₄,
      (c y).eventually_left_inverse (mem_chart_source V y),
      h₅.eventually ((c p).eventually_right_inverse (mem_chart_target V p))] with x hx hu hv hw
    have hh : (c p).symm (φ (c y x)) = f x := (B.embedding s).injective
      (hu.trans ((congrArg (C.embed t) hv).trans hx.2.symm))
    rw [← hh]
    exact hw
  · filter_upwards [Match.entries hf] with z hz
    change (C.embed t (z.2 0)).1 = (C.embed t (z.2 1)).1 ↔
      (B.embed s (f (z.2 0))).1 = (B.embed s (f (z.2 1))).1
    rw [(hz 0).2, (hz 1).2]
  · filter_upwards [continuousAt_snd.eventually hf] with z hz
    exact congrArg (fun v : Ambient => v.1.2.2) hz.2.symm

end

/-! ## Relative general position from the intrinsic end movie tests -/

section

variable {m n : SmoothDiagramMovie M}

/-- Interior Whitney branches, with no extra assumption on either
physical end level of a smooth movie (F l.587–601). -/
def Transverse (m : SmoothDiagramMovie M) : Prop :=
  ∀ p ∈ m.surface.band, m.surface.height p ∈ Ioo (0 : ℝ) 1 →
    m.surface.stationary.IsBranch 0 p → Whitney m.surface.stationary 0 p

theorem Transverse.stable (hm : Transverse m)
    (hc : B.embed s '' B.core = m.surface.carrier)
    (hband : ∀ p, p ∈ B.core ↔ B.height s p ∈ Icc (0 : ℝ) 1) :
    Stable B s := by
  intro p hp hi hb
  obtain ⟨y, hy, ⟨a⟩⟩ := model_of_carrier m hp hc hi
  have he := a.value
  have hy' : m.surface.height y ∈ Ioo (0 : ℝ) 1 := by
    have ht : B.height s p = m.surface.height y := congrArg (fun z : Ambient => z.1.2.2) he
    rwa [← ht]
  have hby := model_branch a hb
  have hw := (hm y hy hy' hby).transport a
  refine ⟨?_, hw.fixed hb⟩
  have h₁ : ∀ᶠ x in 𝓝 p, B.embed s x ∈ range (m.surface.stationary.embed 0) := by
    have ht : Continuous (B.height s) := (B.embedding s).continuous.fst.snd.snd
    filter_upwards [ht.continuousAt.eventually (isOpen_Ioo.eventually_mem hi)] with x hx
    have hh : B.embed s x ∈ m.surface.carrier :=
      hc ▸ mem_image_of_mem _ ((hband x).mpr (Ioo_subset_Icc_self hx))
    exact image_subset_range _ _ hh
  have h₂ : ∀ᶠ x in 𝓝 y, m.surface.stationary.embed 0 x ∈ range (B.embed s) := by
    have ht : Continuous m.surface.height := m.surface.smooth.continuous.fst.snd.snd
    filter_upwards [ht.continuousAt.eventually (isOpen_Ioo.eventually_mem hy')] with x hx
    have hh : m.surface.embed x ∈ B.embed s '' B.core := hc.symm ▸
      (show m.surface.embed x ∈ m.surface.carrier from mem_image_of_mem _ (Ioo_subset_Icc_self hx))
    exact image_subset_range _ _ hh
  obtain ⟨e⟩ := carrier_match he h₁ h₂
  exact e.ordinary (of_stationary m hy hby 0)

open SmoothDiagramMovie.Motion

theorem Transverse.perturbation (hm : Transverse m) (hn : Transverse n)
    {Φ : Diffeotopy 𝓘(ℝ, Ambient) ∞ Ambient}
    (h : m.surface.RealizesIsotopyRelEnds n.surface Φ) :
    (ofIsotopy (m := m) (n := n) Φ h).AdmitsGenericPerturbation := by
  let D := ofIsotopy (m := m) (n := n) Φ h
  exact perturbation_of_stable h
    (hm.stable D.left (D.band 0)) (hn.stable D.right (D.band 1))

theorem Transverse.comparison (hm : Transverse m) (hn : Transverse n)
    (h : m.surface.IsotopicRelEnds n.surface) :
    Relation.EqvGen SmoothDiagramMovie.Step m n := by
  obtain ⟨Φ, h⟩ := h
  let D := ofIsotopy Φ h
  exact D.eqvGen_of_perturbation (hm.perturbation hn h)

end

end ExoticS4.Movie.BranchEnd
