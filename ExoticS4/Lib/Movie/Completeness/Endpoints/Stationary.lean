module

public import ExoticS4.Lib.Movie.Completeness.Limits.Finiteness

/-! # Ordinary branches on stationary movies (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "T" => (S × ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B : FlagFamily M} {s : ℝ} {j p y : M} {b : Bool} {r : ℝ}
local notation "c" => chartAt V (M := M)

open SpatialJets FlagFamily BranchJet FlagConfiguration

/-! ## Testing a time-dependent branch by freezing its outer parameter -/

section

/-- Ordinary signed double-curve coordinates in the actual family (F l.587–601). -/
def Signed (B : FlagFamily M) (s : ℝ) (p : M) : Prop :=
  ∃ β : FlagBranchChart B s p, Change.Ordinary β.reduced

/-- The spatial derivative of the three kernel equations in the two
source coordinates and the slope of the kernel line (F l.587–601). -/
def FixedRank (B : FlagFamily M) (s : ℝ) (p : M) : Prop :=
  ∃ (j : M) (_ : p ∈ (c j).source) (b : Bool) (r : ℝ),
    fixed B j b s (c j p, r) = 0 ∧ Surjective (fderiv ℝ (fixed B j b s) (c j p, r))

theorem boundary_of_fixed (hm : p ∈ (c j).source)
    (hr : Surjective (fderiv ℝ (fixed B j b s) (c j p, r))) :
    BoundaryRank B j b ((s, c j p), r) := by
  have hc := (c j).map_source hm
  have hu : Surjective (fderiv ℝ (boundary B j b) ((s, c j p), r)) := by
    rw [fixed_derivative B j b s r hc] at hr
    exact Surjective.of_comp hr
  refine ⟨hu, fun v hv ht hn => ((fixed_iff hc hu hv hn).mp hr ht).elim, ?_⟩
  intro a ha
  have hx : vertical (dir b r, a) ≠ 0 :=
    fun h => dir_ne b r (congrArg (fun z : T => z.1.2) h)
  exact (fixed_iff hc hu hx ha).mp hr rfl

theorem Signed.unfreeze (h : Signed (B.freeze s) 0 p) (hr : FixedRank B s p) :
    Signed B s p := by
  obtain ⟨j, hm, b, r, hz, hr⟩ := hr
  obtain ⟨R⟩ := resolved (B := B) (s := s) (b := b) (r := r) hm hz (boundary_of_fixed hm hr)
  have ht := R.fixed_rank.mp hr
  obtain ⟨δ, _, he⟩ := R.chart.stationary_jacobian ht
  obtain ⟨β, hβ⟩ := h
  obtain ⟨e⟩ := change δ β
  exact ⟨R.chart, ht, he.symm ▸ mul_ne_zero ht (e.ordinary hβ).2⟩

end

/-! ## Transport of the actual double locus across matching neighborhoods -/

section

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {F : X → Y} {H : Y → X}
  {U : Set X} {U' : Set Y}

theorem carries_closure (hs : ∀ᶠ u in 𝓝 x, ContinuousAt F u)
    (hi : ∀ᶠ u in 𝓝 x, u ∈ U → F u ∈ U') :
    ∀ᶠ u in 𝓝 x, u ∈ closure U → F u ∈ closure U' := by
  filter_upwards [hs, hi.eventually_nhds] with z hz hr
  intro hx
  have hh : ∃ᶠ v in Filter.map F (𝓝 z), v ∈ U' :=
    frequently_map.mpr (((mem_closure_iff_frequently.mp hx).and_eventually hr).mono
      fun _ h => h.2 h.1)
  exact (hh.filter_mono hz.tendsto).mem_closure

theorem local_lift {x : U} {y : U'} (he : F x.val = y.val)
    (h : ∀ᶠ u in 𝓝 x.val, ContinuousAt F u ∧ (u ∈ U → F u ∈ U')) :
    ∃ f : U → U', f x = y ∧ (∀ᶠ u in 𝓝 x, ContinuousAt f u) ∧
      ∀ᶠ u in 𝓝 x, (f u).val = F u.val := by
  classical
  let f (u : U) : U' := if h : F u.val ∈ U' then ⟨F u.val, h⟩ else y
  have hf : Subtype.val ∘ f =ᶠ[𝓝 x] F ∘ Subtype.val := by
    filter_upwards [continuousAt_subtypeVal.eventually h] with u hu
    simp only [Function.comp_apply, f, dite_eq_left (hu.2 u.property)]
  refine ⟨f, Subtype.ext (hf.eq_of_nhds.trans he), ?_, hf⟩
  filter_upwards [hf.eventuallyEq_nhds, continuousAt_subtypeVal.eventually h] with u hu hs
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    ((hs.1.comp continuousAt_subtypeVal).congr hu.symm)

theorem local_equiv {x : U} {y : U'} (he : F x.val = y.val) (he' : H y.val = x.val)
    (hf : ∀ᶠ u in 𝓝 x.val, ContinuousAt F u ∧ H (F u) = u ∧ (u ∈ U → F u ∈ U'))
    (hg : ∀ᶠ v in 𝓝 y.val, ContinuousAt H v ∧ F (H v) = v ∧ (v ∈ U' → H v ∈ U)) :
    ∃ e : OpenPartialHomeomorph U U', x ∈ e.source ∧ ∀ᶠ u in 𝓝 x, (e u).val = F u.val := by
  obtain ⟨f, h₀, h₁, h₂⟩ := local_lift he (hf.mono fun _ h => ⟨h.1, h.2.2⟩)
  obtain ⟨g, h₃, h₄, h₅⟩ := local_lift he' (hg.mono fun _ h => ⟨h.1, h.2.2⟩)
  have ht : Tendsto f (𝓝 x) (𝓝 y) := h₀ ▸ h₁.self_of_nhds.tendsto
  have hu : Tendsto g (𝓝 y) (𝓝 x) := h₃ ▸ h₄.self_of_nhds.tendsto
  have h₆ : ∀ᶠ u in 𝓝 x, ContinuousAt f u ∧ g (f u) = u := by
    filter_upwards [h₁, h₂, ht.eventually h₅,
      continuousAt_subtypeVal.eventually hf] with u hs h e hi
    exact ⟨hs, Subtype.ext (e.trans ((congrArg H h).trans hi.2.1))⟩
  have h₇ : ∀ᶠ v in 𝓝 y, ContinuousAt g v ∧ f (g v) = v := by
    filter_upwards [h₄, h₅, hu.eventually h₂,
      continuousAt_subtypeVal.eventually hg] with v hs h e hi
    exact ⟨hs, Subtype.ext (e.trans ((congrArg F h).trans hi.2.1))⟩
  obtain ⟨e, hx, he⟩ := FlagStratumChart.of_local_inverses f g h₀ h₆ h₇
  exact ⟨e, hx, by rw [he]; exact h₂⟩

end

end

end ExoticS4.Movie.BranchEnd

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B C : FlagFamily M} {s : ℝ} {j p y : M}
local notation "Actual" => (ℝ × (Fin 2 → M))
local notation "c" => chartAt V (M := M)

open SpatialJets FlagFamily BranchJet FlagConfiguration ProjectionRank

/-! ## The local source identification at a branch -/

section

/-- A change of source preserving the local double pairs and physical
height. No ambient rank condition is needed here (F l.587–601). -/
structure Match (B C : FlagFamily M) (s : ℝ) (p y : M) where
  /-- The source map from the first surface to the second. -/
  f : M → M
  /-- Its local inverse. -/
  g : M → M
  center : f p = y
  left : ∀ᶠ x in 𝓝 p, ContinuousAt f x ∧ g (f x) = x
  right : ∀ᶠ x in 𝓝 y, ContinuousAt g x ∧ f (g x) = x
  /-- The forward map in the two source charts. -/
  coord : V → V
  smooth : ContDiffAt ℝ ∞ coord (c p p)
  injective : Injective (fderiv ℝ coord (c p p))
  formula : ∀ᶠ x in 𝓝 p, c y (f x) = coord (c p x)
  pairs : ∀ᶠ z in 𝓝 (diagonal s p),
    (B.projection z.1 (z.2 0) = B.projection z.1 (z.2 1) ↔
      C.projection z.1 (f (z.2 0)) = C.projection z.1 (f (z.2 1)))
  height : ∀ᶠ z : ℝ × M in 𝓝 (s, p), B.height z.1 z.2 = C.height z.1 (f z.2)

namespace Match

/-- Apply the source map to both entries of an ordered pair (F l.587–601). -/
def pair (F : M → M) (z : Actual) : Actual := (z.1, F ∘ z.2)

omit [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem entries {Pred : M → Prop} (h : ∀ᶠ x in 𝓝 p, Pred x) :
    ∀ᶠ z in 𝓝 (diagonal s p), ∀ i, Pred (z.2 i) :=
  eventually_all.mpr fun i => ((continuous_apply i).comp continuous_snd).continuousAt.eventually h

omit [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem nearby {F H : M → M} (h : ∀ᶠ x in 𝓝 p, ContinuousAt F x ∧ H (F x) = x) :
    ∀ᶠ z in 𝓝 (diagonal s p), ContinuousAt (pair F) z ∧ pair H (pair F z) = z := by
  filter_upwards [entries h] with z hz
  exact ⟨continuousAt_fst.prodMk_nhds (continuousAt_pi.mpr fun i =>
    (hz i).1.comp (f := fun x : Actual => x.2 i)
      ((continuous_apply i).comp continuous_snd).continuousAt),
    Prod.ext rfl (funext fun i => (hz i).2)⟩

variable (a : Match B C s p y)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem pair_center : pair a.f (diagonal s p) = diagonal s y :=
  Prod.ext rfl (funext fun _ => a.center)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem membership : ∀ᶠ z in 𝓝 (diagonal s p), z ∈ B.multiple 2 ↔ pair a.f z ∈ C.multiple 2 := by
  filter_upwards [entries a.left, a.pairs] with z hz he
  constructor
  · intro h
    refine ⟨fun i j e => h.1 (((hz i).2.symm.trans (congrArg a.g e)).trans (hz j).2), ?_⟩
    have hh := he.mp (h.2 0 1)
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hh | exact hh.symm
  · intro h
    refine ⟨fun i j e => h.1 (congrArg a.f e), ?_⟩
    have hh := he.mpr (h.2 0 1)
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hh | exact hh.symm

end Match

end

/-! ## Lifting a local change of source to the signed double locus -/

section

namespace Match

variable (a : Match B C s p y)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem closure_map (h : diagonal s p ∈ closure (B.multiple 2)) :
    ∃ (_ : diagonal s y ∈ closure (C.multiple 2))
        (e : OpenPartialHomeomorph (closure (B.multiple 2)) (closure (C.multiple 2))),
      (⟨_, h⟩ : closure (B.multiple 2)) ∈ e.source ∧
      ∀ᶠ u in 𝓝 (⟨_, h⟩ : closure (B.multiple 2)), (e u).val = pair a.f u.val := by
  have hf := nearby (s := s) a.left
  have hg := nearby (s := s) a.right
  have he : pair a.g (diagonal s y) = diagonal s p := by
    rw [← a.pair_center]
    exact hf.self_of_nhds.2
  have hm := carries_closure (hf.mono fun _ h => h.1) (a.membership.mono fun _ h => h.mp)
  have hy : diagonal s y ∈ closure (C.multiple 2) := a.pair_center ▸ hm.self_of_nhds h
  have ht : Tendsto (pair a.g) (𝓝 (diagonal s y)) (𝓝 (diagonal s p)) :=
    he ▸ hg.self_of_nhds.1.tendsto
  have hn : ∀ᶠ z in 𝓝 (diagonal s y), z ∈ C.multiple 2 → pair a.g z ∈ B.multiple 2 := by
    filter_upwards [ht.eventually a.membership, hg] with z hu hv
    rw [hu, hv.2]
    exact id
  have hi := carries_closure (hg.mono fun _ h => h.1) hn
  exact ⟨hy, local_equiv (x := ⟨_, h⟩) (y := ⟨_, hy⟩) a.pair_center he
    ((hf.and hm).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
    ((hg.and hi).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩)⟩

local notation "Tuple" => (ℝ × (Fin 2 → V))

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem immersed {u : V → Tuple} (hs : ContDiffAt ℝ ∞ u 0) (hi : Injective (fderiv ℝ u 0))
    (h₀ : ∀ i, (u 0).2 i = c p p) :
    let v := fun z => ((u z).1, a.coord ∘ (u z).2)
    ContDiffAt ℝ ∞ v 0 ∧ Injective (fderiv ℝ v 0) := by
  have hc (i) : ContDiffAt ℝ ∞ a.coord ((u 0).2 i) := by rw [h₀]; exact a.smooth
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  have he (i) := (hasFDerivAt_apply i _).comp _ hd.snd
  have hf := hd.fst.prodMk (hasFDerivAt_pi.mpr fun i =>
    ((hc i).differentiableAt (by simp)).hasFDerivAt.comp (f := fun z => (u z).2 i)
      0 (he i))
  refine ⟨hs.fst.prodMk (contDiffAt_pi.mpr fun i =>
    (hc i).comp (f := fun z => (u z).2 i) 0 ((contDiffAt_pi.mp hs.snd) i)), ?_⟩
  change Injective (fderiv ℝ (fun x => ((u x).1,
    fun i => (a.coord ∘ fun z => (u z).2 i) x)) 0)
  rw [hf.fderiv]
  intro v w h
  apply hi
  have hx := congrArg Prod.fst h
  refine Prod.ext hx (funext fun i => ?_)
  have hj : Injective (fderiv ℝ a.coord ((u 0).2 i)) := by rw [h₀]; exact a.injective
  exact hj (congrArg (fun z : Tuple => z.2 i) h)

end Match

end

/-! ## Transport of a branch chart preserving the reduced flag -/

section

namespace Match

variable (a : Match B C s p y)

include a

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem signed (β : FlagBranchChart B s p) :
    ∃ δ : FlagBranchChart C s y, δ.reduced = β.reduced := by
  obtain ⟨hy, e, he, hr⟩ := a.closure_map β.on_diagonal
  let d := β.signed
  let E := d.chart.trans e
  have h₀ : d.chart 0 = ⟨diagonal s p, β.on_diagonal⟩ := d.centered
  have hm : 0 ∈ E.source := ⟨d.zero_mem, show d.chart 0 ∈ e.source by rw [h₀]; exact he⟩
  have ht : Tendsto d.chart (𝓝 0) (𝓝 (⟨diagonal s p, β.on_diagonal⟩ : closure (B.multiple 2))) := by
    rw [← h₀]
    exact (d.chart.continuousAt d.zero_mem).tendsto
  have hu : Tendsto (fun z => (d.chart z).val) (𝓝 0) (𝓝 (diagonal s p)) :=
    continuousAt_subtypeVal.tendsto.comp ht
  have hx : ∀ᶠ z in 𝓝 0, (E z).val = pair a.f (d.chart z).val := ht.eventually hr
  have hE : (E 0).val = diagonal s y := by rw [hx.self_of_nhds, h₀]; exact a.pair_center
  let u z := coords (fun _ => p) (d.chart z).val
  let v z := coords (fun _ => y) (E z).val
  have eq : v =ᶠ[𝓝 0] fun z => ((u z).1, a.coord ∘ (u z).2) := by
    filter_upwards [hx, hu.eventually (entries a.formula)] with z hz hi
    unfold v
    rw [hz]
    exact Prod.ext rfl (funext fun i => hi i)
  have hi := a.immersed (u := u) d.smooth d.immersion (fun i => by unfold u; rw [h₀]; rfl)
  have hs : ContDiffAt ℝ ∞ v 0 := hi.1.congr_of_eventuallyEq eq
  have hj : Injective (fderiv ℝ v 0) := by rw [eq.fderiv_eq]; exact hi.2
  let D : FlagStratumChart (closure (C.multiple 2)) ⟨diagonal s y, hy⟩ V :=
    ⟨E, hm, Subtype.ext hE, hs, hj⟩
  refine ⟨⟨hy, D, β.reduced, ?_, ?_, ?_⟩, rfl⟩
  · have hv : ∀ᶠ z in 𝓝 (diagonal s p),
        B.height z.1 (z.2 0) = C.height z.1 (a.f (z.2 0)) :=
      (show Tendsto (fun z : Actual => (z.1, z.2 0)) (𝓝 (diagonal s p)) (𝓝 (s, p)) from
        (continuous_fst.prodMk ((continuous_apply (0 : Fin 2)).comp continuous_snd)).continuousAt
        ).eventually a.height
    filter_upwards [hx, β.realizes, hu.eventually hv] with z hz hr hh
    refine ⟨(congrArg Prod.fst hz).trans hr.1, ?_⟩
    change C.height (E z).val.1 ((E z).val.2 0) = _
    rw [hz]
    exact hh.symm.trans hr.2
  · filter_upwards [hx, β.boundary, hu.eventually (entries a.left)] with z hz hb hg
    change (E z).val.2 0 = (E z).val.2 1 ↔ _
    rw [hz]
    exact Iff.trans ⟨fun h => ((hg 0).2.symm.trans (congrArg a.g h)).trans (hg 1).2,
      fun h => congrArg a.f h⟩ hb
  · have ht' : Tendsto (fun z : V => ((z.1, -z.2) : V)) (𝓝 0) (𝓝 0) :=
      (continuous_fst.prodMk continuous_snd.neg).tendsto' _ _ (by simp [Prod.mk_zero_zero])
    filter_upwards [hx, ht'.eventually hx, β.interchange] with z hz hw h
    intro i j hn
    change (E (z.1, -z.2)).val.2 i = (E z).val.2 j
    rw [hw, hz]
    exact congrArg a.f (h i j hn)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem ordinary (h : Signed B s p) : Signed C s y := by
  obtain ⟨β, hβ⟩ := h
  obtain ⟨δ, he⟩ := a.signed β
  exact ⟨δ, he.symm ▸ hβ⟩

end Match

end

end ExoticS4.Movie.BranchEnd

namespace ExoticS4.Movie.BranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "Ambient" => FlagAmbientSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {B C : FlagFamily M} {s t : ℝ} {p y : M} {r : ℝ}
local notation "Actual" => (ℝ × (Fin 2 → M))

open SpatialJets FlagFamily BranchJet FlagConfiguration

/-! ## Unchanged incidence germs at the physical ends -/

section

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem Signed.of_incidence (h : Signed B s p)
    (he : ∀ᶠ z in 𝓝 (BranchJet.diagonal s p),
      B.projection z.1 (z.2 0) = B.projection z.1 (z.2 1) ↔
      C.projection z.1 (z.2 0) = C.projection z.1 (z.2 1))
    (hh : ∀ᶠ z : ℝ × M in 𝓝 (s, p), B.height z.1 z.2 = C.height z.1 z.2) :
    Signed C s p := by
  let a : Match B C s p p := ⟨id, id, rfl, Eventually.of_forall fun _ => ⟨continuousAt_id, rfl⟩,
    Eventually.of_forall fun _ => ⟨continuousAt_id, rfl⟩, id, contDiffAt_id,
    by rw [fderiv_id]; exact injective_id, Eventually.of_forall fun _ => rfl, he, hh⟩
  exact a.ordinary h

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem Signed.congr (h : Signed B s p)
    (he : ∀ᶠ z : ℝ × M in 𝓝 (s, p), B.embed z.1 z.2 = C.embed z.1 z.2) : Signed C s p := by
  apply h.of_incidence _ (he.mono fun _ h => congrArg (fun z : Ambient => z.1.2.2) h)
  have ht (i : Fin 2) : Tendsto (fun z : Actual => (z.1, z.2 i))
      (𝓝 (BranchJet.diagonal s p)) (𝓝 (s, p)) :=
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).continuousAt
  filter_upwards [(ht 0).eventually he, (ht 1).eventually he] with z h₀ h₁
  unfold projection
  rw [h₀, h₁]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem Signed.stationary (h : Signed (B.freeze t) 0 p) (s : ℝ) : Signed (B.freeze t) s p := by
  let a : AffineTime (B.freeze t) (B.freeze t) :=
    ⟨Equiv.addLeft s, 1, one_pos, fun u v => by simp [add_assoc], fun _ => rfl, rfl⟩
  obtain ⟨β, hβ⟩ := h
  have hh : Signed (B.freeze t) (a.time 0) p :=
    ⟨a.branchChart β, (a.ordinary _).mpr hβ⟩
  rwa [show a.time 0 = s from add_zero s] at hh

theorem of_stationary (m : SmoothDiagramMovie M) (hp : p ∈ m.surface.band)
    (hb : m.surface.stationary.IsBranch 0 p) (s : ℝ) : Signed m.surface.stationary s p := by
  obtain h | ⟨_, _, β, hβ⟩ := m.generic.single p hp (.inl hb)
  · exact (h.2.1 hb).elim
  have hs : Signed (m.surface.stationary.freeze 0) 0 p := ⟨β, hβ⟩
  exact hs.stationary s

end

/-! ## Finitely many branches in a stationary compact movie -/

section

omit [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem continuous_diagonal (s : ℝ) : Continuous (BranchJet.diagonal s (M := M)) :=
  continuous_const.prodMk (continuous_pi fun _ => continuous_id)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem Signed.isolated (h : Signed B s p) :
    ∀ᶠ y in 𝓝 p, BranchJet.diagonal s y ∈ closure (B.multiple 2) → y = p := by
  obtain ⟨β, hβ⟩ := h
  obtain ⟨r⟩ := β.exists_timeInverse hβ.1
  obtain ⟨d, ht, _, hb, _⟩ := r.exists_signed
  let K := (BranchJet.diagonal s) ⁻¹' closure (B.multiple 2)
  have hv : Tendsto (BranchJet.diagonal s) (𝓝[K] p) (𝓝 (BranchJet.diagonal s p)) :=
    (continuous_diagonal s).continuousAt.continuousWithinAt
  have hm : ∀ᶠ x in 𝓝[K] p, BranchJet.diagonal s x ∈ closure (B.multiple 2) :=
    self_mem_nhdsWithin
  obtain ⟨z, hz, he⟩ := EventLimits.Chart.parametrize d hv hm
  apply (eventually_nhdsWithin_iff (s := K) (p := fun x => x = p)).mp
  filter_upwards [he, hz.eventually ht, hz.eventually hb] with x hx ht hb
  have e₁ : (z x).1 = 0 := by
    have e : d.time (z x) = s := congrArg Prod.fst hx.2
    exact add_left_cancel (ht.symm.trans (e.trans (add_zero s).symm))
  have e₂ : (z x).2 = 0 := hb.mp (by rw [hx.2]; rfl)
  have h₀ : z x = 0 := Prod.ext e₁ e₂
  rw [h₀, d.centered] at hx
  exact congrArg (fun q : Actual => q.2 0) hx.2.symm

theorem finite_branches (m : SmoothDiagramMovie M) :
    {p | p ∈ m.surface.band ∧ m.surface.stationary.IsBranch 0 p}.Finite := by
  let B := m.surface.stationary
  let K := (BranchJet.diagonal 0) ⁻¹' closure (B.multiple 2)
  have he : {p | p ∈ m.surface.band ∧ m.surface.stationary.IsBranch 0 p} =
      m.surface.band ∩ K := by
    ext p
    constructor
    · rintro ⟨hp, hb⟩
      obtain ⟨β, _⟩ := of_stationary m hp hb 0
      exact ⟨hp, β.on_diagonal⟩
    · rintro ⟨hp, hk⟩
      exact ⟨hp, B.isBranch_of_mem_closure_multiple_of_collision
        (q := BranchJet.diagonal 0 p) hk Fin.zero_ne_one rfl⟩
  rw [he]
  have hc : IsClosed K := isClosed_closure.preimage (continuous_diagonal 0)
  apply (m.surface.compact_band.inter_right hc).finite
  rw [isDiscrete_iff_nhdsNE]
  intro p hp
  rw [inf_principal_eq_bot]
  have hb := (of_stationary m hp.1 (he.symm.subset hp).2 0).isolated
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hn
  exact fun h => hn (hq h.2)

end

/-! ## Allowed frozen branch data at a parameter end -/

section

theorem model_branch (a : FrozenSheets.Model B s p C t y) (hb : B.IsBranch s p) :
    C.IsBranch t y := by
  intro hi
  have h : Injective (C.projectedTangent t y) := injective_mvfderiv_iff.mpr hi
  apply hb
  apply injective_mvfderiv_iff.mp
  intro v w hv
  obtain ⟨v, rfl⟩ := (show Surjective a.linear from a.invertible.surjective) v
  obtain ⟨w, rfl⟩ := (show Surjective a.linear from a.invertible.surjective) w
  exact congrArg a.linear (h ((a.projected_linear v).symm.trans
    (hv.trans (a.projected_linear w))))

/-- At a parameter end it suffices to check the spatial branch equations
on the interior of the compact band. Physical end branches can have
degenerate spatial minors (F l.587–601). -/
def Stable (B : FlagFamily M) (s : ℝ) : Prop :=
  ∀ p ∈ B.core, B.height s p ∈ Ioo (0 : ℝ) 1 → B.IsBranch s p →
    Signed (B.freeze s) 0 p ∧ FixedRank B s p

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem Stable.ordinary (h : Stable B s) (hp : p ∈ B.core)
    (he : C.embed t = B.embed s) (hc : C.core = B.core)
    (hi : C.height t p ∈ Ioo (0 : ℝ) 1) (hb : C.IsBranch t p) :
    Signed (C.freeze t) 0 p ∧ FixedRank C t p := by
  have hf : C.freeze t = B.freeze s := by
    simp only [freeze, he, hc]
  have hr : Stable (B.freeze s) 0 := h
  exact (show Stable (C.freeze t) 0 from hf.symm ▸ hr) p (hc.symm ▸ hp) hi hb

theorem Stable.transfer (h : Stable B s) (hp : p ∈ B.core)
    (he : C.embed t = B.embed s) (hc : C.core = B.core)
    (hi : C.height t p ∈ Ioo (0 : ℝ) 1) (hb : C.IsBranch t p) : Signed C t p := by
  obtain ⟨ho, hr⟩ := h.ordinary hp he hc hi hb
  exact ho.unfreeze hr

end

end ExoticS4.Movie.BranchEnd
