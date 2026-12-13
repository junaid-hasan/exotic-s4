module

public import ExoticS4.Paper.Manifold.ProductBarThetaComponents
import ExoticS4.Paper.Manifold.ProductBarSelfCutLift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # The two components of the theta cut on bar 45

Map the outer annulus once around the circle in the normal direction. On the
complement of the two self cuffs the map has a real lift. On deleting the
middle circle of the annulus it also has a lift zero at both outer levels.
The two lifts differ by distinct multiples of a full turn on the two sides
(X l.1619–1624).
-/

public noncomputable section

open Set Topology Filter
open scoped Real

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

private def turn (t : ℝ) : ℝ := π * (1 + max (-1) (min 1 t))

private theorem continuous_turn : Continuous turn := by unfold turn; fun_prop

private theorem turn_left {t : ℝ} (ht : t ≤ -1) : turn t = 0 := by
  rw [turn, max_eq_left ((min_le_right _ _).trans ht)]
  ring

private theorem turn_right {t : ℝ} (ht : 1 ≤ t) : turn t = 2 * π := by
  rw [turn, min_eq_left ht, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
  ring

private def cutTurn (t : ℝ) : ℝ := if t < 0 then turn t else turn t - 2 * π

private theorem cutTurn_continuousAt {t : ℝ} (ht : t ≠ 0) : ContinuousAt cutTurn t := by
  rcases lt_or_gt_of_ne ht with h | h
  · apply continuous_turn.continuousAt.congr
    filter_upwards [gt_mem_nhds h] with s hs
    exact (ite_eq_left hs).symm
  · apply (continuous_turn.continuousAt.sub (continuousAt_const (y := 2 * π))).congr
    filter_upwards [lt_mem_nhds h] with s hs
    exact (ite_eq_right hs.not_gt).symm

private theorem cutTurn_exp (t : ℝ) : Circle.exp (cutTurn t) = Circle.exp (turn t) := by
  unfold cutTurn
  split
  · rfl
  · rw [Circle.exp_sub, Circle.exp_two_pi, div_one]

private theorem cutTurn_eq_zero {t : ℝ} (ht : t ∉ Ioo (-1 : ℝ) 1) : cutTurn t = 0 := by
  by_cases h : t < 0
  · rw [cutTurn, ite_eq_left h]
    exact turn_left (le_of_not_gt fun hn => ht ⟨hn, h.trans zero_lt_one⟩)
  · rw [cutTurn, ite_eq_right h, turn_right, sub_self]
    exact le_of_not_gt fun hn => ht ⟨by linarith, hn⟩

section Collar

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  (c : OpenPartialHomeomorph (Circle × ℝ) X)

open Classical in
private def extendHeight {Y : Type*} (f : ℝ → Y) (b : Y) : X → Y :=
  c.target.piecewise (fun x => f (c.symm x).2) (fun _ => b)

omit [T2Space X] in
private theorem extendHeight_apply (hc : c.source = univ) {Y : Type*} (f : ℝ → Y)
    (b : Y) (u : Circle) (t : ℝ) : extendHeight c f b (c (u, t)) = f t := by
  classical
  have hm : (u, t) ∈ c.source := hc ▸ mem_univ _
  rw [extendHeight, piecewise_eq_of_mem _ _ _ (c.map_source hm), c.left_inv hm]

private theorem extendHeight_continuousAt (hc : c.source = univ) {Y : Type*}
    [TopologicalSpace Y] (f : ℝ → Y) (b : Y) (hb : ∀ t ∉ Ioo (-1 : ℝ) 1, f t = b)
    (x : X) (hx : x ∈ c.target → ContinuousAt f (c.symm x).2) :
    ContinuousAt (extendHeight c f b) x := by
  classical
  by_cases ht : x ∈ c.target
  · apply ((hx ht).comp (f := fun y => (c.symm y).2) (c.continuousAt_symm ht).snd).congr
    filter_upwards [c.open_target.mem_nhds ht] with y hy
    rw [extendHeight, piecewise_eq_of_mem _ _ _ hy]
    rfl
  let K := c '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have ck : IsCompact K :=
    (isCompact_univ.prod isCompact_Icc).image (c.isOpenEmbedding hc).continuous
  have hK : x ∈ Kᶜ := by
    rintro ⟨p, _, rfl⟩
    exact ht (c.map_source (hc ▸ mem_univ _))
  apply (continuousAt_const (y := b)).congr
  filter_upwards [ck.isClosed.isOpen_compl.mem_nhds hK] with y hy
  by_cases h : y ∈ c.target
  · rw [extendHeight, piecewise_eq_of_mem _ _ _ h]
    exact (hb _ (fun hm => hy ⟨c.symm y, ⟨trivial, Ioo_subset_Icc_self hm⟩, c.right_inv h⟩)).symm
  · rw [extendHeight, piecewise_eq_of_notMem _ _ _ h]

omit [T2Space X] in
private theorem lifts_diff {g h : X → ℝ} {S : Set X} (hs : IsPreconnected S)
    (cg : ContinuousOn g S) (ch : ContinuousOn h S)
    (he : ∀ x ∈ S, Circle.exp (g x) = Circle.exp (h x)) {a b} (ha : a ∈ S) (hb : b ∈ S) :
    g a - h a = g b - h b := by
  apply Circle.isCoveringMap_exp.constOn_of_comp hs (cg.sub ch) _ ha hb
  intro x hx y hy
  change Circle.exp (g x - h x) = Circle.exp (g y - h y)
  simp only [Circle.exp_sub, he x hx, he y hy, div_self']

private theorem collar_separates (hc : c.source = univ) {W Y : Set X} (hw : c.target ⊆ W)
    (hy : Y ⊆ W) (avoid : ∀ u : Circle, c (u, 0) ∉ Y)
    (lift : ∀ f : C(X, Circle), (∀ x ∉ c.target, f x = 1) →
      ∃ g : X → ℝ, ContinuousOn g W ∧ ∀ x ∈ W, Circle.exp (g x) = f x) :
    Disjoint (connectedComponentIn Y (c (1, 1))) (connectedComponentIn Y (c (1, -1))) := by
  classical
  let f : C(X, Circle) := ⟨extendHeight c (Circle.exp ∘ turn) 1, by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply extendHeight_continuousAt c hc
    · intro t ht
      rw [Function.comp_apply, ← cutTurn_exp, cutTurn_eq_zero ht, Circle.exp_zero]
    · exact fun _ => (Circle.isCoveringMap_exp.continuous.comp continuous_turn).continuousAt⟩
  obtain ⟨g, cg, hg⟩ := lift f (fun x hx => by
    change extendHeight _ _ _ _ = _
    rw [extendHeight, piecewise_eq_of_notMem _ _ _ hx])
  let h := extendHeight c cutTurn 0
  have ch : ContinuousOn h Y := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply extendHeight_continuousAt c hc _ _ (fun _ ht => cutTurn_eq_zero ht)
    intro ht
    apply cutTurn_continuousAt
    intro he
    apply avoid (c.symm x).1
    rwa [← he, Prod.mk.eta, c.right_inv ht]
  have eh (x : X) : Circle.exp (h x) = f x := by
    change Circle.exp (extendHeight _ _ _ _) = extendHeight _ _ _ _
    by_cases hx : x ∈ c.target
    · rw [extendHeight, extendHeight, piecewise_eq_of_mem _ _ _ hx,
        piecewise_eq_of_mem _ _ _ hx, Function.comp_apply, cutTurn_exp]
    · rw [extendHeight, extendHeight, piecewise_eq_of_notMem _ _ _ hx,
        piecewise_eq_of_notMem _ _ _ hx, Circle.exp_zero]
  have src (t : ℝ) : c (1, t) ∈ W := hw (c.map_source (hc ▸ mem_univ _))
  have across : g (c (1, 1)) - turn 1 = g (c (1, -1)) - turn (-1) := by
    apply lifts_diff (g := fun t => g (c (1, t))) isPreconnected_univ _
      continuous_turn.continuousOn _ (mem_univ _) (mem_univ _)
    · exact (cg.comp_continuous ((c.isOpenEmbedding hc).continuous.comp
        (continuous_const.prodMk continuous_id)) src).continuousOn
    · intro t _
      rw [hg _ (src t)]
      exact extendHeight_apply c hc (Circle.exp ∘ turn) 1 1 t
  apply disjoint_left.mpr
  intro x hx hyx
  let A := connectedComponentIn Y (c (1, 1))
  have sub : A ⊆ Y := connectedComponentIn_subset _ _
  have hp : c (1, 1) ∈ A := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨x, hx⟩)
  have hm : c (1, -1) ∈ A := by
    unfold A
    rw [connectedComponentIn_eq hx, ← connectedComponentIn_eq hyx]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨x, hyx⟩)
  have along := lifts_diff isPreconnected_connectedComponentIn (cg.mono (sub.trans hy))
    (ch.mono sub) (fun y h => (hg y (hy (sub h))).trans (eh y).symm) hp hm
  unfold h at along
  rw [extendHeight_apply c hc, extendHeight_apply c hc,
    cutTurn_eq_zero (by simp : (1 : ℝ) ∉ Ioo (-1 : ℝ) 1),
    cutTurn_eq_zero (by simp : (-1 : ℝ) ∉ Ioo (-1 : ℝ) 1)] at along
  rw [turn_right le_rfl, turn_left le_rfl] at across
  linarith [Real.pi_pos]

end Collar

private theorem outerCollar_avoids_self (b : Bool) :
    ∃ U : Set RoundedBoundary, IsOpen U ∧ range (selfCuff b) ⊆ U ∧
      Disjoint outerCollar.target U := by
  let c := thinSelfCollar b (thetaWidth b) (outerCollar_spec.1 b)
  refine ⟨c.target, c.open_target, ?_, (outerCollar_spec.2.2.2 b).mono_right
    (thinSelfCollar_target_subset b (outerCollar_spec.1 b))⟩
  rintro _ ⟨u, rfl⟩
  rw [← thinSelfCollar_zero b (outerCollar_spec.1 b)]
  exact c.map_source (thinSelfCollar_source _ _ ▸ mem_univ _)

private theorem outerCollar_subset :
    outerCollar.target ⊆ (range (selfCuff true) ∪ range (selfCuff false))ᶜ := by
  have dis (b) : Disjoint outerCollar.target (range (selfCuff b)) := by
    obtain ⟨_, _, hs, hd⟩ := outerCollar_avoids_self b
    exact hd.mono_right hs
  exact fun _ hx h => h.elim (disjoint_left.mp (dis true) hx) (disjoint_left.mp (dis false) hx)

/-- The complement of the three smooth theta circles on the rounded
product boundary (X l.1619–1624). -/
@[expose] def thetaCut : Set RoundedBoundary := (⋃ e, range (thetaCuff e))ᶜ

private theorem thetaCut_eq :
    thetaCut = (range (selfCuff true) ∪ range (selfCuff false) ∪ range smoothThetaCuff)ᶜ := by
  unfold thetaCut
  congr 1
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨e, he⟩
    fin_cases e
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr he)
    · exact Or.inr he
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- The components containing the positive and negative outer levels,
respectively (X l.1619–1624). -/
@[expose] def thetaComponent (i : Fin 2) : Set RoundedBoundary :=
  connectedComponentIn thetaCut (outerCollar (1, if i = 0 then 1 else -1))

/-- Both of the indicated components occur (X l.1619–1624). -/
theorem thetaComponent_connected (i : Fin 2) : IsConnected (thetaComponent i) := by
  refine ⟨connectedComponentIn_nonempty_iff.mpr ?_, isPreconnected_connectedComponentIn⟩
  rw [thetaCut_eq]
  have src (q) : q ∈ outerCollar.source := outerCollar_spec.2.1 ▸ mem_univ _
  rintro (h | ⟨z, hz⟩)
  · exact outerCollar_subset (outerCollar.map_source (src _)) h
  · have he := outerCollar.toOpenPartialHomeomorph.injOn (src (z, 0)) (src _)
      ((outerCollar_spec.2.2.1 z).trans hz)
    have hv := congrArg Prod.snd he
    split at hv <;> norm_num at hv

/-- The components exhaust the complement of the three circles (X l.1619–1624). -/
theorem thetaComponent_cover : thetaComponent 0 ∪ thetaComponent 1 = thetaCut := by
  unfold thetaComponent
  rw [thetaCut_eq]
  exact (thetaCut_component_cover outerCollar outerCollar_spec.2.1
    outerCollar_spec.2.2.1 outerCollar_subset).symm

/-- The two sides of the smooth band sum lie in different components after
cutting the two self cuffs. Thus the cut has exactly two components
(X l.1619–1624). -/
theorem thetaComponent_disjoint : Disjoint (thetaComponent 0) (thetaComponent 1) := by
  apply collar_separates outerCollar.toOpenPartialHomeomorph outerCollar_spec.2.1
    outerCollar_subset
  · rw [thetaCut_eq]
    exact fun _ h hs => h (Or.inl hs)
  · intro u
    rw [thetaCut_eq]
    exact fun h => h (Or.inr ⟨u, (outerCollar_spec.2.2.1 u).symm⟩)
  · intro f hf
    apply selfCut_lift f
    intro b
    obtain ⟨U, ho, hs, hd⟩ := outerCollar_avoids_self b
    exact ⟨U, ho, hs, fun x hx => hf x (disjoint_left.mp hd.symm hx)⟩

end ExoticS4.KnotBar.ProductBar.ThetaBand
