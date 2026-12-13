module

public import ExoticS4.Paper.Manifold.ProductBarSelfCut
public import ExoticS4.Paper.Manifold.ProductBarCollaredEnd
import ExoticS4.Paper.Manifold.MarkedPantsSelfCusp
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Lifting circle maps after cutting the two self cuffs of bar 45

A map constant near the self cuffs extends over the two finite punctures
of each original pair of pants. The resulting two real lifts can be matched
across the external annulus (X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Topology Filter
open scoped unitInterval Real

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

private def LiftsOn {X : Type*} [TopologicalSpace X] (f : X → Circle) (s : Set X) : Prop :=
  ∃ g : X → ℝ, ContinuousOn g s ∧ ∀ x ∈ s, Circle.exp (g x) = f x

private theorem lift_pants (M : GenusTwoMarking) (i : Fin 2) (f : C(M.carrier, Circle))
    {U : Set M.carrier} (ho : IsOpen U) (hc : range (M.cuff i.castSucc) ⊆ U)
    (hu : ∀ x ∈ U, f x = 1) : LiftsOn f (M.pantsChart i).source := by
  classical
  let P := M.pantsChart i
  let c := M.cuffCollar i.castSucc
  let K := c '' (univ ×ˢ Icc (-1 : ℝ) 1) \ U
  have ck : IsCompact K :=
    ((isCompact_univ.prod isCompact_Icc).image
      (c.isOpenEmbedding (M.cuffCollar_source i.castSucc)).continuous).diff ho
  have sk : K ⊆ P.source := by
    rintro _ ⟨⟨⟨u, t⟩, _, rfl⟩, hx⟩
    apply M.selfCollar_mem_pants
    rintro rfl
    exact hx (hc ⟨u, (M.cuffCollar_zero _ _).symm⟩)
  have open_compl := (ck.image_of_continuousOn (P.continuousOn.mono sk)).isClosed.isOpen_compl
  let F := P.target.piecewise (f ∘ P.symm) (fun _ => 1)
  have cont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ P.target
    · apply (f.continuous.continuousAt.comp (P.continuousAt_symm hz)).congr
      filter_upwards [P.open_target.mem_nhds hz] with w hw
      exact (P.target.piecewise_eqOn _ _ hw).symm
    have hzK : z ∈ (P '' K)ᶜ := by
      rintro ⟨x, hx, rfl⟩
      exact hz (P.map_source (sk hx))
    have near : ∀ᶠ w in 𝓝 z, w ∈ P.target →
        P.symm w ∈ c '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
      have h : ¬(z ≠ 0 ∧ z ≠ 1) := by
        intro h
        exact hz (show z ∈ (M.pantsChart i).target by rw [M.pants_target]; exact h)
      push Not at h
      rcases eq_or_ne z 0 with rfl | h0
      · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
        intro ht
        apply image_mono (prod_mono_right (show Ioo (-1 : ℝ) 0 ⊆ Icc (-1) 1 from
          fun x hx => ⟨hx.1.le, hx.2.le.trans zero_le_one⟩))
        unfold c
        rw [← M.pants_zero_end_eq_self_half i]
        exact ⟨w, ⟨M.pants_target i ▸ ht, by rwa [Metric.mem_ball, dist_zero_right] at hw⟩, rfl⟩
      · have h1 := h h0
        subst z
        filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
        intro ht
        apply image_mono (prod_mono_right (show Ioo (0 : ℝ) 1 ⊆ Icc (-1) 1 from
          fun x hx => ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1.le, hx.2.le⟩))
        unfold c
        rw [← M.pants_one_end_eq_self_half i]
        exact ⟨w, ⟨M.pants_target i ▸ ht, by rwa [Metric.mem_ball, dist_eq_norm] at hw⟩, rfl⟩
    apply (continuousAt_const (y := (1 : Circle))).congr
    filter_upwards [open_compl.mem_nhds hzK, near] with w hw h
    by_cases ht : w ∈ P.target
    · rw [show F w = f (P.symm w) from P.target.piecewise_eqOn _ _ ht]
      exact (hu _ (by
        by_contra hn
        exact hw ⟨P.symm w, ⟨h ht, hn⟩, P.right_inv ht⟩)).symm
    · exact (P.target.piecewise_eqOn_compl (f ∘ P.symm) (fun _ => 1) ht).symm
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨F, cont⟩ 0 (Complex.arg (F 0)) (Circle.exp_arg _)
  refine ⟨g ∘ P, g.continuous.comp_continuousOn P.continuousOn, fun x hx => ?_⟩
  refine (congrFun hg (P x)).trans ?_
  change F (P x) = f x
  unfold F
  rw [Set.piecewise_eq_of_mem _ _ _ (P.map_source hx), Function.comp_apply, P.left_inv hx]

private theorem LiftsOn.union {X : Type*} [TopologicalSpace X] {f : X → Circle} {s t : Set X}
    (hs : LiftsOn f s) (ht : LiftsOn f t) (os : IsOpen s) (ot : IsOpen t)
    (hi : IsConnected (s ∩ t)) : LiftsOn f (s ∪ t) := by
  classical
  obtain ⟨g, cg, hg⟩ := hs
  obtain ⟨h, ch, hh⟩ := ht
  obtain ⟨a, ha⟩ := hi.nonempty
  let k := fun x => h x + (g a - h a)
  have hk (x) (hx : x ∈ t) : Circle.exp (k x) = f x := by
    simp only [k, Circle.exp_add, Circle.exp_sub, hg a ha.1, hh a ha.2, hh x hx,
      div_self', mul_one]
  have ck : ContinuousOn k t := ch.add continuousOn_const
  have eq : EqOn g k (s ∩ t) := by
    apply Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hi.isPreconnected
      (cg.mono inter_subset_left) (ck.mono inter_subset_right) _ ha
    · dsimp [k]
      ring
    · exact fun x hx => (hg x hx.1).trans (hk x hx.2).symm
  let G := s.piecewise g k
  have es : EqOn G g s := s.piecewise_eqOn g k
  have et : EqOn G k t := by
    intro x hx
    by_cases hxs : x ∈ s
    · exact (es hxs).trans (eq ⟨hxs, hx⟩)
    · exact s.piecewise_eqOn_compl g k hxs
  refine ⟨G, (cg.congr es).union_of_isOpen (ck.congr et) os ot, fun x hx => ?_⟩
  exact hx.elim (fun h => (congrArg Circle.exp (es h)).trans (hg x h))
    (fun h => (congrArg Circle.exp (et h)).trans (hk x h))

private theorem lift_external (f : C(RoundedBoundary, Circle))
    (hp : LiftsOn f (roundedPantsChart true).source) : LiftsOn f externalCuffCollar.target := by
  let c := externalCuffCollar.toOpenPartialHomeomorph
  have cc := (c.isOpenEmbedding externalCuffCollar_source).continuous
  have top (p : Circle × ℝ) : c (p.1, 1) ∈ (roundedPantsChart true).source :=
    mem_externalCuffCollar_pants true p.1 1 (by
      simpa [sheetSign] using div_pos (Real.arctan_pos.mpr zero_lt_one) Real.pi_div_two_pos)
  obtain ⟨g, cg, hg⟩ := hp
  let H : C(I × (Circle × ℝ), Circle) :=
    ⟨fun p => f (c (p.2.1, 1 + p.1.val * (p.2.2 - 1))), by fun_prop⟩
  let G : C(Circle × ℝ, ℝ) := ⟨fun p => g (c (p.1, 1)),
    cg.comp_continuous (cc.comp (continuous_fst.prodMk continuous_const)) top⟩
  have h0 (p) : H (0, p) = Circle.exp (G p) := by
    change f (c (p.1, 1 + (0 : ℝ) * (p.2 - 1))) = Circle.exp (g _)
    simp only [zero_mul, add_zero, hg _ (top p)]
  let L := Circle.isCoveringMap_exp.liftHomotopy H G h0
  refine ⟨fun x => L (1, c.symm x), L.continuous.comp_continuousOn
    (continuousOn_const.prodMk c.continuousOn_symm), fun x hx => ?_⟩
  refine (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H G h0) (1, c.symm x)).trans ?_
  change f (c ((c.symm x).1, 1 + (1 : ℝ) * ((c.symm x).2 - 1))) = f x
  rw [one_mul, show 1 + ((c.symm x).2 - 1) = (c.symm x).2 by ring]
  exact congrArg f (c.right_inv hx)

private theorem external_overlap (b : Bool) :
    IsConnected (externalCuffCollar.target ∩ (roundedPantsChart b).source) := by
  let J := {s : ℝ | 0 < sheetSign b * (Real.arctan s / (Real.pi / 2))}
  have hj : IsConnected J := by
    cases b
    · have heq : J = Iio 0 := by
        ext s
        change 0 < (-1 : ℝ) * (Real.arctan s / (Real.pi / 2)) ↔ s < 0
        rw [neg_one_mul, ← neg_div, ← Real.arctan_neg, div_pos_iff_of_pos_right Real.pi_div_two_pos,
          Real.arctan_pos, neg_pos]
      rw [heq]
      exact isConnected_Iio
    · have heq : J = Ioi 0 := by
        ext s
        change 0 < (1 : ℝ) * (Real.arctan s / (Real.pi / 2)) ↔ 0 < s
        rw [one_mul, div_pos_iff_of_pos_right Real.pi_div_two_pos, Real.arctan_pos]
      rw [heq]
      exact isConnected_Ioi
  have heq : externalCuffCollar.target ∩ (roundedPantsChart b).source =
      externalCuffCollar '' (univ ×ˢ J) := by
    ext x
    constructor
    · rintro ⟨hx, hp⟩
      obtain ⟨⟨u, s⟩, _, rfl⟩ :=
        externalCuffCollar.toOpenPartialHomeomorph.image_source_eq_target.symm ▸ hx
      have hh := ((roundedPantsChart_mem_source b _).mp hp).1
      change 0 < sheetSign b * (externalCuffCollar (u, s)).val.val.2 at hh
      rw [externalCuffCollar_height] at hh
      exact ⟨(u, s), ⟨trivial, hh⟩, rfl⟩
    · rintro ⟨⟨u, s⟩, ⟨_, hs⟩, rfl⟩
      exact ⟨externalCuffCollar.map_source (by simp), mem_externalCuffCollar_pants b u s hs⟩
  rw [heq]
  have cc := externalCuffCollar.toOpenPartialHomeomorph.isOpenEmbedding externalCuffCollar_source
  exact (isConnected_univ.prod hj).image _ cc.continuous.continuousOn

/-- Given a circle map equal to one on open neighborhoods of both self cuffs,
construct its logarithm on their complement in the rounded boundary
(X l.1619–1624). -/
theorem selfCut_lift (f : C(RoundedBoundary, Circle))
    (h : ∀ b, ∃ U : Set RoundedBoundary, IsOpen U ∧ range (selfCuff b) ⊆ U ∧
      ∀ x ∈ U, f x = 1) :
    let W := (range (selfCuff true) ∪ range (selfCuff false))ᶜ
    ∃ g : RoundedBoundary → ℝ, ContinuousOn g W ∧ ∀ x ∈ W, Circle.exp (g x) = f x := by
  have pants (i : Fin 2) :
      LiftsOn f (roundedPantsChart (decide (i = 0))).source := by
    rw [← roundedGenusTwoMarking_coordinates.1]
    obtain ⟨U, ho, hc, hu⟩ := h (decide (i = 0))
    apply lift_pants roundedGenusTwoMarking i f ho _ hu
    fin_cases i <;> exact hc
  have ht : LiftsOn f (roundedPantsChart true).source := pants 0
  have hf : LiftsOn f (roundedPantsChart false).source := pants 1
  have hs := (lift_external f ht).union ht externalCuffCollar.open_target
    (roundedPantsChart true).open_source (external_overlap true)
  have dis : Disjoint (roundedPantsChart true).source (roundedPantsChart false).source :=
    disjoint_left.mpr fun x hx hy => disjoint_left.mp signedSheets_disjoint
      ((roundedPantsChart_mem_source _ _).mp hx).1 ((roundedPantsChart_mem_source _ _).mp hy).1
  rw [selfCut_eq]
  apply hs.union hf (externalCuffCollar.open_target.union (roundedPantsChart true).open_source)
    (roundedPantsChart false).open_source
  rw [union_inter_distrib_right, dis.inter_eq, union_empty]
  exact external_overlap false

end ExoticS4.KnotBar.ProductBar.ThetaBand
