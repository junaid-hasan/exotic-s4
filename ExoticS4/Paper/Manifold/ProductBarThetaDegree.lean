module

public import ExoticS4.Paper.Manifold.ProductBarThetaCollars
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Geometry.Manifold.Orientation.Euclidean
import TauCeti.Geometry.Manifold.Orientation.Prod
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Topology.Circle.FreeLoop

/-! # Winding numbers on the rounded band sum of bar 45

The first torus coordinate and the inverse second coordinate both have
degree one on the outer cuff. Each is constant on one self cuff. We use
the degree of a map of surfaces to detect which sides of the cut meet the
other self cuff (X l.1619–1624).
-/

public noncomputable section

open Set Topology
open scoped Manifold Real ContDiff unitInterval

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

private theorem conjugate_degree {x y : Circle} (p : Path x y) (q : Path y y) :
    Circle.degree ((p.trans q).trans p.symm) = Circle.degree q := by
  rw [Circle.degree_eq_of_homotopic (Path.Homotopic.trans_assoc _ _ _)]
  simpa only [Path.symm_symm] using Circle.degree_symm_trans_trans q p.symm

private theorem map_degree (f : C(RoundedBoundary, Circle)) (d : C(Circle, RoundedBoundary)) :
    Circle.degree ((Circle.expLoop.map d.continuous).map f.continuous) =
      (f.comp d).circleDegree := by
  symm
  apply ContinuousMap.circleDegree_eq_degree
  intro t
  change f (d (Circle.expLoop t)) = f (d (TauCeti.unitToCircle t))
  rw [Circle.expLoop_apply, TauCeti.unitToCircle_apply]

private theorem outer_degree (f : C(RoundedBoundary, Circle)) :
    (f.comp smoothThetaCuff).circleDegree =
      (f.comp (selfCuff true)).circleDegree - (f.comp (selfCuff false)).circleDegree := by
  obtain ⟨a, ha⟩ := homotopic_outerCuff_class
    (d := smoothThetaCuff) exists_marked_smooth_outerCuff.choose_spec.1.some
  rw [PathGroup.conjPath_pathClass, ← pathClass_symm, ← pathClass_trans] at ha
  have he := Circle.degree_eq_of_homotopic ((pathClass_eq_iff.mp ha).map f)
  simp only [basedSelf, ite_true, Bool.false_eq_true, ite_false, Path.map_trans, ← Path.map_symm,
    conjugate_degree, Circle.degree_trans, Circle.degree_symm, map_degree] at he
  exact he.trans (sub_eq_add_neg _ _).symm

private theorem homotopic_id (f : C(Circle, Circle)) (hf : f.circleDegree = 1) :
    f.Homotopic (ContinuousMap.id Circle) := by
  obtain ⟨H⟩ := Circle.freeLoopHomotopyEquiv.left_inv
  let p := PathConnectedSpace.somePath (f 1) (1 : Circle)
  let q : Path f (ContinuousMap.id Circle) := (H.evalAt f).symm.trans {
    toFun t := Circle.freeLoopHomotopyEquiv.symm (1, p t)
    continuous_toFun := by fun_prop
    source' := by
      change _ = Circle.freeLoopHomotopyEquiv.symm (Circle.freeLoopHomotopyEquiv f)
      rw [Circle.freeLoopHomotopyEquiv_apply, hf, p.source]
    target' := by
      ext u
      simp
  }
  exact ⟨{
    toFun x := q x.1 x.2
    continuous_toFun := by fun_prop
    map_zero_left z := by simp
    map_one_left z := by simp
  }⟩

/-- For each self cuff, a circle map constant on the opposite self cuff
and homotopic to the identity on the outer cuff (X l.1621–1624). -/
private theorem exists_outer_coordinate (b : Bool) :
    ∃ f : C(RoundedBoundary, Circle), (∀ u, f (selfCuff (!b) u) = 1) ∧
      (f.comp smoothThetaCuff).Homotopic (ContinuousMap.id Circle) := by
  cases b
  · let f : C(RoundedBoundary, Circle) := ⟨fun x => x.val.val.1.2⁻¹, by fun_prop⟩
    have ht (u) : f (selfCuff true u) = 1 := by
      change (selfCuff true u).val.val.1.2⁻¹ = 1
      rw [selfCuff_horizontal_torus, inv_one]
    refine ⟨f, ht, homotopic_id _ ?_⟩
    have et : f.comp (selfCuff true) = ContinuousMap.const _ 1 := ContinuousMap.ext ht
    have ef : (f.comp (selfCuff false)).circleDegree = -1 := by
      rw [← map_degree, Circle.degree_congr _ Circle.expLoop.inv, Circle.degree_inv,
        Circle.degree_expLoop]
      intro t
      change (selfCuff false (Circle.expLoop t)).val.val.1.2⁻¹ = (Circle.expLoop t)⁻¹
      rw [selfCuff_vertical_torus]
    rw [outer_degree, ef, et, ContinuousMap.circleDegree_const]
    norm_num
  · let f : C(RoundedBoundary, Circle) := ⟨fun x => x.val.val.1.1, by fun_prop⟩
    have hf (u) : f (selfCuff false u) = 1 := by
      change (selfCuff false u).val.val.1.1 = _
      rw [selfCuff_vertical_torus]
    refine ⟨f, hf, homotopic_id _ ?_⟩
    have ef : f.comp (selfCuff false) = ContinuousMap.const _ 1 := ContinuousMap.ext hf
    have et : f.comp (selfCuff true) = ContinuousMap.id Circle := by
      apply ContinuousMap.ext
      intro u
      change (selfCuff true u).val.val.1.1 = u
      rw [selfCuff_horizontal_torus]
    rw [outer_degree, et, ef, ContinuousMap.circleDegree_id, ContinuousMap.circleDegree_const,
      sub_zero]

open TauCeti in
private theorem no_single_fiber (F : C(RoundedBoundary, Circle × ℝ)) (x : RoundedBoundary)
    (hf : F ⁻¹' {F x} = {x}) (hl : IsLocalHomeomorphOn F {x}) : False := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  let : IsManifold (𝓡 2) 1 RoundedBoundary := TauCeti.isManifold_boundary roundedCore
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1) × ℝ) (Circle × ℝ) := prodChartedSpace _ _ _ _
  let o := roundedBoundaryOrientation.toHomologicalOrientation (n := 1) (by simp)
  let cyl : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ)) (Circle × ℝ) (Fin 2) :=
    Complex.orientation.sphereOrientation.prod TauCeti.Manifold.Orientation.real
  let o' := cyl.toHomologicalOrientation (n := 1)
      (by simp [Module.finrank_prod])
  have hd := o.degree_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o' (by simp)
    (by simp [Module.finrank_prod]) F.continuous.isProperMap hf hl (mem_singleton x)
  have hs := o.surjective_of_degree_ne_zero o' (by simp) (by simp [Module.finrank_prod])
    F.continuous.isProperMap (by rcases hd with h | h <;> rw [h] <;> norm_num)
  exact (isCompact_range F.continuous).ne_univ hs.range_eq

private theorem normalize_coordinate (b : Bool) :
    ∃ f : C(RoundedBoundary, Circle), (∀ u, f (selfCuff b u) = 1) ∧
      ∀ u t, |t| < 1 → f (outerCollar (u, t)) = u := by
  classical
  obtain ⟨f, hb, ⟨H⟩⟩ := exists_outer_coordinate (!b)
  rw [Bool.not_not] at hb
  let c := outerCollar.toOpenPartialHomeomorph
  have full (q) : q ∈ c.source := outerCollar_spec.2.1 ▸ mem_univ _
  have cc := (c.isOpenEmbedding outerCollar_spec.2.1).continuous
  let start : C(Circle × ℝ, Circle) := ⟨fun p => f (c p), f.continuous.comp cc⟩
  let mid : C(Circle × ℝ, Circle) := ⟨fun p => f (smoothThetaCuff p.1), by fun_prop⟩
  let last : C(Circle × ℝ, Circle) := ⟨Prod.fst, continuous_fst⟩
  let A : start.Homotopy mid := {
    toFun p := f (c (p.2.1, (1 - p.1.val) * p.2.2))
    continuous_toFun := by fun_prop
    map_zero_left p := by
      change f (c (p.1, (1 - (0 : ℝ)) * p.2)) = f (c p)
      simp
    map_one_left p := by
      change f (c (p.1, (1 - (1 : ℝ)) * p.2)) = f (smoothThetaCuff p.1)
      rw [sub_self, zero_mul, show c (p.1, 0) = _ from outerCollar_spec.2.2.1 p.1]
  }
  let B : mid.Homotopy last := {
    toFun p := H (p.1, p.2.1)
    continuous_toFun := by fun_prop
    map_zero_left p := H.apply_zero _
    map_one_left p := H.apply_one _
  }
  let ρ (t : ℝ) : I := projIcc 0 1 zero_le_one (2 - |t|)
  have cρ : Continuous ρ := by unfold ρ; fun_prop
  let k (p : Circle × ℝ) := (A.trans B) (ρ p.2, p)
  have ck : Continuous k := by unfold k; fun_prop
  let F := c.target.piecewise (k ∘ c.symm) f
  have eq (q) : F (c q) = k q := by
    rw [show F (c q) = _ from c.target.piecewise_eqOn _ _ (c.map_source (full q)),
      Function.comp_apply, c.left_inv (full q)]
  let K := c '' (univ ×ˢ Icc (-2 : ℝ) 2)
  have compact : IsCompact K := (isCompact_univ.prod isCompact_Icc).image cc
  have outside : EqOn F f Kᶜ := by
    intro x hx
    by_cases ht : x ∈ c.target
    · obtain ⟨q, _, rfl⟩ := c.image_source_eq_target.symm ▸ ht
      have hq : 2 ≤ |q.2| := le_of_not_gt fun h => hx ⟨q, ⟨trivial, abs_le.mp h.le⟩, rfl⟩
      have hρ : ρ q.2 = 0 := projIcc_of_le_left _ (sub_nonpos.mpr hq)
      rw [eq]
      unfold k
      rw [hρ, (A.trans B).apply_zero]
      rfl
    · exact c.target.piecewise_eqOn_compl (k ∘ c.symm) f ht
  have cF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ c.target
    · apply (ck.continuousAt.comp (c.continuousAt_symm hx)).congr
      filter_upwards [c.open_target.mem_nhds hx] with y hy
      exact (c.target.piecewise_eqOn (k ∘ c.symm) f hy).symm
    · have hn : x ∈ Kᶜ := by
        rintro ⟨q, _, rfl⟩
        exact hx (c.map_source (full q))
      apply f.continuous.continuousAt.congr
      filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hn] with y hy
      exact (outside hy).symm
  refine ⟨⟨F, cF⟩, fun u => ?_, fun u t ht => ?_⟩
  · have hn : selfCuff b u ∉ c.target := by
      have h := (thinSelfCollar b _ (outerCollar_spec.1 b)).map_source
        (thinSelfCollar_source _ _ ▸ mem_univ (u, 0))
      rw [thinSelfCollar_zero] at h
      exact disjoint_left.mp (outerCollar_spec.2.2.2 b).symm
        (thinSelfCollar_target_subset b (outerCollar_spec.1 b) h)
    exact (c.target.piecewise_eqOn_compl (k ∘ c.symm) f hn).trans (hb u)
  · have hρ : ρ t = 1 := projIcc_of_right_le _ (by linarith : 1 ≤ 2 - |t|)
    change F (c (u, t)) = u
    rw [eq]
    change (A.trans B) (ρ t, (u, t)) = u
    rw [hρ, (A.trans B).apply_one]
    rfl

/-- The outer normal coordinate cannot extend to the whole surface with
zeros only on the band sum and one self cuff. With such an extension, the
winding-one map would give a map to the open cylinder with just one point
over a regular level, hence degree ±1 (X l.1619–1624). -/
theorem outerCollar_no_extension (b : Bool) (g : C(RoundedBoundary, ℝ))
    (hg : ∀ u t, |t| < 1 → g (outerCollar (u, t)) = t)
    (hz : ∀ x, g x = 0 → x ∈ range smoothThetaCuff ∪ range (selfCuff b)) : False := by
  obtain ⟨f, hf, he⟩ := normalize_coordinate b
  let F : C(RoundedBoundary, Circle × ℝ) := ⟨fun x => (f x, g x), f.continuous.prodMk g.continuous⟩
  let c := outerCollar.toOpenPartialHomeomorph
  have full (p) : p ∈ c.source := outerCollar_spec.2.1 ▸ mem_univ _
  let x := c (-1, 0)
  have value (u : Circle) (t : ℝ) (ht : |t| < 1) : F (c (u, t)) = (u, t) :=
    Prod.ext (he u t ht) (hg u t ht)
  have fx : F x = (-1, 0) := value _ _ (by simp)
  apply no_single_fiber F x
  · ext y
    rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, fx]
    refine ⟨fun hy => ?_, fun h => h.symm ▸ fx⟩
    rcases hz y (congrArg Prod.snd hy) with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [← outerCollar_spec.2.2.1 u] at hy ⊢
      change F (c (u, 0)) = _ at hy
      rw [value u 0 (by simp)] at hy
      exact congrArg c hy
    · have hm : f (selfCuff b u) = -1 := congrArg Prod.fst hy
      exact (Circle.neg_ne_self (1 : Circle) (hm.symm.trans (hf u))).elim
  · have ht : x ∈ c.target := c.map_source (full _)
    have localInv : IsLocalHomeomorphOn c.symm {x} := by
      rintro _ rfl
      exact ⟨c.symm, ht, rfl⟩
    apply localInv.congr_of_eventuallyEq
    rintro _ rfl
    have near : ∀ᶠ y in 𝓝 x, |(c.symm y).2| < 1 := by
      apply ((c.continuousAt_symm ht).snd.abs).eventually (gt_mem_nhds _)
      change |(c.symm (c (-1, 0))).2| < 1
      rw [c.left_inv (full _)]
      simp
    filter_upwards [near, c.open_target.mem_nhds ht] with y hy h
    exact ((congrArg F (c.right_inv h)).symm.trans (value _ _ hy)).symm

end ExoticS4.KnotBar.ProductBar.ThetaBand
