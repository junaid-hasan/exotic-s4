module

public import ExoticS4.Paper.Manifold.ProductBarSelfCut
public import ExoticS4.Paper.Manifold.ProductBarThetaCollars

/-! # Components met by the two sides of the rounded outer cuff (X l.1619–1624) -/

public section

open Set Topology
namespace ExoticS4.KnotBar.ProductBar.ThetaBand

private theorem component_cover {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {W Y U : Set X} {a b : X} (hW : IsPreconnected W) (hY : IsOpen Y) (hU : IsOpen U)
    (hcover : W = Y ∪ U) (ha : a ∈ Y)
    (hlocal : U ∩ Y ⊆ connectedComponentIn Y a ∪ connectedComponentIn Y b) :
    Y = connectedComponentIn Y a ∪ connectedComponentIn Y b := by
  let A := connectedComponentIn Y a ∪ connectedComponentIn Y b
  have hA : IsOpen A := hY.connectedComponentIn.union hY.connectedComponentIn
  have hop : IsOpen (Y \ A) := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    refine ⟨connectedComponentIn Y x, ?_, hY.connectedComponentIn, mem_connectedComponentIn hx.1⟩
    intro y hy
    refine ⟨connectedComponentIn_subset Y x hy, ?_⟩
    have back {z : X} (hz : y ∈ connectedComponentIn Y z) : x ∈ connectedComponentIn Y z := by
      rw [connectedComponentIn_eq hz, ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hx.1
    exact fun h => hx.2 (h.elim (Or.inl ∘ back) (Or.inr ∘ back))
  have disj : Disjoint (A ∪ U) (Y \ A) := by
    apply disjoint_left.mpr
    exact fun x hx hy => hy.2 (hx.elim id (fun hu => hlocal ⟨hu,hy.1⟩))
  have sub : W ⊆ A ∪ U := by
    apply hW.subset_left_of_subset_union (hA.union hU) hop disj
    · rw [hcover]
      intro x hx
      by_cases h : x ∈ A
      · exact Or.inl (Or.inl h)
      · exact hx.elim (fun hy => Or.inr ⟨hy,h⟩) (fun hu => Or.inl (Or.inr hu))
    · exact ⟨a, hcover ▸ Or.inl ha, Or.inl (Or.inl (mem_connectedComponentIn ha))⟩
  exact Subset.antisymm (fun x hx => (sub (hcover ▸ Or.inl hx)).elim id (fun hu => hlocal ⟨hu,hx⟩))
    (union_subset (connectedComponentIn_subset Y a) (connectedComponentIn_subset Y b))

/-- Given a full annulus about the third circle disjoint from both self cuffs,
every component of the three-circle cut contains a signed outer level. Thus
there are at most two components, with explicit representatives (X l.1619–1624). -/
theorem thetaCut_component_cover {d : C(Circle, RoundedBoundary)}
    (c : Collar) (hc : c.source = univ) (h0 : ∀ z : Circle, c (z,0) = d z)
    (hself : c.target ⊆ (range (selfCuff true) ∪ range (selfCuff false))ᶜ) :
    let Y := (range (selfCuff true) ∪ range (selfCuff false) ∪ range d)ᶜ
    Y = connectedComponentIn Y (c (1, 1)) ∪ connectedComponentIn Y (c (1, -1)) := by
  intro Y
  let W := (range (selfCuff true) ∪ range (selfCuff false))ᶜ
  have inj := c.toOpenPartialHomeomorph.injOn
  have source (q : Circle × ℝ) : q ∈ c.source := hc ▸ mem_univ _
  have mem (q : Circle × ℝ) (hq : q.2 ≠ 0) : c q ∈ Y := by
    have ht := hself (c.map_source (source q))
    rintro (hs | ⟨z, hz⟩)
    · exact ht hs
    · exact hq (congrArg Prod.snd (inj (source q) (source (z,0)) (hz.symm.trans (h0 z).symm)))
  have hY : IsOpen Y := (((isCompact_range (selfCuff true).continuous).isClosed.union
    (isCompact_range (selfCuff false).continuous).isClosed).union
    (isCompact_range d.continuous).isClosed).isOpen_compl
  have cover : W = Y ∪ c.target := by
    ext x
    constructor
    · intro hw
      by_cases hx : x ∈ range d
      · obtain ⟨z, rfl⟩ := hx
        exact Or.inr (h0 z ▸ c.map_source (source (z,0)))
      · exact Or.inl (fun h => h.elim hw hx)
    · exact fun h => h.elim (fun hy hs => hy (Or.inl hs)) (fun hu => hself hu)
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) RoundedBoundary
  apply component_cover selfCut_pathConnected.isConnected.isPreconnected hY c.open_target cover
    (mem (1,1) one_ne_zero)
  have side (J : Set ℝ) (hJ : IsPreconnected J) (hJ0 : ∀ y ∈ J, y ≠ 0) {v : ℝ} (hv : v ∈ J) :
      c '' (univ ×ˢ J) ⊆ connectedComponentIn Y (c (1,v)) := by
    have hcon := (isPreconnected_univ (α := Circle)).prod hJ
    have him := hcon.image c (c.toOpenPartialHomeomorph.continuousOn.mono (fun q _ => source q))
    apply him.subset_connectedComponentIn
    · exact ⟨(1,v), ⟨trivial,hv⟩, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact mem q (hJ0 _ hq.2)
  rintro x ⟨hx, hy⟩
  let q := c.symm x
  have hq : c q = x := c.right_inv hx
  have hn : q.2 ≠ 0 := by
    intro hz
    have eq : (q.1, (0 : ℝ)) = q := Prod.ext rfl hz.symm
    exact hy (Or.inr ⟨q.1, (h0 q.1).symm.trans ((congrArg c eq).trans hq)⟩)
  rcases lt_or_gt_of_ne hn with h | h
  · exact Or.inr (side (Iio 0) isPreconnected_Iio (fun _ hv => hv.ne) (by norm_num : (-1:ℝ) < 0)
      ⟨q, ⟨trivial,h⟩, hq⟩)
  · exact Or.inl (side (Ioi 0) isPreconnected_Ioi (fun _ hv => hv.ne') (by norm_num : (0 : ℝ) < 1)
      ⟨q, ⟨trivial,h⟩, hq⟩)

end ExoticS4.KnotBar.ProductBar.ThetaBand
