module

public import ExoticS4.Paper.Manifold.ProductBarThetaSeparation
import all ExoticS4.Paper.Manifold.ProductBarCollaredEnd

/-! # From the two components of the theta cut to the product-bar marking

It remains to parametrize each component by a planar pair of pants with
the prescribed leg circles. The annuli and the partition into components
are constructed independently. Disjointness then forces every signed
level to occur exactly once (X l.1619–1624).
-/

public noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

open private realPants_to_complex_smooth realPants_from_complex_smooth
  from ExoticS4.Paper.Manifold.ProductBarCollaredEnd

/-- Parametrize each fixed component by the twice-punctured plane, taking
the three marked legs to unit levels in the constructed annuli, in either
angular direction (X l.1619–1624). -/
@[expose] def HasThetaPantsCharts : Prop :=
  ∀ i : Fin 2, ∃ p : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) RoundedBoundary ℂ ∞,
    p.source = thetaComponent i ∧ p.target = PantsShear.pants ∧
    ∀ r : Fin 3, ∃ side rev : Bool, ∀ t : I,
      p.symm (PantsShear.legLoop r t) = thetaCollar r
        ((if rev then Circle.expLoop.symm t else Circle.expLoop t), if side then 1 else -1)

private theorem components_pairwise : Pairwise fun i j =>
    Disjoint (thetaComponent i) (thetaComponent j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact thetaComponent_disjoint
    | exact thetaComponent_disjoint.symm

private theorem both_sides (side : Fin 2 → Fin 3 → Bool)
    (mem : ∀ i e, thetaCollar e (1, if side i e then 1 else -1) ∈ thetaComponent i)
    (e : Fin 3) (b : Bool) :
    ∃! p : Fin 2 × Fin 3, Theta.pants p.1 p.2 = e ∧ side p.1 p.2 = b := by
  have bij : Function.Bijective (fun i => side i e) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by decide⟩
    intro i j he
    by_contra hne
    apply disjoint_left.mp (components_pairwise hne) (mem i e)
    change side i e = side j e at he
    rw [he]
    exact mem j e
  obtain ⟨i, hi⟩ := bij.surjective b
  refine ⟨(i, e), ⟨rfl, hi⟩, ?_⟩
  rintro ⟨j, r⟩ ⟨he, hj⟩
  change r = e at he
  subst r
  exact Prod.ext (bij.injective (hj.trans hi.symm)) rfl

/-- The two parametrizations yield the full complementary pants on the
placed product-bar splitting at every inward height (X l.1619–1624). -/
def thetaPantsComplement (h : HasThetaPantsCharts) {s : ℝ} (hs : s < 0) :
    BarPantsComplement (roundedCollaredGenusTwoEnd.boundaryParallelSurface hs)
      Theta.pants (thetaPlacement hs).cuff := by
  unfold HasThetaPantsCharts at h
  choose p src tgt leg using h
  choose side rev hleg using leg
  refine {
    cuffCollar := thetaCollar
    collar_source := thetaCollar_source
    collar_zero := thetaCollar_zero
    collar_smooth := thetaCollar_smooth
    collar_symm_smooth := thetaCollar_symm_smooth
    collars_disjoint := thetaCollar_disjoint
    chart := fun i => (p i).toOpenPartialHomeomorph
    chart_target := tgt
    chart_smooth := fun i => realPants_to_complex_smooth (p i)
    chart_symm_smooth := fun i => realPants_from_complex_smooth (p i)
    charts_disjoint := ?_
    complement_eq := ?_
    side := side
    reversed := rev
    leg_collar := hleg
    both_sides := both_sides side ?_
  }
  · intro i j hij
    change Disjoint (p i).source (p j).source
    rw [src, src]
    exact components_pairwise hij
  · change (⋃ i, (p i).source) = thetaCut
    rw [iUnion_congr src, ← thetaComponent_cover]
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  · intro i r
    have ht : PantsShear.legLoop r 0 ∈ (p i).target :=
      tgt i ▸ PantsShear.legLoop_mem r 0
    have hm := (p i).map_target ht
    erw [src, hleg i r 0] at hm
    simpa only [Path.source, ite_self] using hm

end ExoticS4.KnotBar.ProductBar.ThetaBand

namespace ExoticS4.KnotBar.CollaredGenusTwoEnd

/-- Transport the complement on the same surface as the fixed cuff
placement in the native product model (X l.1619–1624). -/
def productThetaComplement (H : CollaredGenusTwoEnd)
    (hmodel : H = ProductBar.roundedCollaredGenusTwoEnd)
    (h : ProductBar.ThetaBand.HasThetaPantsCharts) :
    BarPantsComplement (H.productThetaSplitting hmodel).surface ProductBar.Theta.pants
      (H.productThetaPlacement hmodel).cuff :=
  match H, hmodel with
  | _, rfl => ProductBar.ThetaBand.thetaPantsComplement h (show (-1 : ℝ) < 0 by norm_num)

end ExoticS4.KnotBar.CollaredGenusTwoEnd
