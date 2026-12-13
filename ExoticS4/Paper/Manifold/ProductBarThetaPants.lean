module

public import ExoticS4.Paper.Manifold.ProductBarThetaSides
import all ExoticS4.Paper.Manifold.ProductBarCollaredEnd

/-! # From the two components of the theta cut to the product-bar marking

It remains to parametrize each component by a planar pair of pants with
the prescribed leg circles. The annuli and the partition into components
are constructed independently. Each signed level is assigned to its
component before choosing the charts (X l.1619–1624).
-/

public noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

open private realPants_to_complex_smooth realPants_from_complex_smooth
  from ExoticS4.Paper.Manifold.ProductBarCollaredEnd

/-- Parametrize each fixed component by the twice-punctured plane, taking
the three marked legs to the assigned levels of the fixed annuli, in either
angular direction (X l.1619–1624). -/
@[expose] def HasThetaPantsCharts : Prop :=
  ∀ i : Fin 2, ∃ p : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) RoundedBoundary ℂ ∞,
    p.source = thetaComponent i ∧ p.target = PantsShear.pants ∧
    ∀ r : Fin 3, ∃ rev : Bool, ∀ t : I,
      p.symm (PantsShear.legLoop r t) = thetaCollar r
        ((if rev then Circle.expLoop.symm t else Circle.expLoop t),
          if thetaSide i r then 1 else -1)

/-- Given planar diffeomorphisms of the two fixed components carrying the
prescribed legs to the assigned annulus levels, construct complementary pants
on the placed product-bar splitting at any negative inward height (X l.1619–1624). -/
def thetaPantsComplement (h : HasThetaPantsCharts) {s : ℝ} (hs : s < 0) :
    BarPantsComplement (roundedCollaredGenusTwoEnd.boundaryParallelSurface hs)
      Theta.pants (thetaPlacement hs).cuff := by
  unfold HasThetaPantsCharts at h
  choose p src tgt leg using h
  choose rev hleg using leg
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
    side := thetaSide
    reversed := rev
    leg_collar := hleg
    both_sides := thetaSide_unique
  }
  · intro i j hij
    change Disjoint (p i).source (p j).source
    rw [src, src]
    exact thetaComponent_pairwise hij
  · change (⋃ i, (p i).source) = thetaCut
    rw [iUnion_congr src, ← thetaComponent_cover]
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]

end ExoticS4.KnotBar.ProductBar.ThetaBand

namespace ExoticS4.KnotBar.CollaredGenusTwoEnd

/-- Given the native product-model identification and the prescribed planar
parametrizations, transport the complement to the surface carrying the fixed
cuff placement (X l.1619–1624). -/
def productThetaComplement (H : CollaredGenusTwoEnd)
    (hmodel : H = ProductBar.roundedCollaredGenusTwoEnd)
    (h : ProductBar.ThetaBand.HasThetaPantsCharts) :
    BarPantsComplement (H.productThetaSplitting hmodel).surface ProductBar.Theta.pants
      (H.productThetaPlacement hmodel).cuff :=
  match H, hmodel with
  | _, rfl => ProductBar.ThetaBand.thetaPantsComplement h (show (-1 : ℝ) < 0 by norm_num)

end ExoticS4.KnotBar.CollaredGenusTwoEnd
