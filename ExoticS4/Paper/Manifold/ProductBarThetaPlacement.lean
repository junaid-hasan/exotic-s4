module

public import ExoticS4.Paper.Manifold.ProductBarThetaRoundingWord
public import ExoticS4.Paper.Manifold.ProductBarThetaCombinatorics
public import ExoticS4.Paper.Manifold.BarHeegaard
public import ExoticS4.Paper.Manifold.ProductBarDiskTransport
import all ExoticS4.Paper.Manifold.ProductBarThetaCorners
import all ExoticS4.Paper.Manifold.ProductBarCollaredEnd

/-! # Based theta cuffs on the product-bar splitting

The smooth outer band-sum cuff and both self cuffs lie on the same negative
collar level. Their actual basing paths give A, B and AB⁻¹, before choosing
complementary pants charts (X l.1619–1629).
-/

@[expose] public noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar

/-- Place circles using one common bar tail followed by paths on the surface
(X l.1621–1624). -/
def BarCuffPlacement.ofCommonTail {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSurface H g} (cuff : Fin (3 * g - 3) → C(Circle, S.carrier))
    {b : S.carrier} (t : Path H.basepoint (S.incl b))
    (access : ∀ e, Path b (cuff e 1)) : BarCuffPlacement S where
  cuff := cuff
  tail e := t.trans ((access e).map S.incl.continuous)

/-- The common-tail construction has the expected based surface class
(X l.1621–1624). -/
theorem BarCuffPlacement.ofCommonTail_cuffClass {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSurface H g} (cuff : Fin (3 * g - 3) → C(Circle, S.carrier))
    {b : S.carrier} (t : Path H.basepoint (S.incl b))
    (access : ∀ e, Path b (cuff e 1)) (e : Fin (3 * g - 3)) :
    (ofCommonTail cuff t access).cuffClass e =
      PathGroup.conjPath t (PathGroup.map S.incl b
        (PathGroup.conjPath (access e) (pathClass (Circle.expLoop.map (cuff e).continuous)))) := by
  rw [PathGroup.map_conjPath, PathGroup.map_pathClass, ← PathGroup.conjPath_trans,
    PathGroup.conjPath_pathClass]
  rfl

end ExoticS4.KnotBar

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

/-- Fix one smooth outer band-sum circle using the proved relative rounding
construction (X l.1621–1624). -/
def smoothThetaCuff : C(Circle, RoundedBoundary) := exists_marked_smooth_outerCuff.choose

/-- The fixed circle is smoothly embedded with injective tangent map; its two
protected self collars have positive width (X l.1619–1624). -/
theorem smoothThetaCuff_spec :
    ∃ δ : Bool → ℝ,
      IsEmbedding smoothThetaCuff ∧ ContMDiff (𝓡 1) (𝓡 2) ∞ smoothThetaCuff ∧
      (∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡 2) smoothThetaCuff z)) ∧
      (∀ b, 0 < δ b ∧ Disjoint (range smoothThetaCuff) (closedSelfCollar b (δ b))) ∧
      ∀ {h : ℝ} (hh : h < 0),
        let E := roundedCollaredGenusTwoEnd
        let j := (E.boundaryParallelSurface hh).incl
        ∃ (t : Path E.basepoint (j (selfCuff true 1)))
          (a : Path (selfCuff true 1) (smoothThetaCuff 1)),
          let atBase (l : Path (selfCuff true 1) (selfCuff true 1)) :=
            pathClass ((t.trans (l.map j.continuous)).trans t.symm)
          atBase (basedSelf true) = E.cuffClass 0 ∧
          atBase (basedSelf false) = E.cuffClass 1 ∧
          atBase ((a.trans (Circle.expLoop.map smoothThetaCuff.continuous)).trans a.symm) =
            E.cuffClass 0 * (E.cuffClass 1)⁻¹ :=
  exists_marked_smooth_outerCuff.choose_spec.2

/-- Keep the two self circles and specify a representative of the outer
band sum on the same rounded boundary (X l.1621–1624). -/
def cuffsWithOuter (d : C(Circle, RoundedBoundary)) :
    Fin 3 → C(Circle, RoundedBoundary) := ![selfCuff true, selfCuff false, d]

/-- Given a homotopy from the band sum to the third cuff, the three
based classes are A, B and AB⁻¹ at each inward level (X l.1621–1624). -/
theorem exists_cuff_tail {d : C(Circle, RoundedBoundary)} (H : outerCuff.Homotopy d)
    {h : ℝ} (hh : h < 0) :
    ∃ t : ∀ e : Fin 3, Path roundedCollaredGenusTwoEnd.basepoint
        ((roundedCollaredGenusTwoEnd.boundaryParallelSurface hh).incl (cuffsWithOuter d e 1)),
      ∀ e, ({ cuff := cuffsWithOuter d, tail := t } :
        BarCuffPlacement (roundedCollaredGenusTwoEnd.boundaryParallelSurface hh)).cuffClass e =
        roundedCollaredGenusTwoEnd.thetaCuffClass e := by
  obtain ⟨t, a, hA, hB, hC⟩ := roundedCuffs_commonTail H hh
  let access : ∀ e : Fin 3, Path (selfCuff true 1) (cuffsWithOuter d e 1) :=
    Fin.cases (Path.refl _) (Fin.cases thetaBridge (Fin.cases a (fun i => Fin.elim0 i)))
  refine ⟨(BarCuffPlacement.ofCommonTail
    (S := roundedCollaredGenusTwoEnd.boundaryParallelSurface hh)
    (cuffsWithOuter d) t access).tail, ?_⟩
  intro e
  change (BarCuffPlacement.ofCommonTail
    (S := roundedCollaredGenusTwoEnd.boundaryParallelSurface hh)
    (cuffsWithOuter d) t access).cuffClass e = _
  erw [BarCuffPlacement.ofCommonTail_cuffClass]
  fin_cases e
  · change PathGroup.conjPath t (PathGroup.map _ _ (PathGroup.conjPath (Path.refl _)
      (pathClass (Circle.expLoop.map (selfCuff true).continuous)))) =
        roundedCollaredGenusTwoEnd.cuffClass 0
    erw [PathGroup.conjPath_refl, PathGroup.map_pathClass, PathGroup.conjPath_pathClass]
    exact hA
  · change PathGroup.conjPath t (PathGroup.map _ _ (PathGroup.conjPath thetaBridge
      (pathClass (Circle.expLoop.map (selfCuff false).continuous)))) =
        roundedCollaredGenusTwoEnd.cuffClass 1
    erw [PathGroup.conjPath_pathClass thetaBridge, PathGroup.map_pathClass,
      PathGroup.conjPath_pathClass]
    exact hB
  · change PathGroup.conjPath t (PathGroup.map _ _ (PathGroup.conjPath a
      (pathClass (Circle.expLoop.map d.continuous)))) =
        roundedCollaredGenusTwoEnd.cuffClass 0 * (roundedCollaredGenusTwoEnd.cuffClass 1)⁻¹
    erw [PathGroup.conjPath_pathClass a, PathGroup.map_pathClass,
      PathGroup.conjPath_pathClass]
    exact hC

/-- The two original self circles and the smooth outer band-sum circle, on the
same rounded boundary (X l.1621–1624). -/
def thetaCuff : Fin 3 → C(Circle, RoundedBoundary) :=
  ![selfCuff true, selfCuff false, smoothThetaCuff]

/-- The common basing paths, chosen once at each inward collar level
(X l.1621–1624). -/
theorem exists_thetaCuff_tail {h : ℝ} (hh : h < 0) :
    ∃ t : ∀ e : Fin 3, Path roundedCollaredGenusTwoEnd.basepoint
        ((roundedCollaredGenusTwoEnd.boundaryParallelSurface hh).incl (thetaCuff e 1)),
      ∀ e, ({ cuff := thetaCuff, tail := t } :
        BarCuffPlacement (roundedCollaredGenusTwoEnd.boundaryParallelSurface hh)).cuffClass e =
        roundedCollaredGenusTwoEnd.thetaCuffClass e := by
  exact exists_cuff_tail exists_marked_smooth_outerCuff.choose_spec.1.some hh

/-- Three based circles on the fixed interior splitting surface, with no
remaining choice of cuff representatives or base paths (X l.1619–1624). -/
def thetaPlacement {h : ℝ} (hh : h < 0) :
    BarCuffPlacement (roundedCollaredGenusTwoEnd.boundaryParallelSurface hh) where
  cuff := thetaCuff
  tail := (exists_thetaCuff_tail hh).choose

/-- The constructed based curves give exactly A, B and AB⁻¹
(X l.1621–1624). -/
theorem thetaPlacement_cuffClass {h : ℝ} (hh : h < 0) (e : Fin 3) :
    (thetaPlacement hh).cuffClass e = roundedCollaredGenusTwoEnd.thetaCuffClass e :=
  (exists_thetaCuff_tail hh).choose_spec e

/-- Every constructed theta cuff is embedded on the actual rounded boundary
(X l.1621–1624). -/
theorem thetaCuff_isEmbedding (e : Fin 3) : IsEmbedding (thetaCuff e) := by
  fin_cases e
  · exact selfCuff_isEmbedding true
  · exact selfCuff_isEmbedding false
  · exact smoothThetaCuff_spec.choose_spec.1

/-- The outer circle avoids both self circles because it avoids protected closed
annuli of strictly positive width (X l.1621–1624). -/
theorem smoothThetaCuff_disjoint_self (b : Bool) :
    Disjoint (range smoothThetaCuff) (range (selfCuff b)) := by
  obtain ⟨δ, _, _, _, hδ, _⟩ := smoothThetaCuff_spec
  exact (hδ b).2.mono_right (show range (selfCuff b) ⊆ closedSelfCollar b (δ b) from
    fun _ ⟨z, hz⟩ => ⟨(z, 0),
      ⟨mem_univ _, neg_nonpos.mpr (hδ b).1.le, (hδ b).1.le⟩,
      (selfCuffCollar_zero b z).trans hz⟩)

/-- The three actual theta circles are pairwise disjoint (X l.1621–1624). -/
theorem thetaCuffs_disjoint : Pairwise fun e f : Fin 3 =>
    Disjoint (range (thetaCuff e)) (range (thetaCuff f)) := by
  intro e f hne
  fin_cases e <;> fin_cases f
  all_goals first
    | exact (hne rfl).elim
    | exact roundedGenusTwoMarking.disjoint_cuffs (i := 0) (j := 1) (by decide)
    | exact (roundedGenusTwoMarking.disjoint_cuffs (i := 0) (j := 1) (by decide)).symm
    | exact smoothThetaCuff_disjoint_self true
    | exact smoothThetaCuff_disjoint_self false
    | exact (smoothThetaCuff_disjoint_self true).symm
    | exact (smoothThetaCuff_disjoint_self false).symm

/-- All three parametrized theta cuffs are smooth (X l.1621–1624). -/
theorem thetaCuff_contMDiff (e : Fin 3) : ContMDiff (𝓡 1) (𝓡 2) ∞ (thetaCuff e) := by
  fin_cases e <;> first
    | exact selfCuff_contMDiff true
    | exact selfCuff_contMDiff false
    | exact smoothThetaCuff_spec.choose_spec.2.1

/-- The actual cuff embeddings lie in the interior of the compact product bar
on the specified splitting surface (X l.1619–1624). -/
theorem thetaPlacement_embedded {h : ℝ} (hh : h < 0) (e : Fin 3) :
    IsEmbedding ((roundedCollaredGenusTwoEnd.boundaryParallelSurface hh).incl ∘
      (thetaPlacement hh).cuff e) :=
  (roundedCollaredGenusTwoEnd.boundaryParallelSurface hh).embedding.comp (thetaCuff_isEmbedding e)

open private boundaryCoordinates from ExoticS4.Paper.Manifold.ProductBarCollaredEnd

/-- The three parametrized curves are smooth in the actual bar, using the
complex atlas of the splitting surface (X l.1621–1624). -/
theorem thetaPlacement_smooth {h : ℝ} (hh : h < 0) (e : Fin 3) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ × ℝ) ∞
      ((roundedCollaredGenusTwoEnd.boundaryParallelSurface hh).incl ∘
        (thetaPlacement hh).cuff e) :=
  (roundedCollaredGenusTwoEnd.boundaryParallelSurface hh).incl_smooth.comp
    (boundaryCoordinates.symm.contMDiff.comp (thetaCuff_contMDiff e))

end ExoticS4.KnotBar.ProductBar.ThetaBand

namespace ExoticS4.KnotBar.CollaredGenusTwoEnd

/-- The fixed product-bar splitting transported to the specified placed factor
(X l.1619–1620). -/
def productThetaSplitting (H : CollaredGenusTwoEnd)
    (hmodel : H = ProductBar.roundedCollaredGenusTwoEnd) : BarHeegaardSplitting H 2 :=
  hmodel.symm ▸ ProductBar.roundedBarHeegaardSplitting (show (-1 : ℝ) < 0 by norm_num)

/-- The constructed smooth theta cuffs and their actual tails on the transported
splitting surface (X l.1621–1624). -/
def productThetaPlacement (H : CollaredGenusTwoEnd)
    (hmodel : H = ProductBar.roundedCollaredGenusTwoEnd) :
    BarCuffPlacement (H.productThetaSplitting hmodel).surface :=
  match H, hmodel with
  | _, rfl => ProductBar.ThetaBand.thetaPlacement (show (-1 : ℝ) < 0 by norm_num)

/-- The based words survive transport to the native product factor in C6
(X l.1621–1624). -/
theorem productThetaPlacement_cuffClass (H : CollaredGenusTwoEnd)
    (hmodel : H = ProductBar.roundedCollaredGenusTwoEnd) (e : Fin 3) :
    (H.productThetaPlacement hmodel).cuffClass e = H.thetaCuffClass e := by
  cases hmodel
  exact ProductBar.ThetaBand.thetaPlacement_cuffClass _ e

end ExoticS4.KnotBar.CollaredGenusTwoEnd
