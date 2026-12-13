module

public import ExoticS4.Paper.Manifold.ProductBarThetaPlacement
public import ExoticS4.Paper.Manifold.ProductBarThetaSelfCollars
import ExoticS4.External.DiffTopSurfaceCircle
import all ExoticS4.Paper.Manifold.ProductBarThetaCorners
import all ExoticS4.Paper.Manifold.ProductBarCollaredEnd

/-! # Annular neighborhoods of the three theta cuffs on bar 45

The two self circles keep their original angular coordinates. A tubular
neighborhood of the fixed smooth band sum lies off both closed strips
used in rounding the corners (X l.1619–1624).
-/

@[expose] public noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

open private closedSelfCollar_closed from ExoticS4.Paper.Manifold.ProductBarThetaCorners
open private boundaryCoordinates from ExoticS4.Paper.Manifold.ProductBarCollaredEnd

/-- Smooth cylinder coordinates on a cuff of the product bar (X l.1619–1624). -/
abbrev Collar := PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (Circle × ℝ) RoundedBoundary ∞

/-- The outer cuff has a tubular chart in the complement of the two protected
self collars. Its central parametrization is the one used to compute the
based word `A B⁻¹` (X l.1621–1624). -/
theorem exists_outerCollar :
    ∃ (δ : Bool → ℝ) (c : Collar),
      (∀ b, 0 < δ b) ∧ c.source = univ ∧ (∀ z : Circle, c (z, 0) = smoothThetaCuff z) ∧
        ∀ b, Disjoint c.target (closedSelfCollar b (δ b)) := by
  obtain ⟨δ, he, hs, hi, hd, _⟩ := smoothThetaCuff_spec
  let U := (closedSelfCollar true (δ true) ∪ closedSelfCollar false (δ false))ᶜ
  have hu : IsOpen U :=
    ((closedSelfCollar_closed _ _).union (closedSelfCollar_closed _ _)).isOpen_compl
  have hsub : range smoothThetaCuff ⊆ U := fun _ hx h =>
    h.elim (disjoint_left.mp (hd true).2 hx) (disjoint_left.mp (hd false).2 hx)
  obtain ⟨c, hsrc, htarget, h0⟩ := External.DiffTop.exists_surfaceCircle_collar
    roundedBoundaryOrientation smoothThetaCuff he hs hi U hu hsub
  refine ⟨δ, c, fun b => (hd b).1, hsrc, h0, ?_⟩
  intro b
  apply disjoint_left.mpr
  intro x hx hb
  cases b
  · exact htarget hx (Or.inr hb)
  · exact htarget hx (Or.inl hb)

/-- Given positive protected widths and an outer annulus disjoint from both
closed self strips, the three annuli are pairwise disjoint (X l.1619–1624). -/
theorem threeCollars_disjoint {δ : Bool → ℝ} (hp : ∀ b, 0 < δ b) (a : Collar)
    (hd : ∀ b, Disjoint a.target (closedSelfCollar b (δ b))) :
    let c : Fin 3 → Collar :=
      ![thinSelfCollar true (δ true) (hp true), thinSelfCollar false (δ false) (hp false), a]
    Pairwise fun i j => Disjoint (c i).target (c j).target := by
  have outer (b) : Disjoint a.target (thinSelfCollar b (δ b) (hp b)).target :=
    (hd b).mono_right (thinSelfCollar_target_subset b (hp b))
  intro c i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact thinSelfCollars_disjoint hp (by decide)
    | exact (outer _).symm
    | exact outer _

/-- Choose the protected widths for the two self circles (X l.1619–1624). -/
def thetaWidth : Bool → ℝ := exists_outerCollar.choose

/-- The chosen tubular neighborhood of the smooth band sum (X l.1621–1624). -/
def outerCollar : Collar := exists_outerCollar.choose_spec.choose

theorem outerCollar_spec :
    (∀ b, 0 < thetaWidth b) ∧ outerCollar.source = univ ∧
      (∀ z : Circle, outerCollar (z, 0) = smoothThetaCuff z) ∧
      ∀ b, Disjoint outerCollar.target (closedSelfCollar b (thetaWidth b)) :=
  exists_outerCollar.choose_spec.choose_spec

/-- Restrict the two self collars to their protected widths and insert the
outer annulus without changing any of the three cuff maps (X l.1619–1624). -/
def thetaAnnulus : Fin 3 → Collar :=
  ![thinSelfCollar true (thetaWidth true) (outerCollar_spec.1 true),
    thinSelfCollar false (thetaWidth false) (outerCollar_spec.1 false), outerCollar]

/-- Disjoint annuli on the actual based theta circles, parametrized by
the whole cylinder (X l.1619–1624). -/
def thetaCollar (e : Fin 3) : OpenPartialHomeomorph (Circle × ℝ) RoundedBoundary :=
  (thetaAnnulus e).toOpenPartialHomeomorph

theorem thetaCollar_source (e : Fin 3) : (thetaCollar e).source = univ := by
  fin_cases e <;> simp [thetaCollar, thetaAnnulus, outerCollar_spec.2.1]

theorem thetaCollar_zero (e : Fin 3) (z : Circle) : thetaCollar e (z, 0) = thetaCuff e z := by
  fin_cases e <;> simp [thetaCollar, thetaAnnulus, thetaCuff, outerCollar_spec.2.2.1]

theorem thetaCollar_disjoint : Pairwise fun i j =>
    Disjoint (thetaCollar i).target (thetaCollar j).target :=
  threeCollars_disjoint outerCollar_spec.1 outerCollar outerCollar_spec.2.2.2

/-- The annuli are smooth for the complex atlas on the interior splitting
surface used in the pants decomposition (X l.1619–1624). -/
theorem thetaCollar_smooth (e : Fin 3) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ (thetaCollar e) (thetaCollar e).source :=
  boundaryCoordinates.symm.contMDiff.comp_contMDiffOn (thetaAnnulus e).contMDiffOn

theorem thetaCollar_symm_smooth (e : Fin 3) :
    ContMDiffOn 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ)) ∞ (thetaCollar e).symm
      (thetaCollar e).target :=
  (thetaAnnulus e).symm.contMDiffOn.comp
    boundaryCoordinates.contMDiff.contMDiffOn (fun _ h => h)

end ExoticS4.KnotBar.ProductBar.ThetaBand
