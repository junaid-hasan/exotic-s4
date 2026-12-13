module

public import ExoticS4.Paper.Manifold.ProductBarPlaneMarking
import all ExoticS4.Paper.Manifold.ProductBarCollaredEnd

/-! # The marked theta pants of the product bar

The round circle is freely homotopic to the marked band sum. The common
basing paths therefore recover the required three based words for the
same circles used in the annuli and the two complementary pairs of pants
(X l.649–656, 1619–1629).
-/

public noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.ProductBar

open ThetaBand Plane
open private boundaryCoordinates realPants_to_complex_smooth realPants_from_complex_smooth
  from ExoticS4.Paper.Manifold.ProductBarCollaredEnd

private def complement {m : MarkedPlane} (w : m.Width) (o : Bool) {s : ℝ} (hs : s < 0) :
    BarPantsComplement (roundedCollaredGenusTwoEnd.boundaryParallelSurface hs)
      Theta.pants (cuffsWithOuter (m.unitCuff.comp (angle o))) := by
  choose rev hleg using w.leg_collar o
  refine {
    cuffCollar := fun e => (w.collar o e).toOpenPartialHomeomorph
    collar_source := w.collar_source o
    collar_zero := w.collar_zero o
    collar_smooth := fun e => boundaryCoordinates.symm.contMDiff.comp_contMDiffOn
      (w.collar o e).contMDiffOn
    collar_symm_smooth := fun e => (w.collar o e).symm.contMDiffOn.comp
      boundaryCoordinates.contMDiff.contMDiffOn (fun _ h => h)
    collars_disjoint := w.collar_disjoint o
    chart := fun i => (w.disks (Plane.inner i)).pants.toOpenPartialHomeomorph
    chart_target := fun i => (w.disks (Plane.inner i)).pants_target
    chart_smooth := fun i => realPants_to_complex_smooth (w.disks (Plane.inner i)).pants
    chart_symm_smooth := fun i => realPants_from_complex_smooth (w.disks (Plane.inner i)).pants
    charts_disjoint := ?_
    complement_eq := ?_
    side := fun i => legSide (Plane.inner i)
    reversed := fun i => rev (Plane.inner i)
    leg_collar := fun i => hleg (Plane.inner i)
    both_sides := both_sides
  }
  · intro i j hij
    change Disjoint (w.disks (Plane.inner i)).pants.source (w.disks (Plane.inner j)).pants.source
    rw [MarkedPlane.LegDisk.pants_source, MarkedPlane.LegDisk.pants_source]
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact m.piece_disjoint
      | exact m.piece_disjoint.symm
  · let c := cuffsWithOuter (m.unitCuff.comp (angle o))
    change (⋃ i : Fin 2, (w.disks (Plane.inner i)).pants.source) = (⋃ e : Fin 3, range (c e))ᶜ
    have hs : (⋃ i : Fin 2, (w.disks (Plane.inner i)).pants.source) =
        m.piece true ∪ m.piece false := by
      ext x
      simp only [mem_iUnion, Fin.exists_fin_two, MarkedPlane.LegDisk.pants_source, mem_union]
      rfl
    rw [hs, m.piece_union o]
    ext x
    change (x ∉ range (selfCuff true) ∪ range (selfCuff false) ∧
      x ∉ range (m.unitCuff.comp (angle o))) ↔ x ∉ ⋃ e : Fin 3, range (c e)
    rw [mem_iUnion]
    constructor
    · rintro ⟨h, h'⟩ ⟨e, he⟩
      fin_cases e
      · exact h (.inl he)
      · exact h (.inr he)
      · exact h' he
    · intro h
      exact ⟨fun he => he.elim (fun ht => h ⟨0, ht⟩) (fun hf => h ⟨1, hf⟩),
        fun he => h ⟨2, he⟩⟩

/-- Given a negative collar level of the native product bar, construct two
marked pairs of pants realizing A, B and AB⁻¹ on the boundary-parallel
genus-two splitting (X l.1619–1629). -/
theorem exists_rounded_theta_pants {s : ℝ} (hs : s < 0) :
    ∃ D : BarPantsDecomposition (roundedCollaredGenusTwoEnd.boundaryParallelSurface hs)
        Theta.pants, ∀ e, D.cuffClass e = roundedCollaredGenusTwoEnd.thetaCuffClass e := by
  obtain ⟨m⟩ := exists_marked_plane
  obtain ⟨o, ho⟩ := m.unit_homotopic
  have h : outerCuff.Homotopic (m.unitCuff.comp (angle o)) :=
    ContinuousMap.Homotopic.trans exists_marked_smooth_outerCuff.choose_spec.1 ho
  obtain ⟨t, ht⟩ := exists_cuff_tail h.some hs
  obtain ⟨w⟩ := m.exists_width
  exact ⟨(complement w o hs).complete ⟨_, t⟩, ht⟩

end ExoticS4.KnotBar.ProductBar

namespace ExoticS4.KnotBar.CollaredGenusTwoEnd

/-- Given the identification of the placed bar with the native product
model, transport the complete marked decomposition to its splitting
surface (X l.1619–1629). -/
theorem exists_productThetaPants (H : CollaredGenusTwoEnd)
    (hmodel : H = ProductBar.roundedCollaredGenusTwoEnd) :
    ∃ D : BarPantsDecomposition (H.productThetaSplitting hmodel).surface ProductBar.Theta.pants,
      ∀ e, D.cuffClass e = H.thetaCuffClass e := by
  subst H
  exact ProductBar.exists_rounded_theta_pants (show (-1 : ℝ) < 0 by norm_num)

end ExoticS4.KnotBar.CollaredGenusTwoEnd
