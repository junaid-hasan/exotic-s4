module

public import ExoticS4.Paper.Manifold.ProductBarThetaRounding
public import ExoticS4.Paper.Manifold.ProductBarThetaCuffWord
public import ExoticS4.Paper.Manifold.BarSelfTransport
public import TauCeti.Topology.Homotopy.Path
import all ExoticS4.Paper.Manifold.ProductBarThetaOuter
import all TauCeti.Topology.Circle.Loop

/-!
# Marked words of a rounded theta cuff

Following the basepoint during the isotopy gives a compatible tail at the
smooth endpoint, on the boundary and at every inward height (X l.1619–1629).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open scoped unitInterval Manifold ContDiff
namespace ExoticS4.KnotBar.ProductBar.ThetaBand

open private reading reading_upper reading_lower from
  ExoticS4.Paper.Manifold.ProductBarThetaCuffWord

/-- Transport the basing tail along a parametrized rounding of the outer cuff.
The smooth endpoint has the same difference word with
the two original based self circles (X l.1621–1629). -/
theorem homotopic_outerCuff_class {d : C(Circle, RoundedBoundary)}
    (H : outerCuff.Homotopy d) :
    ∃ a : Path (selfCuff true 1) (d 1),
      PathGroup.conjPath a (pathClass (Circle.expLoop.map d.continuous)) =
        pathClass (basedSelf true) * (pathClass (basedSelf false))⁻¹ := by
  let a : Path (selfCuff true 1) (outerCuff 1) := cuffAccess.cast rfl (Path.toCircle_one outerPath)
  refine ⟨a.trans (H.evalAt 1), ?_⟩
  rw [PathGroup.conjPath_trans, conjPath_eq_of_homotopic
    (Path.Homotopic.map_trans_evalAt H Circle.expLoop), ← outerBasedLoop_class,
    PathGroup.conjPath_pathClass]
  apply congrArg pathClass
  apply Path.ext
  funext t
  simp only [outerBasedLoop, Path.trans_apply, Path.symm_apply]
  split_ifs <;> first | rfl | exact outerCuff_expLoop _

/-- One integral winding detects all three geometrically based cuffs, including after
rounding. The absolute winding numbers 1, 3, and 2 rule out null curves and
parallel pairs, allowing both orientations (X l.1619–1624). -/
theorem roundedCuffs_winding {d : C(Circle, RoundedBoundary)} (H : outerCuff.Homotopy d) :
    ∃ (a : Path (selfCuff true 1) (d 1))
      (w : PathGroup RoundedBoundary (selfCuff true 1) →* Multiplicative ℤ),
      (w (pathClass (basedSelf true))).toAdd = 1 ∧
      (w (pathClass (basedSelf false))).toAdd = 3 ∧
      (w (PathGroup.conjPath a (pathClass (Circle.expLoop.map d.continuous)))).toAdd = -2 := by
  obtain ⟨a, ha⟩ := homotopic_outerCuff_class H
  let f := FreeGroup.lift (fun i : Fin 2 =>
    Multiplicative.ofAdd (if i = 0 then (1 : ℤ) else 3))
  refine ⟨a, f.comp reading, ?_, ?_, ?_⟩
  · simp [reading_upper, f]
  · simp [reading_lower, f]
  · rw [ha]
    simp [reading_lower, reading_upper, f]

/-- The three actual surface classes are essential and pairwise nonconjugate
even after reversing a cuff (X l.1619–1624). -/
theorem roundedCuffs_essential_distinct {d : C(Circle, RoundedBoundary)}
    (H : outerCuff.Homotopy d) :
    ∃ a : Path (selfCuff true 1) (d 1),
      let g := ![pathClass (basedSelf true), pathClass (basedSelf false),
        PathGroup.conjPath a (pathClass (Circle.expLoop.map d.continuous))]
      (∀ i, g i ≠ 1) ∧ Pairwise fun i j => ¬ IsConj (g i) (g j) ∧ ¬ IsConj (g i) (g j)⁻¹ := by
  obtain ⟨a, w, hu, hl, hd⟩ := roundedCuffs_winding H
  refine ⟨a, ?_⟩
  intro g
  let v (i : Fin 3) := (w (g i)).toAdd.natAbs
  have hv (i : Fin 3) : v i = ![1, 3, 2] i := by
    fin_cases i
    · exact congrArg Int.natAbs hu
    · exact congrArg Int.natAbs hl
    · exact congrArg Int.natAbs hd
  have hinj : Function.Injective v := by
    intro i j h
    rw [hv, hv] at h
    fin_cases i <;> fin_cases j <;> simp_all
  constructor
  · intro i h
    have hz : v i = 0 := by simp [v, h]
    rw [hv] at hz
    fin_cases i <;> simp_all
  · intro i j h
    constructor
    · intro hc
      exact h (hinj (congrArg (fun z : Multiplicative ℤ => z.toAdd.natAbs)
        (isConj_iff_eq.mp (w.map_isConj hc))))
    · intro hc
      apply h
      apply hinj
      have he := congrArg (fun z : Multiplicative ℤ => z.toAdd.natAbs)
        (isConj_iff_eq.mp (w.map_isConj hc))
      simpa [v] using he

/-- A smooth representative at any inward level uses the very same marked
bar reading for both self curves and the rounded outer loop (X l.1619–1629). -/
theorem roundedCuffs_commonTail {d : C(Circle, RoundedBoundary)} (H : outerCuff.Homotopy d)
    {h : ℝ} (hh : h < 0) :
    let E := roundedCollaredGenusTwoEnd
    let j := (E.boundaryParallelSurface hh).incl
    ∃ (t : Path E.basepoint (j (selfCuff true 1))) (a : Path (selfCuff true 1) (d 1)),
      let atBase (l : Path (selfCuff true 1) (selfCuff true 1)) :=
        pathClass ((t.trans (l.map j.continuous)).trans t.symm)
      atBase (basedSelf true) = E.cuffClass 0 ∧
        atBase (basedSelf false) = E.cuffClass 1 ∧
        atBase ((a.trans (Circle.expLoop.map d.continuous)).trans a.symm) =
          E.cuffClass 0 * (E.cuffClass 1)⁻¹ := by
  obtain ⟨a, ha⟩ := homotopic_outerCuff_class H
  rw [← outerBasedLoop_class, PathGroup.conjPath_pathClass] at ha
  obtain ⟨t, ht, hf, ho⟩ := placedCuffs_commonTail hh
  refine ⟨t, a, ht, hf, ?_⟩
  apply Eq.trans _ ho
  apply pathClass_eq
  exact ((Path.Homotopic.refl t).hcomp
    ((pathClass_eq_iff.mp ha).map _)).hcomp (Path.Homotopic.refl t.symm)

/-- One smooth outer cuff works simultaneously at all negative heights, with two
positive-width protected self collars and one marked bar base path at each level
(X l.1619–1629). -/
theorem exists_marked_smooth_outerCuff :
    ∃ d : C(Circle, RoundedBoundary), Nonempty (outerCuff.Homotopy d) ∧ ∃ δ : Bool → ℝ,
      Topology.IsEmbedding d ∧ ContMDiff (𝓡 1) (𝓡 2) ∞ d ∧
      (∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡 2) d z)) ∧
      (∀ b, 0 < δ b ∧ Disjoint (Set.range d) (closedSelfCollar b (δ b))) ∧
      ∀ {h : ℝ} (hh : h < 0),
        let E := roundedCollaredGenusTwoEnd
        let j := (E.boundaryParallelSurface hh).incl
        ∃ (t : Path E.basepoint (j (selfCuff true 1))) (a : Path (selfCuff true 1) (d 1)),
          let atBase (l : Path (selfCuff true 1) (selfCuff true 1)) :=
            pathClass ((t.trans (l.map j.continuous)).trans t.symm)
          atBase (basedSelf true) = E.cuffClass 0 ∧ atBase (basedSelf false) = E.cuffClass 1 ∧
            atBase ((a.trans (Circle.expLoop.map d.continuous)).trans a.symm) =
              E.cuffClass 0 * (E.cuffClass 1)⁻¹ := by
  obtain ⟨δ, _, d, hδ, _, _, _, he, hs, hi, H, hH⟩ := exists_smooth_outerCuff
  refine ⟨d, ⟨H⟩, δ, he, hs, hi, fun b => ⟨hδ b, ?_⟩, fun hh => roundedCuffs_commonTail H hh⟩
  simpa only [H.apply_one] using (hH 1).2.2 b

end ExoticS4.KnotBar.ProductBar.ThetaBand
