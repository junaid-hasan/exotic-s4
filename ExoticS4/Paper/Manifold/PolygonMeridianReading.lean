module

public import ExoticS4.Lib.Interfaces.HomotopySphere
public import ExoticS4.Lib.HomotopySphere.VanKampen.BasedSubdivision
public import ExoticS4.Paper.Manifold.PolygonCapClosure
public import ExoticS4.Paper.Manifold.PolygonCapFilling

/-!
# Recognition after the four marked polygon fillings

Based readings of the subdivided positive meridians recover the marked
polygon circuit classes. When these circuits normally generate, the closed
marked cap assembly of an exterior of Euler characteristic two is a
homotopy sphere (X l.844–855, 889–907).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology OAI.AlgebraicTopology.AugmentedSingular
open OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff unitInterval OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.PolygonCap

/-- Comparison of the positive meridians of four caps with specified circuit
classes. Conjugacy permits independent choices of the four basing paths. -/
structure PolygonMeridianReading {W : Type} [TopologicalSpace W] (D : Fin 4 → PolygonCap.Collar W)
    (base : W) (circuit : Fin 4 → Loops W base) where
  /-- Pick a point of the attaching annulus of each cap. -/
  point : Fin 4 → Cap
  /-- Each picked point is in its marked annulus. -/
  point_mem : ∀ i, point i ∈ annulus
  /-- Paths from the common basepoint to the four meridian starting points. -/
  tail : ∀ i, Path base ((D i).chart.symm (point i))
  /-- Each actual positive meridian represents the given circuit class up to conjugacy. -/
  reading : ∀ i, ∃ t : Loops W base,
    toLoop (Path.Homotopic.Quotient.mk (tail i) ▷
      Path.Homotopic.Quotient.mk (exteriorMeridian (D i) (point i) (point_mem i)) ▷
      (Path.Homotopic.Quotient.mk (tail i)).symm) = t * circuit i * t⁻¹

namespace PolygonMeridianReading

variable {W : Type} [TopologicalSpace W] {D : Fin 4 → PolygonCap.Collar W}
  {base : W} {circuit : Fin 4 → Loops W base}

/-- The based class of the positive meridian in the marked exterior. -/
def meridianClass (R : PolygonMeridianReading D base circuit) (i : Fin 4) : Loops W base :=
  toLoop (Path.Homotopic.Quotient.mk (R.tail i) ▷
    Path.Homotopic.Quotient.mk (exteriorMeridian (D i) (R.point i) (R.point_mem i)) ▷
    (Path.Homotopic.Quotient.mk (R.tail i)).symm)

/-- Normal generation passes from the circuits to the actual meridians. -/
theorem meridian_normalClosure (R : PolygonMeridianReading D base circuit)
    (hgen : Subgroup.normalClosure (range circuit) = ⊤) :
    Subgroup.normalClosure (range R.meridianClass) = ⊤ := by
  apply top_unique
  rw [← hgen]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i, rfl⟩
  obtain ⟨t, ht⟩ := R.reading i
  have hm : R.meridianClass i ∈ Subgroup.normalClosure (range R.meridianClass) :=
    Subgroup.subset_normalClosure (mem_range_self i)
  have hc := (Subgroup.normalClosure_normal : (Subgroup.normalClosure (range R.meridianClass)).Normal).conj_mem
    (R.meridianClass i) hm t⁻¹
  have he : t⁻¹ * R.meridianClass i * (t⁻¹)⁻¹ = circuit i := by
    change R.meridianClass i = t * circuit i * t⁻¹ at ht
    rw [ht]
    group
  exact he ▸ hc

/-- Filling the four caps gives simple connectivity whenever their read
circuits normally generate. -/
theorem attachedFour_simplyConnected [PathConnectedSpace W]
    (R : PolygonMeridianReading D base circuit)
    (hgen : Subgroup.normalClosure (range circuit) = ⊤) :
    SimplyConnectedSpace (AttachedFour D) :=
  attachedFour_simplyConnected_of_normalClosure D base R.point R.point_mem R.tail
    (R.meridian_normalClosure hgen)

/-- The closed cap assembly is a homotopy sphere when the read circuits
normally generate and the exterior has Euler characteristic two. -/
theorem homotopyEquiv_sphere
    [T2Space W] [PathConnectedSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (R : PolygonMeridianReading D base circuit)
    (hgen : Subgroup.normalClosure (range circuit) = ⊤) (he : HasEulerCharacteristic ℚ W 2)
    (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (D i).chart.source (D j).chart.source)
    (hgraphs : ∀ i, IsClosed (OpenGlue.graph (D i).chart)) (hsmooth : ∀ i, (D i).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ i, x ∈ (D i).chart.source ∧ (D i).chart x ∈ capTruncation r) :
    Nonempty (ContinuousMap.HomotopyEquiv (closedAttachedFour D K r hr hr' hdis hgraphs hsmooth hK hcover) S4) := by
  let X := closedAttachedFour D K r hr hr' hdis hgraphs hsmooth hK hcover
  have hs : SimplyConnectedSpace (AttachedFour D) := R.attachedFour_simplyConnected hgen
  let : SimplyConnectedSpace X := hs
  have hχ : eulerChar4 X = 2 := closedAttachedFour_euler D K r hr hr' hdis hgraphs hsmooth hK hcover he
  exact homotopyEquiv_sphere_of_simplyConnected_of_eulerChar X hχ

end PolygonMeridianReading

/-- Local path readings around each marked normal circle. Endpoint tails are
chosen to agree with the resulting based meridian, and successive subpaths
are identified with the prescribed segment classes. -/
structure PolygonMeridianSubdivision {W : Type} [TopologicalSpace W]
    (D : Fin 4 → PolygonCap.Collar W) (base : W) (segments : Fin 4 → List (Loops W base)) where
  /-- Pick a point of the attaching annulus of each cap. -/
  point : Fin 4 → Cap
  /-- Each picked point is in the cap annulus. -/
  point_mem : ∀ i, point i ∈ annulus
  /-- A single based approach for each normal circle. -/
  tail : ∀ i, Path base ((D i).chart.symm (point i))
  /-- The subdivision times on each normal circle, one for each segment boundary. -/
  time : ∀ i, Fin ((segments i).length + 1) → I
  /-- The subdivision starts at the initial point of the loop. -/
  time_first : ∀ i, time i 0 = 0
  /-- The subdivision ends after traversing the loop. -/
  time_last : ∀ i, time i (Fin.last (segments i).length) = 1
  /-- Basing paths at the subdivision points. -/
  approach : ∀ i k, Path base (exteriorMeridian (D i) (point i) (point_mem i) (time i k))
  /-- The first basing path agrees with the chosen meridian tail. -/
  approach_first : ∀ i, approach i 0 = (tail i).cast rfl
    ((congrArg (fun s : I ↦ exteriorMeridian (D i) (point i) (point_mem i) s)
      (time_first i)).trans (exteriorMeridian (D i) (point i) (point_mem i)).source)
  /-- The last basing path agrees with the same meridian tail. -/
  approach_last : ∀ i, approach i (Fin.last (segments i).length) = (tail i).cast rfl
    ((congrArg (fun s : I ↦ exteriorMeridian (D i) (point i) (point_mem i) s)
      (time_last i)).trans (exteriorMeridian (D i) (point i) (point_mem i)).target)
  /-- Each based subpath realizes the corresponding segment class. -/
  read_segment : ∀ i k,
    basedSubpath (exteriorMeridian (D i) (point i) (point_mem i)) (time i) (approach i) k =
      (segments i).get k

/-- Concatenating the local readings gives the required comparison of the
full positive meridian with the product of the circuit segments. -/
def PolygonMeridianSubdivision.toReading {W : Type} [TopologicalSpace W]
    {D : Fin 4 → PolygonCap.Collar W} {base : W} {segments : Fin 4 → List (Loops W base)}
    (S : PolygonMeridianSubdivision D base segments) :
    PolygonMeridianReading D base (fun i ↦ (segments i).prod) where
  point := S.point
  point_mem := S.point_mem
  tail := S.tail
  reading := by
    intro i
    refine ⟨1, ?_⟩
    have hsegments :
        (List.ofFn (basedSubpath (exteriorMeridian (D i) (S.point i) (S.point_mem i)) (S.time i) (S.approach i))) =
          segments i := by
      conv_rhs => rw [← List.ofFn_get (segments i)]
      exact congrArg List.ofFn (funext (S.read_segment i))
    have hloop := prod_basedSubpath_loop (exteriorMeridian (D i) (S.point i) (S.point_mem i))
      (S.time i) (S.approach i) (S.tail i) (S.time_first i) (S.time_last i)
      (S.approach_first i) (S.approach_last i)
    rw [hsegments] at hloop
    simpa only [one_mul, inv_one, mul_one] using hloop.symm

end ExoticS4.KnotBar.PolygonCap
