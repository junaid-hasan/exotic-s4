module

public import ExoticS4.Paper.Manifold.FourBarGeometricPassages
public import ExoticS4.Paper.Manifold.PolygonMeridianReading

/-!
# A polygon meridian subdivision from geometric placements

Choose the subdivision times on each positive normal circle. When its
successive arcs lie in the prescribed native bar images or in the core,
the four-bar geometry supplies the based paths and reads every segment.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped unitInterval

namespace ExoticS4.KnotBar.FourBarAttachment

private def coreTail {W : Type} [TopologicalSpace W] (j : C(OSpace, W)) {x : W}
    (hx : x ∈ range j) : Path (j oBase) x :=
  ((PathConnectedSpace.somePath oBase hx.choose).map j.continuous).cast rfl hx.choose_spec.symm

private theorem coreTail_mem {W : Type} [TopologicalSpace W] (j : C(OSpace, W)) {x : W}
    (hx : x ∈ range j) (t : I) : coreTail j hx t ∈ range j :=
  ⟨_, rfl⟩

private theorem coreTail_cast {W : Type} [TopologicalSpace W] (j : C(OSpace, W)) {x y : W}
    (hx : x ∈ range j) (hy : y ∈ range j) (he : x = y) :
    coreTail j hx = (coreTail j hy).cast rfl he := by
  subst y
  rfl

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)
    (p : CableBar.Section × CableBar.Band)
local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "placed" => PassagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
local notation "readPassage" => polygonPassageValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p

/-- Read the four positive meridians when every segment first crosses its
native passage and then travels through the original core. The core arc can
connect disjoint attaching collars of successive bars. -/
def polygonMeridianSubdivisionWithCoreConnectors
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)
    (D : Fin 4 → PolygonCap.Collar Y) (point : Fin 4 → PolygonCap.Cap)
    (hm : ∀ i, point i ∈ PolygonCap.annulus)
    (time : ∀ i, Fin ((polygonPassages i).length + 1) → I)
    (hfirst : ∀ i, time i 0 = 0) (hlast : ∀ i, time i (Fin.last _) = 1)
    (cut : ∀ i, Fin (polygonPassages i).length → I)
    (hplace : ∀ i (k : Fin (polygonPassages i).length),
      placed ((PolygonCap.exteriorMeridian (D i) (point i) (hm i)).subpath
        (time i k.castSucc) (cut i k)) ((polygonPassages i).get k))
    (hconnector : ∀ i (k : Fin (polygonPassages i).length) t,
      (PolygonCap.exteriorMeridian (D i) (point i) (hm i)).subpath (cut i k) (time i k.succ) t ∈ range j) :
    PolygonCap.PolygonMeridianSubdivision D (j oBase) (fun i ↦ (polygonPassages i).map readPassage) := by
  let μ i := PolygonCap.exteriorMeridian (D i) (point i) (hm i)
  have hc (i) (k : Fin ((polygonPassages i).length + 1)) : μ i (time i k) ∈ range j := by
    refine Fin.cases ?_ (fun q ↦ ?_) k
    · let q : Fin (polygonPassages i).length := ⟨0, by fin_cases i <;> decide⟩
      exact (PassagePlacement.mem_core_ends _ _ _ _ _ _ _ _ p (hplace i q)).1
    · simpa only [Path.target] using hconnector i q 1
  have hc₀ (i) : (D i).chart.symm (point i) ∈ range j := by
    have h := hc i 0
    rwa [hfirst i, Path.source] at h
  let times (i) (k : Fin (((polygonPassages i).map readPassage).length + 1)) :=
    time i (k.cast (by simp only [List.length_map]))
  have h₀ (i) : times i 0 = 0 := hfirst i
  have h₁ (i) : times i (Fin.last _) = 1 := by
    convert hlast i using 2
    ext
    simp
  refine
    { point := point
      point_mem := hm
      time := times
      time_first := h₀
      time_last := h₁
      tail := fun i ↦ coreTail j (hc₀ i)
      approach := fun i k ↦ coreTail j (hc i (k.cast (by simp only [List.length_map])))
      approach_first := fun i ↦ coreTail_cast _ _ _ _
      approach_last := fun i ↦ coreTail_cast _ _ _ _
      read_segment := ?_ }
  intro i k
  let q : Fin (polygonPassages i).length := k.cast (by simp only [List.length_map])
  have he : ((polygonPassages i).map readPassage).get k = readPassage ((polygonPassages i).get q) := by
    simp [q]
  rw [he]
  apply basedSubpath_eq_polygonPassage_of_core_connector _ _ _ _ _ _ _ _ p h₁₂ h₄₅ h₀₃ _ _ _ _ (cut i q)
  · exact hplace i q
  · exact hconnector i q
  · exact coreTail_mem _ _
  · exact coreTail_mem _ _

/-- In the actual four-bar space geometric containment of the subdivided
positive meridians gives the marked polygon readings. The basing paths and
the equalities of their based segment classes are constructed here. -/
def polygonMeridianSubdivisionOfPlacement
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)
    (D : Fin 4 → PolygonCap.Collar Y) (point : Fin 4 → PolygonCap.Cap)
    (hm : ∀ i, point i ∈ PolygonCap.annulus)
    (time : ∀ i, Fin ((polygonPassages i).length + 1) → I)
    (hfirst : ∀ i, time i 0 = 0) (hlast : ∀ i, time i (Fin.last _) = 1)
    (hplace : ∀ i (k : Fin (polygonPassages i).length),
      placed ((PolygonCap.exteriorMeridian (D i) (point i) (hm i)).subpath
        (time i k.castSucc) (time i k.succ)) ((polygonPassages i).get k)) :
    PolygonCap.PolygonMeridianSubdivision D (j oBase) (fun i ↦ (polygonPassages i).map readPassage) := by
  apply polygonMeridianSubdivisionWithCoreConnectors _ _ _ _ _ _ _ _ p h₁₂ h₄₅ h₀₃ D point hm
    time hfirst hlast (fun i k ↦ time i k.succ) hplace
  intro i k t
  rw [Path.subpath_self]
  exact (PassagePlacement.mem_core_ends _ _ _ _ _ _ _ _ p (hplace i k)).2

end ExoticS4.KnotBar.FourBarAttachment
