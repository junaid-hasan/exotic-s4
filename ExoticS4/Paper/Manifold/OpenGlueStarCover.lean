module

public import ExoticS4.Lib.HomotopySphere.VanKampen.StarCover
public import ExoticS4.Paper.Manifold.OpenGlue

/-!
# A based star cover of an open attachment

When the attaching source has specified path-connected components, the two
open images of the gluing form a star cover with one side. Each source
component gives one overlap, and the paths chosen in the original pieces
serve as the cover's basing paths.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped Function
open OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.OpenGlue

universe u v

variable {M N : Type u} {κ : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {e : OpenPartialHomeomorph M N}

/-- The decomposition of the attaching source used for based van Kampen. -/
structure OverlapComponents (e : OpenPartialHomeomorph M N) (κ : Type*) where
  /-- The subsets of the left piece which map to the overlap components. -/
  regions : κ → Set M
  /-- The union is exactly the attaching source. -/
  union_eq_source : (⋃ j, regions j) = e.source
  /-- The regions are pairwise disjoint. -/
  disjoint : Pairwise (Disjoint on regions)
  /-- The regions are open in the left piece. -/
  isOpen : ∀ j, IsOpen (regions j)
  /-- Every region is path connected. -/
  isPathConnected : ∀ j, IsPathConnected (regions j)

private def intoLeft (e : OpenPartialHomeomorph M N) : C(M, range (inl e)) :=
  ⟨fun x ↦ ⟨inl e x, mem_range_self x⟩, continuous_inl.subtype_mk _⟩

private def intoRight (e : OpenPartialHomeomorph M N) : C(N, range (inr e)) :=
  ⟨fun y ↦ ⟨inr e y, mem_range_self y⟩, continuous_inr.subtype_mk _⟩

variable (C : OverlapComponents e κ)

/-- Each component belongs to the attaching source. -/
theorem OverlapComponents.region_subset_source (j : κ) : C.regions j ⊆ e.source :=
  C.union_eq_source ▸ subset_iUnion C.regions j

private theorem overlap_subset_left (j : κ) : inl e '' C.regions j ⊆ range (inl e) :=
  image_subset_range _ _

private theorem overlap_subset_right (j : κ) : inl e '' C.regions j ⊆ range (inr e) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨e x, (inl_eq_inr (C.region_subset_source j hx)).symm⟩

variable [PathConnectedSpace M] [PathConnectedSpace N]
  (x : M) (y : N) (point : ∀ j, C.regions j) (preferred : κ)
  (leftPath : ∀ j, Path x (point j))
  (rightPath : ∀ j, Path y (e (point j)))

/-- The actual open images form a based star cover, with the supplied paths
mapped into their respective vertex pieces. -/
def starCover : StarCover Unit κ (OpenGlue e) where
  U := range (inl e)
  V := fun _ ↦ range (inr e)
  E := fun _ j ↦ inl e '' C.regions j
  center := intoLeft e x
  sideBasepoint := fun _ ↦ intoRight e y
  overlapBasepoint := fun _ j ↦ ⟨inl e (point j), mem_image_of_mem _ (point j).property⟩
  overlap_subset_left := fun _ ↦ overlap_subset_left C
  overlap_subset_right := fun _ ↦ overlap_subset_right C
  common := by
    intro q i hL hR
    have hq : q ∈ range (inl e) ∩ range (inr e) := ⟨hL, hR⟩
    rw [range_inl_inter_range_inr, ← C.union_eq_source] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    exact ⟨j, mem_image_of_mem _ hj⟩
  cover := by
    intro q
    obtain ⟨a | b, rfl⟩ := mk_surjective (e := e) q
    · exact .inl (mem_range_self a)
    · exact .inr ⟨(), mem_range_self b⟩
  disjoint_sides := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  disjoint_overlaps := by
    intro i j k hjk
    refine Set.disjoint_left.mpr ?_
    rintro q ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    exact (Set.disjoint_left.mp (C.disjoint hjk)) ha ((inl_injective he) ▸ hb)
  openU := (isOpenEmbedding_inl (e := e)).isOpen_range
  openV := fun _ ↦ (isOpenEmbedding_inr (e := e)).isOpen_range
  openE := fun _ j ↦ (isOpenEmbedding_inl (e := e)).isOpenMap _ (C.isOpen j)
  connU := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_range continuous_inl)
  connV := fun _ ↦ isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_range continuous_inr)
  connE := fun _ j ↦ isPathConnected_iff_pathConnectedSpace.mp ((C.isPathConnected j).image continuous_inl)
  preferred := preferred
  leftPath := fun _ j ↦ Path.Homotopic.Quotient.mk ((leftPath j).map (intoLeft e).continuous)
  rightPath := fun _ j ↦ Path.Homotopic.Quotient.mk <|
    ((rightPath j).map (intoRight e).continuous).cast rfl <|
      Subtype.ext (inl_eq_inr (C.region_subset_source j (point j).property))

/-- The connecting path goes out in the left piece and back in the right
piece along the supplied paths, in traversal order. -/
theorem starCover_connectingPath (j : κ) :
    (starCover C x y point preferred leftPath rightPath).connectingPath () j =
      Path.Homotopic.Quotient.mk (((leftPath j).map continuous_inl).trans
        (((rightPath j).map continuous_inr).cast rfl
          (inl_eq_inr (C.region_subset_source j (point j).property))).symm) := by
  rfl

end ExoticS4.OpenGlue
