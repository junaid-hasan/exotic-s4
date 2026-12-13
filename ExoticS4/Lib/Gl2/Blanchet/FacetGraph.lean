module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The graph of regular circle identifications

A regular circle identifies one cut facet on each side. On every resulting
connected component the number of original facets is at most the number of
sewing circles plus one. This ensures that regular circle sewing gives a
nonnegative genus, including multiple circles between the same two facets
(BHPW §2.5, l.702–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FacetGraph

variable {A B E : Type} (f : E → A) (g : E → B)

/-- Adjacency of original facets along an actual sewing circle
(BHPW §2.5, l.702–740). -/
def Identification (x y : A ⊕ B) : Prop :=
  ∃ e, x = .inl (f e) ∧ y = .inr (g e)

/-- Connected components under the circle identifications
(BHPW §2.5, l.702–740). -/
abbrev Component := Quot (Identification f g)

/-- The connected component of an original facet
(BHPW §2.5, l.702–740). -/
def component : A ⊕ B → Component f g := Quot.mk _

/-- A sewing circle has the same connected component on both sides
(BHPW §2.5, l.702–740). -/
theorem component_circle (e : E) :
    component f g (.inl (f e)) = component f g (.inr (g e)) :=
  Quot.sound ⟨e, rfl, rfl⟩

/-- Original facets in a fixed connected component of the sewn surface
(BHPW §2.5, l.702–740). -/
abbrev Vertex (K : Component f g) := {x // component f g x = K}

/-- Sewing circles in a fixed connected component of the sewn surface
(BHPW §2.5, l.702–740). -/
abbrev Circle (K : Component f g) := {e // component f g (.inl (f e)) = K}

/-- The simple graph underlying the sewing multigraph on one component.
Parallel sewing circles may give the same graph edge
(BHPW §2.5, l.702–740). -/
def graph (K : Component f g) : SimpleGraph (Vertex f g K) :=
  SimpleGraph.fromRel (fun x y => Identification f g x.val y.val)

private theorem reachable_of_identification (K : Component f g)
    {x y : A ⊕ B} (h : Identification f g x y)
    (hx : component f g x = K) (hy : component f g y = K) :
    (graph f g K).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  exact SimpleGraph.Adj.reachable (show (graph f g K).Adj ⟨x, hx⟩ ⟨y, hy⟩ from
    ⟨fun he => by
        obtain ⟨e, rfl, rfl⟩ := h
        exact Sum.inl_ne_inr (congrArg (fun z : Vertex f g K => z.val) he),
      Or.inl h⟩)

private theorem reachable_of_eqvGen (K : Component f g)
    {x y : A ⊕ B} (h : Relation.EqvGen (Identification f g) x y) :
    ∀ (hx : component f g x = K) (hy : component f g y = K),
      (graph f g K).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | rel x y h => exact reachable_of_identification f g K h
  | refl x => exact fun _ _ => .rfl
  | symm x y h ih => exact fun hx hy => (ih hy hx).symm
  | trans x y z hxy hyz ihxy ihyz =>
    exact fun hx hz =>
      (ihxy hx ((Quot.eqvGen_sound hxy).symm.trans hx)).trans
        (ihyz ((Quot.eqvGen_sound hxy).symm.trans hx) hz)

/-- The graph on the facets in a quotient component is connected
(BHPW §2.5, l.702–740). -/
theorem connected (K : Component f g) : (graph f g K).Connected := by
  have : Nonempty (Vertex f g K) :=
    Quot.ind (β := fun K => Nonempty (Vertex f g K)) (fun x => ⟨⟨x, rfl⟩⟩) K
  exact ⟨fun x y => reachable_of_eqvGen f g K
    (Quot.eqvGen_exact (x.property.trans y.property.symm)) x.property y.property⟩

/-- The graph edge of a sewing circle, retaining its actual endpoints
(BHPW §2.5, l.702–740). -/
def circleEdge (K : Component f g) (e : Circle f g K) : (graph f g K).edgeSet :=
  ⟨s(⟨.inl (f e.val), e.property⟩,
      ⟨.inr (g e.val), (component_circle f g e.val).symm.trans e.property⟩),
    ⟨fun h => Sum.inl_ne_inr (congrArg (fun z : Vertex f g K => z.val) h),
      Or.inl ⟨e.val, rfl, rfl⟩⟩⟩

private theorem circleEdge_surjective (K : Component f g) :
    Function.Surjective (circleEdge f g K) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf x y =>
    rcases he.2 with ⟨e, hx, hy⟩ | ⟨e, hy, hx⟩
    · exact ⟨⟨e, hx ▸ x.property⟩, Subtype.ext
        (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hx.symm, Subtype.ext hy.symm⟩))⟩
    · exact ⟨⟨e, hy ▸ y.property⟩, Subtype.ext
        (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hy.symm, Subtype.ext hx.symm⟩))⟩

/-- On each sewn component, at least one fewer sewing circles than
original facets are necessary. Parallel circles count separately
(BHPW §2.5, l.702–740; F l.1213–1219). -/
theorem card_vertex_le_card_circle_add_one [Finite E]
    (K : Component f g) : Nat.card (Vertex f g K) ≤ Nat.card (Circle f g K) + 1 := by
  exact (connected f g K).card_vert_le_card_edgeSet_add_one.trans
    (Nat.add_le_add_right
      (Nat.card_le_card_of_surjective _ (circleEdge_surjective f g K)) 1)

end ExoticS4.Gl2.Blanchet.FacetGraph
