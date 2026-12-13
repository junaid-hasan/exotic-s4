module

public import ExoticS4.Lib.Gl2.Blanchet.FacetGraph

/-!
# Components of the circular collar of an interval sewing

First sew one disk per original cut-boundary circle along the selected
regular intervals and circles. Remove an interior disk from every original
disk, and attach the original surfaces along those circular inputs. The
result has exactly the components of the original interval sewing. This
component comparison is needed before Frobenius circle sewing can be used
for arbitrary surfaces (BHPW l.458–487, 597–627, 728–747;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FacetGraph

variable {A B X Y E : Type} (a : X → A) (b : Y → B) (f : E → X) (g : E → Y)

/-- Original facets attached to the circular inputs of the elementary
interval sewing (BHPW l.458–487, 597–627). -/
def collarSource : X ⊕ Y → A ⊕ B := Sum.map a b

/-- The elementary sewn facet containing each original disk, before its
interior is removed (BHPW l.458–487, 597–627). -/
def collarTarget : X ⊕ Y → Component f g := component f g

/-- Components of the surface obtained by attaching the original facets
to the circular collar of the elementary sewing (BHPW l.597–627). -/
abbrev CollarComponent := Component (collarSource a b) (collarTarget f g)

/-- Each elementary sewn facet attaches to a unique component of the
original interval sewing (BHPW l.458–487, 597–627). -/
def elementaryComponent : Component f g → Component (a ∘ f) (b ∘ g) :=
  Quot.lift (component (a ∘ f) (b ∘ g) ∘ Sum.map a b)
    (fun _ _ ⟨e, hx, hy⟩ => hx ▸ hy ▸ component_circle (a ∘ f) (b ∘ g) e)

/-- Forget the circular collar after attaching the original facets
(BHPW l.458–487, 597–627). -/
def collapseCollar : CollarComponent a b f g → Component (a ∘ f) (b ∘ g) :=
  Quot.lift (Sum.elim (component (a ∘ f) (b ∘ g)) (elementaryComponent a b f g))
    (fun _ _ ⟨_e, hx, hy⟩ => hx ▸ hy ▸ rfl)

/-- Attaching the original facets identifies the two ends of every
original regular sewing component (BHPW l.458–487, 597–627). -/
theorem collar_component_edge (e : E) :
    component (collarSource a b) (collarTarget f g) (.inl (.inl (a (f e)))) =
      component (collarSource a b) (collarTarget f g) (.inl (.inr (b (g e)))) := by
  exact (component_circle (collarSource a b) (collarTarget f g) (.inl (f e))).trans
    ((congrArg (fun k => component (collarSource a b) (collarTarget f g) (.inr k))
      (component_circle f g e)).trans
      (component_circle (collarSource a b) (collarTarget f g) (.inr (g e))).symm)

/-- Insert the circular collar on components of the original sewing
(BHPW l.458–487, 597–627). -/
def insertCollar : Component (a ∘ f) (b ∘ g) → CollarComponent a b f g :=
  Quot.lift (fun v => component (collarSource a b) (collarTarget f g) (.inl v))
    (fun _ _ ⟨e, hx, hy⟩ => hx ▸ hy ▸ collar_component_edge a b f g e)

/-- Collapsing an inserted collar fixes every original component,
including facets not incident to the sewn web (BHPW l.597–627). -/
@[simp] theorem collapseCollar_insertCollar (K : Component (a ∘ f) (b ∘ g)) :
    collapseCollar a b f g (insertCollar a b f g K) = K := by
  induction K using Quot.ind with
  | mk v => rfl

/-- Every component of the circular collar is retained when the collar
is collapsed (BHPW l.458–487, 597–627). -/
@[simp] theorem insertCollar_collapseCollar (K : CollarComponent a b f g) :
    insertCollar a b f g (collapseCollar a b f g K) = K := by
  induction K using Quot.ind with
  | mk v =>
    cases v with
    | inl v => rfl
    | inr k =>
      induction k using Quot.ind with
      | mk x => exact component_circle (collarSource a b) (collarTarget f g) x

end ExoticS4.Gl2.Blanchet.FacetGraph

namespace ExoticS4.Gl2.Blanchet.FacetGraph

variable {A B X Y E : Type} (a : X → A) (b : Y → B) (f : E → X) (g : E → Y)

/-- Attaching the original facets to the circular collar of the
elementary interval sewing recovers exactly the original sewn
components. No connectedness or surjectivity of boundary attachments
is assumed (BHPW l.458–487, 597–627; F l.1213–1219). -/
def circleCollarEquiv : CollarComponent a b f g ≃ Component (a ∘ f) (b ∘ g) where
  toFun := collapseCollar a b f g
  invFun := insertCollar a b f g
  left_inv := insertCollar_collapseCollar a b f g
  right_inv := collapseCollar_insertCollar a b f g

/-- Original facets retain their actual quotient class under the collar
comparison (BHPW l.597–627). -/
@[simp] theorem circleCollarEquiv_original (v : A ⊕ B) :
    circleCollarEquiv a b f g
      (component (collarSource a b) (collarTarget f g) (.inl v)) =
        component (a ∘ f) (b ∘ g) v := rfl

/-- Every circular input has the component prescribed by its original
surface attachment (BHPW l.458–487, 597–627). -/
@[simp] theorem circleCollarEquiv_elementary (x : X ⊕ Y) :
    circleCollarEquiv a b f g
      (component (collarSource a b) (collarTarget f g) (.inr (component f g x))) =
        component (a ∘ f) (b ∘ g) (Sum.map a b x) := rfl

end ExoticS4.Gl2.Blanchet.FacetGraph
