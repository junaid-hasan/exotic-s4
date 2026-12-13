module

public import ExoticS4.Lib.Gl2.Blanchet.FacetGraph

/-!
# Associativity of connected facet identifications

The two successive quotient constructions identify the same original
facets along the two common webs (BHPW l.601–603).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FacetGraph

variable {A B C E D : Type} (f : E → A) (g : E → B) (h : D → B) (k : D → C)

/-- Facets when the first two inputs are sewn first (BHPW l.601–603). -/
abbrev LeftAssociated := Component (fun d => component f g (.inr (h d))) k

/-- Facets when the last two inputs are sewn first (BHPW l.601–603). -/
abbrev RightAssociated := Component f (fun e => component h k (.inl (g e)))

/-- First-stage components map to the other order of identification
(BHPW l.601–603). -/
def leftFirstToRight : Component f g → RightAssociated f g h k :=
  Quot.lift (Sum.elim
    (fun a => component f (fun e => component h k (.inl (g e))) (.inl a))
    (fun b => component f (fun e => component h k (.inl (g e)))
      (.inr (component h k (.inl b)))))
    (fun _ _ ⟨e, ha, hb⟩ => ha ▸ hb ▸ component_circle f
      (fun e => component h k (.inl (g e))) e)

/-- The first order of gluing maps to the second on actual facet components
(BHPW l.601–603). -/
def leftToRight : LeftAssociated f g h k → RightAssociated f g h k :=
  Quot.lift (Sum.elim (leftFirstToRight f g h k)
    (fun c => component f (fun e => component h k (.inl (g e)))
      (.inr (component h k (.inr c)))))
    (fun _ _ ⟨d, ha, hb⟩ => ha ▸ hb ▸
      congrArg (fun q => component f (fun e => component h k (.inl (g e))) (.inr q))
        (component_circle h k d))

/-- Second-stage components map to the first order of identification
(BHPW l.601–603). -/
def rightSecondToLeft : Component h k → LeftAssociated f g h k :=
  Quot.lift (Sum.elim
    (fun b => component (fun d => component f g (.inr (h d))) k
      (.inl (component f g (.inr b))))
    (fun c => component (fun d => component f g (.inr (h d))) k (.inr c)))
    (fun _ _ ⟨d, ha, hb⟩ => ha ▸ hb ▸
      component_circle (fun d => component f g (.inr (h d))) k d)

/-- The second order of gluing maps back to the first on actual facets
(BHPW l.601–603). -/
def rightToLeft : RightAssociated f g h k → LeftAssociated f g h k :=
  Quot.lift (Sum.elim
    (fun a => component (fun d => component f g (.inr (h d))) k
      (.inl (component f g (.inl a))))
    (rightSecondToLeft f g h k))
    (fun _ _ ⟨e, ha, hb⟩ => ha ▸ hb ▸
      congrArg (fun q => component (fun d => component f g (.inr (h d))) k (.inl q))
        (component_circle f g e))

/-- Canonical associativity of the actual facet quotients. Every original
facet is retained, including isolated facets (BHPW l.601–603). -/
def assoc : LeftAssociated f g h k ≃ RightAssociated f g h k where
  toFun := leftToRight f g h k
  invFun := rightToLeft f g h k
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk x =>
      cases x with
      | inl q =>
        induction q using Quot.ind with
        | mk x => cases x <;> rfl
      | inr c => rfl
  right_inv := by
    intro q
    induction q using Quot.ind with
    | mk x =>
      cases x with
      | inl a => rfl
      | inr q =>
        induction q using Quot.ind with
        | mk x => cases x <;> rfl

end ExoticS4.Gl2.Blanchet.FacetGraph
