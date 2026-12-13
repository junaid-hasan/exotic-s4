module

public import ExoticS4.Lib.Gl2.Blanchet.FacetGraph

/-!
# Cut-facet components under complementary closure

Three pieces have pairwise sewing interfaces. Sewing the first two and
then closing with the third gives the same components as sewing the last
two and closing with the first. All three interfaces are retained
(BHPW l.597–627, 728–774; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FacetGraph.Recutting

variable {A B C E D J : Type}
  (a : E → A) (b : E → B) (c : D → A) (d : D → C)
  (e : J → B) (f : J → C)

/-- Facets after sewing the first two pieces and closing with the third
(BHPW l.597–627, 728–774). -/
abbrev Left := Component
  (Sum.elim (fun x => component a b (.inl (c x)))
    (fun x => component a b (.inr (e x)))) (Sum.elim d f)

/-- Facets after sewing the last two pieces and closing with the first
(BHPW l.597–627, 728–774). -/
abbrev Right := Component (Sum.elim a c)
  (Sum.elim (fun x => component e f (.inl (b x)))
    (fun x => component e f (.inr (d x))))

/-- The first piece maps to the second closed decomposition
(BHPW l.597–627, 728–774). -/
def rightA (x : A) : Right a b c d e f := component _ _ (.inl x)

/-- The second piece maps to the second closed decomposition
(BHPW l.597–627, 728–774). -/
def rightB (x : B) : Right a b c d e f :=
  component _ _ (.inr (component e f (.inl x)))

/-- The third piece maps to the second closed decomposition
(BHPW l.597–627, 728–774). -/
def rightC (x : C) : Right a b c d e f :=
  component _ _ (.inr (component e f (.inr x)))

/-- The first sewing descends to the second closed decomposition
(BHPW l.597–627, 728–774). -/
def firstToRight : Component a b → Right a b c d e f :=
  Quot.lift (Sum.elim (rightA a b c d e f) (rightB a b c d e f))
    (fun _ _ ⟨x, hx, hy⟩ => hx ▸ hy ▸ component_circle (Sum.elim a c)
      (Sum.elim (fun x => component e f (.inl (b x)))
        (fun x => component e f (.inr (d x)))) (.inl x))

/-- Recut the first closed decomposition along the second interface
(BHPW l.597–627, 728–774). -/
def toRight : Left a b c d e f → Right a b c d e f :=
  Quot.lift (Sum.elim (firstToRight a b c d e f) (rightC a b c d e f))
    (fun _ _ ⟨x, hx, hy⟩ => hx ▸ hy ▸ match x with
      | .inl x => component_circle (Sum.elim a c)
          (Sum.elim (fun x => component e f (.inl (b x)))
            (fun x => component e f (.inr (d x)))) (.inr x)
      | .inr x => congrArg (fun q => component _ _ (.inr q)) (component_circle e f x))

/-- The first piece maps to the first closed decomposition
(BHPW l.597–627, 728–774). -/
def leftA (x : A) : Left a b c d e f :=
  component _ _ (.inl (component a b (.inl x)))

/-- The second piece maps to the first closed decomposition
(BHPW l.597–627, 728–774). -/
def leftB (x : B) : Left a b c d e f :=
  component _ _ (.inl (component a b (.inr x)))

/-- The third piece maps to the first closed decomposition
(BHPW l.597–627, 728–774). -/
def leftC (x : C) : Left a b c d e f := component _ _ (.inr x)

/-- The complementary sewing descends to the first closed decomposition
(BHPW l.597–627, 728–774). -/
def secondToLeft : Component e f → Left a b c d e f :=
  Quot.lift (Sum.elim (leftB a b c d e f) (leftC a b c d e f))
    (fun _ _ ⟨x, hx, hy⟩ => hx ▸ hy ▸ component_circle
      (Sum.elim (fun x => component a b (.inl (c x)))
      (fun x => component a b (.inr (e x)))) (Sum.elim d f) (.inr x))

/-- Recut the second closed decomposition along the first interface
(BHPW l.597–627, 728–774). -/
def toLeft : Right a b c d e f → Left a b c d e f :=
  Quot.lift (Sum.elim (leftA a b c d e f) (secondToLeft a b c d e f))
    (fun _ _ ⟨x, hx, hy⟩ => hx ▸ hy ▸ match x with
      | .inl x => congrArg (fun q => component _ _ (.inl q)) (component_circle a b x)
      | .inr x => component_circle (Sum.elim (fun x => component a b (.inl (c x)))
      (fun x => component a b (.inr (e x)))) (Sum.elim d f) (.inl x))

/-- The two closed decompositions have canonically equivalent cut-facet
components. No component is discarded, including isolated closed facets
(BHPW l.597–627, 728–774). -/
def equiv : Left a b c d e f ≃ Right a b c d e f where
  toFun := toRight a b c d e f
  invFun := toLeft a b c d e f
  left_inv := Quot.ind (fun x => match x with
    | .inl q => Quot.ind
        (β := fun q => toLeft a b c d e f (firstToRight a b c d e f q) =
          component _ _ (.inl q))
        (fun x => match x with | .inl _ => rfl | .inr _ => rfl) q
    | .inr _ => rfl)
  right_inv := Quot.ind (fun x => match x with
    | .inl _ => rfl
    | .inr q => Quot.ind
        (β := fun q => toRight a b c d e f (secondToLeft a b c d e f q) =
          component _ _ (.inr q))
        (fun x => match x with | .inl _ => rfl | .inr _ => rfl) q)

end ExoticS4.Gl2.Blanchet.FacetGraph.Recutting
