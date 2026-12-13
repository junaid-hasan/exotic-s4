module

public import ExoticS4.Lib.Gl2.Blanchet.FacetSewing

/-!
# Open prefoams with regular circle boundaries

We allow external blue and red boundary circles in the cut-surface description
of BHPW (2.23), l.702–740. Bindings are still circles: boundary webs with vertices
require binding intervals and are not included here. The state is expressed in
the tensor circle basis, and regular circle sewing contracts with the blue or
red Frobenius pairing. The connected-surface sewing identities are proved in
`FacetSewing`. These are steps toward the embedded foam category used in
F l.1213–1219, not an identification with that category.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra

/-- Cut blue and red facet surfaces with ordered circular bindings and
external regular circle boundaries. In each ordered pair `0` is positive
and `1` negative (BHPW Figure 1, l.450–479, §2.5, l.702–740;
F l.1213–1219). -/
structure OpenPrefoam (B C : Type) [Fintype B] [Fintype C] where
  /-- Internal binding circles. -/
  Binding : Type
  /-- There are finitely many internal bindings. -/
  [fintypeBinding : Fintype Binding]
  /-- The cut blue facets, including their external boundary attachments. -/
  blue : FacetSurface ((Binding × Fin 2) ⊕ B)
  /-- The cut red facets, including their external boundary attachments. -/
  red : FacetSurface (Binding ⊕ C)
  /-- Dots on blue connected components. -/
  dots : blue.Component → ℕ

attribute [instance] OpenPrefoam.fintypeBinding

variable (R : Type*) [CommRing R]

/-- Coordinates of a state on the external blue circles. The red state
space has rank one, so it needs no additional indices
(BHPW §2.5, l.702–740; F l.1213–1219). -/
abbrev CircleState (B : Type) := (B → Fin 2) → Coeff R

namespace OpenPrefoam

open Classical in
/-- The cut-surface state obtained by contracting every internal ordered
binding, retaining the external blue circle indices. All external red
circles are represented by their rank-one generator
(BHPW (2.23), l.728–740; F l.1213–1219). -/
def state {B C : Type} [Fintype B] [Fintype C]
    (F : OpenPrefoam B C) : CircleState R B := fun k =>
  F.red.redState R * ∑ i : (F.Binding × Fin 2) → Fin 2,
    F.blue.blueState R F.dots (Sum.elim i k) * ∏ s : F.Binding,
      seam R (RankTwo.basis R (i (s, 0))) (RankTwo.basis R (i (s, 1))) 1

end OpenPrefoam

/-- Sew one distinguished blue boundary circle on each state. `none`
denotes the sewing circle and `some b` a remaining boundary circle.
The contraction uses the regular blue pairing, not the binding pairing
(BHPW §2.5, l.702–740; F l.1213–1219). -/
def sewBlue {B C : Type} (f : CircleState R (Option B))
    (g : CircleState R (Option C)) : CircleState R (B ⊕ C) := fun k =>
  ∑ i : Fin 2, ∑ j : Fin 2,
    f (fun b => b.elim i (fun b => k (.inl b))) *
      g (fun c => c.elim j (fun c => k (.inr c))) *
        bluePair R (RankTwo.basis R i) (RankTwo.basis R j)

/-- Sew regular red boundary circles on two states. Since the red circle
has rank one, this is minus the external tensor product
(BHPW §2.5, l.710–714; F l.1213–1219). -/
def sewRed {B C : Type} (f : CircleState R B) (g : CircleState R C) :
    CircleState R (B ⊕ C) := fun k =>
  redPair R (f (fun b => k (.inl b))) (g (fun c => k (.inr c)))

/-- Self-sewing of two distinguished blue boundary circles. The remaining
boundary coefficients are retained (BHPW §2.5, l.702–740;
F l.1213–1219). -/
def selfSewBlue {B : Type} (f : CircleState R (Fin 2 ⊕ B)) :
    CircleState R B := fun k =>
  ∑ i : Fin 2, ∑ j : Fin 2,
    f (Sum.elim ![i, j] k) *
      bluePair R (RankTwo.basis R i) (RankTwo.basis R j)

/-- Regular blue sewing is linear in the first state. This permits
local cut-surface identities inside arbitrary finite binding contractions
(BHPW (2.23), l.728–740; F l.1213–1219). -/
theorem sewBlue_add_left {B C : Type} (f₁ f₂ : CircleState R (Option B))
    (g : CircleState R (Option C)) :
    sewBlue R (f₁ + f₂) g = sewBlue R f₁ g + sewBlue R f₂ g := by
  funext k
  simp [sewBlue, add_mul, Finset.sum_add_distrib]

/-- A connected blue facet state, in the external circle basis, retains
its genus, dots and every boundary circle (BHPW §2.5, l.702–740;
F l.1213–1219). -/
def connectedBlueState {B : Type} [Fintype B] (g d : ℕ) : CircleState R B :=
  blueStateCoefficient R g d

/-- Sewing connected blue facets along one regular boundary circle gives
the connected surface with summed genera and dots. This holds with
arbitrary remaining boundaries (BHPW §2.5, l.702–740; F l.1213–1219). -/
theorem sewBlue_connected {B C : Type} [Fintype B] [Fintype C]
    (g h d e : ℕ) :
    sewBlue R (connectedBlueState R (B := Option B) g d)
      (connectedBlueState R (B := Option C) h e) =
      connectedBlueState R (B := B ⊕ C) (g + h) (d + e) := by
  funext k
  simp only [sewBlue, connectedBlueState, blueStateCoefficient_option]
  rw [blue_sew_genus]
  simp only [blueStateCoefficient, Fintype.prod_sum_type, pow_add]
  congr 1
  ring

/-- The connected red facet state on a specified number of regular red
boundary circles. The blue boundary is empty (BHPW §2.5, l.710–714;
F l.1213–1219). -/
def connectedRedState (g b : ℕ) : CircleState R Empty :=
  fun _ => redStateCoefficient R g b

/-- Regular red sewing of connected surfaces gives the surface with summed
genera and the two sewing boundaries removed. This checks the negative
pairing on the actual connected facet coefficients
(BHPW §2.5, l.710–714; F l.1213–1219). -/
theorem sewRed_connected (g h b c : ℕ) :
    sewRed R (connectedRedState R g (b + 1))
      (connectedRedState R h (c + 1)) =
      (fun _ => redStateCoefficient R (g + h) (b + c)) := by
  exact funext (fun _ => red_sew_genus R g h b c)

end ExoticS4.Gl2.Blanchet
