module

public import ExoticS4.Lib.Gl2.Blanchet.OpenPrefoam
public import ExoticS4.Lib.Gl2.Blanchet.CircleGluing

/-!
# Partial regular-circle gluing of prefoams

Sew specified blue and red boundary circles and retain every other boundary
circle, the ordered circular bindings, dots and the constructed facet genera.
This supplies partial-boundary gluing in the vertex-free case. Web vertices,
binding intervals, associativity and compatibility with the full Blanchet
contraction require further constructions
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.OpenPrefoam

variable {B C D H E J : Type} [Fintype B] [Fintype C] [Fintype D] [Fintype H]
  [Fintype E] [Fintype J]
  (F : OpenPrefoam (B ⊕ E) (C ⊕ J)) (G : OpenPrefoam (D ⊕ E) (H ⊕ J))

/-- Separate the blue sewing circles from the retained binding sides
and external circles (BHPW §2.5, l.730–740). -/
def blueSewingSurface : FacetSurface (((F.Binding × Fin 2) ⊕ B) ⊕ E) :=
  F.blue.reindexBoundary (Equiv.sumAssoc _ _ _)

/-- Separate the red sewing circles from the retained binding circles
and external circles (BHPW §2.5, l.730–740). -/
def redSewingSurface : FacetSurface ((F.Binding ⊕ C) ⊕ J) :=
  F.red.reindexBoundary (Equiv.sumAssoc _ _ _)

/-- Regroup the retained positive and negative binding sides and the
remaining external circles, preserving their labels
(BHPW l.478–487, 730–740). -/
def blueSewnBoundaryEquiv :
    ((F.Binding ⊕ G.Binding) × Fin 2) ⊕ (B ⊕ D) ≃
      ((F.Binding × Fin 2) ⊕ B) ⊕ ((G.Binding × Fin 2) ⊕ D) :=
  (Equiv.sumCongr (Equiv.sumProdDistrib _ _ _) (Equiv.refl _)).trans
    (Equiv.sumSumSumComm _ _ _ _)

/-- The actual blue cut surfaces after sewing the selected blue circles
(BHPW §2.5, l.702–740; F l.1213–1219). -/
def sewnBlue : FacetSurface (((F.Binding ⊕ G.Binding) × Fin 2) ⊕ (B ⊕ D)) :=
  (F.blueSewingSurface.sew G.blueSewingSurface).reindexBoundary (F.blueSewnBoundaryEquiv G)

/-- The actual red cut surfaces after sewing the selected red circles
(BHPW §2.5, l.702–740; F l.1213–1219). -/
def sewnRed : FacetSurface ((F.Binding ⊕ G.Binding) ⊕ (C ⊕ H)) :=
  (F.redSewingSurface.sew G.redSewingSurface).reindexBoundary
    (Equiv.sumSumSumComm _ _ _ _)

open Classical in
/-- Partial gluing along any finite selected regular circles of both
colors. The unsewn circles remain external, old binding sides keep their
order, and every original genus and dot contribution is retained
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219).
This does not include binding intervals or embedded isotopy classes. -/
def sewCircles : OpenPrefoam (B ⊕ D) (C ⊕ H) where
  Binding := F.Binding ⊕ G.Binding
  blue := F.sewnBlue G
  red := F.sewnRed G
  dots K := ∑ v : {v // F.blueSewingSurface.sewnComponent G.blueSewingSurface v = K},
    Sum.elim F.dots G.dots v.val

open Classical in
/-- Componentwise blue Euler additivity for partial regular-circle gluing,
with all remaining boundary circles retained
(BHPW §2.5, l.702–740; F l.1213–1219). -/
theorem sewCircles_blue_eulerChar
    (K : F.blueSewingSurface.SewnComponent G.blueSewingSurface) :
    (F.sewCircles G).blue.toNilPreFoam.eulerChar K =
      ∑ v : {v // F.blueSewingSurface.sewnComponent G.blueSewingSurface v = K},
        Sum.elim F.blue.toNilPreFoam.eulerChar G.blue.toNilPreFoam.eulerChar v.val := by
  have he := (F.blueSewingSurface.sew G.blueSewingSurface).reindexBoundary_eulerChar
    (F.blueSewnBoundaryEquiv G) K
  refine he.trans ((F.blueSewingSurface.sew_eulerChar G.blueSewingSurface K).trans ?_)
  exact Finset.sum_congr rfl (fun v _ => match v.val with
    | .inl K => F.blue.reindexBoundary_eulerChar (Equiv.sumAssoc _ _ _) K
    | .inr K => G.blue.reindexBoundary_eulerChar (Equiv.sumAssoc _ _ _) K)

open Classical in
/-- Componentwise red Euler additivity for the same partial gluing
(BHPW §2.5, l.710–740; F l.1213–1219). -/
theorem sewCircles_red_eulerChar
    (K : F.redSewingSurface.SewnComponent G.redSewingSurface) :
    (F.sewCircles G).red.toNilPreFoam.eulerChar K =
      ∑ v : {v // F.redSewingSurface.sewnComponent G.redSewingSurface v = K},
        Sum.elim F.red.toNilPreFoam.eulerChar G.red.toNilPreFoam.eulerChar v.val :=
  ((F.redSewingSurface.sew G.redSewingSurface).reindexBoundary_eulerChar
    (Equiv.sumSumSumComm _ _ _ _) K).trans
      ((F.redSewingSurface.sew_eulerChar G.redSewingSurface K).trans
        (Finset.sum_congr rfl (fun v _ => match v.val with
          | .inl K => F.red.reindexBoundary_eulerChar (Equiv.sumAssoc _ _ _) K
          | .inr K => G.red.reindexBoundary_eulerChar (Equiv.sumAssoc _ _ _) K)))

/-- Partial regular-circle gluing neither discards nor creates dots
(BHPW l.458–464, 597–613; F l.1213–1219). -/
theorem sewCircles_sum_dots :
    (∑ K, (F.sewCircles G).dots K) = ∑ a, F.dots a + ∑ b, G.dots b := by
  classical
  exact (Fintype.sum_fiberwise (F.blueSewingSurface.sewnComponent G.blueSewingSurface)
    (Sum.elim F.dots G.dots)).trans (Fintype.sum_sum_type (Sum.elim F.dots G.dots))

end ExoticS4.Gl2.Blanchet.OpenPrefoam
