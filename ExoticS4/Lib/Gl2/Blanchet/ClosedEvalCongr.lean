module

public import ExoticS4.Lib.Gl2.Blanchet.CircleWebGluing

/-!
# Invariance of the closed Blanchet evaluation

Identifying the bindings and connected facets of two closed prefoams preserves
the state sum of BHPW (2.23), l.730–747, provided the identifications preserve
attachments, genera, dots and the order of the two blue sides. This is the
evaluation step for comparing closures in the foam category of F l.1213–1219.

We apply this to exchanging the two inputs of whole-boundary gluing. The
Euler characteristic and boundary count comparisons allow vertices. For
a vertex-free web we obtain symmetry of the existing closed pairing.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

variable (R : Type*) [CommRing R]

namespace FacetSurface

variable {A B : Type} [Fintype A] [Fintype B] {S : FacetSurface A} {T : FacetSurface B}
    (e : A ≃ B) (f : S.Component ≃ T.Component)
    (h : ∀ a, f (S.boundary a) = T.boundary (e a))

include h in
/-- A boundary identification respecting attachment restricts to the
boundary circles of each connected facet (BHPW §2.5, l.730–747). -/
theorem boundaryCount_congr (K : S.Component) :
    S.boundaryCount K = T.boundaryCount (f K) :=
  Nat.card_congr (Equiv.subtypeEquiv e (fun a => by rw [← h, f.injective.eq_iff]))

include h in
/-- Matching the red facets and their attachments preserves the rank-one
red state (BHPW §2.5, l.710–714, 730–747). -/
theorem redState_congr (g : ∀ K, S.genus K = T.genus (f K)) :
    S.redState R = T.redState R := by
  refine Fintype.prod_equiv f _ _ fun K => ?_
  rw [g, boundaryCount_congr e f h]

include h in
/-- Matching the blue facets preserves their state coefficients after
transporting the boundary basis labels (BHPW (2.23), l.730–747). -/
theorem blueState_congr (g : ∀ K, S.genus K = T.genus (f K))
    {d : S.Component → ℕ} {d' : T.Component → ℕ} (hd : ∀ K, d K = d' (f K))
    (i : B → Fin 2) :
    S.blueState R d (i ∘ e) = T.blueState R d' i := by
  classical
  refine Fintype.prod_equiv f _ _ fun K => ?_
  rw [g, hd]
  let k : {a // S.boundary a = K} ≃ {b // T.boundary b = f K} :=
    Equiv.subtypeEquiv e (fun a => by rw [← h, f.injective.eq_iff])
  exact blueStateCoefficient_reindex R _ _ k (fun b => i b.val)

end FacetSurface

/-- Relabeling arbitrary closed prefoams preserves the full evaluation.
The binding bijection acts on both blue sides without exchanging them
(BHPW Figure 1, l.465–487, and (2.23), l.730–747). -/
theorem ClosedPrefoam.eval_congr {F G : ClosedPrefoam} (e : F.Binding ≃ G.Binding)
    (b : F.blue.Component ≃ G.blue.Component) (r : F.red.Component ≃ G.red.Component)
    (hb : ∀ s j, b (F.blue.boundary (s, j)) = G.blue.boundary (e s, j))
    (hr : ∀ s, r (F.red.boundary s) = G.red.boundary (e s))
    (gb : ∀ K, F.blue.genus K = G.blue.genus (b K))
    (gr : ∀ K, F.red.genus K = G.red.genus (r K))
    (hd : ∀ K, F.dots K = G.dots (b K)) :
    F.eval R = G.eval R := by
  classical
  unfold eval
  rw [FacetSurface.redState_congr R e r hr gr]
  apply congrArg (G.red.redState R * ·)
  let u := e.prodCongr (Equiv.refl (Fin 2))
  symm
  refine Fintype.sum_equiv (u.symm.arrowCongr (Equiv.refl (Fin 2))) _ _ fun i => ?_
  symm
  congr 1
  · exact FacetSurface.blueState_congr R u b (fun s => hb s.1 s.2) gb hd i
  · exact Fintype.prod_equiv e _ _ fun _ => rfl

namespace WebPrefoam

/-- Closed web prefoams with identified binding circles and connected
facets have equal evaluation when the ordered attachments, genera and
dots agree (BHPW l.458–487, 730–747; F l.1213–1219). -/
theorem closedEval_congr {F G : WebPrefoam emptyWeb} (e : F.BindingCircle ≃ G.BindingCircle)
    (f : ∀ red, (F.surface red).Component ≃ (G.surface red).Component)
    (h : ∀ red s j, f red ((F.surface red).boundary (.inl (s, j))) =
      (G.surface red).boundary (.inl (e s, j)))
    (g : ∀ red K, (F.surface red).genus K = (G.surface red).genus (f red K))
    (hd : ∀ K, F.dots K = G.dots (f false K)) :
    F.closedEval R = G.closedEval R :=
  ClosedPrefoam.eval_congr R (F := F.toClosedPrefoam) (G := G.toClosedPrefoam)
    e (f false) (f true) (h false) (fun s => h true s ()) (g false) (g true) hd

variable {W : BicoloredWeb} (F G : WebPrefoam W)

/-- Exchanging the prefoams transports every additive decoration on each
glued facet (BHPW l.458–487, 597–613). -/
theorem facetSum_swap (red : Bool) {M : Type*} [AddCommMonoid M]
    (f : (F.surface red).Component → M) (g : (G.surface red).Component → M)
    (K : F.GluedFacet G red) :
    F.facetSum G red f g K = G.facetSum F red g f (F.gluedFacetSwap G red K) := by
  classical
  have h (a) : F.gluedFacetSwap G red (F.facetClass G red a) =
      G.facetClass F red (Equiv.sumComm _ _ a) := by cases a <;> rfl
  let u : {a // F.facetClass G red a = K} ≃
      {b // G.facetClass F red b = F.gluedFacetSwap G red K} :=
    Equiv.subtypeEquiv (Equiv.sumComm _ _) (fun a => by
      rw [← h, (F.gluedFacetSwap G red).injective.eq_iff])
  refine Fintype.sum_equiv u _ _ ?_
  rintro ⟨a | b, _⟩ <;> rfl

/-- The interval correction to the Euler characteristic is unchanged by
exchanging the two prefoams (BHPW (2.18), l.597–613). -/
theorem gluedEdgeCount_swap (red : Bool) (K : F.GluedFacet G red) :
    F.gluedEdgeCount G red K = G.gluedEdgeCount F red (F.gluedFacetSwap G red K) := by
  classical
  unfold gluedEdgeCount
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [G.facetClass_regular F red (.inl e)]
  exact if_congr ((F.gluedFacetSwap G red).injective.eq_iff).symm rfl rfl

/-- The prescribed Euler characteristic of each glued facet is symmetric,
including for webs with vertices (BHPW (2.18), l.597–613, 728–740). -/
theorem gluedEulerChar_swap (red : Bool) (K : F.GluedFacet G red) :
    F.gluedEulerChar G red K = G.gluedEulerChar F red (F.gluedFacetSwap G red K) :=
  congrArg₂ (· - ·) (F.facetSum_swap G red (F.surface red).toNilPreFoam.eulerChar
    (G.surface red).toNilPreFoam.eulerChar K) (congrArg Nat.cast (F.gluedEdgeCount_swap G red K))

/-- The ordered binding attachments give the same number of boundary
circles on corresponding glued facets (BHPW l.458–487, 728–740). -/
theorem gluedBoundaryCount_swap (h : F.BlueCornersCompatible G)
    (red : Bool) (K : F.GluedFacet G red) :
    F.gluedBoundaryCount G h red K =
      G.gluedBoundaryCount F (h.symm F G) red (F.gluedFacetSwap G red K) := by
  refine Nat.card_congr (Equiv.subtypeEquiv
    ((F.gluedBindingSwap G).prodCongr (Equiv.refl (FacetSide red))) ?_)
  rintro ⟨k, s⟩
  exact ((F.gluedFacetSwap G red).injective.eq_iff).symm.trans
    (by rw [← F.gluedBoundary_swap G h red k s]; rfl)

/-- Genera computed by the Euler formula for the two orders of gluing
agree on corresponding facets, also in the presence of binding intervals
(BHPW l.458–487, 597–613, 728–740). -/
theorem gluedGenus_swap (h : F.BlueCornersCompatible G) (red : Bool) (K : F.GluedFacet G red)
    {g g' : ℕ}
    (hg : F.gluedEulerChar G red K = 2 - 2 * (g : ℤ) - F.gluedBoundaryCount G h red K)
    (hg' : G.gluedEulerChar F red (F.gluedFacetSwap G red K) = 2 - 2 * (g' : ℤ) -
      G.gluedBoundaryCount F (h.symm F G) red (F.gluedFacetSwap G red K)) :
    g = g' := by
  rw [F.gluedEulerChar_swap G, F.gluedBoundaryCount_swap G h] at hg
  omega

/-- Closing two prefoams along a common vertex-free web gives the same
Blanchet evaluation in either order, with all binding sides retained
(BHPW l.597–627, (2.23), l.730–747; F l.1213–1219). -/
theorem closedCircleComposite_eval_swap [IsEmpty W.Vertex] :
    (F.closedCircleComposite G).eval R = (G.closedCircleComposite F).eval R := by
  have h := F.blueCornersCompatible_of_isEmptyVertex G
  have genus (red : Bool) (K : F.GluedFacet G red) :=
    F.gluedGenus_swap G h red K
      (F.existsUnique_gluedGenus_of_isEmptyVertex G red K).exists.choose_spec
      (G.existsUnique_gluedGenus_of_isEmptyVertex F red
        (F.gluedFacetSwap G red K)).exists.choose_spec
  have attach := F.gluedBoundary_swap G h
  exact ClosedPrefoam.eval_congr R (F := F.closedCircleComposite G)
    (G := G.closedCircleComposite F) (F.gluedBindingSwap G)
    (F.gluedFacetSwap G false) (F.gluedFacetSwap G true)
    (fun s j => (attach false s j).symm) (fun s => (attach true s ()).symm)
    (genus false) (genus true) (F.facetSum_swap G false F.dots G.dots)

end WebPrefoam

end ExoticS4.Gl2.Blanchet
