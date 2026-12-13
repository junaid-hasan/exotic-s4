module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCoarsenedEdgePieces
public import ExoticS4.Lib.Gl2.Blanchet.MarkedIntervalComponents

/-!
# Untouched edge positions and the actual regular support

Identify the retained original positions with the complement of the
selected regular support, before comparing complete coarsened boundary
permutations (BHPW (2.19), l.616–620, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

/-- A selected path starting at a terminal piece has length zero
(BHPW l.616–620, 774). -/
theorem terminal_path_eq {X : Type} (p : Equiv.Perm X) (R : X → Prop)
    (t : Terminal p R) {x : Piece R} (hp : Path p R t.val x) : t.val = x :=
  hp.cases_head.elim id (fun ⟨z, hz, _⟩ => False.elim (t.property (hz.symm ▸ z.property)))

/-- Every piece reached from an initial piece can continue to the
terminal piece of the same maximal interval (BHPW l.616–620, 774). -/
theorem path_to_terminal {X : Type} [Finite X] (p : Equiv.Perm X) (R : X → Prop)
    (a : Initial p R) {x : Piece R} (hp : Path p R a.val x) :
    Path p R x (endpoints p R a).val :=
  (hp.total_of_right_unique (fun _ _ _ h₁ h₂ => Subtype.ext (h₁.symm.trans h₂))
    (endpoints_path p R a)).elim id
      (fun ht => terminal_path_eq p R (endpoints p R a) ht ▸ Relation.ReflTransGen.refl)

end ExoticS4.Gl2.Blanchet.RegularContinuation

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance retainedEdgeSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner pieces (BHPW l.616–620). -/
local instance retainedEdgeCornerFintype : Fintype (F.intervals.Segment red) :=
  Fintype.ofFinite _

/-- Every selected path retains its original edge or circle
(BHPW l.616–620, 774). -/
theorem path_regular_component {x y : Piece R}
    (hp : Path (next F red circle n) R x y) :
    (regularPieceEquiv F red circle n ⟨x.val, hR _ x.property⟩).1 =
      (regularPieceEquiv F red circle n ⟨y.val, hR _ y.property⟩).1 := by
  induction hp with
  | refl => rfl
  | @tail y z hp hs ih =>
    exact ih.trans (regular_successor_component F red circle n _ _ hs)

include hR in
/-- A selected piece on an original edge lies in a maximal interval;
no all-selected edge component is possible (BHPW l.616–620, 774). -/
theorem edge_support_has_initial (e : {e : W.Edge // W.redEdge e = red})
    (i : Fin (n (.inl e) + 1))
    (hi : R ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val) :
    ∃ a : Initial (next F red circle n) R,
      Path (next F red circle n) R a.val
        ⟨((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val, hi⟩ := by
  by_contra hn
  exact loop_ne_edge F red circle n R hR
    ((loopEquivOutside (next F red circle n) R).symm ⟨⟨_, hi⟩, hn⟩) e i rfl

include hR in
/-- Compare the original positions of both ends of a selected path
on an edge (BHPW l.616–620, 774). -/
theorem path_edge_le {x y : Piece R} (hp : Path (next F red circle n) R x y)
    (e : {e : W.Edge // W.redEdge e = red}) (i j : Fin (n (.inl e) + 1))
    (hx : x.val = ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val)
    (hy : y.val = ((regularPieceEquiv F red circle n).symm ⟨.inl e, j⟩).val) :
    i.val ≤ j.val := by
  obtain ⟨k, hk, hik⟩ := path_edge_position F red circle n R hR hp e i hx
  have he : k = j := Fin.ext (congrArg
    (fun z : (r : Regular red circle) × Fin (n r + 1) => z.2.val)
    ((regularPieceEquiv F red circle n).symm.injective (Subtype.ext (hk.symm.trans hy))))
  exact he ▸ hik

/-- A marked original edge piece is selected exactly when its position
lies in one of the constructed closed endpoint intervals
(BHPW l.616–620, 774). -/
theorem edge_support_iff_covered (e : {e : W.Edge // W.redEdge e = red})
    (i : Fin (n (.inl e) + 1)) :
    R ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val ↔
      ∃ a, (edgeIntervalEndpoints F red circle n R hR e a).1 ≤ i.val ∧
        i.val < (edgeIntervalEndpoints F red circle n R hR e a).2 := by
  constructor
  · intro hi
    obtain ⟨a, ha⟩ := edge_support_has_initial F red circle n R hR e i hi
    have hb : intervalComponent F red circle n R hR a = .inl e :=
      (path_regular_component F red circle n R hR ha).trans
        (congrArg Sigma.fst ((regularPieceEquiv F red circle n).apply_symm_apply ⟨.inl e, i⟩))
    let b : EdgeInterval F red circle n R e :=
      ⟨a, (intervalComponent_eq_iff F red circle n R hR a (.inl e)).mp hb⟩
    refine ⟨b, path_edge_le F red circle n R hR ha e _ i
      (edgeIntervalStart_spec F red circle n R e b) rfl, ?_⟩
    exact Nat.lt_succ_of_le (path_edge_le F red circle n R hR
      (path_to_terminal (next F red circle n) R a ha) e i _ rfl
      (edgeIntervalEnd_spec F red circle n R hR e b).1)
  · rintro ⟨a, hi, hj⟩
    exact path_edge_support F red circle n R hR (endpoints_path _ R a.val) e
      (edgeIntervalStart F red circle n R e a) (edgeIntervalEnd F red circle n R hR e a)
      (edgeIntervalStart_spec F red circle n R e a)
      (edgeIntervalEnd_spec F red circle n R hR e a).1 i hi (Nat.le_of_lt_succ hj)

/-- The original position labels of the retained pieces are precisely
the complement of the actual support (BHPW l.616–620, 774). -/
def edgeRetainedPositionEquiv (e : {e : W.Edge // W.redEdge e = red}) :
    EdgeRetainedPosition F red circle n R hR e ≃
      {i : Fin (n (.inl e) + 1) //
        ¬ R ((regularPieceEquiv F red circle n).symm ⟨.inl e, i⟩).val} :=
  Equiv.subtypeEquivRight (fun i =>
    not_exists.symm.trans (not_congr (edge_support_iff_covered F red circle n R hR e i)).symm)

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
