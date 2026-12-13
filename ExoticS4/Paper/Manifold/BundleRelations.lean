module

public import ExoticS4.Paper.Manifold.PathGroup
public import ExoticS4.Topology.Pi1.Lemma21

/-!
# The path identities needed for the bundle relations

Paper X l.736–745, (2.4)–(2.5). `bundleRel_of_homotopies` checks the conversion into
`Pi1.BundleRel` in the opposite of Mathlib's fundamental group. All the geometric path
identities are explicit hypotheses: this is the conversion step, not a construction of the
Artin marking or an unconditional proof of the bundle relations for `OSpace`.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace ExoticS4.KnotBar

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- Path-level (2.4)–(2.5) imply the algebraic interface in path order. The separate node and
corner hypotheses keep the two geometric sources of (2.5) visible (X l.742–743). -/
theorem bundleRel_of_homotopies (p q y b x₅ x₇ : Path x x)
    (h_q : (q.trans b).Homotopic (b.trans p))
    (h_p : (p.trans b).Homotopic (b.trans ((p.trans q).trans p.symm)))
    (h_by : (b.trans y).Homotopic (y.trans b))
    (h_node : x₇.Homotopic (x₅.trans (q.trans y)))
    (h_corner : (x₇.trans (q.trans q)).Homotopic (Path.refl x))
    (h_in : (x₇.trans y).Homotopic (y.trans x₇))
    (h_out : (x₅.trans p).Homotopic (p.trans x₅)) :
    Pi1.BundleRel (pathClass p) (pathClass q) (pathClass y) (pathClass b) (pathClass x₅) := by
  refine ⟨pathClass_conj h_q, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using pathClass_conj h_p
  · simpa [Commute, SemiconjBy] using pathClass_eq h_by
  · have e : pathClass x₇ * (pathClass q ^ 2) = 1 := by
      simpa [pow_two] using pathClass_eq h_corner
    simpa using (pathClass_eq h_node).symm.trans ((mul_eq_one_iff_eq_inv).1 e)
  · have e : pathClass x₇ = pathClass x₅ * (pathClass q * pathClass y) := by
      simpa using pathClass_eq h_node
    simpa [Commute, SemiconjBy, e] using pathClass_eq h_in
  · simpa [Commute, SemiconjBy] using pathClass_eq h_out

/-- The relations persist under inclusion into the exterior group, or under the isomorphism
that reverses all marked loops to use Mathlib's multiplication convention. -/
theorem bundleRel_map {G H : Type*} [Group G] [Group H] (f : G →* H)
    {p q y b x₅ : G} (h : Pi1.BundleRel p q y b x₅) :
    Pi1.BundleRel (f p) (f q) (f y) (f b) (f x₅) where
  braid_q := by simpa only [map_mul, map_inv] using congrArg f h.braid_q
  braid_p := by simpa only [map_mul, map_inv] using congrArg f h.braid_p
  comm_b_y := h.comm_b_y.map f
  corner := by simpa only [map_mul, map_inv, map_pow] using congrArg f h.corner
  fiber_in := by simpa only [map_mul] using h.fiber_in.map f
  fiber_out := h.fiber_out.map f

/-- In Mathlib's fundamental group the same presentation holds on the reversed marked
loops. This is the alternative to working in the opposite group (X l.736–740). -/
theorem bundleRel_inverses (p q y b x₅ : Path x x)
    (h : Pi1.BundleRel (pathClass p) (pathClass q) (pathClass y) (pathClass b) (pathClass x₅)) :
    Pi1.BundleRel (FundamentalGroup.fromPath (.mk p.symm))
      (FundamentalGroup.fromPath (.mk q.symm)) (FundamentalGroup.fromPath (.mk y.symm))
      (FundamentalGroup.fromPath (.mk b.symm)) (FundamentalGroup.fromPath (.mk x₅.symm)) := by
  exact bundleRel_map pathGroupEquiv.toMonoidHom h

end ExoticS4.KnotBar
