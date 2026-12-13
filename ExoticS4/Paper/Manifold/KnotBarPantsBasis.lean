module

public import ExoticS4.Paper.Manifold.KnotBarPantsWords
public import ExoticS4.Topology.Pi1.StabilizedFreeBasis

/-! # Prescribed images of the knot-bar handlebody generators

X l.1513–1522 changes a stabilized free basis twice. For the finite pants
model of #2040 there are twenty unreserved nonreference vertices and seven
reserved constituent generators. The initial twenty images must generate,
and the seven reserved images must initially be trivial. This module proves
the claimed change of free basis for both knot bars. It does not construct
that initial marked handlebody or assert a genus bound on the actual bar.
-/

@[expose] public section

namespace ExoticS4.KnotBar.Pants

/-- Nonreference generator labels: twenty unreserved positions and the seven
reserved constituent generators (X l.1505–1522). -/
abbrev BasisLabel := Fin 20 ⊕ Satellite.BarGenerator

/-- The vertex associated to a handlebody generator (X l.1493–1495). -/
def basisVertex : BasisLabel → Fin 28
  | .inl a => ⟨a.val + 1, by omega⟩
  | .inr b => generatorVertex b

/-- No handlebody generator is assigned to the reference vertex
(X l.1494–1495). -/
theorem basisVertex_ne_zero : ∀ j, basisVertex j ≠ 0 := by decide

/-- The labels enumerate exactly the nonreference vertices
(X l.1493–1495). -/
noncomputable def basisVertexEquiv : BasisLabel ≃ {v : Fin 28 // v ≠ 0} :=
  Equiv.ofBijective (fun j => ⟨basisVertex j, basisVertex_ne_zero j⟩) (by decide)

/-- The standard vertex words in the free handlebody group, with the reference
vertex assigned one (X l.1493–1495). -/
noncomputable def vertexWord (v : Fin 28) : FreeGroup BasisLabel :=
  if hv : v = 0 then 1 else FreeGroup.of (basisVertexEquiv.symm ⟨v, hv⟩)

@[simp] theorem vertexWord_zero : vertexWord 0 = 1 := by simp [vertexWord]

/-- Every nonreference vertex word is its corresponding free generator
(X l.1493–1495). -/
@[simp] theorem vertexWord_basisVertex (j : BasisLabel) :
    vertexWord (basisVertex j) = FreeGroup.of j := by
  simpa only [vertexWord, dite_eq_right (basisVertex_ne_zero j),
    basisVertexEquiv, Equiv.ofBijective_apply] using
    congrArg FreeGroup.of (basisVertexEquiv.symm_apply_apply j)

/-- The oriented edge meridian word in the free handlebody group, before
changing its basis (X l.1493–1496). -/
noncomputable def cuffWord (r : Fin 78) : FreeGroup BasisLabel :=
  vertexWord (edge r).1 * (vertexWord (edge r).2)⁻¹

end ExoticS4.KnotBar.Pants

namespace ExoticS4.BarGroups.MarkedEquiv

open KnotBar KnotBar.Pants

variable {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
  (e : MarkedEquiv (Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) B)

/-- The two free-basis changes give all prescribed knot-bar vertex images.
The hypotheses are exactly the images of the old generators and seven new
stabilization generators needed in X l.1513–1522. Whether the actual splitting
admits this allocation of twenty old and seven new handles is a separate
geometric question. -/
theorem exists_knotPants_basis_images {i : Fin 2} (w : KnotPantsWords (B := B) i)
    (φ : FreeGroup BasisLabel →* B.H i.castSucc)
    (old_surjective : Function.Surjective
      (FreeGroup.lift (fun a : Fin 20 => φ (FreeGroup.of (.inl a)))))
    (reserved_trivial : ∀ b, φ (FreeGroup.of (.inr b)) = 1) :
    ∃ A : FreeGroup BasisLabel ≃* FreeGroup BasisLabel,
      ∀ j, φ (A (FreeGroup.of j)) = e.knotPantsWord w (basisVertex j) := by
  apply Pi1.StabilizedFreeBasis.exists_prescribed_images φ old_surjective
    reserved_trivial
  simpa only [basisVertex, e.knotPantsWord_generator] using e.knotGenerator_generates i

/-- The same automorphism realizes every vertex, including the reference
vertex (X l.1493–1495, 1513–1522). -/
theorem exists_knotPants_vertex_images {i : Fin 2} (w : KnotPantsWords (B := B) i)
    (φ : FreeGroup BasisLabel →* B.H i.castSucc)
    (old_surjective : Function.Surjective
      (FreeGroup.lift (fun a : Fin 20 => φ (FreeGroup.of (.inl a)))))
    (reserved_trivial : ∀ b, φ (FreeGroup.of (.inr b)) = 1) :
    ∃ A : FreeGroup BasisLabel ≃* FreeGroup BasisLabel,
      ∀ v, φ (A (vertexWord v)) = e.knotPantsWord w v := by
  obtain ⟨A, hA⟩ := e.exists_knotPants_basis_images w φ old_surjective reserved_trivial
  refine ⟨A, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, e.knotPantsWord_zero]
  · have he : basisVertex (basisVertexEquiv.symm ⟨v, hv⟩) = v :=
      congrArg Subtype.val (basisVertexEquiv.apply_symm_apply ⟨v, hv⟩)
    simpa only [vertexWord, dite_eq_right hv, he] using hA (basisVertexEquiv.symm ⟨v, hv⟩)

/-- One change of free basis realizes all 78 prescribed cuff differences at
once (X l.1493–1496, 1513–1522). This is an equation of group words, before
constructing any embedded cuffs. -/
theorem exists_knotPants_cuff_images {i : Fin 2} (w : KnotPantsWords (B := B) i)
    (φ : FreeGroup BasisLabel →* B.H i.castSucc)
    (old_surjective : Function.Surjective
      (FreeGroup.lift (fun a : Fin 20 => φ (FreeGroup.of (.inl a)))))
    (reserved_trivial : ∀ b, φ (FreeGroup.of (.inr b)) = 1) :
    ∃ A : FreeGroup BasisLabel ≃* FreeGroup BasisLabel,
      ∀ r, φ (A (cuffWord r)) =
        e.knotPantsWord w (edge r).1 * (e.knotPantsWord w (edge r).2)⁻¹ := by
  obtain ⟨A, hA⟩ := e.exists_knotPants_vertex_images w φ old_surjective reserved_trivial
  exact ⟨A, fun r => by simp only [cuffWord, map_mul, map_inv, hA]⟩

end ExoticS4.BarGroups.MarkedEquiv
