module

public import ExoticS4.Paper.Manifold.KnotBarPantsWords
public import ExoticS4.Topology.Pi1.StabilizedFreeBasis

/-! # Prescribed images of the knot-bar handlebody generators

X l.1513–1522 changes a stabilized free basis twice. For the finite pants
model there are `20 + n` unreserved nonreference vertices and seven
reserved constituent generators. The initial unreserved images must generate,
and the seven reserved images must initially be trivial. This module proves
the claimed change of free basis for both knot bars. It does not construct
that initial marked handlebody or assert a genus bound on the actual bar.
-/

@[expose] public section

namespace ExoticS4.KnotBar.Pants.Seed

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

end ExoticS4.KnotBar.Pants.Seed

namespace ExoticS4.KnotBar.Pants

/-- Old positions and the seven reserved stabilization positions
(X 1503–1522). The old rank is `20 + n`. -/
abbrev BasisLabel (n : ℕ) := (Fin 20 ⊕ Fin n) ⊕ Satellite.BarGenerator

/-- Reorder labels to retain the original nonreference vertices
(X 1493–1504). -/
def basisShuffle (n : ℕ) : BasisLabel n ≃ Seed.BasisLabel ⊕ Fin n :=
  ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumComm _ _))).trans (Equiv.sumAssoc _ _ _).symm

/-- Nonreference vertices split into original and added vertices
(X 1493–1504). -/
def nonreferenceEquiv (n : ℕ) :
    {v : Vertex n // v ≠ .inl 0} ≃ {v : Fin 28 // v ≠ 0} ⊕ Fin n where
  toFun v := match v with
    | ⟨.inl a,h⟩ => .inl ⟨a, fun ha => h (congrArg Sum.inl ha)⟩
    | ⟨.inr a,_⟩ => .inr a
  invFun v := match v with
    | .inl a => ⟨.inl a.val, fun h => a.property (Sum.inl.inj h)⟩
    | .inr a => ⟨.inr a, Sum.inr_ne_inl⟩
  left_inv := by rintro ⟨a | a,h⟩ <;> rfl
  right_inv := by rintro (a | a) <;> rfl

/-- Every nonreference vertex is exactly one free basis position
(X 1493–1504). -/
noncomputable def basisVertexEquiv (n : ℕ) :
    BasisLabel n ≃ {v : Vertex n // v ≠ .inl 0} :=
  (basisShuffle n).trans ((Equiv.sumCongr Seed.basisVertexEquiv (Equiv.refl _)).trans
    (nonreferenceEquiv n).symm)

/-- Vertex associated to a handlebody basis generator (X 1493–1495). -/
noncomputable def basisVertex {n : ℕ} (j : BasisLabel n) : Vertex n :=
  (basisVertexEquiv n j).val

/-- No basis position is the reference vertex (X 1494–1495). -/
theorem basisVertex_ne_zero {n : ℕ} (j : BasisLabel n) : basisVertex j ≠ .inl 0 :=
  (basisVertexEquiv n j).property

/-- The reserved basis positions are exactly the constituent generators
(X 1505–1522). -/
theorem basisVertex_reserved {n : ℕ} (j : Satellite.BarGenerator) :
    basisVertex (n := n) (.inr j) = generatorVertex j := rfl

/-- The standard free word at each vertex (X 1493–1495). -/
noncomputable def vertexWord {n : ℕ} (v : Vertex n) : FreeGroup (BasisLabel n) :=
  if hv : v = .inl 0 then 1 else FreeGroup.of ((basisVertexEquiv n).symm ⟨v,hv⟩)

@[simp] theorem vertexWord_zero (n : ℕ) : vertexWord (n := n) (.inl 0) = 1 := by
  simp [vertexWord]

/-- Nonreference words give the free basis (X 1493–1495). -/
@[simp] theorem vertexWord_basisVertex {n : ℕ} (j : BasisLabel n) :
    vertexWord (basisVertex j) = FreeGroup.of j := by
  rw [vertexWord, dite_eq_right (basisVertex_ne_zero j)]
  exact congrArg FreeGroup.of ((basisVertexEquiv n).symm_apply_apply j)

/-- The edge meridian word for arbitrary genus (X 1493–1504). -/
noncomputable def cuffWord {n : ℕ} (r : Edge n) : FreeGroup (BasisLabel n) :=
  vertexWord (edge r).1 * (vertexWord (edge r).2)⁻¹

end ExoticS4.KnotBar.Pants

namespace ExoticS4.BarGroups.MarkedEquiv

open KnotBar KnotBar.Pants

variable {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
  (e : MarkedEquiv (Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) B)

/-- The two free-basis changes give all prescribed knot-bar vertex images.
The hypotheses are exactly the images of the old generators and seven new
stabilization generators needed in X l.1513–1522. Whether the actual splitting
admits this allocation of `20 + n` old and seven new handles is a separate
geometric question. -/
theorem exists_knotPants_basis_images {n : ℕ} {i : Fin 2} (w : KnotPantsWords (B := B) n i)
    (φ : FreeGroup (BasisLabel n) →* B.H i.castSucc)
    (old_surjective : Function.Surjective
      (FreeGroup.lift (fun a : (Fin 20 ⊕ Fin n) => φ (FreeGroup.of (.inl a)))))
    (reserved_trivial : ∀ b, φ (FreeGroup.of (.inr b)) = 1) :
    ∃ A : FreeGroup (BasisLabel n) ≃* FreeGroup (BasisLabel n),
      ∀ j, φ (A (FreeGroup.of j)) = e.knotPantsWord w (basisVertex j) := by
  apply Pi1.StabilizedFreeBasis.exists_prescribed_images φ old_surjective
    reserved_trivial
  simpa only [basisVertex_reserved, e.knotPantsWord_generator] using e.knotGenerator_generates i

/-- The same automorphism realizes every vertex, including the reference
vertex (X l.1493–1495, 1513–1522). -/
theorem exists_knotPants_vertex_images {n : ℕ} {i : Fin 2} (w : KnotPantsWords (B := B) n i)
    (φ : FreeGroup (BasisLabel n) →* B.H i.castSucc)
    (old_surjective : Function.Surjective
      (FreeGroup.lift (fun a : (Fin 20 ⊕ Fin n) => φ (FreeGroup.of (.inl a)))))
    (reserved_trivial : ∀ b, φ (FreeGroup.of (.inr b)) = 1) :
    ∃ A : FreeGroup (BasisLabel n) ≃* FreeGroup (BasisLabel n),
      ∀ v, φ (A (vertexWord v)) = e.knotPantsWord w v := by
  obtain ⟨A, hA⟩ := e.exists_knotPants_basis_images w φ old_surjective reserved_trivial
  refine ⟨A, fun v => ?_⟩
  by_cases hv : v = .inl 0
  · simp [hv, e.knotPantsWord_zero]
  · have he : basisVertex ((basisVertexEquiv n).symm ⟨v, hv⟩) = v :=
      congrArg Subtype.val ((basisVertexEquiv n).apply_symm_apply ⟨v, hv⟩)
    simpa only [vertexWord, dite_eq_right hv, he] using hA ((basisVertexEquiv n).symm ⟨v, hv⟩)

/-- One change of free basis realizes all prescribed cuff differences at
once (X l.1493–1496, 1513–1522). This is an equation of group words, before
constructing any embedded cuffs. -/
theorem exists_knotPants_cuff_images {n : ℕ} {i : Fin 2} (w : KnotPantsWords (B := B) n i)
    (φ : FreeGroup (BasisLabel n) →* B.H i.castSucc)
    (old_surjective : Function.Surjective
      (FreeGroup.lift (fun a : (Fin 20 ⊕ Fin n) => φ (FreeGroup.of (.inl a)))))
    (reserved_trivial : ∀ b, φ (FreeGroup.of (.inr b)) = 1) :
    ∃ A : FreeGroup (BasisLabel n) ≃* FreeGroup (BasisLabel n),
      ∀ r, φ (A (cuffWord r)) =
        e.knotPantsWord w (edge r).1 * (e.knotPantsWord w (edge r).2)⁻¹ := by
  obtain ⟨A, hA⟩ := e.exists_knotPants_vertex_images w φ old_surjective reserved_trivial
  exact ⟨A, fun r => by simp only [cuffWord, map_mul, map_inv, hA]⟩

end ExoticS4.BarGroups.MarkedEquiv
