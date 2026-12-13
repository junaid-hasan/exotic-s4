/-
Abelianization of group presentations with prescribed exponent sums (F lines 3563–3567).
-/
module

public import Mathlib
public import ExoticS4.Paper.LoopSurgery.LaurentFactor

/-!
# Abelianization of presentations with prescribed exponent sums

Paper F, Section 6, lines 3563–3567, uses the convention that `A j i` is the coefficient
of the `j`th generator in the class of the `i`th surgery circle. Thus the columns of the
paper's matrix are the exponent vectors of the relators, and the abelianization is
`ℤ^r ⧸ A ℤ^r`.

Given arbitrary relator words with these exponent vectors,
`abelianizationPresentationOfExponentSums` computes their presented group's abelianization
as `CokerTranspose Aᵀ`, which is `ℤ^r ⧸ A ℤ^r`. Given also `det A ≠ 0`,
`natCard_abelianization_of_exponentSums` computes its cardinality as `|det A|`.

For the calculation we first use an auxiliary presentation whose `j`th relator is the
ordered word `∏ᵢ xᵢ ^ B j i`. Its exponent vectors are the rows of `B`, and
`abelianizationMatrixPresentation` identifies its abelianization with `CokerTranspose B`.
These ordered words need not be the words of a geometric surgery presentation. Only their
exponent sums are used in the comparison with arbitrary relators.

The manifolds, their fundamental groups, the surgery presentation of those groups and the
identification of first homology with abelianization remain outside this file. No geometric
fundamental group or homology group is defined here. This supplies the algebraic calculation
used in F lines 3565–3567, given the relators and their exponent sums.
-/

@[expose] public noncomputable section

namespace ExoticS4.LoopSurgery

open Finsupp Matrix

variable {M : Type*} [AddCommGroup M] {ι : Type*} {r : ℕ} (rels : Set (FreeAddGroup ι))

/-- The `j`th auxiliary matrix relator: the word `∏ᵢ xᵢ ^ (A j i)` in the free additive group on the
generators, in increasing order of `i`. These are auxiliary words, not geometric relators. -/
def matrixRelator (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) : FreeAddGroup (Fin r) :=
  ((List.finRange r).map fun i => (A j i) • FreeAddGroup.of i).sum

/-- The abelianized `j`-th matrix relator, as an element of the free abelian group on the
generators: the class of the relator in `AddGroup.Abelianization (FreeAddGroup (Fin r))`,
identified with `FreeAddCommGroup (Fin r)`. -/
def matrixRelAbelianized (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) :
    FreeAddCommGroup (Fin r) :=
  @Finset.sum (Fin r) (FreeAddCommGroup (Fin r)) _ Finset.univ
    (fun i => (A j i) • FreeAddCommGroup.of i)

/-- The set of auxiliary relators: one per matrix row. -/
def matrixRelators (A : Matrix (Fin r) (Fin r) ℤ) : Set (FreeAddGroup (Fin r)) :=
  Set.range (matrixRelator A)

/-- The exponent vector of the `j`-th matrix relator: the `j`-th row of `A`, as a finsupp. -/
def matrixExponentVector (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) : Fin r →₀ ℤ :=
  ∑ i, (A j i) • Finsupp.single i (1 : ℤ)

/-- The set of exponent vectors of the matrix relators: the rows of `A`. -/
def matrixRelExponentSet (A : Matrix (Fin r) (Fin r) ℤ) : Set (Fin r →₀ ℤ) :=
  Set.range (matrixExponentVector A)

/-- The abelianization of a presented additive group, as the quotient of the free abelian group
on the generators by the image of the normal closure of the relators. -/
def abelianizationPresentedAddGroup :
    AddGroup.Abelianization (PresentedAddGroup rels) ≃+
      AddGroup.Abelianization (FreeAddGroup ι) ⧸
        AddSubgroup.map (AddGroup.Abelianization.of (G := FreeAddGroup ι))
          (AddSubgroup.normalClosure rels) :=
  AddGroup.Abelianization.quotientAddEquiv (AddSubgroup.normalClosure rels)

/-- The image of the normal closure of the relators in the abelianization of the free group is
the normal closure of the images of the relators. -/
theorem map_normalClosure_of :
    AddSubgroup.map (AddGroup.Abelianization.of (G := FreeAddGroup ι))
        (AddSubgroup.normalClosure rels) =
      AddSubgroup.normalClosure
        ((AddGroup.Abelianization.of (G := FreeAddGroup ι)) '' rels) :=
  AddSubgroup.map_normalClosure rels _ (AddGroup.Abelianization.surjective_of _)

/-- The abelianization of a presented additive group is the free abelian group on the generators
modulo the normal closure of the images of the relators. -/
def abelianizationPresentedAddGroupQuotient :
    AddGroup.Abelianization (PresentedAddGroup rels) ≃+
      AddGroup.Abelianization (FreeAddGroup ι) ⧸
        AddSubgroup.normalClosure
          ((AddGroup.Abelianization.of (G := FreeAddGroup ι)) '' rels) :=
  (abelianizationPresentedAddGroup rels).trans <|
    QuotientAddGroup.congr _ _ (AddEquiv.refl _) (by
      rw [map_normalClosure_of rels]
      ext x; simp)

/-- `AddGroup.Abelianization.of` of the `j`-th matrix relator is the sum of the generators
with coefficients the `j`-th row of `A`. -/
theorem of_matrixRelator (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) :
    AddGroup.Abelianization.of (G := FreeAddGroup (Fin r)) (matrixRelator A j) =
      ∑ i, (A j i) • (FreeAddCommGroup.of i : FreeAddCommGroup (Fin r)) := by
  unfold matrixRelator
  rw [AddMonoidHom.map_list_sum, List.map_map]
  rw [← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- Given a matrix `A`, the auxiliary presentation with one generator per column and
one ordered relator per row (F lines 3565–3566, with the matrix transposed). -/
abbrev matrixPresentation (A : Matrix (Fin r) (Fin r) ℤ) : Type :=
  PresentedAddGroup (matrixRelators A)

/-- The exponents of the matrix relators are the rows of `A`, under
`Finsupp.toFreeAddCommGroup`. -/
theorem matrixRelAbelianized_eq_toFreeAddCommGroup (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) :
    matrixRelAbelianized A j = Finsupp.toFreeAddCommGroup (matrixExponentVector A j) := by
  simp [matrixRelAbelianized, matrixExponentVector, Finsupp.toFreeAddCommGroup]

/-- In the commutative target, the normal closure of the abelianized relators is the closure. -/
theorem normalClosure_abelianized_eq_closure (A : Matrix (Fin r) (Fin r) ℤ) :
    AddSubgroup.normalClosure
        ((AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' matrixRelators A) =
      AddSubgroup.closure
        ((AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' matrixRelators A) :=
  AddSubgroup.normalClosure_eq_closure _

/-- The image of the relators under abelianization, written as a set of finsupp
vectors: it is the image of the rows of `A`. -/
theorem image_matrixRelators_eq (A : Matrix (Fin r) (Fin r) ℤ) :
    (AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' matrixRelators A =
      Finsupp.toFreeAddCommGroup '' matrixRelExponentSet A := by
  ext y
  constructor
  · rintro ⟨w, ⟨j, rfl⟩, rfl⟩
    refine ⟨matrixExponentVector A j, ⟨j, rfl⟩, ?_⟩
    exact (matrixRelAbelianized_eq_toFreeAddCommGroup A j).symm.trans
      (of_matrixRelator A j).symm
  · rintro ⟨v, ⟨j, rfl⟩, rfl⟩
    refine ⟨matrixRelator A j, ⟨j, rfl⟩, ?_⟩
    refine ((matrixRelAbelianized_eq_toFreeAddCommGroup A j).symm.trans
      (of_matrixRelator A j).symm).symm

/-- The rows of `A` generate the relation lattice. -/
theorem relationLattice_eq_span_rows (A : Matrix (Fin r) (Fin r) ℤ) :
    relationLattice A = Submodule.span ℤ (Set.range fun j => A j) := by
  rw [relationLattice, exponentMap, Matrix.range_mulVecLin, Matrix.col_transpose]
  rfl

/-- The additive subgroup underlying the `ℤ`-span of a set is the closure of that set. -/
theorem span_toAddSubgroup_eq_closure (s : Set M) :
    (Submodule.span ℤ s).toAddSubgroup = AddSubgroup.closure s := by
  apply le_antisymm
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x h => exact AddSubgroup.subset_closure h
    | zero => exact zero_mem _
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | smul n x hx ih => exact zsmul_mem ih n
  · intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | neg x hx ih => exact neg_mem ih

/-- The rows of `A` are the images of the exponent vectors under the canonical linear
equivalence `Fin r →₀ ℤ ≃ₗ[ℤ] (Fin r → ℤ)`. -/
theorem range_eq_image_exponentVectors (A : Matrix (Fin r) (Fin r) ℤ) :
    Set.range A =
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)) '' matrixRelExponentSet A := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨matrixExponentVector A j, ⟨j, rfl⟩, ?_⟩
    ext i
    change (matrixExponentVector A j) i = A j i
    rw [matrixExponentVector, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  · rintro ⟨w, ⟨j, rfl⟩, rfl⟩
    refine ⟨j, funext fun i => ?_⟩
    change A j i = (matrixExponentVector A j) i
    rw [matrixExponentVector, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]

/-- The image of the image of the exponent vectors is the set of exponent vectors, for the
`Finsupp ↔ FreeAddCommGroup` round trip. -/
theorem toFinsupp_image_toFreeAddCommGroup (s : Set (Fin r →₀ ℤ)) :
    (⇑FreeAddCommGroup.toFinsupp) '' (⇑Finsupp.toFreeAddCommGroup '' s) = s := by
  ext v
  constructor
  · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    rwa [FreeAddCommGroup.toFinsupp_toFreeAddCommGroup]
  · intro hv
    exact ⟨Finsupp.toFreeAddCommGroup v, ⟨v, hv, rfl⟩,
      FreeAddCommGroup.toFinsupp_toFreeAddCommGroup v⟩

/-- The image of the matrix relators under `toFinsupp ∘ Abelianization.of` is the set of
exponent vectors, written via `matrixRelExponentSet`. -/
theorem toFinsupp_image_matrixRelators (A : Matrix (Fin r) (Fin r) ℤ) :
    (⇑FreeAddCommGroup.toFinsupp) ''
        ((AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' matrixRelators A) =
      matrixRelExponentSet A := by
  have h₂ : (⇑FreeAddCommGroup.toFinsupp) ''
        ((AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' matrixRelators A) =
      (⇑FreeAddCommGroup.toFinsupp) ''
        (Finsupp.toFreeAddCommGroup '' matrixRelExponentSet A) :=
    congrArg (Set.image (⇑FreeAddCommGroup.toFinsupp)) (image_matrixRelators_eq A)
  rw [h₂]
  exact toFinsupp_image_toFreeAddCommGroup _

/-- Given a matrix `A`, the auxiliary ordered-relator presentation has abelianization
`CokerTranspose A`, namely `ℤ^r ⧸ Aᵀ ℤ^r`. The matrix convention here is the transpose
of F Section 6, lines 3565–3566; this does not identify a geometric fundamental group. -/
noncomputable def abelianizationMatrixPresentation (A : Matrix (Fin r) (Fin r) ℤ) :
    AddGroup.Abelianization (matrixPresentation A) ≃+ CokerTranspose A := by
  let e₁ : AddGroup.Abelianization (FreeAddGroup (Fin r)) ≃+ (Fin r →₀ ℤ) :=
    FreeAddCommGroup.equivFinsupp (Fin r)
  let e₂ : (Fin r →₀ ℤ) ≃+ (Fin r → ℤ) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv
  have h₁ := abelianizationPresentedAddGroupQuotient (matrixRelators A)
  rw [normalClosure_abelianized_eq_closure A] at h₁
  have h₂ : (AddSubgroup.closure
        ((AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' matrixRelators A)).map
        (e₁ : AddGroup.Abelianization (FreeAddGroup (Fin r)) →+ (Fin r →₀ ℤ)) =
      AddSubgroup.closure (matrixRelExponentSet A) := by
    rw [AddMonoidHom.map_closure]
    congr 1
    exact toFinsupp_image_matrixRelators A
  have h₃ : (AddSubgroup.closure (matrixRelExponentSet A)).map
        (e₂ : (Fin r →₀ ℤ) →+ (Fin r → ℤ)) =
      (relationLattice A).toAddSubgroup := by
    have h4 : (e₂ : (Fin r →₀ ℤ) →+ (Fin r → ℤ)) '' matrixRelExponentSet A =
        Set.range A := (range_eq_image_exponentVectors A).symm
    rw [AddMonoidHom.map_closure, h4, ← span_toAddSubgroup_eq_closure,
      relationLattice_eq_span_rows]
  exact (h₁.trans (QuotientAddGroup.congr _ _ e₁ h₂)).trans
    (QuotientAddGroup.congr _ _ e₂ h₃)

/-- Given `det A ≠ 0`, the auxiliary matrix presentation has abelianization of cardinality
`|det A|` (F Section 6, lines 3566–3567). -/
theorem natCard_abelianization_matrixPresentation (A : Matrix (Fin r) (Fin r) ℤ) (hA : A.det ≠ 0) :
    Nat.card (AddGroup.Abelianization (matrixPresentation A)) = A.det.natAbs := by
  rw [Nat.card_congr (abelianizationMatrixPresentation A).toEquiv, natCard_cokerTranspose hA]

/-- Given relator words whose exponent sums are the columns of `A`, their presented group's
abelianization is `ℤ^r ⧸ A ℤ^r` (F Section 6, lines 3565–3566). The words and their exponent
sums are inputs; identification with the surgery fundamental group is additional topology. -/
def abelianizationPresentationOfExponentSums (A : Matrix (Fin r) (Fin r) ℤ)
    (w : Fin r → FreeAddGroup (Fin r))
    (h : ∀ j, AddGroup.Abelianization.of (G := FreeAddGroup (Fin r)) (w j) =
      ∑ i, (A i j) • (FreeAddCommGroup.of i : FreeAddCommGroup (Fin r))) :
    AddGroup.Abelianization (PresentedAddGroup (Set.range w)) ≃+ CokerTranspose Aᵀ := by
  have himage :
      (AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' Set.range w =
        (AddGroup.Abelianization.of (G := FreeAddGroup (Fin r))) '' matrixRelators Aᵀ := by
    simp only [matrixRelators, ← Set.range_comp]
    congr 1
    funext j
    exact (h j).trans (of_matrixRelator Aᵀ j).symm
  have e := abelianizationPresentedAddGroupQuotient (Set.range w)
  rw [himage] at e
  exact (e.trans (abelianizationPresentedAddGroupQuotient (matrixRelators Aᵀ)).symm).trans
    (abelianizationMatrixPresentation Aᵀ)

/-- Given relator words with the column exponent sums of `A` and `det A ≠ 0`, their
presented group's abelianization has `|det A|` elements (F Section 6, lines 3565–3567). -/
theorem natCard_abelianization_of_exponentSums (A : Matrix (Fin r) (Fin r) ℤ)
    (w : Fin r → FreeAddGroup (Fin r))
    (h : ∀ j, AddGroup.Abelianization.of (G := FreeAddGroup (Fin r)) (w j) =
      ∑ i, (A i j) • (FreeAddCommGroup.of i : FreeAddCommGroup (Fin r)))
    (hA : A.det ≠ 0) :
    Nat.card (AddGroup.Abelianization (PresentedAddGroup (Set.range w))) = A.det.natAbs := by
  rw [Nat.card_congr (abelianizationPresentationOfExponentSums A w h).toEquiv]
  simpa only [Matrix.det_transpose] using
    natCard_cokerTranspose (A := Aᵀ) (Matrix.det_transpose A ▸ hA)

end ExoticS4.LoopSurgery
