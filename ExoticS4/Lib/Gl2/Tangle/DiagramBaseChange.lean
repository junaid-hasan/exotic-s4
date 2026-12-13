/-
Scalar base change for tangle diagrams, contexts, and Morse events.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.ReducedHomBaseChange
public import ExoticS4.Lib.Gl2.Tangle.Movie.VacuumHomology

/-!
# Base change for tangle diagrams and Morse events

For a field extension `K → L`, the foam functor `foamCatFunctor K L P C` commutes strictly
with single-term complexes, crossing complexes, planar tensor products, regluing, reindexing,
and quantum shifts, yielding strict base change for `Diagram`, `DiagramContext`, and `Morse`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.BaseChange

open CategoryTheory TensorProduct Equiv
open scoped ExoticS4.Gl2.Tangle.BaseChange Web

set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L]
variable {R : Type} [CommRing R] [Algebra K R] [Invertible (2 : R)]
variable (P : Pigments R)

/-! ### Complex equality and generator compatibility -/

/-- Two complexes sharing the same index type are equal when their object families, degrees, and
differentials agree entrywise. -/
theorem cx_eq_of_same_idx {A : Type*} [Category A] [Preadditive A]
    {ι : Type} [Fintype ι] {X₁ X₂ : ι → A} {deg₁ deg₂ : ι → ℤ}
    {d₁ : (⟨ι, X₁⟩ : Mat_ A) ⟶ ⟨ι, X₁⟩} {d₂ : (⟨ι, X₂⟩ : Mat_ A) ⟶ ⟨ι, X₂⟩}
    {h₁ h₂ h₃ h₄}
    (hX : X₁ = X₂) (hdeg : deg₁ = deg₂)
    (hd : ∀ i j, HEq (d₁ i j) (d₂ i j)) :
    (⟨⟨ι, X₁⟩, deg₁, d₁, h₁, h₂⟩ : Cx A) = ⟨⟨ι, X₂⟩, deg₂, d₂, h₃, h₄⟩ := by
  subst hX
  subst hdeg
  congr 1
  funext i j
  exact eq_of_heq (hd i j)

/-- Conjugating a chain map by `eqToIso` between complexes with identical underlying `Mat_` agrees
with any chain map having the same underlying matrix. -/
theorem eqToIso_conj_eq {A : Type*} [Category A] [Preadditive A]
    {X Y : Mat_ A} {degX₁ degX₂ : X.ι → ℤ} {degY₁ degY₂ : Y.ι → ℤ}
    {dX₁ dX₂ : X ⟶ X} {dY₁ dY₂ : Y ⟶ Y} {hx₁ hx₂ hx₃ hx₄ hy₁ hy₂ hy₃ hy₄}
    (hX : (⟨X, degX₁, dX₁, hx₁, hx₂⟩ : Cx A) = ⟨X, degX₂, dX₂, hx₃, hx₄⟩)
    (hY : (⟨Y, degY₁, dY₁, hy₁, hy₂⟩ : Cx A) = ⟨Y, degY₂, dY₂, hy₃, hy₄⟩)
    (φ : (⟨X, degX₂, dX₂, hx₃, hx₄⟩ : Cx A) ⟶ ⟨Y, degY₂, dY₂, hy₃, hy₄⟩)
    (ψ : (⟨X, degX₁, dX₁, hx₁, hx₂⟩ : Cx A) ⟶ ⟨Y, degY₁, dY₁, hy₁, hy₂⟩)
    (hf : φ.f = ψ.f) :
    (eqToIso hX).hom ≫ φ ≫ (eqToIso hY).inv = ψ := by
  cases hX
  cases hY
  simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
  exact Cx.Hom.ext hf

theorem foamCatFunctor_saddle {C : Type} (X : FoamCat P K C) {a a' : X.E} (h : a ≠ a') :
    (foamCatFunctor K L P C).map (X.saddle h) = (objBC K L P C X).saddle h :=
  Subtype.ext (includeRightMat_saddleMat (K := K) (L := L) P X.web a a')

theorem foamCatFunctor_birth {C : Type} (X : FoamCat P K C) :
    (foamCatFunctor K L P C).map X.birth = (objBC K L P C X).birth :=
  Subtype.ext (includeRightMat_birthMat (K := K) (L := L) P X.web)

theorem foamCatFunctor_death {C : Type} (X : FoamCat P K C) :
    (foamCatFunctor K L P C).map X.death = (objBC K L P C X).death :=
  Subtype.ext (includeRightMat_deathMat (K := K) (L := L) P X.web)

theorem foamCatFunctor_tensorHom {C₁ C₂ : Type} {X X' : FoamCat P K C₁} {Y Y' : FoamCat P K C₂}
    (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    (foamCatFunctor K L P (C₁ ⊕ C₂)).map (FoamCat.tensorHom φ ψ) =
      FoamCat.tensorHom ((foamCatFunctor K L P C₁).map φ) ((foamCatFunctor K L P C₂).map ψ) :=
  Subtype.ext (includeRightMat_tmul (K := K) (L := L) φ.val ψ.val)

theorem foamCatFunctor_reindex {C C' : Type} (f : C' ↪ C) {X Y : FoamCat P K C} (φ : X ⟶ Y) :
    (foamCatFunctor K L P C').map ((FoamCat.reindex f).map φ) =
      (FoamCat.reindex f).map ((foamCatFunctor K L P C).map φ) := by
  apply Subtype.ext
  change includeRightMat (K := K) (L := L) ((X.web.reindex f).proj ⬝ φ.val) =
    (X.web.reindex f).proj ⬝ includeRightMat (K := K) (L := L) φ.val
  rw [includeRightMat_mul, includeRightMat_proj]

theorem foamCatFunctor_reglue {C : Type} (θ : Perm C) {X Y : FoamCat P K C} (φ : X ⟶ Y) :
    (foamCatFunctor K L P C).map ((FoamCat.reglue θ).map φ) =
      (FoamCat.reglue θ).map ((foamCatFunctor K L P C).map φ) := rfl

theorem cxBC_single {C : Type} (X : FoamCat P K C) (n : ℤ) :
    Cx.single (objBC K L P C X) n = (cxBC K L P C).obj (Cx.single X n) := by
  apply cx_eq_of_same_idx rfl rfl
  intro _ _
  exact heq_of_eq ((foamCatFunctor K L P C).map_zero (X := X) (Y := X)).symm

theorem cxBC_twoTerm {C : Type} {X Y : FoamCat P K C} (f : X ⟶ Y) (n : ℤ) :
    Cx.twoTerm ((foamCatFunctor K L P C).map f) n = (cxBC K L P C).obj (Cx.twoTerm f n) := by
  have hX : (fun b : Bool => bif b then objBC K L P C Y else objBC K L P C X) =
      (fun b : Bool => objBC K L P C (bif b then Y else X)) := by
    funext b; cases b <;> rfl
  apply cx_eq_of_same_idx hX rfl
  intro i j
  cases i <;> cases j
  · exact heq_of_eq ((foamCatFunctor K L P C).map_zero (X := X) (Y := X)).symm
  · exact HEq.rfl
  · exact heq_of_eq ((foamCatFunctor K L P C).map_zero (X := Y) (Y := X)).symm
  · exact heq_of_eq ((foamCatFunctor K L P C).map_zero (X := Y) (Y := Y)).symm

theorem cxBC_matId {C : Type} (K₁ : Cx (FoamCat P K C)) (i j : K₁.X.ι) :
    (𝟙 ((cxBC K L P C).obj K₁).X : Mat_.Hom _ _) i j =
      (foamCatFunctor K L P C).map ((𝟙 K₁.X : Mat_.Hom _ _) i j) := by
  by_cases h : i = j
  · subst h
    rw [Mat_.id_apply_self, Mat_.id_apply_self]
    exact ((foamCatFunctor K L P C).map_id (K₁.X.X i)).symm
  · rw [Mat_.id_apply_of_ne ((cxBC K L P C).obj K₁).X i j h,
      Mat_.id_apply_of_ne K₁.X i j h, Functor.map_zero]

theorem cxBC_tensor {C₁ C₂ : Type} (K₁ : Cx (FoamCat P K C₁)) (K₂ : Cx (FoamCat P K C₂)) :
    FoamCat.tensor.tensor ((cxBC K L P C₁).obj K₁) ((cxBC K L P C₂).obj K₂) =
      (cxBC K L P (C₁ ⊕ C₂)).obj (FoamCat.tensor.tensor K₁ K₂) := by
  apply cx_eq_of_same_idx rfl rfl
  intro p q
  let p₁ : K₁.X.ι := p.1
  let p₂ : K₂.X.ι := p.2
  let q₁ : K₁.X.ι := q.1
  let q₂ : K₂.X.ι := q.2
  apply heq_of_eq
  have hid₂ : (𝟙 ((cxBC K L P C₂).obj K₂).X : Mat_.Hom _ _) p₂ q₂ =
      (foamCatFunctor K L P C₂).map ((𝟙 K₂.X : Mat_.Hom _ _) p₂ q₂) :=
    cxBC_matId K L P K₂ p₂ q₂
  have hsgn₁ : ((cxBC K L P C₁).obj K₁).sgn p₁ q₁ =
      (foamCatFunctor K L P C₁).map (K₁.sgn p₁ q₁) := by
    change ((K₁.deg p₁).negOnePow : ℤ) • (𝟙 ((cxBC K L P C₁).obj K₁).X : Mat_.Hom _ _) p₁ q₁ =
      (foamCatFunctor K L P C₁).map (((K₁.deg p₁).negOnePow : ℤ) • (𝟙 K₁.X : Mat_.Hom _ _) p₁ q₁)
    rw [cxBC_matId K L P K₁ p₁ q₁, Functor.map_zsmul]
  change FoamCat.tensorHom (((cxBC K L P C₁).obj K₁).d p₁ q₁)
        ((𝟙 ((cxBC K L P C₂).obj K₂).X : Mat_.Hom _ _) p₂ q₂) +
      FoamCat.tensorHom (((cxBC K L P C₁).obj K₁).sgn p₁ q₁)
        (((cxBC K L P C₂).obj K₂).d p₂ q₂) =
    (foamCatFunctor K L P (C₁ ⊕ C₂)).map
      (FoamCat.tensorHom (K₁.d p₁ q₁) ((𝟙 K₂.X : Mat_.Hom _ _) p₂ q₂) +
        FoamCat.tensorHom (K₁.sgn p₁ q₁) (K₂.d p₂ q₂))
  rw [hid₂, hsgn₁, Functor.map_add, foamCatFunctor_tensorHom, foamCatFunctor_tensorHom]
  rfl

theorem cxBC_reglue {C : Type} (θ : Perm C) (K₁ : Cx (FoamCat P K C)) :
    (Cx.map (FoamCat.reglue θ)).obj ((cxBC K L P C).obj K₁) =
      (cxBC K L P C).obj ((Cx.map (FoamCat.reglue θ)).obj K₁) := by
  apply cx_eq_of_same_idx rfl rfl
  intro _ _
  exact HEq.rfl

theorem cxBC_reindex {C C' : Type} (f : C' ↪ C) (K₁ : Cx (FoamCat P K C)) :
    (Cx.map (FoamCat.reindex f)).obj ((cxBC K L P C).obj K₁) =
      (cxBC K L P C').obj ((Cx.map (FoamCat.reindex f)).obj K₁) := by
  apply cx_eq_of_same_idx rfl rfl
  intro i j
  exact heq_of_eq (foamCatFunctor_reindex K L P f (K₁.d i j)).symm

theorem shiftCx_cxBC {C : Type} (q : ℤ) (K₁ : Cx (FoamCat P K C)) :
    (FoamCat.shiftCx q).obj ((cxBC K L P C).obj K₁) =
      (cxBC K L P C).obj ((FoamCat.shiftCx q).obj K₁) := by
  apply cx_eq_of_same_idx rfl rfl
  intro _ _
  exact HEq.rfl

/-- Base change preserves the empty-disk vacuum complex on the nose. -/
theorem vacuum_eq :
    Diagram.vacuum (P := P.baseChange K L) (k := L) =
      (cxBC K L P Empty).obj (Diagram.vacuum (P := P) (k := K)) :=
  cxBC_single K L P (MovieTool.BentMorse.empty 0) 0

/-! ### Diagram, context, and Morse base change -/

/-- Transport a formal tangle diagram along scalar extension. -/
def diagramBC {C : Type} : Diagram P K C → Diagram (P.baseChange K L) L C
  | .flat X => .flat (objBC K L P C X)
  | .positive X a b h => .positive (objBC K L P C X) a b h
  | .negative X a b h => .negative (objBC K L P C X) a b h
  | .tensor D E => .tensor (diagramBC D) (diagramBC E)
  | .reglue θ D => .reglue θ (diagramBC D)
  | .close f D => .close f (diagramBC D)

/-- Inverse phantom transport of a formal tangle diagram back to `K`. -/
def diagramUnBC {C : Type} : Diagram (P.baseChange K L) L C → Diagram P K C
  | .flat X => .flat (objUnBC K L P C X)
  | .positive X a b h => .positive (objUnBC K L P C X) a b h
  | .negative X a b h => .negative (objUnBC K L P C X) a b h
  | .tensor D E => .tensor (diagramUnBC D) (diagramUnBC E)
  | .reglue θ D => .reglue θ (diagramUnBC D)
  | .close f D => .close f (diagramUnBC D)

omit [Invertible (2 : R)] in
theorem diagramUnBC_diagramBC {C : Type} (D : Diagram P K C) :
    diagramUnBC K L P (diagramBC K L P D) = D := by
  induction D with
  | flat X => rfl
  | positive X a b h => rfl
  | negative X a b h => rfl
  | tensor D E ihD ihE => simp [diagramBC, diagramUnBC, ihD, ihE]
  | reglue θ D ih => simp [diagramBC, diagramUnBC, ih]
  | close f D ih => simp [diagramBC, diagramUnBC, ih]

omit [Invertible (2 : R)] in
theorem diagramBC_diagramUnBC {C : Type} (D : Diagram (P.baseChange K L) L C) :
    diagramBC K L P (diagramUnBC K L P D) = D := by
  induction D with
  | flat X => rfl
  | positive X a b h => rfl
  | negative X a b h => rfl
  | tensor D E ihD ihE => simp [diagramBC, diagramUnBC, ihD, ihE]
  | reglue θ D ih => simp [diagramBC, diagramUnBC, ih]
  | close f D ih => simp [diagramBC, diagramUnBC, ih]

/-- Base change of a diagram computes the exact base-changed complex. -/
theorem diagramBC_complex {C : Type} (D : Diagram P K C) :
    (diagramBC K L P D).complex = (cxBC K L P C).obj D.complex := by
  induction D with
  | flat X => exact cxBC_single K L P X 0
  | positive X a b h =>
    change Cx.twoTerm ((objBC K L P _ (X.shiftBy (-1))).saddle h) (-1) =
      (cxBC K L P _).obj (Cx.twoTerm ((X.shiftBy (-1)).saddle h) (-1))
    rw [← foamCatFunctor_saddle K L P (X.shiftBy (-1)) h]
    exact cxBC_twoTerm K L P ((X.shiftBy (-1)).saddle h) (-1)
  | negative X a b h =>
    change Cx.twoTerm ((objBC K L P _ X).saddle h) 0 =
      (cxBC K L P _).obj (Cx.twoTerm (X.saddle h) 0)
    rw [← foamCatFunctor_saddle K L P X h]
    exact cxBC_twoTerm K L P (X.saddle h) 0
  | tensor D E ihD ihE =>
    change FoamCat.tensor.tensor (diagramBC K L P D).complex (diagramBC K L P E).complex = _
    rw [ihD, ihE]
    exact cxBC_tensor K L P D.complex E.complex
  | reglue θ D ih =>
    change (Cx.map (FoamCat.reglue θ)).obj (diagramBC K L P D).complex = _
    rw [ih]
    exact cxBC_reglue K L P θ D.complex
  | close f D ih =>
    change (Cx.map (FoamCat.reindex f)).obj (diagramBC K L P D).complex = _
    rw [ih]
    exact cxBC_reindex K L P f D.complex

/-- Canonical equality isomorphism `(diagramBC D).complex ≅ (cxBC).obj D.complex`. -/
def diagramComplexIso {C : Type} (D : Diagram P K C) :
    (diagramBC K L P D).complex ≅ (cxBC K L P C).obj D.complex :=
  eqToIso (diagramBC_complex K L P D)

/-- Transport a chain map between diagram complexes along scalar base change. -/
def bcMap {C : Type} {D E : Diagram P K C} (φ : D.complex ⟶ E.complex) :
    (diagramBC K L P D).complex ⟶ (diagramBC K L P E).complex :=
  (diagramComplexIso K L P D).hom ≫ (cxBC K L P C).map φ ≫ (diagramComplexIso K L P E).inv

theorem bcMap_id {C : Type} (D : Diagram P K C) :
    bcMap K L P (𝟙 D.complex) = 𝟙 (diagramBC K L P D).complex := by
  simp [bcMap]

theorem bcMap_comp {C : Type} {D E F : Diagram P K C}
    (φ : D.complex ⟶ E.complex) (ψ : E.complex ⟶ F.complex) :
    bcMap K L P (φ ≫ ψ) = bcMap K L P φ ≫ bcMap K L P ψ := by
  simp [bcMap, Functor.map_comp, Category.assoc]

theorem bcMap_homotopic {C : Type} {D E : Diagram P K C} {φ ψ : D.complex ⟶ E.complex}
    (h : Cx.Homotopic φ ψ) : Cx.Homotopic (bcMap K L P φ) (bcMap K L P ψ) :=
  ((h.map (foamCatFunctor K L P C)).comp_left (diagramComplexIso K L P E).inv).comp_right
    (diagramComplexIso K L P D).hom

/-- Transport a homotopy equivalence between diagram complexes along scalar base change. -/
def bcHEquiv {C : Type} {D E : Diagram P K C} (e : Cx.HEquiv D.complex E.complex) :
    Cx.HEquiv (diagramBC K L P D).complex (diagramBC K L P E).complex where
  hom := bcMap K L P e.hom
  inv := bcMap K L P e.inv
  hom_inv := by
    rw [← bcMap_comp, ← bcMap_id]
    exact bcMap_homotopic K L P e.hom_inv
  inv_hom := by
    rw [← bcMap_comp, ← bcMap_id]
    exact bcMap_homotopic K L P e.inv_hom

omit [Invertible (2 : R)] in
theorem diagramBC_crossings {C : Type} (D : Diagram P K C) :
    (diagramBC K L P D).crossings = D.crossings := by
  induction D with
  | flat _ => rfl
  | positive _ _ _ _ => rfl
  | negative _ _ _ _ => rfl
  | tensor D E ihD ihE => simp [diagramBC, Diagram.crossings, ihD, ihE]
  | reglue _ D ih => exact ih
  | close _ D ih => exact ih

omit [Invertible (2 : R)] in
theorem diagramUnBC_crossings {C : Type} (D : Diagram (P.baseChange K L) L C) :
    (diagramUnBC K L P D).crossings = D.crossings := by
  have h := diagramBC_crossings K L P (diagramUnBC K L P D)
  rw [diagramBC_diagramUnBC] at h
  exact h.symm

theorem fin_addCases_congr {α : Type*} {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    {f : Fin m → α} {f' : Fin m' → α} {g : Fin n → α} {g' : Fin n' → α}
    (hf : ∀ i, f i = f' (i.cast hm)) (hg : ∀ j, g j = g' (j.cast hn)) (i : Fin (m + n)) :
    Fin.addCases (motive := fun _ => α) f g i =
      Fin.addCases (motive := fun _ => α) f' g' (i.cast (by rw [hm, hn])) := by
  subst hm; subst hn
  refine Fin.addCases
    (motive := fun x =>
      Fin.addCases (motive := fun _ => α) f g x = Fin.addCases (motive := fun _ => α) f' g' x)
    (fun a => by simp [Fin.addCases_left, hf a])
    (fun b => by simp [Fin.addCases_right, hg b]) i

omit [Invertible (2 : R)] in
theorem diagramBC_crossingSign {C : Type} (D : Diagram P K C)
    (i : Fin (diagramBC K L P D).crossings) :
    Movie.Diagram.crossingSign (diagramBC K L P D) i =
      Movie.Diagram.crossingSign D (i.cast (diagramBC_crossings K L P D)) := by
  induction D with
  | flat _ => exact Fin.elim0 i
  | positive _ _ _ _ => rfl
  | negative _ _ _ _ => rfl
  | tensor D E ihD ihE =>
    exact fin_addCases_congr (diagramBC_crossings K L P D) (diagramBC_crossings K L P E) ihD ihE i
  | reglue _ D ih => exact ih i
  | close _ D ih => exact ih i

/-- Transport a one-hole diagram context along scalar base change. -/
def contextBC {C D : Type} :
    DiagramContext P K C D → DiagramContext (P.baseChange K L) L C D
  | .hole => .hole
  | .left H E => .left (contextBC H) (diagramBC K L P E)
  | .right E H => .right (diagramBC K L P E) (contextBC H)
  | .reglue θ H => .reglue θ (contextBC H)
  | .close f H => .close f (contextBC H)

/-- Inverse phantom transport of a one-hole diagram context back to `K`. -/
def contextUnBC {C D : Type} :
    DiagramContext (P.baseChange K L) L C D → DiagramContext P K C D
  | .hole => .hole
  | .left H E => .left (contextUnBC H) (diagramUnBC K L P E)
  | .right E H => .right (diagramUnBC K L P E) (contextUnBC H)
  | .reglue θ H => .reglue θ (contextUnBC H)
  | .close f H => .close f (contextUnBC H)

omit [Invertible (2 : R)] in
theorem contextUnBC_contextBC {C D : Type} (H : DiagramContext P K C D) :
    contextUnBC K L P (contextBC K L P H) = H := by
  induction H with
  | hole => rfl
  | left H E ih => simp [contextBC, contextUnBC, ih, diagramUnBC_diagramBC]
  | right E H ih => simp [contextBC, contextUnBC, ih, diagramUnBC_diagramBC]
  | reglue θ H ih => simp [contextBC, contextUnBC, ih]
  | close f H ih => simp [contextBC, contextUnBC, ih]

omit [Invertible (2 : R)] in
theorem contextBC_contextUnBC {C D : Type} (H : DiagramContext (P.baseChange K L) L C D) :
    contextBC K L P (contextUnBC K L P H) = H := by
  induction H with
  | hole => rfl
  | left H E ih => simp [contextBC, contextUnBC, ih, diagramBC_diagramUnBC]
  | right E H ih => simp [contextBC, contextUnBC, ih, diagramBC_diagramUnBC]
  | reglue θ H ih => simp [contextBC, contextUnBC, ih]
  | close f H ih => simp [contextBC, contextUnBC, ih]

omit [Invertible (2 : R)] in
theorem contextBC_plug {C D : Type} (H : DiagramContext P K C D) (X : Diagram P K C) :
    (contextBC K L P H).plug (diagramBC K L P X) = diagramBC K L P (H.plug X) := by
  induction H with
  | hole => rfl
  | left H E ih => simp [contextBC, DiagramContext.plug, diagramBC, ih]
  | right E H ih => simp [contextBC, DiagramContext.plug, diagramBC, ih]
  | reglue θ H ih => simp [contextBC, DiagramContext.plug, diagramBC, ih]
  | close f H ih => simp [contextBC, DiagramContext.plug, diagramBC, ih]

omit [Invertible (2 : R)] in
theorem contextBC_plug_unBC {C D : Type} (H : DiagramContext P K C D)
    (X' : Diagram (P.baseChange K L) L C) :
    diagramBC K L P (H.plug (diagramUnBC K L P X')) = (contextBC K L P H).plug X' := by
  rw [← contextBC_plug, diagramBC_diagramUnBC]

theorem cxBC_map_tensorMap {C₁ C₂ : Type} {K₁ K₁' : Cx (FoamCat P K C₁)}
    {K₂ K₂' : Cx (FoamCat P K C₂)} (φ : K₁ ⟶ K₁') (ψ : K₂ ⟶ K₂') :
    (eqToIso (cxBC_tensor K L P K₁ K₂)).hom ≫
        (cxBC K L P (C₁ ⊕ C₂)).map (FoamCat.tensor.tensorMap φ ψ) ≫
        (eqToIso (cxBC_tensor K L P K₁' K₂')).inv =
      FoamCat.tensor.tensorMap ((cxBC K L P C₁).map φ) ((cxBC K L P C₂).map ψ) := by
  apply eqToIso_conj_eq (cxBC_tensor K L P K₁ K₂) (cxBC_tensor K L P K₁' K₂')
  apply Mat_.hom_ext
  intro p q
  exact foamCatFunctor_tensorHom K L P (φ.f p.1 q.1) (ψ.f p.2 q.2)

theorem cxBC_map_reglue {C : Type} (θ : Perm C) {K₁ K₂ : Cx (FoamCat P K C)} (φ : K₁ ⟶ K₂) :
    (eqToIso (cxBC_reglue K L P θ K₁)).hom ≫
        (cxBC K L P C).map ((Cx.map (FoamCat.reglue θ)).map φ) ≫
        (eqToIso (cxBC_reglue K L P θ K₂)).inv =
      (Cx.map (FoamCat.reglue θ)).map ((cxBC K L P C).map φ) :=
  eqToIso_conj_eq (cxBC_reglue K L P θ K₁) (cxBC_reglue K L P θ K₂) _ _ rfl

theorem cxBC_map_reindex {C C' : Type} (f : C' ↪ C) {K₁ K₂ : Cx (FoamCat P K C)} (φ : K₁ ⟶ K₂) :
    (eqToIso (cxBC_reindex K L P f K₁)).hom ≫
        (cxBC K L P C').map ((Cx.map (FoamCat.reindex f)).map φ) ≫
        (eqToIso (cxBC_reindex K L P f K₂)).inv =
      (Cx.map (FoamCat.reindex f)).map ((cxBC K L P C).map φ) := by
  apply eqToIso_conj_eq (cxBC_reindex K L P f K₁) (cxBC_reindex K L P f K₂)
  apply Mat_.hom_ext
  intro i j
  exact foamCatFunctor_reindex K L P f (φ.f i j)

theorem tensorMap_eqToIso {A B D : Type*} [Category A] [Category B] [Category D]
    [Preadditive A] [Preadditive B] [Preadditive D] (T : Pairing A B D)
    {K₁ K₁' K₂ K₂' : Cx A} {L₁ L₁' L₂ L₂' : Cx B}
    (h₁ : K₁ = K₁') (h₂ : K₂ = K₂') (g₁ : L₁ = L₁') (g₂ : L₂ = L₂')
    (φ : K₁' ⟶ K₂') (ψ : L₁' ⟶ L₂') :
    T.tensorMap ((eqToIso h₁).hom ≫ φ ≫ (eqToIso h₂).inv)
        ((eqToIso g₁).hom ≫ ψ ≫ (eqToIso g₂).inv) =
      (eqToIso (by rw [h₁, g₁])).hom ≫ T.tensorMap φ ψ ≫ (eqToIso (by rw [h₂, g₂])).inv := by
  subst h₁; subst h₂; subst g₁; subst g₂
  simp

theorem functor_map_eqToIso {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {X X' Y Y' : A} (hX : X = X') (hY : Y = Y') (f : X' ⟶ Y') :
    F.map ((eqToIso hX).hom ≫ f ≫ (eqToIso hY).inv) =
      (eqToIso (congrArg F.obj hX)).hom ≫ F.map f ≫ (eqToIso (congrArg F.obj hY)).inv := by
  subst hX; subst hY
  simp

theorem contextBC_map {C D : Type} (H : DiagramContext P K C D) {X Y : Diagram P K C}
    (φ : X.complex ⟶ Y.complex) :
    (eqToIso (congrArg Diagram.complex (contextBC_plug K L P H X))).hom ≫
        bcMap K L P (H.map φ) ≫
        (eqToIso (congrArg Diagram.complex (contextBC_plug K L P H Y))).inv =
      (contextBC K L P H).map (bcMap K L P φ) := by
  induction H with
  | hole =>
    change (𝟙 _) ≫ bcMap K L P φ ≫ (𝟙 _) = bcMap K L P φ
    simp only [Category.id_comp, Category.comp_id]
  | left H E ih =>
    dsimp only [contextBC, DiagramContext.map]
    rw [← ih]
    have hE : 𝟙 (diagramBC K L P E).complex =
        (eqToIso (diagramBC_complex K L P E)).hom ≫ (cxBC K L P _).map (𝟙 E.complex) ≫
          (eqToIso (diagramBC_complex K L P E)).inv := by
      simp
    rw [hE]
    have hX : ((contextBC K L P H).plug (diagramBC K L P X)).complex =
        (cxBC K L P _).obj (H.plug X).complex :=
      (congrArg Diagram.complex (contextBC_plug K L P H X)).trans
        (diagramBC_complex K L P (H.plug X))
    have hY : ((contextBC K L P H).plug (diagramBC K L P Y)).complex =
        (cxBC K L P _).obj (H.plug Y).complex :=
      (congrArg Diagram.complex (contextBC_plug K L P H Y)).trans
        (diagramBC_complex K L P (H.plug Y))
    have hleft : (eqToIso (congrArg Diagram.complex (contextBC_plug K L P H X))).hom ≫
          bcMap K L P (H.map φ) ≫
          (eqToIso (congrArg Diagram.complex (contextBC_plug K L P H Y))).inv =
        (eqToIso hX).hom ≫ (cxBC K L P _).map (H.map φ) ≫ (eqToIso hY).inv := by
      simp [bcMap, diagramComplexIso, Category.assoc]
    rw [hleft, tensorMap_eqToIso FoamCat.tensor hX hY (diagramBC_complex K L P E)
      (diagramBC_complex K L P E), ← cxBC_map_tensorMap K L P (H.map φ) (𝟙 E.complex)]
    simp [bcMap, diagramComplexIso, Category.assoc]
  | right E H ih =>
    dsimp only [contextBC, DiagramContext.map]
    rw [← ih]
    have hE : 𝟙 (diagramBC K L P E).complex =
        (eqToIso (diagramBC_complex K L P E)).hom ≫ (cxBC K L P _).map (𝟙 E.complex) ≫
          (eqToIso (diagramBC_complex K L P E)).inv := by
      simp
    rw [hE]
    have hX : ((contextBC K L P H).plug (diagramBC K L P X)).complex =
        (cxBC K L P _).obj (H.plug X).complex :=
      (congrArg Diagram.complex (contextBC_plug K L P H X)).trans
        (diagramBC_complex K L P (H.plug X))
    have hY : ((contextBC K L P H).plug (diagramBC K L P Y)).complex =
        (cxBC K L P _).obj (H.plug Y).complex :=
      (congrArg Diagram.complex (contextBC_plug K L P H Y)).trans
        (diagramBC_complex K L P (H.plug Y))
    have hright : (eqToIso (congrArg Diagram.complex (contextBC_plug K L P H X))).hom ≫
          bcMap K L P (H.map φ) ≫
          (eqToIso (congrArg Diagram.complex (contextBC_plug K L P H Y))).inv =
        (eqToIso hX).hom ≫ (cxBC K L P _).map (H.map φ) ≫ (eqToIso hY).inv := by
      simp [bcMap, diagramComplexIso, Category.assoc]
    rw [hright, tensorMap_eqToIso FoamCat.tensor (diagramBC_complex K L P E)
      (diagramBC_complex K L P E) hX hY, ← cxBC_map_tensorMap K L P (𝟙 E.complex) (H.map φ)]
    simp [bcMap, diagramComplexIso, Category.assoc]
  | reglue θ H ih =>
    dsimp only [contextBC, DiagramContext.map]
    rw [← ih]
    have hX : ((contextBC K L P H).plug (diagramBC K L P X)).complex =
        (cxBC K L P _).obj (H.plug X).complex :=
      (congrArg Diagram.complex (contextBC_plug K L P H X)).trans
        (diagramBC_complex K L P (H.plug X))
    have hY : ((contextBC K L P H).plug (diagramBC K L P Y)).complex =
        (cxBC K L P _).obj (H.plug Y).complex :=
      (congrArg Diagram.complex (contextBC_plug K L P H Y)).trans
        (diagramBC_complex K L P (H.plug Y))
    have hmid : (eqToIso (congrArg Diagram.complex (contextBC_plug K L P H X))).hom ≫
          bcMap K L P (H.map φ) ≫
          (eqToIso (congrArg Diagram.complex (contextBC_plug K L P H Y))).inv =
        (eqToIso hX).hom ≫ (cxBC K L P _).map (H.map φ) ≫ (eqToIso hY).inv := by
      simp [bcMap, diagramComplexIso, Category.assoc]
    rw [hmid, functor_map_eqToIso (Cx.map (FoamCat.reglue θ)) hX hY,
      ← cxBC_map_reglue K L P θ (H.map φ)]
    simp only [bcMap, diagramComplexIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
      Category.assoc, eqToHom_trans]
  | close f H ih =>
    dsimp only [contextBC, DiagramContext.map]
    rw [← ih]
    have hX : ((contextBC K L P H).plug (diagramBC K L P X)).complex =
        (cxBC K L P _).obj (H.plug X).complex :=
      (congrArg Diagram.complex (contextBC_plug K L P H X)).trans
        (diagramBC_complex K L P (H.plug X))
    have hY : ((contextBC K L P H).plug (diagramBC K L P Y)).complex =
        (cxBC K L P _).obj (H.plug Y).complex :=
      (congrArg Diagram.complex (contextBC_plug K L P H Y)).trans
        (diagramBC_complex K L P (H.plug Y))
    have hmid : (eqToIso (congrArg Diagram.complex (contextBC_plug K L P H X))).hom ≫
          bcMap K L P (H.map φ) ≫
          (eqToIso (congrArg Diagram.complex (contextBC_plug K L P H Y))).inv =
        (eqToIso hX).hom ≫ (cxBC K L P _).map (H.map φ) ≫ (eqToIso hY).inv := by
      simp [bcMap, diagramComplexIso, Category.assoc]
    rw [hmid, functor_map_eqToIso (Cx.map (FoamCat.reindex f)) hX hY,
      ← cxBC_map_reindex K L P f (H.map φ)]
    simp [bcMap, diagramComplexIso, Category.assoc]

/-- Transport an elementary Morse event along scalar base change. -/
def morseBC {C : Type} {D E : Diagram P K C} :
    Morse D E → Morse (diagramBC K L P D) (diagramBC K L P E)
  | .birth X => .birth (objBC K L P C X)
  | .death X => .death (objBC K L P C X)
  | .saddle X a b h => .saddle (objBC K L P C X) a b h

/-- Inverse phantom transport of an elementary Morse event back to `K`. -/
def morseUnBC {C : Type} {D E : Diagram (P.baseChange K L) L C} :
    Morse D E → Morse (diagramUnBC K L P D) (diagramUnBC K L P E)
  | .birth X => .birth (objUnBC K L P C X)
  | .death X => .death (objUnBC K L P C X)
  | .saddle X a b h => .saddle (objUnBC K L P C X) a b h

omit [Invertible (2 : R)] in
theorem morseUnBC_morseBC {C : Type} {D E : Diagram P K C} (m : Morse D E) :
    HEq (morseUnBC K L P (morseBC K L P m)) m := by
  cases m <;> exact HEq.rfl

theorem morseBC_singleMap {C : Type} {X Y : FoamCat P K C} (f : X ⟶ Y) :
    bcMap K L P (D := Diagram.flat X) (E := Diagram.flat Y) (Cx.singleMap f 0) =
      Cx.singleMap ((foamCatFunctor K L P C).map f) 0 :=
  eqToIso_conj_eq (cxBC_single K L P X 0) (cxBC_single K L P Y 0) _ _ rfl

theorem morseBC_map {C : Type} {D E : Diagram P K C} (m : Morse D E) :
    (morseBC K L P m).map = bcMap K L P m.map := by
  cases m with
  | birth X =>
    rw [morseBC, Morse.map, FoamCat.birthMap, Morse.map, FoamCat.birthMap,
      morseBC_singleMap, foamCatFunctor_birth]
  | death X =>
    rw [morseBC, Morse.map, FoamCat.deathMap, Morse.map, FoamCat.deathMap,
      morseBC_singleMap, foamCatFunctor_death]
  | saddle X a b h =>
    rw [morseBC, Morse.map, FoamCat.saddleMap, Morse.map, FoamCat.saddleMap,
      morseBC_singleMap, foamCatFunctor_saddle]

end ExoticS4.Gl2.Tangle.BaseChange
