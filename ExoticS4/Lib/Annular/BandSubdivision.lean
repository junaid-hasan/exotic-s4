module

public import ExoticS4.Lib.Annular.CutCoherence
public import ExoticS4.Lib.Gl2.Tangle.Movie.CutStrands

/-!
# Unit cylinders for planar bands

The identity band in F 245–266 and 354–374 is a parallel cylinder. Its composition
with a cut web subdivides the seam arcs. We construct its comparison using finite
subdivision cylinders (F 1272–1283), with no equality of raw arc presentations.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle Equiv
open scoped Web

section Cuts

variable {C B E : Type} [Fintype B]

open scoped Classical in
/-- The finite set of cuts selected by an embedding of the seam endpoints. -/
def seamCuts (j : B ↪ C) : Finset C := Finset.univ.map j

/-- The selected cuts retain their original endpoint labels. -/
def seamCutLabels (j : B ↪ C) : B ≃ seamCuts j :=
  Equiv.ofBijective (fun b => ⟨j b, Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩)
    ⟨fun _ _ h => j.injective (congrArg Subtype.val h), fun c => by
      rcases Finset.mem_map.mp c.property with ⟨b, _, h⟩
      exact ⟨b, Subtype.ext h⟩⟩

@[simp] theorem seamCutLabels_val (j : B ↪ C) (b : B) :
    ((seamCutLabels j b : seamCuts j) : C) = j b := rfl

/-- Insert one arc at each selected endpoint, retaining the endpoint labels. -/
def cutWeb (W : Web C E) (j : B ↪ C) (outer : C → Bool) : Web C (B ⊕ E) :=
  (W.cutStrands (seamCuts j) outer).relabel
    (sumCongr (seamCutLabels j).symm (Equiv.refl E))

/-- The new arc is followed by the original incoming arc at that endpoint. -/
theorem cutWeb_next_new (W : Web C E) (j : B ↪ C) (outer : C → Bool) (b : B) :
    (cutWeb W j outer).next (.inl b) = .inr (W.next (W.out (j b))) := by
  rfl

/-- The original outgoing arc is followed by the new arc. -/
theorem cutWeb_next_out (W : Web C E) (j : B ↪ C) (outer : C → Bool) (b : B) :
    (cutWeb W j outer).next (.inr (W.out (j b))) = .inl b := by
  simpa [cutWeb, Web.relabel_next] using congrArg
    (sumCongr (seamCutLabels j).symm (Equiv.refl E))
    (W.cutStrands_next_out (seamCuts j) outer (seamCutLabels j b))

/-- Arcs away from the selected outgoing ends keep their successors. -/
theorem cutWeb_next_away (W : Web C E) (j : B ↪ C) (outer : C → Bool) (p : E)
    (hp : ∀ b, W.out (j b) ≠ p) :
    (cutWeb W j outer).next (.inr p) = .inr (W.next p) := by
  refine (congrArg (sumCongr (seamCutLabels j).symm (Equiv.refl E))
    (W.cutStrands_next_of_notMem (seamCuts j) outer ?_))
  exact fun ⟨c, h⟩ => hp ((seamCutLabels j).symm c)
    ((congrArg W.out (congrArg Subtype.val ((seamCutLabels j).apply_symm_apply c))).trans h)

/-- Moving the exterior end onto the inserted arc. -/
theorem cutWeb_out_new (W : Web C E) (j : B ↪ C) (outer : C → Bool) (b : B)
    (ho : outer (j b) = true) : (cutWeb W j outer).out (j b) = .inl b := by
  exact (congrArg (sumCongr (seamCutLabels j).symm (Equiv.refl E))
    (W.cutStrands_out_inl (seamCuts j) outer (seamCutLabels j b).property ho)).trans
      (congrArg Sum.inl ((seamCutLabels j).symm_apply_apply b))

/-- Fixing the exterior end when the arc is inserted on its incoming side. -/
theorem cutWeb_out_old (W : Web C E) (j : B ↪ C) (outer : C → Bool) (c : C)
    (ho : ¬ (c ∈ seamCuts j ∧ outer c = true)) :
    (cutWeb W j outer).out c = .inr (W.out c) := by
  exact congrArg (sumCongr (seamCutLabels j).symm (Equiv.refl E))
    (W.cutStrands_out_inr (seamCuts j) outer ho)

/-- The old arc continued by each inserted arc. -/
def cutWebSource (W : Web C E) (j : B ↪ C) (outer : C → Bool) : B ⊕ E → E
  | .inl b => if outer (j b) then W.out (j b) else W.next (W.out (j b))
  | .inr p => p

/-- Relabelling the inserted cuts preserves the colour pullback. -/
theorem cutWebSource_labels (W : Web C E) (j : B ↪ C) (outer : C → Bool) :
    W.cutStrandsSource (seamCuts j) outer = cutWebSource W j outer ∘
      sumCongr (seamCutLabels j).symm (Equiv.refl E) := by
  apply (Equiv.eq_comp_symm (sumCongr (seamCutLabels j) (Equiv.refl E)) _ _).mpr
  exact funext fun x => by cases x <;> rfl

end Cuts

section Foam

variable {C B : Type} [Fintype B]
  {R : Type} [CommRing R] {P : Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

open scoped Classical in
/-- Insert arcs at the specified boundary cuts in the actual foam category. -/
def cutFoam (X : FoamCat P k C) (j : B ↪ C) (outer : C → Bool) : FoamCat P k C :=
  ⟨B ⊕ X.E, cutWeb X.web j outer, X.shift⟩

/-- Boundary subdivision is a finite composite of explicit foam cylinders,
with its matrix determined by the continued old arc colours (F 1272–1283). -/
theorem exists_cutFoam (X : FoamCat P k C) (j : B ↪ C) (outer : C → Bool) :
    ∃ r : FoamCat.WebRecut X (cutFoam X j outer),
      FoamCat.IsPullback r.iso.hom (cutWebSource X.web j outer) ∧
      ∀ σ, X.web.Adm σ → (cutWeb X.web j outer).Adm
        (σ ∘ cutWebSource X.web j outer) := by
  classical
  obtain ⟨r, hr, ha⟩ := X.exists_cutStrands (seamCuts j) outer
  rw [cutWebSource_labels] at hr ha
  let e := sumCongr (seamCutLabels j).symm (Equiv.refl X.E)
  have he : (X.cutStrands (seamCuts j) outer).relabel e = cutFoam X j outer := rfl
  refine ⟨r.then ((FoamCat.WebRecut.relabel _ e).then (.identify he)), ?_, ?_⟩
  · exact hr.relabel e he ha
  · exact fun σ h => (Web.relabel_adm _).mpr (ha σ h)

/-- The identity cylinder pulls back colours by the identity. -/
theorem identity_isPullback (X : FoamCat P k C) : FoamCat.IsPullback (𝟙 X) id := by
  intro σ τ
  change (X.web.proj σ τ : R) = _
  by_cases h : σ = τ
  · subst h
    simp [Web.proj_apply_self]
  · simp [Web.proj_apply_ne X.web h, Web.chi, Ne.symm h]

variable {D : Type}

omit [Fintype B] in
/-- Stacking subdivision cylinders pulls back the two colourings separately. -/
theorem map_isPullback {X X' : FoamCat P k (C ⊕ B)}
    {Y Y' : FoamCat P k (B ⊕ D)} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {m : X'.E → X.E} {n : Y'.E → Y.E}
    (hf : FoamCat.IsPullback f m) (hg : FoamCat.IsPullback g n) :
    FoamCat.IsPullback (map f g) (Sum.map m n) := by
  intro σ τ
  rw [map_val_apply, hf, hg, Web.chi_mul_chi, Web.chi_mul_chi]
  exact Web.chi_congr ⟨fun h => ⟨h.1, funext fun x => match x with
    | .inl x => congrFun h.2.1.2 x
    | .inr x => congrFun h.2.2.2 x⟩,
    fun ⟨ha, ht⟩ => ⟨ha, ⟨web_adm_left ha, congrArg (fun t => t ∘ Sum.inl) ht⟩,
      web_adm_right ha, congrArg (fun t => t ∘ Sum.inr) ht⟩⟩

/-- A subdivision matrix carries every admissible source colouring to an
admissible target colouring whenever the coefficient ring is nonzero. -/
theorem pullback_admissible [Nontrivial R] {X Y : FoamCat P k C} {f : X ⟶ Y}
    {m : Y.E → X.E} (hf : FoamCat.IsPullback f m) (σ : X.E → Bool) (hσ : X.web.Adm σ) :
    Y.web.Adm (σ ∘ m) := by
  apply (f.property.supported σ (σ ∘ m) ?_).2.1
  exact (hf σ (σ ∘ m)).trans (Web.chi_pos ⟨hσ, rfl⟩) ▸ one_ne_zero

/-- Subdivision cylinders agree if their colour pullbacks agree on every
admissible source state. No faithfulness of scalar specialization is required. -/
theorem pullback_ext {X Y : FoamCat P k C} {f g : X ⟶ Y} {m n : Y.E → X.E}
    (hf : FoamCat.IsPullback f m) (hg : FoamCat.IsPullback g n)
    (hmn : ∀ σ, X.web.Adm σ → σ ∘ m = σ ∘ n) : f = g := by
  apply FoamCat.hom_ext
  ext σ τ
  rw [hf, hg]
  by_cases hσ : X.web.Adm σ
  · rw [hmn σ hσ]
  · simp [Web.chi, hσ]

end Foam

end ExoticS4.Annular.PlanarStack
