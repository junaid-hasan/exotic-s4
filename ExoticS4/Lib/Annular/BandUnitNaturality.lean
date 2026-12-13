module

public import ExoticS4.Lib.Annular.BandUnits

/-!
# Naturality of the band unit cylinders

F 354–374 and 1272–1302: unit cylinders commute with all foam arrows,
including arrows in arbitrary quantum degree obtained by shifting the target.
The proof uses preservation of both incoming and outgoing boundary colours.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle Equiv
open scoped Web

variable {C I : Type} {R : Type} [CommRing R] {P : Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Continue an incoming or outgoing boundary arc into a cylinder. -/
private def boundarySource {E : Type} (W : Web C E) (ends : I → C) (outer : I → Bool) :
    I ⊕ E → E
  | .inl c => if outer c then W.out (ends c) else W.next (W.out (ends c))
  | .inr x => x

/-- A cylinder obtained by continuing boundary arcs is natural when its
composite has the displayed matrix. -/
private theorem boundaryCylinder_natural (ends : I → C) (outer : I → Bool)
    {X X' Y Y' : FoamCat P k C} (e : I ⊕ X.E ≃ Y.E) (e' : I ⊕ X'.E ≃ Y'.E)
    (f : X ⟶ X') (g : Y ⟶ Y') (t : X ⟶ Y) (t' : X' ⟶ Y')
    (ht : FoamCat.IsPullback t (boundarySource X.web ends outer ∘ e.symm))
    (ht' : FoamCat.IsPullback t' (boundarySource X'.web ends outer ∘ e'.symm))
    (h : ∀ σ τ, X.web.Adm σ → g.val (σ ∘ boundarySource X.web ends outer ∘ e.symm) τ =
      Web.chi (∀ c, σ (boundarySource X.web ends outer (.inl c)) = τ (e' (.inl c))) *
        f.val σ (τ ∘ e' ∘ Sum.inr)) : f ≫ t' = t ≫ g := by
  apply FoamCat.hom_ext
  ext σ τ
  have hl : (f ≫ t').val σ τ =
      Web.chi (∀ c, σ (boundarySource X.web ends outer (.inl c)) = τ (e' (.inl c))) *
        f.val σ (τ ∘ e' ∘ Sum.inr) := by
    rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single (τ ∘ e' ∘ Sum.inr), ht',
      mul_comm]
    · by_cases hf : f.val σ (τ ∘ e' ∘ Sum.inr) = 0
      · rw [hf, mul_zero, mul_zero]
      · obtain ⟨-, h₂, ho, hi⟩ := f.property.supported _ _ hf
        have hb (c : I) : σ (boundarySource X.web ends outer (.inl c)) =
            (τ ∘ e' ∘ Sum.inr) (boundarySource X'.web ends outer (.inl c)) := by
          simp only [boundarySource]
          split
          · exact congrFun ho (ends c)
          · exact congrFun hi (ends c)
        congr 2
        refine propext ((and_iff_right h₂).trans ⟨fun hτ c => ?_, fun hc => ?_⟩)
        · rw [hb c]
          conv_rhs => rw [hτ]
          exact congrArg (fun x => (τ ∘ e' ∘ Sum.inr) (boundarySource X'.web ends outer x))
            (e'.symm_apply_apply (.inl c)).symm
        · funext y
          obtain ⟨x, rfl⟩ := e'.surjective y
          change _ = (τ ∘ e' ∘ Sum.inr) (boundarySource X'.web ends outer (e'.symm (e' x)))
          rw [e'.symm_apply_apply]
          rcases x with c | x
          · exact (hc c).symm.trans (hb c)
          · rfl
    · intro ρ _ hρ
      have hn : ¬ (X'.web.Adm ρ ∧ τ = ρ ∘ boundarySource X'.web ends outer ∘ e'.symm) :=
        fun h => hρ (by
          funext x
          rw [h.2]
          exact congrArg (fun y => ρ (boundarySource X'.web ends outer y))
            (e'.symm_apply_apply (.inr x)).symm)
      rw [ht', Web.chi_neg hn, mul_zero]
    · simp
  have hr : (t ≫ g).val σ τ =
      Web.chi (X.web.Adm σ) * g.val (σ ∘ boundarySource X.web ends outer ∘ e.symm) τ := by
    rw [FoamCat.comp_val, Matrix.mul_apply,
      Finset.sum_eq_single (σ ∘ boundarySource X.web ends outer ∘ e.symm), ht]
    · congr 2
      exact propext (and_iff_left rfl)
    · intro ρ _ hρ
      rw [ht, Web.chi_neg fun h => hρ h.2, zero_mul]
    · simp
  rw [hl, hr]
  by_cases hσ : X.web.Adm σ
  · rw [Web.chi_pos hσ, one_mul, h σ τ hσ]
  · rw [Web.chi_neg hσ, zero_mul]
    by_cases hf : f.val σ (τ ∘ e' ∘ Sum.inr) = 0
    · rw [hf, mul_zero]
    · exact (hσ (f.property.supported _ _ hf).1).elim

variable {A B : Type} [Fintype B] [DecidableEq B]

local instance [Subsingleton R] (X Y : FoamCat P k C) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => FoamCat.hom_ext (Subsingleton.elim _ _)⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem seamUnit_proj (σ τ : B ⊕ B → Bool) :
    ((seamUnit (P := P) (k := k) B).web.proj σ τ : R) =
      Web.chi (∀ b, σ b = τ b) := by
  change ((unitWeb B).proj σ τ : R) = _
  by_cases h : σ = τ
  · subst h
    have hA : (unitWeb B).Adm σ := fun p hp => (hp ⟨p, rfl⟩).elim
    rw [Web.proj_apply_self, Web.chi_pos hA, Web.chi_pos (fun _ => rfl)]
  · rw [Web.proj_apply_ne _ h, Web.chi_neg (fun hc => h (funext hc))]

omit [Fintype B] [DecidableEq B] in
private theorem rightUnitSource_boundary {E : Type} (W : Web (A ⊕ B) E) :
    rightUnitSource W = boundarySource W
      (fun c : B ⊕ B => Sum.inr (Sum.elim id id c))
      (Sum.elim (fun _ => false) (fun _ => true)) ∘ (sumComm (B ⊕ B) E).symm := by
  funext x
  rcases x with p | (b | b) <;> rfl

/-- Inserting the right identity band is natural for every foam arrow,
with both endpoint colours retained (F 354–374, 1272–1302). -/
theorem rightUnitIso_natural {X X' : FoamCat P k (A ⊕ B)} (f : X ⟶ X') :
    f ≫ (rightUnitIso X').hom =
      (rightUnitIso X).hom ≫ map f (𝟙 (seamUnit B)) := by
  nontriviality R
  refine boundaryCylinder_natural
    (fun c : B ⊕ B => Sum.inr (Sum.elim id id c))
    (Sum.elim (fun _ => false) (fun _ => true))
    (sumComm (B ⊕ B) X.E) (sumComm (B ⊕ B) X'.E)
    f (map f (𝟙 (seamUnit B))) (rightUnitIso X).hom (rightUnitIso X').hom ?_ ?_ ?_
  · exact (congrArg (FoamCat.IsPullback _) (rightUnitSource_boundary X.web)).mp
      (rightUnitIso_isPullback X)
  · exact (congrArg (FoamCat.IsPullback _) (rightUnitSource_boundary X'.web)).mp
      (rightUnitIso_isPullback X')
  · intro σ τ hσ
    erw [← rightUnitSource_boundary X.web]
    have ha := pullback_admissible (rightUnitIso_isPullback X) σ hσ
    erw [map_val_apply, Web.chi_pos ha, one_mul]
    change f.val σ (τ ∘ Sum.inl) *
      (seamUnit (P := P) (k := k) B).web.proj
        ((σ ∘ rightUnitSource X.web) ∘ Sum.inr) (τ ∘ Sum.inr) = _
    rw [seamUnit_proj, mul_comm]
    congr 1
    exact Web.chi_congr (forall_congr' (fun b => by cases b <;> rfl))

omit [Fintype B] [DecidableEq B] in
private theorem leftUnitSource_boundary {E : Type} (W : Web (B ⊕ A) E) :
    leftUnitSource W = boundarySource W
      (fun c : B ⊕ B => Sum.inl (Sum.elim id id c))
      (Sum.elim (fun _ => true) (fun _ => false)) ∘ (Equiv.refl ((B ⊕ B) ⊕ E)).symm := by
  funext x
  rcases x with (b | b) | p <;> rfl

/-- Inserting the left identity band is natural for every foam arrow,
with both endpoint colours retained (F 354–374, 1272–1302). -/
theorem leftUnitIso_natural {X X' : FoamCat P k (B ⊕ A)} (f : X ⟶ X') :
    f ≫ (leftUnitIso X').hom =
      (leftUnitIso X).hom ≫ map (𝟙 (seamUnit B)) f := by
  nontriviality R
  refine boundaryCylinder_natural
    (fun c : B ⊕ B => Sum.inl (Sum.elim id id c))
    (Sum.elim (fun _ => true) (fun _ => false))
    (Equiv.refl _) (Equiv.refl _)
    f (map (𝟙 (seamUnit B)) f) (leftUnitIso X).hom (leftUnitIso X').hom ?_ ?_ ?_
  · exact (congrArg (FoamCat.IsPullback _) (leftUnitSource_boundary X.web)).mp
      (leftUnitIso_isPullback X)
  · exact (congrArg (FoamCat.IsPullback _) (leftUnitSource_boundary X'.web)).mp
      (leftUnitIso_isPullback X')
  · intro σ τ hσ
    erw [← leftUnitSource_boundary X.web]
    have ha := pullback_admissible (leftUnitIso_isPullback X) σ hσ
    erw [map_val_apply, Web.chi_pos ha, one_mul]
    change (seamUnit (P := P) (k := k) B).web.proj
      ((σ ∘ leftUnitSource X.web) ∘ Sum.inl) (τ ∘ Sum.inl) * f.val σ (τ ∘ Sum.inr) = _
    rw [seamUnit_proj]
    congr 1
    exact Web.chi_congr (forall_congr' (fun b => by cases b <;> rfl))

end ExoticS4.Annular.PlanarStack
