module

public import ExoticS4.Lib.Annular.BandSubdivision

/-!
# Unit comparisons for cut bands

The parallel band of F 245–266 and 354–374 is a weak unit. Its composition
subdivides each seam strand twice. The comparison is a composite of the explicit
birth-saddle and saddle-death cylinders of F 1272–1283.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle Equiv
open scoped Web

variable {A B E : Type} [Fintype B]

/-- The two subdivisions place the exterior end between the inserted arcs. -/
def unitSubdivision (W : Web A E) (j : B ↪ A) : Web A (B ⊕ (B ⊕ E)) :=
  cutWeb (cutWeb W j (fun _ => true)) j (fun _ => false)

/-- Arc labels for subdivision by the right identity band. -/
def rightUnitLabels (B E : Type) : B ⊕ (B ⊕ E) ≃ E ⊕ (B ⊕ B) :=
  (sumAssoc B B E).symm.trans (sumComm (B ⊕ B) E)

/-- Arc labels for subdivision by the left identity band. -/
def leftUnitLabels (B E : Type) : B ⊕ (B ⊕ E) ≃ (B ⊕ B) ⊕ E :=
  (sumAssoc B B E).symm.trans (sumCongr (sumComm B B) (Equiv.refl E))

/-- The second inserted arc continues to the old incoming arc. -/
theorem unitSubdivision_next_second (W : Web A E) (j : B ↪ A) (b : B) :
    (unitSubdivision W j).next (.inl b) = .inr (.inr (W.next (W.out (j b)))) := by
  simp only [unitSubdivision, cutWeb_next_new, cutWeb_out_new W j (fun _ => true) b rfl]

/-- The exterior arc is followed by the second inserted arc. -/
theorem unitSubdivision_next_first (W : Web A E) (j : B ↪ A) (b : B) :
    (unitSubdivision W j).next (.inr (.inl b)) = .inl b := by
  simpa only [unitSubdivision, cutWeb_out_new W j (fun _ => true) b rfl] using
    cutWeb_next_out (cutWeb W j (fun _ => true)) j (fun _ => false) b

/-- The second subdivision changes no old arc except the first inserted arcs. -/
theorem unitSubdivision_next_old (W : Web A E) (j : B ↪ A) (p : E) :
    (unitSubdivision W j).next (.inr (.inr p)) =
      .inr ((cutWeb W j (fun _ => true)).next (.inr p)) := by
  exact cutWeb_next_away (cutWeb W j (fun _ => true)) j (fun _ => false) (.inr p)
    (fun b h => Sum.inl_ne_inr ((cutWeb_out_new W j (fun _ => true) b rfl).symm.trans h))

/-- The second subdivision keeps the exterior ends fixed. -/
theorem unitSubdivision_out (W : Web A E) (j : B ↪ A) (c : A) :
    (unitSubdivision W j).out c = .inr ((cutWeb W j (fun _ => true)).out c) := by
  exact cutWeb_out_old (cutWeb W j (fun _ => true)) j (fun _ => false) c
    (fun h => Bool.false_ne_true h.2)

/-- The right parallel band is exactly the two boundary subdivisions,
after the displayed relabelling of arcs (F 354–374, 1272–1283). -/
theorem rightUnit_web (W : Web (A ⊕ B) E) :
    (unitSubdivision W Function.Embedding.inr).relabel (rightUnitLabels B E) =
      web W (unitWeb B) := by
  apply Web.ext
  · refine Equiv.ext fun x => ?_
    rcases x with p | (b | b)
    · change rightUnitLabels B E ((unitSubdivision W Function.Embedding.inr).next
        (.inr (.inr p))) = (web W (unitWeb B)).next (.inl p)
      rw [unitSubdivision_next_old]
      by_cases hp : ∃ b, W.out (.inr b) = p
      · rcases hp with ⟨b, rfl⟩
        erw [cutWeb_next_out W Function.Embedding.inr (fun _ => true) b,
          web_next_out_left W (unitWeb B) (.inr b)]
        rfl
      · rw [cutWeb_next_away W Function.Embedding.inr _ p (not_exists.mp hp),
          web_next_left_away W (unitWeb B) p (not_exists.mp hp)]
        rfl
    · change rightUnitLabels B E ((unitSubdivision W Function.Embedding.inr).next
        (.inl b)) = (web W (unitWeb B)).next (.inr ((unitWeb B).out (.inl b)))
      rw [unitSubdivision_next_second, web_next_out_right]
      rfl
    · change rightUnitLabels B E ((unitSubdivision W Function.Embedding.inr).next
        (.inr (.inl b))) = (web W (unitWeb B)).next (.inr ((unitWeb B).out (.inr b)))
      rw [unitSubdivision_next_first, web_next_out_right]
      rfl
  · refine Function.Embedding.ext fun c => ?_
    rcases c with a | b
    · change rightUnitLabels B E ((unitSubdivision W Function.Embedding.inr).out (.inl a)) =
        .inl (W.out (.inl a))
      rw [unitSubdivision_out, cutWeb_out_old W Function.Embedding.inr (fun _ => true)
        (.inl a) (by simp [seamCuts])]
      rfl
    · change rightUnitLabels B E ((unitSubdivision W Function.Embedding.inr).out (.inr b)) =
        .inr (.inr b)
      rw [unitSubdivision_out]
      erw [cutWeb_out_new W Function.Embedding.inr (fun _ => true) b rfl]
      rfl

/-- The left parallel band gives the same subdivisions with the two new
arc labels interchanged (F 354–374, 1272–1283). -/
theorem leftUnit_web (W : Web (B ⊕ A) E) :
    (unitSubdivision W Function.Embedding.inl).relabel (leftUnitLabels B E) =
      web (unitWeb B) W := by
  apply Web.ext
  · refine Equiv.ext fun x => ?_
    rcases x with (b | b) | p
    · change leftUnitLabels B E ((unitSubdivision W Function.Embedding.inl).next
        (.inr (.inl b))) = (web (unitWeb B) W).next (.inl ((unitWeb B).out (.inl b)))
      rw [unitSubdivision_next_first, web_next_out_left]
      rfl
    · change leftUnitLabels B E ((unitSubdivision W Function.Embedding.inl).next
        (.inl b)) = (web (unitWeb B) W).next (.inl ((unitWeb B).out (.inr b)))
      rw [unitSubdivision_next_second, web_next_out_left]
      rfl
    · change leftUnitLabels B E ((unitSubdivision W Function.Embedding.inl).next
        (.inr (.inr p))) = (web (unitWeb B) W).next (.inr p)
      rw [unitSubdivision_next_old]
      by_cases hp : ∃ b, W.out (.inl b) = p
      · rcases hp with ⟨b, rfl⟩
        erw [cutWeb_next_out W Function.Embedding.inl (fun _ => true) b,
          web_next_out_right (unitWeb B) W (.inl b)]
        rfl
      · rw [cutWeb_next_away W Function.Embedding.inl _ p (not_exists.mp hp),
          web_next_right_away (unitWeb B) W p (not_exists.mp hp)]
        rfl
  · refine Function.Embedding.ext fun c => ?_
    rcases c with b | a
    · change leftUnitLabels B E ((unitSubdivision W Function.Embedding.inl).out (.inl b)) =
        .inl (.inl b)
      rw [unitSubdivision_out]
      erw [cutWeb_out_new W Function.Embedding.inl (fun _ => true) b rfl]
      rfl
    · change leftUnitLabels B E ((unitSubdivision W Function.Embedding.inl).out (.inr a)) =
        .inr (W.out (.inr a))
      rw [unitSubdivision_out, cutWeb_out_old W Function.Embedding.inl (fun _ => true)
        (.inr a) (by simp [seamCuts])]
      rfl

section Foam

variable {C : Type} {R : Type} [CommRing R] {P : Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The foam object with the two boundary subdivisions. -/
def unitSubdivisionFoam (X : FoamCat P k C) (j : B ↪ C) : FoamCat P k C :=
  cutFoam (cutFoam X j (fun _ => true)) j (fun _ => false)

/-- Each new arc continues one of the two old boundary arcs. -/
def unitSubdivisionSource (W : Web C E) (j : B ↪ C) : B ⊕ (B ⊕ E) → E :=
  cutWebSource W j (fun _ => true) ∘
    cutWebSource (cutWeb W j (fun _ => true)) j (fun _ => false)

/-- The parallel-band comparison is a finite sequence of constructed
subdivision cylinders, whose matrix is a pullback (F 1272–1283). -/
theorem exists_unitSubdivision (X : FoamCat P k C) (j : B ↪ C) :
    ∃ r : FoamCat.WebRecut X (unitSubdivisionFoam X j),
      FoamCat.IsPullback r.iso.hom (unitSubdivisionSource X.web j) ∧
      ∀ σ, X.web.Adm σ → (unitSubdivision X.web j).Adm
        (σ ∘ unitSubdivisionSource X.web j) := by
  obtain ⟨r, hr, ha⟩ := exists_cutFoam X j (fun _ => true)
  obtain ⟨s, hs, hb⟩ := exists_cutFoam (cutFoam X j (fun _ => true)) j (fun _ => false)
  exact ⟨r.then s, hr.comp hs ha, fun σ hσ => hb _ (ha σ hσ)⟩

variable [DecidableEq B]

/-- The constructed right subdivision has exactly the stacked web and shift. -/
theorem rightUnit_object (X : FoamCat P k (A ⊕ B)) :
    (unitSubdivisionFoam X Function.Embedding.inr).relabel (rightUnitLabels B X.E) =
      obj X (seamUnit B) := by
  change (⟨X.E ⊕ (B ⊕ B), _, X.shift⟩ : FoamCat P k (A ⊕ B)) =
    ⟨X.E ⊕ (B ⊕ B), web X.web (unitWeb B), X.shift + 0⟩
  simpa only [unitSubdivisionFoam, cutFoam, unitSubdivision, add_zero] using congrArg
    (fun W : Web (A ⊕ B) (X.E ⊕ (B ⊕ B)) => (⟨_, W, X.shift⟩ : FoamCat P k (A ⊕ B)))
    (rightUnit_web X.web)

/-- The constructed left subdivision has exactly the stacked web and shift. -/
theorem leftUnit_object (X : FoamCat P k (B ⊕ A)) :
    (unitSubdivisionFoam X Function.Embedding.inl).relabel (leftUnitLabels B X.E) =
      obj (seamUnit B) X := by
  change (⟨(B ⊕ B) ⊕ X.E, _, X.shift⟩ : FoamCat P k (B ⊕ A)) =
    ⟨(B ⊕ B) ⊕ X.E, web (unitWeb B) X.web, 0 + X.shift⟩
  simpa only [unitSubdivisionFoam, cutFoam, unitSubdivision, zero_add] using congrArg
    (fun W : Web (B ⊕ A) ((B ⊕ B) ⊕ X.E) => (⟨_, W, X.shift⟩ : FoamCat P k (B ⊕ A)))
    (leftUnit_web X.web)

/-- A finite subdivision cylinder inserting the right identity band. -/
def rightUnitRecut (X : FoamCat P k (A ⊕ B)) : FoamCat.WebRecut X (obj X (seamUnit B)) :=
  (exists_unitSubdivision X Function.Embedding.inr).choose.then
    ((FoamCat.WebRecut.relabel _ (rightUnitLabels B X.E)).then (.identify (rightUnit_object X)))

/-- A finite subdivision cylinder inserting the left identity band. -/
def leftUnitRecut (X : FoamCat P k (B ⊕ A)) : FoamCat.WebRecut X (obj (seamUnit B) X) :=
  (exists_unitSubdivision X Function.Embedding.inl).choose.then
    ((FoamCat.WebRecut.relabel _ (leftUnitLabels B X.E)).then (.identify (leftUnit_object X)))

/-- The right-unit comparison uses actual subdivision foams (F 354–374). -/
def rightUnitIso (X : FoamCat P k (A ⊕ B)) : X ≅ obj X (seamUnit B) :=
  (rightUnitRecut X).iso

/-- The left-unit comparison uses actual subdivision foams (F 354–374). -/
def leftUnitIso (X : FoamCat P k (B ⊕ A)) : X ≅ obj (seamUnit B) X :=
  (leftUnitRecut X).iso

/-- Continued arc colours after insertion of the right identity band. -/
def rightUnitSource (W : Web (A ⊕ B) E) : E ⊕ (B ⊕ B) → E
  | .inl p => p
  | .inr (.inl b) => W.next (W.out (.inr b))
  | .inr (.inr b) => W.out (.inr b)

/-- Continued arc colours after insertion of the left identity band. -/
def leftUnitSource (W : Web (B ⊕ A) E) : (B ⊕ B) ⊕ E → E
  | .inl (.inl b) => W.out (.inl b)
  | .inl (.inr b) => W.next (W.out (.inl b))
  | .inr p => p

omit [DecidableEq B] in
/-- The two-subdivision source agrees with the colours on the right cylinder. -/
theorem rightUnitSource_labels (W : Web (A ⊕ B) E) :
    unitSubdivisionSource W Function.Embedding.inr =
      rightUnitSource W ∘ rightUnitLabels B E := by
  funext x
  rcases x with b | (b | p)
  · exact congrArg (cutWebSource W Function.Embedding.inr (fun _ => true))
      ((congrArg (cutWeb W Function.Embedding.inr (fun _ => true)).next
        (cutWeb_out_new W Function.Embedding.inr (fun _ => true) b rfl)).trans
        (cutWeb_next_new W Function.Embedding.inr (fun _ => true) b))
  · rfl
  · rfl

omit [DecidableEq B] in
/-- The two-subdivision source agrees with the colours on the left cylinder. -/
theorem leftUnitSource_labels (W : Web (B ⊕ A) E) :
    unitSubdivisionSource W Function.Embedding.inl =
      leftUnitSource W ∘ leftUnitLabels B E := by
  funext x
  rcases x with b | (b | p)
  · exact congrArg (cutWebSource W Function.Embedding.inl (fun _ => true))
      ((congrArg (cutWeb W Function.Embedding.inl (fun _ => true)).next
        (cutWeb_out_new W Function.Embedding.inl (fun _ => true) b rfl)).trans
        (cutWeb_next_new W Function.Embedding.inl (fun _ => true) b))
  · rfl
  · rfl

/-- The right comparison has the unique matrix of its subdivision cylinder. -/
theorem rightUnitIso_isPullback (X : FoamCat P k (A ⊕ B)) :
    FoamCat.IsPullback (rightUnitIso X).hom (rightUnitSource X.web) := by
  have hr := (exists_unitSubdivision X Function.Embedding.inr).choose_spec.1
  have ha := (exists_unitSubdivision X Function.Embedding.inr).choose_spec.2
  have hr' := (congrArg (FoamCat.IsPullback _) (rightUnitSource_labels X.web)).mp hr
  have ha' := fun σ h =>
    (congrArg (unitSubdivision X.web Function.Embedding.inr).Adm
      (congrArg (fun m => σ ∘ m) (rightUnitSource_labels X.web))).mp (ha σ h)
  let : DecidableEq (B ⊕ (B ⊕ X.E)) :=
    (unitSubdivisionFoam X Function.Embedding.inr).decEq
  exact hr'.relabel (rightUnitLabels B X.E) (rightUnit_object X) ha'

/-- The left comparison has the unique matrix of its subdivision cylinder. -/
theorem leftUnitIso_isPullback (X : FoamCat P k (B ⊕ A)) :
    FoamCat.IsPullback (leftUnitIso X).hom (leftUnitSource X.web) := by
  have hr := (exists_unitSubdivision X Function.Embedding.inl).choose_spec.1
  have ha := (exists_unitSubdivision X Function.Embedding.inl).choose_spec.2
  have hr' := (congrArg (FoamCat.IsPullback _) (leftUnitSource_labels X.web)).mp hr
  have ha' := fun σ h =>
    (congrArg (unitSubdivision X.web Function.Embedding.inl).Adm
      (congrArg (fun m => σ ∘ m) (leftUnitSource_labels X.web))).mp (ha σ h)
  let : DecidableEq (B ⊕ (B ⊕ X.E)) :=
    (unitSubdivisionFoam X Function.Embedding.inl).decEq
  exact hr'.relabel (leftUnitLabels B X.E) (leftUnit_object X) ha'

end Foam

end ExoticS4.Annular.PlanarStack
