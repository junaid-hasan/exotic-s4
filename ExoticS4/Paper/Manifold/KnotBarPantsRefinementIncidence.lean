module

public import ExoticS4.Paper.Manifold.KnotBarPantsRefinement

/-! # Two-face incidence after interior refinement (X 1489–1504) -/

@[expose] public section

set_option maxRecDepth 16384

namespace ExoticS4.KnotBar.Pants

/-- The two incident faces in the initial triangulation (X 1489–1496). -/
def Seed.incident : Fin 78 → Fin 52 × Fin 52 :=
  ![(0,1),
    (1,2),
    (0,2),
    (1,9),
    (7,13),
    (9,14),
    (13,14),
    (0,8),
    (7,8),
    (4,11),
    (9,10),
    (10,11),
    (2,3),
    (3,4),
    (11,12),
    (12,13),
    (5,6),
    (4,5),
    (6,7),
    (10,15),
    (14,19),
    (15,20),
    (19,20),
    (12,17),
    (15,16),
    (16,17),
    (17,18),
    (18,19),
    (16,23),
    (20,31),
    (21,32),
    (30,32),
    (21,23),
    (30,31),
    (18,27),
    (22,24),
    (24,25),
    (22,23),
    (25,27),
    (26,28),
    (28,29),
    (26,27),
    (29,31),
    (24,33),
    (32,37),
    (33,38),
    (37,38),
    (21,22),
    (28,35),
    (33,34),
    (34,35),
    (25,26),
    (35,36),
    (36,37),
    (29,30),
    (34,39),
    (38,43),
    (39,44),
    (43,44),
    (36,41),
    (39,40),
    (40,41),
    (41,42),
    (42,43),
    (40,46),
    (44,51),
    (47,51),
    (46,47),
    (42,49),
    (45,50),
    (45,46),
    (49,50),
    (48,51),
    (48,49),
    (3,5),
    (6,8),
    (45,47),
    (48,50)]

set_option maxHeartbeats 1600000 in
-- This finite certificate checks every one of the 52 × 78 original incidences.
/-- Complete incidence certificate for the initial triangulation (X 1489–1496). -/
theorem Seed.mem_incident : ∀ P e,
    (∃ t, Seed.pants P t = e) ↔ P = (Seed.incident e).1 ∨ P = (Seed.incident e).2 := by
  decide

/-- The face next to a side after the last subdivision (X 1500–1504). -/
def nextFace {n : ℕ} (j : Fin n) (t : Fin 2) : Face n :=
  if h : j.val + 1 < n then .inr (⟨j.val + 1,h⟩,t) else .inl 51

/-- The replacement for the original face on either subdivided side
(X 1500–1504). -/
def firstFace (n : ℕ) (t : Fin 2) : Face n :=
  if h : 0 < n then .inr (⟨0,h⟩,t) else .inl 51

/-- The two faces incident to each edge of the refined triangulation
(X 1489–1504). -/
def incident {n : ℕ} : Edge n → Face n × Face n
  | .inl e => (.inl (Seed.incident e).1,
      if e = 65 then firstFace n 1 else if e = 72 then firstFace n 0
      else .inl (Seed.incident e).2)
  | .inr (j,t) => if h : t.val < 2 then
      (.inr (j,⟨t.val,h⟩), nextFace j ⟨t.val,h⟩)
      else (.inr (j,0), .inr (j,1))

/-- A side is an original edge exactly at the first vertex (X 1500–1504). -/
theorem side_eq_inl {n : ℕ} (j : Fin (n + 1)) (t : Fin 2) (e : Fin 78) :
    side j t = .inl e ↔ j.val = 0 ∧ (![72,65] t) = e := by
  unfold side
  split_ifs <;> simp_all

/-- A side is a new edge exactly at its successor vertex (X 1500–1504). -/
theorem side_eq_inr {n : ℕ} (j : Fin (n + 1)) (t : Fin 2)
    (k : Fin n) (u : Fin 3) :
    side j t = .inr (k,u) ↔ j.val = k.val + 1 ∧ t.castSucc = u := by
  unfold side
  split_ifs <;> simp only [Sum.inr.injEq, Prod.mk.injEq,
    Fin.ext_iff, Fin.val_castSucc, false_iff]
  all_goals omega

set_option maxHeartbeats 1600000 in
-- This finite certificate checks every one of the 52 × 78 original incidences.
/-- Removing the last original triangle removes just its three incidences
(X 1500–1504). -/
theorem Seed.mem_incident_without_last : ∀ P e,
    (if P = 51 then (66 : Fin 78) = e else ∃ t, Seed.pants P t = e) ↔
      P = (Seed.incident e).1 ∨
        (e ≠ 65 ∧ e ≠ 72 ∧ P = (Seed.incident e).2) := by
  decide

/-- With no subdivision the edge labels agree with the original ones
(X 1489–1504). -/
theorem pants_zero (P : Fin 52) (t : Fin 3) :
    pants (n := 0) (.inl P) t = .inl (Seed.pants P t) := by
  by_cases h : P = 51
  · subst P
    fin_cases t <;> rfl
  · simp [pants, h]

/-- With a subdivision, the original triangles retain precisely these old
edge labels (X 1500–1504). -/
theorem mem_old_old (n : ℕ) (P : Fin 52) (e : Fin 78) :
    (∃ t, pants (n := n + 1) (.inl P) t = .inl e) ↔
      P = (Seed.incident e).1 ∨ (e ≠ 65 ∧ e ≠ 72 ∧ P = (Seed.incident e).2) := by
  rw [← Seed.mem_incident_without_last]
  by_cases h : P = 51
  · subst P
    simp [pants, Fin.exists_fin_succ, side_eq_inl]
  · simp [pants, h]

/-- The two displayed faces are precisely all faces incident to an edge
(X 1489–1504). -/
theorem mem_incident {n : ℕ} (P : Face n) (e : Edge n) :
    (∃ t, pants P t = e) ↔ P = (incident e).1 ∨ P = (incident e).2 := by
  cases P with
  | inl P =>
    cases e with
    | inl e =>
      cases n with
      | zero =>
        simp only [pants_zero, Sum.inl.injEq]
        by_cases h₆₅ : e = 65
        · subst e
          simpa [incident, firstFace, Seed.incident] using Seed.mem_incident P 65
        · by_cases h₇₂ : e = 72
          · subst e
            simpa [incident, firstFace, Seed.incident] using Seed.mem_incident P 72
          · simpa [incident, h₆₅, h₇₂] using Seed.mem_incident P e
      | succ n =>
        rw [mem_old_old]
        simp [incident, firstFace]
        split_ifs <;> simp_all
    | inr e =>
      rcases e with ⟨j,u⟩
      by_cases hP : P = 51
      · subst P
        fin_cases u <;> simp [pants, Fin.exists_fin_succ, side_eq_inr,
          incident, nextFace, Fin.ext_iff]
        all_goals omega
      · fin_cases u <;> simp [pants, hP, incident, nextFace]
        all_goals split_ifs <;> simp_all
  | inr P =>
    rcases P with ⟨j,t⟩
    cases e with
    | inl e =>
      fin_cases t <;> simp [pants, Fin.exists_fin_succ, side_eq_inl, incident, firstFace]
      all_goals split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    | inr e =>
      rcases e with ⟨k,u⟩
      fin_cases t <;> fin_cases u <;> simp [pants, Fin.exists_fin_succ,
        side_eq_inr, incident, nextFace, Fin.ext_iff]
      all_goals split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- The original incident faces are distinct, with the subdivided face second
whenever it occurs (X 1489–1504). -/
theorem Seed.incident_distinct : ∀ e,
    (Seed.incident e).1 ≠ (Seed.incident e).2 ∧ (Seed.incident e).1 ≠ 51 := by
  decide

/-- The two incident faces remain distinct (X 1489–1504). -/
theorem incident_distinct {n : ℕ} (e : Edge n) : (incident e).1 ≠ (incident e).2 := by
  cases e with
  | inl e =>
    have h := Seed.incident_distinct e
    simp only [incident]
    split_ifs <;> simp_all [firstFace]
    all_goals split_ifs <;> simp_all
  | inr e =>
    rcases e with ⟨j,t⟩
    fin_cases t <;> simp [incident, nextFace]
    all_goals split_ifs <;> simp_all [Fin.ext_iff]

/-- Every edge has exactly two distinct incident pants faces, for every genus
`27 + n` (X 1489–1504). -/
theorem two_faces {n : ℕ} (e : Edge n) :
    (Finset.univ.filter fun P => ∃ t, pants P t = e).card = 2 := by
  apply Finset.card_eq_two.mpr
  exact ⟨(incident e).1, (incident e).2, incident_distinct e,
    Finset.ext (fun P => by simp [mem_incident])⟩

end ExoticS4.KnotBar.Pants
