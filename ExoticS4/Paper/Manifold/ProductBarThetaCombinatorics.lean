module

public import ExoticS4.Paper.Manifold.SatelliteBarGroups
public import ExoticS4.Paper.Manifold.SphereGroupMarking

/-! # The two-triangle sphere for the product bar

X l.1489–1496 and 1619–1629 use the exterior of a planar theta graph.
The dual sphere has two triangular faces with the same three edges. It is a
cellulation, rather than an abstract simplicial complex (PI-040a).
-/

@[expose] public section

namespace ExoticS4.KnotBar.ProductBar.Theta

/-- The reference face has value one; the other two faces give the free basis
(X l.1493–1496, 1621–1624). -/
def word : Fin (2 + 1) → FreeGroup (Fin 2) := ![1, FreeGroup.of 0, FreeGroup.of 1]

/-- Oriented edges whose differences are `A`, `B`, and `A B⁻¹`
(X l.1621–1624). -/
def edge : Fin (3 * 2 - 3) → Fin (2 + 1) × Fin (2 + 1) := ![(1, 0), (2, 0), (1, 2)]

/-- Each of the two pants has all three cuffs (X l.1619–1623). -/
def pants : Fin (2 * 2 - 2) → Fin 3 → Fin (3 * 2 - 3) := fun _ ↦ id

/-- Each face has three distinct vertices, with the prescribed edge incidence
(X l.1493–1496). -/
theorem triangle : ∀ P, ∃ a b c : Fin (2 + 1), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    s((edge (pants P 0)).1, (edge (pants P 0)).2) = s(a, b) ∧
    s((edge (pants P 1)).1, (edge (pants P 1)).2) = s(b, c) ∧
    s((edge (pants P 2)).1, (edge (pants P 2)).2) = s(a, c) := by
  decide

/-- Both faces are incident to every edge (X l.1619–1623). -/
theorem two_faces : ∀ e, (Finset.univ.filter fun P => ∃ t, pants P t = e).card = 2 := by
  decide

/-- The reference word is the identity (X l.1494–1495). -/
theorem word_zero : word 0 = 1 := rfl

/-- The two nonreference words generate the product-bar group
(X l.1621–1624). -/
theorem generates : Subgroup.closure (Set.range word) = ⊤ := by
  rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact Subgroup.subset_closure ⟨i.succ, by fin_cases i <;> rfl⟩

end ExoticS4.KnotBar.ProductBar.Theta

namespace ExoticS4.BarGroups.MarkedEquiv

open KnotBar.ProductBar

variable {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
  (e : MarkedEquiv (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) B)

/-- The product-bar group comparison in its free-group presentation (X l.1621–1624). -/
def thetaEquiv : FreeGroup (Fin 2) ≃* B.H 2 := e.group 2

/-- The sole product-bar constituent is the whole free group (X l.1619–1624). -/
theorem thetaIncl (x : FreeGroup (Fin 2)) :
    B.incl 2 0 (e.piece 2 0 x) = e.thetaEquiv x := (e.incl_eq 2 0 x).symm

/-- Transport the three theta face words to the actual bar group
(X l.1621–1624). -/
def thetaWord (v : Fin (2 + 1)) : B.H 2 := e.thetaEquiv (Theta.word v)

/-- Transport preserves the reference word (X l.1494–1495). -/
theorem thetaWord_zero : e.thetaWord 0 = 1 := e.thetaEquiv.map_one

/-- The transported nonreference words are precisely the marked self classes
(X l.1621–1624). -/
theorem thetaWord_eq : e.thetaWord = ![1, B.selfA 2, B.selfB 2] := by
  funext v
  fin_cases v
  · exact e.thetaWord_zero
  · exact e.selfA_eq 2
  · exact e.selfB_eq 2

/-- The transported theta face words generate the placed bar group
(X l.1621–1624). -/
theorem thetaWord_generates : Subgroup.closure (Set.range e.thetaWord) = ⊤ := by
  change Subgroup.closure (Set.range (e.thetaEquiv.toMonoidHom ∘ Theta.word)) = ⊤
  rw [Set.range_comp, ← MonoidHom.map_closure, Theta.generates,
    Subgroup.map_top_of_surjective _ e.thetaEquiv.surjective]

/-- Every theta cuff lies in the free constituent, without conjugating it
(X l.1619–1624). -/
theorem thetaWord_narrow (r : Fin (3 * 2 - 3)) :
    ∃ (j : Fin 3) (g : B.H 2),
      g * (e.thetaWord (Theta.edge r).1 * (e.thetaWord (Theta.edge r).2)⁻¹) * g⁻¹ ∈
        (B.incl 2 j).range := by
  refine ⟨0, 1, (e.piece 2 0) (Theta.word (Theta.edge r).1 * (Theta.word (Theta.edge r).2)⁻¹), ?_⟩
  simpa only [thetaWord, map_mul, map_inv, one_mul, inv_one, mul_one] using
    e.thetaIncl (Theta.word (Theta.edge r).1 * (Theta.word (Theta.edge r).2)⁻¹)

end ExoticS4.BarGroups.MarkedEquiv

namespace ExoticS4.KnotBar

/-- The three based theta cuff classes, with the two self orientations fixed
(X l.1621–1624). The third is the band sum with the opposite second orientation. -/
noncomputable def CollaredGenusTwoEnd.thetaCuffClass (H : CollaredGenusTwoEnd)
    (r : Fin (3 * 2 - 3)) :
    PathGroup H.carrier H.basepoint :=
  ![H.cuffClass 0, H.cuffClass 1, H.cuffClass 0 * (H.cuffClass 1)⁻¹] r

end ExoticS4.KnotBar

namespace ExoticS4.MarkedBarSpace

variable {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}

/-- The peripheral marking sends the based theta classes to the edge differences;
there is no additional group-marking hypothesis (X l.1621–1624). -/
theorem thetaCuffClass_eq (bar : MarkedBarSpace B 2)
    (e : BarGroups.MarkedEquiv (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
    (r : Fin (3 * 2 - 3)) :
    bar.groupEquiv (bar.space.thetaCuffClass r) =
      e.thetaWord (KnotBar.ProductBar.Theta.edge r).1 *
        (e.thetaWord (KnotBar.ProductBar.Theta.edge r).2)⁻¹ := by
  fin_cases r <;> simp [KnotBar.CollaredGenusTwoEnd.thetaCuffClass,
    KnotBar.ProductBar.Theta.edge, e.thetaWord_eq, bar.selfA_eq, bar.selfB_eq]


end ExoticS4.MarkedBarSpace
