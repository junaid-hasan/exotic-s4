module

public import ExoticS4.Paper.Manifold.SatelliteBarGroups
public import ExoticS4.Paper.Manifold.SphereGroupMarking

/-! # Finite generating words for the satellite bars

The two free-pair generators, three link generators and two companion
generators give the finite generating set reserved in the Heegaard marking
of X l.1505–1522. This assertion concerns the actual presented bar group;
placing these words at nonadjacent vertices remains geometric data.
-/

@[expose] public section

namespace ExoticS4.KnotBar.Satellite

/-- Indices of the two free, three link and two companion generators
(X l.987, 1505–1512). -/
abbrev BarGenerator := Fin 2 ⊕ (Fin 3 ⊕ Fin 2)

/-- The seven constituent generators included in the knot-bar group
(X l.867, 987, 1505–1512). -/
def barGenerator (p : ℕ) : BarGenerator → SatelliteBarGroup p
  | .inl i => satelliteFreeIncl p (FreeGroup.of i)
  | .inr (.inl i) => satelliteKnotIncl p (satelliteLinkHom p (PresentedGroup.of i))
  | .inr (.inr i) => satelliteKnotIncl p (satelliteCompanionHom p (PresentedGroup.of i))

private theorem range_le_of_generators {ι Γ G : Type*} [Group Γ] [Group G]
    (f : ι → Γ) (hf : Subgroup.closure (Set.range f) = ⊤)
    (φ : Γ →* G) (S : Subgroup G) (h : ∀ i, φ (f i) ∈ S) : φ.range ≤ S := by
  rw [MonoidHom.range_eq_map, ← hf, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  exact fun _ ⟨i, hi⟩ ↦ hi ▸ h i

/-- The constituent generating words generate the entire amalgamated bar group
(X l.1505–1522). -/
theorem barGenerator_generates (p : ℕ) : Subgroup.closure (Set.range (barGenerator p)) = ⊤ := by
  rw [eq_top_iff, ← satelliteBarGroup_generated p]
  exact sup_le
    (range_le_of_generators _ (FreeGroup.closure_range_of _) _ _ fun i ↦
      Subgroup.subset_closure ⟨Sum.inl i, rfl⟩)
    (sup_le
      (range_le_of_generators _ (PresentedGroup.closure_range_of _) _ _ fun i ↦
        Subgroup.subset_closure ⟨Sum.inr (Sum.inl i), rfl⟩)
      (range_le_of_generators _ (PresentedGroup.closure_range_of _) _ _ fun i ↦
        Subgroup.subset_closure ⟨Sum.inr (Sum.inr i), rfl⟩))

/-- The same prescribed generators for the two indexed knot bars
(X l.1505–1512). -/
def knotBarGenerator (p₁ p₂ : ℕ) : ∀ i : Fin 2, BarGenerator → handleBarCarrier p₁ p₂ i.castSucc
  | ⟨0, _⟩ => barGenerator p₁
  | ⟨1, _⟩ => barGenerator p₂

/-- Both indexed generating families generate, independently of the representation
(X l.1505–1522). -/
theorem knotBarGenerator_generates (p₁ p₂ : ℕ) (i : Fin 2) :
    Subgroup.closure (Set.range (knotBarGenerator p₁ p₂ i)) = ⊤ := by
  fin_cases i <;> exact barGenerator_generates _

end ExoticS4.KnotBar.Satellite

namespace ExoticS4.BarGroups.MarkedEquiv

open KnotBar.Satellite

variable {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
  (e : MarkedEquiv (satelliteBarGroups p₁ p₂ hp₁ hp₂) B)

/-- The group comparison for an indexed knot bar (X l.857–888). -/
def knotEquiv (i : Fin 2) : handleBarCarrier p₁ p₂ i.castSucc ≃* B.H i.castSucc :=
  e.group i.castSucc

/-- The prescribed constituent generators in the actual placed group
(X l.1505–1512). -/
def knotGenerator (i : Fin 2) : BarGenerator → B.H i.castSucc :=
  e.knotEquiv i ∘ knotBarGenerator p₁ p₂ i

/-- The prescribed generators still generate after the based group comparison
(X l.1505–1522). -/
theorem knotGenerator_generates (i : Fin 2) :
    Subgroup.closure (Set.range (e.knotGenerator i)) = ⊤ := by
  change Subgroup.closure (Set.range ((e.knotEquiv i).toMonoidHom ∘
    knotBarGenerator p₁ p₂ i)) = ⊤
  rw [Set.range_comp, ← MonoidHom.map_closure, knotBarGenerator_generates,
    Subgroup.map_top_of_surjective _ (e.knotEquiv i).surjective]

/-- A word assignment containing the prescribed generators generates the whole
placed knot-bar group (X l.1505–1522). -/
theorem generates_of_generatorVertex {n : ℕ} (i : Fin 2) (word : Fin n → B.H i.castSucc)
    (vertex : BarGenerator → Fin n) (h : ∀ j, word (vertex j) = e.knotGenerator i j) :
    Subgroup.closure (Set.range word) = ⊤ := by
  rw [eq_top_iff, ← e.knotGenerator_generates i, Subgroup.closure_le]
  exact fun _ ⟨j, hj⟩ ↦ Subgroup.subset_closure ⟨vertex j, (h j).trans hj⟩

end ExoticS4.BarGroups.MarkedEquiv
