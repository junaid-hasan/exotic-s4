module

public import ExoticS4.Paper.Manifold.KnotBarPantsRefinementIncidence

/-! # Constituent words for the knot-bar pants

The reserved vertices contain the seven constituent generators. The two
separating cycles contain the first three positive powers of the knot and
companion meridians. All remaining vertices may vary independently in their
constituents, as required for the finite specializations in X l.1505–1594.
The generating and narrowness assertions are group theoretic; realizing the
words by based cuffs on one splitting surface remains a geometric obligation.
-/

@[expose] public section

namespace ExoticS4.KnotBar.Pants

/-- Constituent containing a reserved generator (X l.1505–1508). -/
def generatorZone : Satellite.BarGenerator → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

end ExoticS4.KnotBar.Pants

namespace ExoticS4.BarGroups.MarkedEquiv

open KnotBar KnotBar.Satellite KnotBar.Pants KnotBar.Pants.Seed

variable {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
  (e : MarkedEquiv (satelliteBarGroups p₁ p₂ hp₁ hp₂) B)

/-- Each prescribed generator is in its own constituent image
(X l.1505–1512). -/
theorem knotGenerator_mem (i : Fin 2) (j : BarGenerator) :
    e.knotGenerator i j ∈ (B.incl i.castSucc (generatorZone j)).range := by
  rcases j with j | (j | j)
  · fin_cases i <;>
      exact ⟨e.piece _ _ (FreeGroup.of j), (e.incl_eq _ _ _).symm⟩
  · fin_cases i <;>
      exact ⟨e.piece _ _ (PresentedGroup.of j), (e.incl_eq _ _ _).symm⟩
  · fin_cases i <;>
      exact ⟨e.piece _ _ (PresentedGroup.of j), (e.incl_eq _ _ _).symm⟩

/-- Values at all unreserved interior vertices. There is no bound on the word
lengths, and no restriction coming from a representation (X l.1505–1594). -/
structure SeedKnotPantsWords (i : Fin 2) where
  /-- Four unreserved vertices in the free-pair zone. -/
  free : Fin 4 → B.piece i.castSucc 0
  /-- Six unreserved vertices in the link zone. -/
  link : Fin 6 → B.piece i.castSucc 1
  /-- Four unreserved vertices in the companion zone. -/
  companion : Fin 4 → B.piece i.castSucc 2

/-- The complete vertex assignment, including the identity, constituent
generators, and common meridian powers (X l.1505–1512). -/
def seedKnotPantsWord {i : Fin 2} (w : SeedKnotPantsWords (B := B) i) :
    Fin 28 → B.H i.castSucc :=
  let μ := B.selfA i.castSucc * B.selfB i.castSucc
  let W := B.gluingMeridian i
  ![1,
    B.incl _ 0 (w.free 0), B.incl _ 0 (w.free 1), B.incl _ 0 (w.free 2),
    μ ^ 1, μ ^ 2, μ ^ 3,
    B.incl _ 1 (w.link 0), B.incl _ 1 (w.link 1), B.incl _ 1 (w.link 2),
    B.incl _ 1 (w.link 3), B.incl _ 1 (w.link 4), B.incl _ 1 (w.link 5),
    W ^ 1, W ^ 2, W ^ 3,
    B.incl _ 2 (w.companion 0), B.incl _ 2 (w.companion 1),
    B.incl _ 2 (w.companion 2), B.incl _ 0 (w.free 3), B.incl _ 2 (w.companion 3),
    e.knotGenerator i (.inl 0), e.knotGenerator i (.inl 1),
    e.knotGenerator i (.inr (.inl 0)), e.knotGenerator i (.inr (.inl 1)),
    e.knotGenerator i (.inr (.inl 2)),
    e.knotGenerator i (.inr (.inr 0)), e.knotGenerator i (.inr (.inr 1))]

/-- The reserved vertices have exactly the seven required values
(X l.1505–1508). -/
theorem seedKnotPantsWord_generator {i : Fin 2} (w : SeedKnotPantsWords (B := B) i)
    (j : BarGenerator) :
    e.seedKnotPantsWord w (KnotBar.Pants.Seed.generatorVertex j) = e.knotGenerator i j := by
  rcases j with j | (j | j) <;> fin_cases j <;> rfl

/-- The two KnotBar.Pants.Seed.cycle assignments are powers of the prescribed common meridians
(X l.1509–1512). -/
theorem seedKnotPantsWord_cycle {i : Fin 2} (w : SeedKnotPantsWords (B := B) i) :
    (∀ t, e.seedKnotPantsWord w (KnotBar.Pants.Seed.cycle 0 t) =
      (B.selfA i.castSucc * B.selfB i.castSucc) ^ (t.val + 1)) ∧
    (∀ t, e.seedKnotPantsWord w (KnotBar.Pants.Seed.cycle 1 t) =
      B.gluingMeridian i ^ (t.val + 1)) := by
  constructor <;> intro t <;> fin_cases t <;> rfl

/-- All assigned words are in every constituent incident to their vertex
(X l.1511–1512). -/
theorem seedKnotPantsWord_mem {i : Fin 2} (w : SeedKnotPantsWords (B := B) i)
    (v : Fin 28) (z : Fin 3) (hv : KnotBar.Pants.Seed.inZone v z = true) :
    e.seedKnotPantsWord w v ∈ (B.incl i.castSucc z).range := by
  have hμ₀ : B.selfA i.castSucc * B.selfB i.castSucc ∈ (B.incl i.castSucc 0).range :=
    Subgroup.mul_mem _ (B.self_mem _).1 (B.self_mem _).2
  have hμ₁ := B.meridian_mem i.castSucc (Fin.castSucc_ne_last i)
  have hW₁ := (B.gluingMeridian_mem i).1
  have hW₂ := (B.gluingMeridian_mem i).2
  have hg := e.knotGenerator_mem i
  fin_cases v <;> fin_cases z <;>
    simp [KnotBar.Pants.Seed.inZone] at hv <;>
    first
    | exact Subgroup.one_mem _
    | exact ⟨_, rfl⟩
    | exact Subgroup.pow_mem _ hμ₀ _
    | exact Subgroup.pow_mem _ hμ₁ _
    | exact Subgroup.pow_mem _ hW₁ _
    | exact Subgroup.pow_mem _ hW₂ _
    | exact hg (.inl 0)
    | exact hg (.inl 1)
    | exact hg (.inr (.inl 0))
    | exact hg (.inr (.inl 1))
    | exact hg (.inr (.inl 2))
    | exact hg (.inr (.inr 0))
    | exact hg (.inr (.inr 1))

/-- Arbitrary interior words after `n` companion-zone subdivisions
(X 1500–1512, 1523–1594). Every added vertex has an independent word. -/
structure KnotPantsWords (n : ℕ) (i : Fin 2) where
  /-- The original fourteen interior words. -/
  initial : SeedKnotPantsWords (B := B) i
  /-- Words at the additional companion-zone vertices. -/
  additional : Fin n → B.piece i.castSucc 2

/-- All vertex values for arbitrary stabilized genus `27 + n`
(X 1493–1512). -/
def knotPantsWord {n : ℕ} {i : Fin 2} (w : KnotPantsWords (B := B) n i) :
    KnotBar.Pants.Vertex n → B.H i.castSucc :=
  Sum.elim (e.seedKnotPantsWord w.initial) (fun j => B.incl _ 2 (w.additional j))

/-- The reference vertex has value one (X 1494–1495, 1505). -/
theorem knotPantsWord_zero {n : ℕ} {i : Fin 2} (w : KnotPantsWords (B := B) n i) :
    e.knotPantsWord w (.inl 0) = 1 := rfl

/-- The seven reserved values are preserved by every refinement (X 1505–1508). -/
theorem knotPantsWord_generator {n : ℕ} {i : Fin 2}
    (w : KnotPantsWords (B := B) n i) (j : BarGenerator) :
    e.knotPantsWord w (KnotBar.Pants.generatorVertex j) = e.knotGenerator i j :=
  e.seedKnotPantsWord_generator w.initial j

/-- The two separating cycles retain their meridian powers (X 1509–1512). -/
theorem knotPantsWord_cycle {n : ℕ} {i : Fin 2}
    (w : KnotPantsWords (B := B) n i) :
    (∀ t, e.knotPantsWord w (KnotBar.Pants.cycle 0 t) =
      (B.selfA i.castSucc * B.selfB i.castSucc) ^ (t.val + 1)) ∧
    (∀ t, e.knotPantsWord w (KnotBar.Pants.cycle 1 t) =
      B.gluingMeridian i ^ (t.val + 1)) :=
  e.seedKnotPantsWord_cycle w.initial

/-- Every vertex word belongs to each incident constituent (X 1511–1512). -/
theorem knotPantsWord_mem {n : ℕ} {i : Fin 2} (w : KnotPantsWords (B := B) n i)
    (v : KnotBar.Pants.Vertex n) (z : Fin 3) (hv : KnotBar.Pants.inZone v z = true) :
    e.knotPantsWord w v ∈ (B.incl i.castSucc z).range := by
  cases v with
  | inl v => exact e.seedKnotPantsWord_mem w.initial v z hv
  | inr j =>
    fin_cases z <;> simp [KnotBar.Pants.inZone] at hv
    exact ⟨w.additional j, rfl⟩

/-- The seven reserved generators generate for every enlarged triangulation
(X 1505–1522). -/
theorem knotPantsWord_generates {n : ℕ} {i : Fin 2} (w : KnotPantsWords (B := B) n i) :
    Subgroup.closure (Set.range (e.knotPantsWord w)) = ⊤ :=
  e.generates_of_generatorVertex i (e.knotPantsWord w) KnotBar.Pants.generatorVertex
    (e.knotPantsWord_generator w)

/-- Every refined cuff difference lies in one constituent (X 1511–1512). -/
theorem knotPantsWord_narrow {n : ℕ} {i : Fin 2} (w : KnotPantsWords (B := B) n i)
    (r : KnotBar.Pants.Edge n) :
    ∃ (j : Fin 3) (g : B.H i.castSucc),
      g * (e.knotPantsWord w (KnotBar.Pants.edge r).1 *
        (e.knotPantsWord w (KnotBar.Pants.edge r).2)⁻¹) * g⁻¹ ∈
        (B.incl i.castSucc j).range := by
  refine ⟨KnotBar.Pants.edgeZone r, 1, ?_⟩
  simpa only [one_mul, inv_one, mul_one] using
    (B.incl i.castSucc (KnotBar.Pants.edgeZone r)).range.mul_mem
      (e.knotPantsWord_mem w _ _ (KnotBar.Pants.edge_inZone r).1)
      ((B.incl i.castSucc (KnotBar.Pants.edgeZone r)).range.inv_mem
        (e.knotPantsWord_mem w _ _ (KnotBar.Pants.edge_inZone r).2))

end ExoticS4.BarGroups.MarkedEquiv
