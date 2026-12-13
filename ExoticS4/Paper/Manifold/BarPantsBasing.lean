module

public import ExoticS4.Paper.Manifold.BarHeegaard

/-! # Choosing the basing paths of already placed pants curves

X l.1493–1496 first identifies oriented edge meridians up to conjugation.
Once the actual pants are placed and the orientations are chosen, the basing
paths can be chosen independently to obtain the exact prescribed group
elements. This does not change any circle or any annular or pants chart.
-/

@[expose] public section

namespace ExoticS4.KnotBar

/-- Every element of the path-order fundamental group is represented by an
actual loop (used for the basing paths in X l.1493–1496). -/
theorem exists_pathClass_eq {X : Type*} [TopologicalSpace X] {x : X}
    (a : PathGroup X x) : ∃ l : Path x x, pathClass l = a := by
  exact ⟨_, congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q))
    (Quotient.out_eq (FundamentalGroup.toPath a.unop))⟩

/-- Prepending a loop to a cuff's basing path conjugates its class, with
the path-order convention of X l.736 and l.1493–1496. -/
theorem pathClass_prepend_tail {X : Type*} [TopologicalSpace X] {x y : X}
    (k : Path x x) (t : Path x y) (l : Path y y) :
    pathClass (((k.trans t).trans l).trans (k.trans t).symm) =
      pathClass k * pathClass ((t.trans l).trans t.symm) * (pathClass k)⁻¹ := by
  rw [← pathClass_symm, ← pathClass_trans, ← pathClass_trans]
  apply pathClass_eq
  simp only [Path.trans_symm, ← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

/-- Rechoose only the basing paths of the fixed pants curves
(X l.1493–1496). All annuli, complementary charts, leg parameters and
orientations are inherited from `D`. -/
noncomputable def BarPantsDecomposition.prependTails {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSurface H g}
    {legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)}
    (D : BarPantsDecomposition S legs)
    (k : Fin (3 * g - 3) → Path H.basepoint H.basepoint) :
    BarPantsDecomposition S legs where
  toBarCuffPlacement := { cuff := D.cuff, tail := fun r => (k r).trans (D.tail r) }
  toBarPantsComplement := D.toBarPantsComplement

/-- Rechoosing the tails realizes the specified conjugation on every cuff
(X l.1493–1496). -/
theorem BarPantsDecomposition.prependTails_cuffClass {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSurface H g}
    {legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)}
    (D : BarPantsDecomposition S legs)
    (k : Fin (3 * g - 3) → Path H.basepoint H.basepoint) (r : Fin (3 * g - 3)) :
    (D.prependTails k).cuffClass r = pathClass (k r) * D.cuffClass r * (pathClass (k r))⁻¹ :=
  pathClass_prepend_tail (k r) (D.tail r) _

/-- Conjugacy of the actual oriented curves suffices for exact based cuff
equations, without changing any embedded pants (X l.1493–1496). -/
theorem BarPantsDecomposition.exists_tails_of_isConj {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSurface H g}
    {legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)}
    (D : BarPantsDecomposition S legs) {Γ : Type*} [Group Γ]
    (e : PathGroup H.carrier H.basepoint ≃* Γ) (word : Fin (3 * g - 3) → Γ)
    (h : ∀ r, IsConj (e (D.cuffClass r)) (word r)) :
    ∃ k : Fin (3 * g - 3) → Path H.basepoint H.basepoint,
      ∀ r, e ((D.prependTails k).cuffClass r) = word r := by
  choose c hc using fun r => isConj_iff.mp (h r)
  choose k hk using fun r => exists_pathClass_eq (e.symm (c r))
  exact ⟨k, fun r => by simpa [prependTails_cuffClass, hk] using hc r⟩

end ExoticS4.KnotBar
