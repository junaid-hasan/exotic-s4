module

public import ExoticS4.Paper.Characters.ConcreteMatchedPin
public import ExoticS4.Paper.Characters.ExternalIntegrality
public import ExoticS4.Paper.Characters.FiniteExternal

/-!
# External rigidity and finite-word pole exclusion for the concrete matched pin

This file connects the concrete rigid matched pin of `ConcreteMatchedPin` (`Proposition 3.2(1)–(2)`,
paper X lines 1117–1313), the marked satellite bar presentations of `ConcreteBarPresentations`
(X lines 857–888, 956–961, 1292–1313), and the concrete bar groups of `SatelliteBarGroups` directly
to the downstream external-rigidity, tangent-independence, finite-generation, and pole-exclusion
results (paper X, Proposition 3.2(1)–(3), lines 1156–1163, 2130–2219; `PLAN.md` I.21–I.22):

1. `MatchedPinData.dense` and `MatchedPinData.exists_tangent` lift whole-bar Zariski density and
   nonzero differentials of the four polygon traces directly to `MatchedPinData`, without requiring
   narrow Heegaard markings (`NarrowMarking`).
2. `satelliteBarGroups_piece_fg` and `satelliteBarGroups_handle_fg` prove finite generation of every
   constituent vertex group and the product handlebody of `satelliteBarGroups p₁ p₂ hp₁ hp₂`,
   yielding a finite generating set of external words `exists_finite_external_generators_satellite`
   for `ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R` over any Noetherian ring `R`.
3. `exists_finite_pole_test_of_rigid` generalizes `FiniteExternal.exists_finite_pole_test` to any
   affine-rigid `MatchedPinData` with marked knot-bar presentations and finitely generated
   constituent and handlebody groups, removing the `NarrowMarking` hypothesis and obtaining a
   uniform finite test set for all valued fields and residue embeddings.
4. The `satellitePin_*` theorems and `exists_concrete_rigid_pin_with_finite_pole_test` specialize
   this chain to the concrete rigid matched pin of `exists_concrete_rigid_matchedPin`.
-/

@[expose] public section

namespace ExoticS4

/-- Whole-bar Zariski density follows from constituent density on vertex zero, without requiring
narrow Heegaard markings (paper X, Proposition 3.2(1), lines 1156–1157). -/
theorem MatchedPinData.dense {k : Type} [Field k] [CharZero k] {B : BarGroups}
    (pin : MatchedPinData k B) (i : Fin 3)
    (P : MvPolynomial (Fin 2 × Fin 2) k)
    (h : ∀ g, MvPolynomial.eval (fun ij => (pin.ρ i g).val ij.1 ij.2) P = 0) :
    ∀ A : Matrix.SpecialLinearGroup (Fin 2) k,
      MvPolynomial.eval (fun ij => A.val ij.1 ij.2) P = 0 :=
  pin.dense_constituent i 0 (.inr rfl) P (fun g => h (B.incl i 0 g))

/-- Each of the four polygon traces `(x, y, X, Y)` has nonzero differential on the tangent space of
the matching surface at any `MatchedPinData` (node I.21; paper X, Proposition 3.2(1),
lines 1158–1160). -/
theorem MatchedPinData.exists_tangent {k : Type} [Field k] [CharZero k] {B : BarGroups}
    (pin : MatchedPinData k B) (v : Fin 4) :
    ∃ ξ : Fin 5 → k,
      (matchingJacobian pin.c pin.h pin.C pin.H' pin.x pin.y pin.X pin.Y pin.Z).mulVec ξ = 0 ∧
      ξ v.castSucc ≠ 0 := by
  set J := matchingJacobian pin.c pin.h pin.C pin.H' pin.x pin.y pin.X pin.Y pin.Z with hJ
  set M := J.submatrix id (Fin.succAbove v.castSucc) with hM
  have hr : Module.finrank k (LinearMap.range M.mulVecLin) = Module.finrank k (Fin 3 → k) := by
    rw [Matrix.finrank_range_mulVecLin, hM, hJ, pin.jacobian v]
    simp
  have htop : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hr
  obtain ⟨η, hη⟩ : ∃ η, M.mulVec η = J.mulVec (Pi.single v.castSucc 1) := by
    have : J.mulVec (Pi.single v.castSucc 1) ∈ LinearMap.range M.mulVecLin := by
      rw [htop]
      trivial
    exact this
  have hins : J.mulVec (Fin.insertNth v.castSucc (0 : k) η) = M.mulVec η := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.submatrix_apply, id]
    rw [Fin.sum_univ_succAbove _ v.castSucc]
    simp
  refine ⟨Pi.single v.castSucc 1 - Fin.insertNth v.castSucc (0 : k) η, ?_, ?_⟩
  · rw [Matrix.mulVec_sub, hins, hη, sub_self]
  · simp

end ExoticS4

namespace ExoticS4.Characters

open SL2 KnotBar.Satellite SweepAlgebra MatchedPoint MatchedCoordinateRing
open scoped PowerSeries LaurentSeries

/-! ### 1. Finite generation of all constituent groups of `satelliteBarGroups` -/

private theorem presentedGroup_fg_of_finite {α : Type*} [Finite α] (rels : Set (FreeGroup α)) :
    Group.FG (PresentedGroup rels) :=
  Group.fg_of_surjective (PresentedGroup.mk_surjective rels)

/-- Every constituent vertex group of the two concrete knot bars in `satelliteBarGroups` is
finitely generated (each is `FreeGroup (Fin 2)`, `LinkGroup`, or `TorusKnotGroup pᵢ`;
paper X, lines 926–990, 2128–2129). -/
theorem satelliteBarGroups_piece_fg (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) :
    ∀ i : Fin 2, ∀ j, Group.FG ((satelliteBarGroups p₁ p₂ hp₁ hp₂).piece i.castSucc j) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact inferInstanceAs (Group.FG (FreeGroup (Fin 2)))
  · exact presentedGroup_fg_of_finite linkRelators
  · exact presentedGroup_fg_of_finite ({torusKnotRelator p₁} : Set (FreeGroup (Fin 2)))
  · exact inferInstanceAs (Group.FG (FreeGroup (Fin 2)))
  · exact presentedGroup_fg_of_finite linkRelators
  · exact presentedGroup_fg_of_finite ({torusKnotRelator p₂} : Set (FreeGroup (Fin 2)))

/-- The product handlebody group `(satelliteBarGroups p₁ p₂ hp₁ hp₂).H 2 = FreeGroup (Fin 2)` is
finitely generated (paper X, lines 888, 2128–2129). -/
theorem satelliteBarGroups_handle_fg (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) :
    Group.FG ((satelliteBarGroups p₁ p₂ hp₁ hp₂).H 2) :=
  inferInstanceAs (Group.FG (FreeGroup (Fin 2)))

/-- Over any Noetherian commutative ring `R`, a finite set of external words generates the universal
external squared-trace algebra `ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R`
(paper X, lines 2128–2129, 2166–2175). -/
theorem exists_finite_external_generators_satellite (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
    (R : Type) [CommRing R] [IsNoetherianRing R] :
    ∃ s : Finset (Σ i, ExternalWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) i),
      Algebra.adjoin R
        (Set.range fun j : s =>
          squareSymbol (universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) R j.val.1 j.val.2) = ⊤ :=
  exists_finite_external_generators (satelliteBarGroups p₁ p₂ hp₁ hp₂) R
    (satelliteBarGroups_piece_fg p₁ p₂ hp₁ hp₂) (satelliteBarGroups_handle_fg p₁ p₂ hp₁ hp₂)

/-! ### 2. Finite-word pole exclusion for any affine-rigid `MatchedPinData` -/

/-- Generalization of `FiniteExternal.exists_finite_pole_test` to any `MatchedPinData` with
affine-line rigidity, marked knot-bar presentations, and finitely generated constituent and
handlebody groups, removing the `NarrowMarking` hypothesis (paper X, lines 2130–2219). A single
finite set `s` of external words generates `ExternalAlgebra B R` and certifies both vanishing of
all low coefficients and integrality of `φ z` for every `z : ExternalAlgebra B R`. -/
theorem exists_finite_pole_test_of_rigid {B : BarGroups} {k : Type} [Field k] [CharZero k]
    (pin : MatchedPinData k B) (rigid : pin.AffineRigid)
    (P : ∀ i : Fin 2, KnotBarPresentation B i)
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (hfg : ∀ i : Fin 2, ∀ j, Group.FG (B.piece i.castSucc j))
    (handle : Group.FG (B.H 2)) :
    ∃ s : Finset (Σ i, ExternalWord B i),
      Algebra.adjoin R
        (Set.range fun j : s => squareSymbol (universal B R) R j.val.1 j.val.2) = ⊤ ∧
      ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L] [Algebra k L]
        (O : ValuationSubring K) (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
        (d : ℕ) (A : s → O⟦X⟧) (φ : ExternalAlgebra B R →+* K⸨X⸩),
        (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
        (∀ j : s, φ (squareSymbol (universal B R) R j.val.1 j.val.2) =
          integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
        (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
        (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
          algebraMap k L (tr (pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
        (∀ j n, n < d → (A j).coeff n = 0) ∧
        (∀ z : ExternalAlgebra B R, φ z ∈ (integralSeries O).range) := by
  obtain ⟨s, hs⟩ := exists_finite_external_generators B R hfg handle
  refine ⟨s, hs, ?_⟩
  intro K L _ _ _ _ _ O base incl d A φ hC hX hres htop
  have hreal : pin.Realizable := pin.realizable_of_presentation P
  exact ⟨external_low_coeff_zero pin rigid hreal (fun j : s => j.val) hs O base incl d A φ
      hC hX hres htop,
    external_integral_series pin rigid hreal (fun j : s => j.val) hs O base incl d A φ
      hC hX hres htop⟩

/-! ### 3. Downstream consequences for concrete satellite pins -/

section ConcreteSatellitePin

variable {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {K : Type} [Field K] [CharZero K]

/-- Rigidity on open subsets of `P¹` implies rigidity on the affine line for any rigid pin on
`satelliteBarGroups p₁ p₂ hp₁ hp₂` (paper X, Proposition 3.2(2) and lines 2206–2207). -/
theorem satellitePin_affineRigid
    (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)) (hrigid : pin.Rigid) :
    pin.AffineRigid :=
  hrigid.affineRigid

/-- Any `MatchedPinData` on `satelliteBarGroups p₁ p₂ hp₁ hp₂` has the realization property of
paper X, lines 2130–2138, via the marked presentations `satelliteKnotBarPresentation`. -/
theorem satellitePin_realizable
    (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)) :
    pin.Realizable :=
  pin.realizable_of_presentation (satelliteKnotBarPresentation p₁ p₂ hp₁ hp₂)

/-- Each of the four polygon traces `(x, y, X, Y)` has nonzero differential on the tangent space
of the matching surface at any `MatchedPinData` on `satelliteBarGroups p₁ p₂ hp₁ hp₂`
(node I.21; paper X, Proposition 3.2(1), lines 1158–1160). -/
theorem satellitePin_exists_tangent
    (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)) (v : Fin 4) :
    ∃ ξ : Fin 5 → K,
      (matchingJacobian pin.c pin.h pin.C pin.H' pin.x pin.y pin.X pin.Y pin.Z).mulVec ξ = 0 ∧
      ξ v.castSucc ≠ 0 :=
  pin.exists_tangent v

/-- Every regular rational external-trace family through a rigid satellite pin is constant, with
no separate `KnotBarPresentation` hypothesis (paper X, Proposition 3.2(2), lines 1161–1163,
2157–2160). -/
theorem satellitePin_external_family_constant
    {A L : Type} [CommRing A] [Field L] [IsAlgClosed L] [Algebra K L]
    (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)) (hrigid : pin.Rigid)
    (u : ∀ i, (satelliteBarGroups p₁ p₂ hp₁ hp₂).H i →* Matrix.SpecialLinearGroup (Fin 2) A)
    (R : Type) [CommRing R] [Algebra R A]
    (χ : squareAlgebra (R := R) (externalTraces u) →+* RatFunc L)
    {t : Fin 4 → A}
    (hm : PolygonMatched (satelliteBarGroups p₁ p₂ hp₁ hp₂) (fun i g => tr (u i g) ^ 2) t)
    (bad : Finset L) (s₀ : L) (hs : s₀ ∉ bad)
    (hpoles : ∀ i e, ∀ a ∉ bad, (χ (squareSymbol u R i e)).denom.eval a ≠ 0)
    (hpin : ∀ i e, (χ (squareSymbol u R i e)).eval (RingHom.id L) s₀ =
      algebraMap K L (tr (pin.ρ i e.eval) ^ 2)) :
    ∀ i e, ∃ a : L, χ (squareSymbol u R i e) = RatFunc.C a :=
  external_family_constant pin hrigid u R (satelliteKnotBarPresentation p₁ p₂ hp₁ hp₂)
    χ hm bad s₀ hs hpoles hpin

/-- Once the single-centre valuation test holds on any finite generating family of external words,
every element of `ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R` has an integral power
series (paper X, lines 2208–2219). -/
theorem satellitePin_external_integral_series
    {R K' L : Type} [CommRing R] [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L]
    [Algebra K L]
    (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)) (hrigid : pin.Rigid)
    {ι : Type} [Finite ι]
    (w : ι → Σ i, ExternalWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) i)
    (hgen : Algebra.adjoin R (Set.range fun j =>
      squareSymbol (universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) R (w j).1 (w j).2) = ⊤)
    (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
    (d : ℕ) (A : ι → O⟦X⟧)
    (φ : ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R →+* K'⸨X⸩)
    (hC : ∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a)))
    (hX : ∀ j, φ (squareSymbol (universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) R
      (w j).1 (w j).2) = integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d))
    (hres : ∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0)
    (htop : ∀ j, incl (IsLocalRing.residue O ((A j).coeff d)) =
      algebraMap K L (tr (pin.ρ (w j).1 (w j).2.eval) ^ 2))
    (z : ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) :
    φ z ∈ (integralSeries O).range :=
  external_integral_series pin (satellitePin_affineRigid pin hrigid)
    (satellitePin_realizable pin) w hgen O base incl d A φ hC hX hres htop z

/-- **Finite-word pole exclusion** on `satelliteBarGroups p₁ p₂ hp₁ hp₂`
(paper X, lines 2166–2219): given a rigid matched pin `pin` and a Noetherian ring `R`, there is a
fixed finite set `s` of external words generating `ExternalAlgebra` over `R` such that for every
algebraically closed valued field `K'`, algebraically closed `K`-extension `L`, valuation subring
`O ⊆ K'`, and Laurent-series point `φ` whose numerators over `X^d` reduce to the pin in degree `d`
and to zero in lower degrees, all coefficients of degree `< d` vanish and `φ z` is integral for
every `z : ExternalAlgebra`. -/
theorem satellitePin_exists_finite_pole_test
    (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)) (hrigid : pin.Rigid)
    (R : Type) [CommRing R] [IsNoetherianRing R] :
    ∃ s : Finset (Σ i, ExternalWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) i),
      Algebra.adjoin R
        (Set.range fun j : s =>
          squareSymbol (universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) R j.val.1 j.val.2) = ⊤ ∧
      ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra K L]
        (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
        (d : ℕ) (A : s → O⟦X⟧)
        (φ : ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R →+* K'⸨X⸩),
        (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
        (∀ j : s, φ (squareSymbol (universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) R
          j.val.1 j.val.2) =
          integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
        (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
        (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
          algebraMap K L (tr (pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
        (∀ j n, n < d → (A j).coeff n = 0) ∧
        (∀ z : ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R,
          φ z ∈ (integralSeries O).range) :=
  exists_finite_pole_test_of_rigid pin (satellitePin_affineRigid pin hrigid)
    (satelliteKnotBarPresentation p₁ p₂ hp₁ hp₂) R
    (satelliteBarGroups_piece_fg p₁ p₂ hp₁ hp₂) (satelliteBarGroups_handle_fg p₁ p₂ hp₁ hp₂)

end ConcreteSatellitePin

/-! ### 4. Existence of a concrete rigid pin with finite-word pole exclusion -/

/-- **Concrete rigid matched pin with external rigidity and finite-word pole exclusion**
(paper X, Proposition 3.2(1)–(3), lines 1117–1313, 2130–2219; `PLAN.md` I.15, I.18–I.22).

There exist distinct primes `5 ≤ p₁ < p₂`, an algebraically closed characteristic-zero field `K`,
and a matched pin `pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)` simultaneously
satisfying:
- rigidity on open subsets of `P¹` (`pin.Rigid`) and on the affine line (`pin.AffineRigid`);
- the generic-point realization property (`pin.Realizable`);
- nonzero differential of each of the four polygon traces `(x, y, X, Y)` on the tangent space of
  the matching surface;
- finite-word pole exclusion and integrality of `ExternalAlgebra` over every Noetherian base ring
  `R`, algebraically closed valued field `K'`, and algebraically closed extension `L` of `K`. -/
theorem exists_concrete_rigid_pin_with_finite_pole_test :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable ∧
      (∀ v : Fin 4, ∃ ξ : Fin 5 → K,
        (matchingJacobian pin.c pin.h pin.C pin.H' pin.x pin.y pin.X pin.Y pin.Z).mulVec ξ = 0 ∧
        ξ v.castSucc ≠ 0) ∧
      (∀ (R : Type) [CommRing R] [IsNoetherianRing R],
        ∃ s : Finset (Σ i, ExternalWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) i),
          Algebra.adjoin R
            (Set.range fun j : s =>
              squareSymbol (universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) R
                j.val.1 j.val.2) = ⊤ ∧
          ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra K L]
            (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
            (d : ℕ) (A : s → O⟦X⟧)
            (φ : ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R →+* K'⸨X⸩),
            (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
            (∀ j : s, φ (squareSymbol (universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) R
              j.val.1 j.val.2) =
              integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
            (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
            (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
              algebraMap K L (tr (pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
            (∀ j n, n < d → (A j).coeff n = 0) ∧
            (∀ z : ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R,
              φ z ∈ (integralSeries O).range)) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, K, _, _, _, pin, hp₁_prime, hp₂_prime, hp₁5, hp12, hrigid⟩ :=
    exists_concrete_rigid_matchedPin
  exact ⟨p₁, p₂, hp₁, hp₂, K, inferInstance, inferInstance, inferInstance, pin,
    hp₁_prime, hp₂_prime, hp₁5, hp12,
    hrigid,
    satellitePin_affineRigid pin hrigid,
    satellitePin_realizable pin,
    satellitePin_exists_tangent pin,
    fun R _ _ => satellitePin_exists_finite_pole_test pin hrigid R⟩

end ExoticS4.Characters
