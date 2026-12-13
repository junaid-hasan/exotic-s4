module

public import ExoticS4.Lib.Movie.FlagAffineRegular

/-! # Genericity on a subinterval with regular endpoints (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A B : FlagFamily M} (c : AffineTime A B)

variable {s : ℝ} {k : ℕ}

theorem backPair {x : Fin 2 → M} (h : B.IsTransverseStillPair (c.time s) x) :
    A.IsTransverseStillPair s x := by
  have e := c.symm.transversePair h
  rwa [c.time_symm] at e

theorem backTriple {x : Fin 3 → M} (h : B.IsRegularTripleAtTime (c.time s) x) :
    A.IsRegularTripleAtTime s x := by
  have e := c.symm.fixedMultiple h
  rwa [c.time_symm] at e

include c in
theorem core_sources {x : Fin k → M} (h : ∀ i, x i ∈ A.core) : ∀ i, x i ∈ B.core :=
  fun i => c.core_mem.mpr (h i)

/-- Restricting to an interval whose endpoints contain no exceptional configurations
preserves the entire list of genericity tests (F l.587–601, CRS Theorem 3.3.3). -/
theorem restrict_generic (h : FlagGeneric B)
    (hi : MapsTo c.time (Icc 0 1) (Icc 0 1)) (ho : MapsTo c.time (Ioo 0 1) (Ioo 0 1))
    (h₀ : B.IsNonexceptional (c.time 0)) (h₁ : B.IsNonexceptional (c.time 1)) :
    FlagGeneric A where
  ordinary_slice _ := c.restrict_regular h hi h₀ h₁
  branch_charts t ht p hp hb := c.backwardBranch <|
    h.branch_charts _ (hi ht) _ (c.core_mem.mpr hp) ((c.branch _ _).mpr hb)
  double_charts q hq hu :=
    c.charts (h.double_charts (c.multipleMap _ q) (hi hq) (c.core_sources hu))
  triple_charts q hq hu :=
    c.charts (h.triple_charts (c.multipleMap _ q) (hi hq) (c.core_sources hu))
  regular_multiple k h₁ h₃ q hq hu := by
    have e := c.symm.regularMultiple
      (h.regular_multiple k h₁ h₃ (c.multipleMap _ q) (hi hq) (c.core_sources hu))
    rwa [c.multiple_symm] at e
  quadruple_triple_regular q hq hu i := c.backTriple <|
    h.quadruple_triple_regular (c.multipleMap _ q) (hi hq) (c.core_sources hu) i
  quadruple_still_transverse q hq hu i := c.backPair <|
    h.quadruple_still_transverse (c.multipleMap _ q) (hi hq) (c.core_sources hu) i
  no_quintuple q hq hu := h.no_quintuple (c.multipleMap _ q) (hi hq) (c.core_sources hu)
  branch_nondegenerate t ht p hp b := by
    have e := h.branch_nondegenerate _ (hi ht) _ (c.core_mem.mpr hp) (c.branchChart b)
    exact e.imp (c.ordinary _).mp ((Or.imp (c.fold _).mp (c.horizontal _).mp))
  branch_through_sheet_nondegenerate t ht p hp q hq hn hb hb' he := by
    have e := c.symm.mixedPassage (h.branch_through_sheet_nondegenerate _ (hi ht) p
      (c.core_mem.mpr hp) q (c.core_mem.mpr hq) hn ((c.branch _ _).mpr hb)
      (mt (c.branch _ _).mp hb') (by rwa [c.projection]))
    rwa [c.time_symm] at e
  mm6_passage q hq hu hc := by
    have e := c.symm.mm6 (h.mm6_passage (c.multipleMap _ q) (hi hq) (c.core_sources hu)
      (c.contains hc))
    rwa [c.multiple_symm] at e
  branch_fold_rank t ht p hp b hf := by
    have e := c.symm.familyBranch (h.branch_fold_rank _ (hi ht) _ (c.core_mem.mpr hp)
      (c.branchChart b) ((c.fold _).mpr hf))
    rwa [c.time_symm] at e
  triple_fold_pairs q hq hu d hd i :=
    c.backPair (h.triple_fold_pairs (c.multipleMap _ q) (hi hq) (c.core_sources hu)
      (c.stratum d) (by rw [c.stratum_time, c.deriv_comp, hd, mul_zero]) i)
  birth_death_immersed t ht p hp hbd := mt (c.branch _ _).mpr <|
    h.birth_death_immersed _ (hi ht) _ (c.core_mem.mpr hp) (c.birthDeath hbd)
  morse_branch_regular t ht p hp hc hb := by
    have e := c.symm.morseBranch (h.morse_branch_regular _ (hi ht) _ (c.core_mem.mpr hp)
      ((c.critical _ _).mpr hc) ((c.branch _ _).mpr hb))
    rwa [c.time_symm] at e
  horizontal_branch_regular t ht p hp hn b hh := (c.transverse _ _).mp <|
    h.horizontal_branch_regular _ (hi ht) _ (c.core_mem.mpr hp) (mt (c.critical _ _).mp hn)
      (c.branchChart b) ((c.horizontal _).mpr hh)
  morse_sheet_regular q hq hu hc := by
    have hx : B.MorseSheetRegular (c.time q.val.1) q.val.2 :=
      h.morse_sheet_regular (c.multipleMap _ q) (hi hq) (c.core_sources hu)
        ((c.critical _ _).mpr hc)
    have e := c.symm.morseSheet hx
    rwa [c.time_symm] at e
  confluence_height_tangent q hq hu d hd v hv hv' := by
    have e := h.confluence_height_tangent (c.multipleMap _ q) (hi hq) (c.core_sources hu)
      (c.stratum d) (by rw [c.stratum_time, c.fderiv_comp, hd, smul_zero]) v hv
      (by rwa [c.stratum_height])
    rw [c.stratum_time, c.hessian] at e
    exact right_ne_zero_of_mul e
  finite_exceptional := Set.Finite.of_injOn (mapsTo_univ _ _)
    (c.events ho).injective.injOn h.finite_exceptional
  separated_exceptional_times := fun _ _ he => (c.events ho).injective
    (h.separated_exceptional_times (congrArg c.time he))

end ExoticS4.Movie.FlagFamily.AffineTime
