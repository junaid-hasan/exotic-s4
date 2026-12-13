module

public import ExoticS4.Lib.Movie.FlagAffineExceptional

/-! # Regular slices in a rescaled interval (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily.AffineTime

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A B : FlagFamily M} (c : AffineTime A B)

variable {s : ℝ} {k : ℕ}

include c in
theorem core_mem {p : M} : p ∈ B.core ↔ p ∈ A.core := by rw [c.core]

theorem time_symm (s : ℝ) : c.symm.time (c.time s) = s := c.time.symm_apply_apply s

theorem multiple_symm (q : A.multiple k) :
    c.symm.multipleMap k (c.multipleMap _ q) = q :=
  Subtype.ext (Prod.ext (c.time_symm _) rfl)

/-- Ordinary slices remain ordinary, including their height critical points, the
actual immersed incidence charts and the strict separation of event heights
(F l.587–601). -/
theorem regular (h : RegularFlagSlice A s) : RegularFlagSlice B (c.time s) where
  single p hp he := c.single <| h.single p ((c.core_mem).mp hp)
    (he.imp (c.branch _ _).mp (c.critical _ _).mp)
  isolated_height_critical p hp he := by
    simp only [c.critical]
    exact h.isolated_height_critical p (c.core_mem.mp hp) ((c.critical _ _).mp he)
  double q hq hu := by
    obtain ⟨x, rfl⟩ := (c.multipleMap _).surjective q
    obtain ⟨hn, d, hd⟩ := h.double x (c.time.injective hq) (fun i => c.core_mem.mp (hu i))
    refine ⟨fun i => ⟨mt (c.branch _ _).mp (hn i).1, mt (c.critical _ _).mp (hn i).2⟩,
      c.double d, ?_⟩
    rwa [c.fibre_height]
  triple q hq hu := by
    obtain ⟨x, rfl⟩ := (c.multipleMap _).surjective q
    obtain ⟨hn, d, hd⟩ := h.triple x (c.time.injective hq) (fun i => c.core_mem.mp (hu i))
    refine ⟨fun i => ⟨mt (c.branch _ _).mp (hn i).1, mt (c.critical _ _).mp (hn i).2⟩,
      c.stratum d, ?_⟩
    rw [c.stratum_time, c.deriv_comp]
    exact mul_ne_zero c.pos.ne' hd
  regular_multiple_at_time k hk h₂ q hq hu := by
    obtain ⟨x, rfl⟩ := (c.multipleMap _).surjective q
    exact c.fixedMultiple (h.regular_multiple_at_time _ hk h₂ x
      (c.time.injective hq) (fun i => c.core_mem.mp (hu i)))
  no_quadruple q hq hu := by
    obtain ⟨x, rfl⟩ := (c.multipleMap _).surjective q
    exact h.no_quadruple x (c.time.injective hq) (fun i => c.core_mem.mp (hu i))
  distinct_heights u v hu hv ou ov e :=
    h.distinct_heights (c.symm.config u) (c.symm.config v)
      ((congrArg c.symm.time hu).trans (c.time_symm _))
      ((congrArg c.symm.time hv).trans (c.time_symm _))
      (c.symm.ordinaryConfig ou) (c.symm.ordinaryConfig ov) e

theorem restrict_regular (h : FlagGeneric B)
    (hi : MapsTo c.time (Icc 0 1) (Icc 0 1)) (h₀ : B.IsNonexceptional (c.time 0))
    (h₁ : B.IsNonexceptional (c.time 1)) (hs : s ∈ Icc (0 : ℝ) 1)
    (hn : A.IsNonexceptional s) : RegularFlagSlice A s := by
  have h' : B.IsNonexceptional (c.time s) := by
    rcases hs.1.eq_or_lt with he | hl
    · rwa [← he]
    rcases hs.2.eq_or_lt with he | hr
    · rwa [he]
    exact c.nonexceptional hn (fun _ => ⟨hl, hr⟩)
  have e := c.symm.regular (h.ordinary_slice _ (hi hs) h')
  rwa [c.time_symm] at e

theorem charts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : A.multiple k}
    (h : Nonempty (FlagStratumChart (B.multiple k) (c.multipleMap k q) E)) :
    Nonempty (FlagStratumChart (A.multiple k) q E) := by
  have he := h.map (fun d => c.symm.stratum d)
  rwa [c.multiple_symm] at he

theorem backwardBranch {p : M} (h : Nonempty (FlagBranchChart B (c.time s) p)) :
    Nonempty (FlagBranchChart A s p) := by
  have he := h.map (fun b => c.symm.branchChart b)
  rwa [c.time_symm] at he

end ExoticS4.Movie.FlagFamily.AffineTime
