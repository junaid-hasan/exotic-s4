module

public import ExoticS4.Lib.Movie.FlagAffineGeneric
public import Mathlib.Tactic.Ring

/-! # Restriction to a single geometric movie move (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {s : ℝ} {k : ℕ}

/-- Affine time on a subinterval (F l.599–601). -/
def elapsed (a b t : ℝ) := a + (b - a) * t

theorem elapsed_zero (a b : ℝ) : elapsed a b 0 = a := by simp [elapsed]
theorem elapsed_one (a b : ℝ) : elapsed a b 1 = b := by unfold elapsed; ring

theorem elapsed_strict {a b : ℝ} (h : a < b) : StrictMono (elapsed a b) :=
  fun _ _ h' => add_lt_add_right (mul_lt_mul_of_pos_left h' (sub_pos.mpr h)) _

theorem elapsed_mem {a b : ℝ} (h : a < b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    elapsed a b t ∈ Icc a b :=
  ⟨(elapsed_zero a b).symm.trans_le ((elapsed_strict h).monotone ht.1),
   ((elapsed_strict h).monotone ht.2).trans_eq (elapsed_one _ _)⟩

theorem elapsed_open {a b : ℝ} (h : a < b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    elapsed a b t ∈ Ioo a b :=
  ⟨(elapsed_zero a b).symm.trans_lt (elapsed_strict h ht.1),
   (elapsed_strict h ht.2).trans_eq (elapsed_one _ _)⟩

/-- Restrict the family to a subinterval, retaining the smooth continuation
on the whole real line (F l.587–601). -/
def subinterval (A : FlagFamily M) (a b : ℝ) : FlagFamily M where
  embed t := A.embed (elapsed a b t)
  smooth := A.smooth.comp
    (((show ContDiff ℝ ∞ (elapsed a b) by unfold elapsed; fun_prop).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)
  embedding _ := A.embedding _
  immersion _ := A.immersion _
  core := A.core
  compact_core := A.compact_core

variable {a b : ℝ}

/-- The increasing affine identification of the continued parameters (F l.599–601). -/
def includeInterval (A : FlagFamily M) (h : a < b) :
    AffineTime (A.subinterval a b) A where
  time :=
    { toFun := elapsed a b
      invFun := fun t => (t - a) / (b - a)
      left_inv := fun t => by simp [elapsed, mul_div_cancel_left₀ _ (sub_pos.mpr h).ne']
      right_inv := fun t => by simp [elapsed, mul_div_cancel₀ _ (sub_pos.mpr h).ne'] }
  slope := b - a
  pos := sub_pos.mpr h
  add := fun s t => by change elapsed a b _ = elapsed a b _ + _; unfold elapsed; ring
  embed _ := rfl
  core := rfl

theorem openInterval (A : FlagFamily M) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1) :
    MapsTo (A.includeInterval h).time (Ioo 0 1) (Ioo 0 1) :=
  fun _ ht => ⟨ha.trans_lt (elapsed_open h ht).1, (elapsed_open h ht).2.trans_le hb⟩

theorem generic_subinterval (hg : FlagGeneric A) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1)
    (h₀ : A.IsNonexceptional a) (h₁ : A.IsNonexceptional b) :
    FlagGeneric (A.subinterval a b) := by
  apply (A.includeInterval h).restrict_generic hg _ (A.openInterval ha h hb)
  · change A.IsNonexceptional (elapsed a b 0)
    rwa [elapsed_zero]
  · change A.IsNonexceptional (elapsed a b 1)
    rwa [elapsed_one]
  · exact fun _ ht => ⟨ha.trans (elapsed_mem h ht).1, (elapsed_mem h ht).2.trans hb⟩

/-- If the subinterval contains at most one event, its restriction is elementary
in the sense of CRS Theorem 3.3.3 (F l.599–601). -/
theorem one_event (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1)
    (hu : ∀ p q : ExceptionalPoint A, p.parameter ∈ Ioo a b → q.parameter ∈ Ioo a b → p = q)
    (p q : ExceptionalPoint (A.subinterval a b)) : p = q :=
  ((A.includeInterval h).events (A.openInterval ha h hb)).injective
    (hu _ _ (elapsed_open h p.active) (elapsed_open h q.active))

end ExoticS4.Movie.FlagFamily
