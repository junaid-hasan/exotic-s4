module

public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentTransport
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Maximal intervals on a circle cut at an unselected piece

After rotating an unselected piece to position zero, every selected path
has increasing finite position. Thus the actual maximal intervals have
disjoint closed endpoint intervals, including at the cut
(BHPW (2.19), l.616–620, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation.CutCircle

variable {n : ℕ} (R : Fin (n + 1) → Prop) (hzero : ¬ R 0)

include hzero in
/-- A selected successor cannot wrap across the unselected cut
(BHPW l.616–620, 774). -/
theorem successor_position (x y : Piece R) (h : finRotate (n + 1) x.val = y.val) :
    x.val.val + 1 = y.val.val := by
  by_cases hx : x.val = Fin.last n
  · exact False.elim (hzero ((h.symm.trans (hx ▸ finRotate_last)) ▸ y.property))
  · exact (coe_finRotate_of_ne_last hx).symm.trans (congrArg Fin.val h)

include hzero in
/-- Every selected path increases its position without crossing the
cut (BHPW l.616–620, 774). -/
theorem path_position_le {x y : Piece R} (h : Path (finRotate (n + 1)) R x y) :
    x.val.val ≤ y.val.val := by
  induction h with
  | refl => exact le_rfl
  | tail h hstep ih => exact Nat.le_trans ih (Nat.le_of_lt
      ((Nat.lt_succ_self _).trans_eq (successor_position R hzero _ _ hstep)))

include hzero in
/-- Every position between the actual ends of a selected path belongs
to its support (BHPW l.616–620, 774). -/
theorem path_support {x y : Piece R} (h : Path (finRotate (n + 1)) R x y)
    (k : Fin (n + 1)) (hx : x.val.val ≤ k.val) (hy : k.val ≤ y.val.val) : R k := by
  induction h with
  | refl => exact (Fin.ext (Nat.le_antisymm hx hy) ▸ x.property)
  | @tail y z h hstep ih =>
    have hs := successor_position R hzero y z hstep
    by_cases hk : k.val ≤ y.val.val
    · exact ih hk
    · exact (Fin.ext (show z.val.val = k.val by omega) ▸ z.property)

/-- The actual initial and terminal closed endpoints of a maximal
selected interval (BHPW l.616–620, 774). -/
def intervalEndpoints : Initial (finRotate (n + 1)) R ↪ ℕ × ℕ where
  toFun a := (a.val.val.val, (endpoints (finRotate (n + 1)) R a).val.val.val + 1)
  inj' _ _ h := Subtype.ext (Subtype.ext (Fin.ext (congrArg Prod.fst h)))

include hzero in
/-- Every actual maximal interval has nondegenerate ordered closed
endpoints (BHPW l.616–620, 774). -/
theorem intervalEndpoints_lt (a : Initial (finRotate (n + 1)) R) :
    (intervalEndpoints R a).1 < (intervalEndpoints R a).2 :=
  Nat.lt_succ_of_le (path_position_le R hzero (endpoints_path _ R a))

include hzero in
/-- Distinct maximal selected intervals have disjoint closed endpoints
in the linear order beginning at the cut (BHPW l.616–620, 774). -/
theorem terminal_lt_initial (a b : Initial (finRotate (n + 1)) R) (hab : a ≠ b)
    (hle : a.val.val.val ≤ b.val.val.val) :
    (intervalEndpoints R a).2 < (intervalEndpoints R b).1 := by
  by_contra hn
  have hb : b.val.val ≠ 0 := fun he => hzero (he ▸ b.val.property)
  have hlt : a.val.val.val < b.val.val.val := lt_of_le_of_ne hle
    (fun he => hab (Subtype.ext (Subtype.ext (Fin.ext he))))
  have hp : ((finRotate (n + 1)).symm b.val.val).val = b.val.val.val - 1 :=
    coe_finRotate_symm_of_ne_zero hb
  exact b.property (path_support R hzero (endpoints_path _ R a)
    ((finRotate (n + 1)).symm b.val.val) (by omega)
    (by change ¬ (endpoints (finRotate (n + 1)) R a).val.val.val + 1 < b.val.val.val at hn; omega))

include hzero in
/-- Closed endpoints of distinct maximal intervals are strictly
separated, derived from maximality (BHPW l.616–620, 774). -/
theorem intervalEndpoints_disjoint (a b : Initial (finRotate (n + 1)) R) (hab : a ≠ b) :
    (intervalEndpoints R a).2 < (intervalEndpoints R b).1 ∨
      (intervalEndpoints R b).2 < (intervalEndpoints R a).1 :=
  (le_total a.val.val.val b.val.val.val).elim
    (fun h => .inl (terminal_lt_initial R hzero a b hab h))
    (fun h => .inr (terminal_lt_initial R hzero b a hab.symm h))

/-- The actual endpoints lie in the original finite subdivision
(BHPW l.616–620, 774). -/
theorem intervalEndpoints_mem (a : Initial (finRotate (n + 1)) R) :
    (intervalEndpoints R a).1 ∈ Finset.range (n + 2) ∧
      (intervalEndpoints R a).2 ∈ Finset.range (n + 2) :=
  ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt a.val.val.isLt),
    Finset.mem_range.mpr (Nat.succ_lt_succ (endpoints _ R a).val.val.isLt)⟩

include hzero in
/-- No maximal selected interval starts at the cut (BHPW l.616–620, 774). -/
theorem intervalEndpoints_start_pos (a : Initial (finRotate (n + 1)) R) :
    0 < (intervalEndpoints R a).1 :=
  Nat.pos_of_ne_zero (fun he => hzero ((show a.val.val = 0 from Fin.ext he) ▸ a.val.property))

end ExoticS4.Gl2.Blanchet.RegularContinuation.CutCircle
