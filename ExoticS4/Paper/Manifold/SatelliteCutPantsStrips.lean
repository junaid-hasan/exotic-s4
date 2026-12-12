import ExoticS4.Paper.Manifold.SatelliteCutPantsModels

/-!
# Opening the two satellite pants sides into punctured cylinders

Unwrapping the boundary of the polar radius-height square at its inner-wall
midpoint gives one open interval. The separating slit removes a closed rectangle
in this angular cylinder, and the two ends of the cylinder are the two copies of
the original self meridian after cutting (X l.652–656, 864–883).
-/

open Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli

/-- Perimeter of the polar radius-height square with the midpoint of the inner wall removed. -/
def openRim := {q : I × I | (q.1=0 ∨ q.1=1 ∨ q.2=0 ∨ q.2=1) ∧ ¬(q.1=0 ∧ q.2=mid)}

private def trace (x : ℝ) : ℝ × ℝ :=
  if x ≤ -(3/2) then (0, -3/2-x) else
  if x ≤ -(1/2) then (x+3/2, 0) else
  if x ≤ 1/2 then (1, x+1/2) else
  if x ≤ 3/2 then (3/2-x, 1) else (0, 5/2-x)

private theorem trace_cont : Continuous trace := by
  unfold trace
  repeat' first
    | apply Continuous.if_le (by fun_prop) _ continuous_id continuous_const
    | exact (by fun_prop)
    | exact (by rintro x rfl; norm_num)

private def lowerLevel (r h : ℝ) := -3/2 + r + (2*r-1)*h

private def level (r h : ℝ) := if h ≤ 1/2 then lowerLevel r h else -lowerLevel r (1-h)

private theorem rim_aux (q : openRim) :
    (q.val.1.val=0 ∨ q.val.1.val=1 ∨ q.val.2.val=0 ∨ q.val.2.val=1) ∧
      ¬(q.val.1.val=0 ∧ q.val.2.val=1/2) := by
  constructor
  · rcases q.property.1 with h|h|h|h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
  · intro h
    exact q.property.2 ⟨Subtype.ext h.1, Subtype.ext h.2⟩

private theorem level_cont : Continuous (fun q : openRim ↦ level q.val.1.val q.val.2.val) := by
  have hr : Continuous (fun q : openRim ↦ q.val.1.val) := by fun_prop
  have ht : Continuous (fun q : openRim ↦ q.val.2.val) := by fun_prop
  unfold level
  apply Continuous.if_le (by unfold lowerLevel; fun_prop) (by unfold lowerLevel; fun_prop) ht continuous_const
  intro q h
  have hmid : q.val.2.val = 1/2 := h
  have hz : q.val.1.val = 1 := by
    obtain ⟨hc, hn⟩ := rim_aux q
    rcases hc with h|h|h|h
    · exact (hn ⟨h, hmid⟩).elim
    · exact h
    all_goals linarith
  rw [hmid, hz]
  norm_num [lowerLevel]

private theorem trace_facts {x : ℝ} (hx : x ∈ Ioo (-(2:ℝ)) 2) :
    (trace x).1 ∈ Icc 0 1 ∧ (trace x).2 ∈ Icc 0 1 ∧
    ((trace x).1=0 ∨ (trace x).1=1 ∨ (trace x).2=0 ∨ (trace x).2=1) ∧
    ¬((trace x).1=0 ∧ (trace x).2=1/2) := by
  obtain ⟨hl, hu⟩ := hx
  unfold trace
  split_ifs <;> norm_num [mem_Icc] <;> (repeat' apply And.intro) <;> linarith

private theorem trace_outer {x : ℝ} (hx : x ∈ Ioo (-(2:ℝ)) 2) : (trace x).1 = 1 ↔ |x| ≤ 1/2 := by
  obtain ⟨hl, hu⟩ := hx
  rw [abs_le]
  unfold trace
  split_ifs <;> grind

private theorem level_trace {x : ℝ} (hx : x ∈ Ioo (-(2:ℝ)) 2) : level (trace x).1 (trace x).2 = x := by
  obtain ⟨hl, hu⟩ := hx
  unfold trace
  split_ifs <;> simp only [level, lowerLevel] <;> split_ifs <;> linarith

private theorem trace_lower_inner (h : ℝ) (hh : h ∈ Icc 0 (1/2)) :
    trace (-3/2-h) = (0, h) := by
  obtain ⟨hl, hu⟩ := hh
  rw [trace, ite_eq_left (by linarith)]
  congr 1
  ring

private theorem trace_upper_inner (h : ℝ) (hh : h ∈ Icc (1/2) 1) :
    trace (5/2-h) = (0, h) := by
  obtain ⟨hl, hu⟩ := hh
  unfold trace
  split_ifs <;> apply Prod.ext <;> dsimp only <;> linarith

private theorem trace_on_outer (h : ℝ) (hh : h ∈ Icc 0 1) :
    trace (h-1/2) = (1, h) := by
  obtain ⟨hl, hu⟩ := hh
  unfold trace
  split_ifs <;> apply Prod.ext <;> dsimp only <;> linarith

private theorem trace_on_end (b : Bool) (r : ℝ) (hr : r ∈ Icc 0 1) :
    trace (if b then 3/2-r else r-3/2) = (r, if b then 1 else 0) := by
  obtain ⟨hl, hu⟩ := hr
  cases b <;> unfold trace <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    split_ifs <;> apply Prod.ext <;> dsimp only <;> linarith

private theorem level_facts (r h : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (ht : h ∈ Icc (0:ℝ) 1)
    (hc : r=0 ∨ r=1 ∨ h=0 ∨ h=1) (hn : ¬(r=0 ∧ h=1/2)) :
    level r h ∈ Ioo (-(2:ℝ)) 2 ∧ trace (level r h) = (r, h) := by
  rcases hc with rfl|rfl|rfl|rfl
  · rcases lt_or_gt_of_ne (show h ≠ 1/2 from fun e ↦ hn ⟨rfl, e⟩) with hh|hh
    · have he : level 0 h = -3/2-h := by rw [level, ite_eq_left hh.le, lowerLevel]; ring
      rw [he]
      exact ⟨⟨by linarith, by linarith [ht.1]⟩, trace_lower_inner h ⟨ht.1, hh.le⟩⟩
    · have he : level 0 h = 5/2-h := by rw [level, ite_eq_right hh.not_ge, lowerLevel]; ring
      rw [he]
      exact ⟨⟨by linarith [ht.2], by linarith⟩, trace_upper_inner h ⟨hh.le, ht.2⟩⟩
  · have he : level 1 h = h-1/2 := by unfold level lowerLevel; split_ifs <;> ring
    rw [he]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, trace_on_outer h ht⟩
  · have he : level r 0 = r-3/2 := by norm_num [level, lowerLevel]; ring
    rw [he]
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, trace_on_end false r hr⟩
  · have he : level r 1 = 3/2-r := by norm_num [level, lowerLevel]; ring
    rw [he]
    exact ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, trace_on_end true r hr⟩

private def along (x : Ioo (-(2:ℝ)) 2) : openRim := by
  obtain ⟨hr, ht, hc, hn⟩ := trace_facts x.property
  refine ⟨(⟨(trace x.val).1, hr⟩, ⟨(trace x.val).2, ht⟩), ?_, ?_⟩
  · exact hc.imp Subtype.ext (Or.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext))
  · rintro ⟨ha, hb⟩
    exact hn ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩

private def off (q : openRim) : Ioo (-(2:ℝ)) 2 :=
  ⟨level q.val.1.val q.val.2.val, (level_facts _ _ q.val.1.property q.val.2.property (rim_aux q).1 (rim_aux q).2).1⟩

/-- Traverse the square perimeter once, starting and ending at the two banks of the cut meridian. -/
def openRimParam : Ioo (-(2:ℝ)) 2 ≃ₜ openRim where
  toFun := along
  invFun := off
  left_inv x := Subtype.ext (level_trace x.property)
  right_inv q := by
    have hh := (level_facts _ _ q.val.1.property q.val.2.property (rim_aux q).1 (rim_aux q).2).2
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh)))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_fst.comp (trace_cont.comp continuous_subtypeVal)).subtype_mk _).prodMk
      ((continuous_snd.comp (trace_cont.comp continuous_subtypeVal)).subtype_mk _)
  continuous_invFun := level_cont.subtype_mk _

/-- Given `x ∈ (-3/2, -1/2]`, `openRimParam x` lies on the bottom edge of the
radius-height square with radial coordinate `x + 3/2` and height `0`
(X l.652–656, 864–883). -/
theorem openRimParam_lowerEnd (x : Ioo (-(2 : ℝ)) 2)
    (hl : -(3 / 2) < x.val) (hu : x.val ≤ -(1 / 2)) :
    (openRimParam x).val.1.val = x.val + 3 / 2 ∧ (openRimParam x).val.2 = 0 := by
  have he : trace x.val = (x.val + 3 / 2, 0) := by
    rw [trace, ite_eq_right hl.not_ge, ite_eq_left hu]
  exact ⟨congrArg Prod.fst he, Subtype.ext (congrArg Prod.snd he)⟩

/-- The outer edge occupies the closed middle interval of the opened square. -/
theorem openRimParam_outer (x : Ioo (-(2:ℝ)) 2) : (openRimParam x).val.1 = 1 ↔ |x.val| ≤ 1/2 := by
  change (along x).val.1=1 ↔ _
  exact ⟨fun h ↦ (trace_outer x.property).mp (congrArg Subtype.val h),
    fun h ↦ Subtype.ext ((trace_outer x.property).mpr h)⟩

/-- The radius vanishes precisely on the two portions of the inner wall. -/
theorem openRimParam_inner (x : Ioo (-(2:ℝ)) 2) :
    (openRimParam x).val.1 = 0 ↔ 3/2 ≤ |x.val| := by
  have hr : (openRimParam x).val.1 = 0 ↔ (trace x.val).1 = 0 :=
    ⟨fun h ↦ congrArg Subtype.val h,fun h ↦ Subtype.ext h⟩
  rw [hr,le_abs]
  unfold trace
  split_ifs <;> dsimp only <;> constructor <;> intro h <;> grind

/-- Open angular cylinder with the closed chord-facing rectangle excised. -/
def stripSide (b : Bool) := {q : Circle × Ioo (-(2:ℝ)) 2 | ¬(1/4 ≤ facing b q.1 ∧ |q.2.val| ≤ 1/2)}

private def stripToPolar (b : Bool) (x : stripSide b) : polarSide b := by
  let q := openRimParam x.val.2
  obtain ⟨hr, hn⟩ := q.property
  refine ⟨((x.val.1, q.val.1), q.val.2), ⟨by tauto, ?_, hn⟩⟩
  intro h
  have hu := (openRimParam_outer x.val.2).mp h
  exact lt_of_not_ge (fun he ↦ x.property ⟨he, hu⟩)

private def rimOfPolar (b : Bool) (x : polarSide b) : openRim :=
  ⟨(x.val.1.2, x.val.2), by have h := x.property.1; tauto, x.property.2.2⟩

private def polarToStrip (b : Bool) (x : polarSide b) : stripSide b := by
  let u := openRimParam.symm (rimOfPolar b x)
  refine ⟨(x.val.1.1, u), ?_⟩
  rintro ⟨h, hh⟩
  have he := (openRimParam_outer u).mpr hh
  rw [show openRimParam u = rimOfPolar b x from openRimParam.apply_symm_apply _] at he
  exact (not_lt_of_ge h) (x.property.2.1 he)

/-- Unrolling the radius-height square identifies both actual cut pants sides with punctured cylinders. -/
def stripHomeomorph (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) : stripSide b ≃ₜ cutSide p hp n b :=
  Homeomorph.trans (Y := polarSide b) {
    toFun := stripToPolar b
    invFun := polarToStrip b
    left_inv := fun x ↦ Subtype.ext (Prod.ext rfl (openRimParam.symm_apply_apply _))
    right_inv := by
      intro x
      have hh := congrArg Subtype.val (openRimParam.apply_symm_apply (rimOfPolar b x))
      exact Subtype.ext (Prod.ext (Prod.ext rfl (congrArg Prod.fst hh)) (congrArg (fun q : I × I ↦ q.2) hh))
    continuous_toFun := by
      apply Continuous.subtype_mk
      have ht : Continuous (fun x : stripSide b ↦ (openRimParam x.val.2).val) :=
        continuous_subtypeVal.comp (openRimParam.continuous.comp (continuous_snd.comp continuous_subtypeVal))
      exact ((continuous_fst.comp continuous_subtypeVal).prodMk (continuous_fst.comp ht)).prodMk (continuous_snd.comp ht)
    continuous_invFun := by
      apply Continuous.subtype_mk
      have hh : Continuous (rimOfPolar b) := ((continuous_snd.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
        (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
      exact (continuous_fst.comp (continuous_fst.comp continuous_subtypeVal)).prodMk (openRimParam.symm.continuous.comp hh)
  } (polarHomeomorph p hp n b)

/-- On the lower bank of the opened square the radius vanishes and height increases toward the self meridian. -/
theorem openRimParam_lower (x : Ioo (-(2:ℝ)) 2) (hx : x.val ≤ -(3/2)) :
    (openRimParam x).val.1 = 0 ∧ (openRimParam x).val.2.val = -3/2-x.val := by
  have he : trace x.val = (0, -3/2-x.val) := by rw [trace, ite_eq_left hx]
  exact ⟨Subtype.ext (congrArg Prod.fst he), congrArg Prod.snd he⟩

/-- On the other bank the radius again vanishes and the same middle height is reached from above. -/
theorem openRimParam_upper (x : Ioo (-(2:ℝ)) 2) (hx : 3/2 ≤ x.val) :
    (openRimParam x).val.1 = 0 ∧ (openRimParam x).val.2.val = 5/2-x.val := by
  have he : trace x.val = (0, 5/2-x.val) := by
    unfold trace
    split_ifs <;> apply Prod.ext <;> dsimp only <;> linarith
  exact ⟨Subtype.ext (congrArg Prod.fst he), congrArg Prod.snd he⟩

/-- The cylinder presentation uses the original meridian argument and radius-height square on the physical side. -/
theorem strip_coordinates (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (x : stripSide b) :
    ((SeparatingSlit.placementHomeomorph p hp n).symm (stripHomeomorph p hp n b x).val).val =
      ((halfAnnulus b (x.val.1, (openRimParam x.val.2).val.1)).val, (openRimParam x.val.2).val.2) := by
  change ((SeparatingSlit.placementHomeomorph p hp n).symm (SeparatingSlit.placementHomeomorph p hp n _)).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
