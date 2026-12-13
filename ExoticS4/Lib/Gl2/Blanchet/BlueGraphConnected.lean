module

public import ExoticS4.Lib.Gl2.Blanchet.BlueGraphContraction
public import Mathlib.Logic.Equiv.Option

/-!
# Evaluation of a connected blue sewing graph

A connected graph of blue facets contributes the trace of the product of
its decorations times the handle element to its first Betti number
(BHPW l.710–714, 728–747; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BlueGraph

open TauCeti.CircleAlgebra

/-- The two facets incident to a sewing circle are identified
(BHPW l.728–747). -/
def Identification {V E : Type} (f g : E → V) (x y : V) : Prop :=
  ∃ e, x = f e ∧ y = g e

/-- All facets are joined by sewing circles; loops do not change this
condition (BHPW l.728–747). -/
def Connected {V E : Type} (f g : E → V) : Prop :=
  ∀ x y, Relation.EqvGen (Identification f g) x y

private theorem map_identifications {V W E D : Type} (f g : E → V)
    (f' g' : D → W) (p : V → W)
    (h : ∀ e, Relation.EqvGen (Identification f' g') (p (f e)) (p (g e)))
    {x y : V} (hxy : Relation.EqvGen (Identification f g) x y) :
    Relation.EqvGen (Identification f' g') (p x) (p y) := by
  induction hxy with
  | rel x y he => obtain ⟨e, rfl, rfl⟩ := he; exact h e
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Identifying the endpoints of a separating circle and removing that
circle preserves connectedness (BHPW l.728–747). -/
theorem Connected.fuse {V E : Type} {f g : Option E → Option V}
    (hc : Connected f g) (v : V) (hf : f none = none) (hg : g none = some v) :
    Connected (merge v ∘ f ∘ some) (merge v ∘ g ∘ some) := by
  intro x y
  refine map_identifications f g _ _ (merge v) ?_ (hc (some x) (some y))
  intro e
  cases e with
  | none => simpa only [hf, hg, merge, Option.elim_none, Option.elim_some, id_eq] using
      (Relation.EqvGen.refl v : Relation.EqvGen (Identification
        (merge v ∘ f ∘ some) (merge v ∘ g ∘ some)) v v)
  | some e => exact .rel _ _ ⟨e, rfl, rfl⟩

/-- Renaming the facets preserves connectedness (BHPW l.728–747). -/
theorem Connected.reindex_vertices {V W E : Type} {f g : E → V}
    (hc : Connected f g) (u : V ≃ W) : Connected (u ∘ f) (u ∘ g) := by
  intro x y
  simpa only [Equiv.apply_symm_apply] using
    map_identifications f g (u ∘ f) (u ∘ g) u
      (fun e => .rel _ _ ⟨e, rfl, rfl⟩) (hc (u.symm x) (u.symm y))

/-- Renaming the sewing circles preserves connectedness (BHPW l.728–747). -/
theorem Connected.reindex_circles {V D E : Type} {f g : E → V}
    (hc : Connected f g) (h : D ≃ E) : Connected (f ∘ h) (g ∘ h) := by
  intro x y
  exact map_identifications f g (f ∘ h) (g ∘ h) id
    (fun e => .rel _ _ ⟨h.symm e, by simp, by simp⟩) (hc x y)

/-- A connected graph with only loops has at most one facet
(BHPW l.728–747). -/
theorem Connected.subsingleton_of_loops {V E : Type} {f g : E → V}
    (hc : Connected f g) (hloop : ∀ e, f e = g e) : Subsingleton V := by
  refine ⟨fun x y => ?_⟩
  have h := hc x y
  induction h with
  | rel x y he => obtain ⟨e, rfl, rfl⟩ := he; exact hloop e
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

open Classical in
/-- Identifying two facets multiplies their decorations and preserves
the product of all decorations (BHPW l.728–747). -/
theorem prod_mergeDecoration {V : Type} [Fintype V]
    (R : Type*) [CommRing R] (v : V) (a : Option V → Blue R) :
    (∏ w, mergeDecoration R v a w) = ∏ u, a u := by
  have h (w : V) : mergeDecoration R v a w = (if w = v then a none else 1) * a (some w) := by
    by_cases h : w = v <;> simp [mergeDecoration, h]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
    Fintype.prod_option]

open Classical in
/-- A connected blue sewing graph evaluates by its first Betti number,
with arbitrary genus, dot and external boundary decorations included at
the vertices (BHPW l.710–714, 728–747; F l.1213–1219). -/
theorem contraction_connected (R : Type*) [CommRing R]
    {V E : Type} [Fintype V] [Fintype E] [Nonempty V]
    (f g : E → V) (a : V → Blue R) (hc : Connected f g) :
    contraction R f g a =
      blueTrace R ((∏ v, a v) * blueHandle R ^ (Fintype.card E + 1 - Fintype.card V)) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V E with
  | ind n ih =>
    by_cases hs : Subsingleton V
    · let : Subsingleton V := hs
      let : Unique V :=
        { default := Classical.choice inferInstance, uniq := fun _ => Subsingleton.elim _ _ }
      simpa only [← hn, Fintype.card_unique, Nat.add_sub_cancel] using contraction_unique R f g a
    · have he : ∃ e, f e ≠ g e := by
        by_contra! hloop
        exact hs (hc.subsingleton_of_loops hloop)
      obtain ⟨e, he⟩ := he
      let W := {w : V // w ≠ f e}
      let D := {d : E // d ≠ e}
      let u : V ≃ Option W := (Equiv.optionSubtypeNe (f e)).symm
      let h : Option D ≃ E := Equiv.optionSubtypeNe e
      let v : W := ⟨g e, he.symm⟩
      let : Nonempty W := ⟨v⟩
      let f' := u ∘ f ∘ h
      let g' := u ∘ g ∘ h
      let a' := a ∘ u.symm
      have hf : f' none = none := by
        dsimp only [f', Function.comp_apply, u, h]
        rw [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_symm_self]
      have hg : g' none = some v := by
        dsimp only [g', Function.comp_apply, u, h]
        rw [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_symm_of_ne he.symm]
      have hv : Fintype.card W + 1 = n := by
        simpa only [Fintype.card_option] using (Fintype.card_congr u).symm.trans hn
      have hd : Fintype.card E = Fintype.card D + 1 := by
        simpa only [Fintype.card_option] using (Fintype.card_congr h).symm
      have hc' : Connected f' g' := (hc.reindex_vertices u).reindex_circles h
      have hi := ih (Fintype.card W) (by omega)
        (merge v ∘ f' ∘ some) (merge v ∘ g' ∘ some) (mergeDecoration R v a')
        (hc'.fuse v hf hg) rfl
      have ho : contraction R f' g' a' = contraction R f g a :=
        (contraction_reindex_circles R h (u ∘ f) (u ∘ g) a').trans
          (contraction_reindex_vertices R u f g a)
      have ha : (∏ w, a' w) = ∏ x, a x := u.symm.prod_comp a
      have hexp : Fintype.card D + 1 - Fintype.card W = Fintype.card E + 1 - n := by omega
      rw [← ho, contraction_fuse R v f' g' a' hf hg, hi, prod_mergeDecoration, ha, hexp]

end ExoticS4.Gl2.Blanchet.BlueGraph
