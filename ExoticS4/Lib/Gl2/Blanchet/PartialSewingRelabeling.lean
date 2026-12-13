module

public import ExoticS4.Lib.Gl2.Blanchet.PartialSewing
public import ExoticS4.Lib.Gl2.Blanchet.BoundaryCycleEquiv

/-!
# Boundary permutations under relabeling sewing intervals

Transporting the actual input segments and the selected occurrences
transports boundary continuation and every sewn cut-boundary circle
(BHPW (2.18)–(2.19), l.597–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialSewing

variable {X Y X' Y' E : Type} [Fintype X] [Fintype Y]
  [Fintype X'] [Fintype Y'] [Fintype E]
  (i : E ↪ X) (j : E ↪ Y) (a : X ≃ X') (b : Y ≃ Y')

omit [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] in
/-- Relabeling both selected occurrences commutes with crossing a sewn
interval (BHPW l.597–620). -/
theorem exchange_relabel (x : X ⊕ Y) :
    (Equiv.sumCongr a b) (exchange i j x) =
      exchange (i.trans a.toEmbedding) (j.trans b.toEmbedding) ((Equiv.sumCongr a b) x) := by
  classical
  by_cases hx : x ∈ Set.range (i.sumMap j)
  · obtain ⟨e | e, rfl⟩ := hx
    · exact (congrArg (Equiv.sumCongr a b) (exchange_left i j e)).trans
        (exchange_left (i.trans a.toEmbedding) (j.trans b.toEmbedding) e).symm
    · exact (congrArg (Equiv.sumCongr a b) (exchange_right i j e)).trans
        (exchange_right (i.trans a.toEmbedding) (j.trans b.toEmbedding) e).symm
  · have hn : (Equiv.sumCongr a b) x ∉ Set.range
        ((i.trans a.toEmbedding).sumMap (j.trans b.toEmbedding)) :=
      fun ⟨e, he⟩ => hx ⟨e, (Equiv.sumCongr a b).injective (by cases e <;> exact he)⟩
    simp only [exchange, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hx,
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hn]

omit [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] in
/-- Boundary continuation is transported by the actual input relabelings
and selected occurrences (BHPW l.597–620). -/
theorem next_relabel (p : Equiv.Perm X) (q : Equiv.Perm Y)
    (p' : Equiv.Perm X') (q' : Equiv.Perm Y')
    (ha : ∀ x, a (p x) = p' (a x)) (hb : ∀ y, b (q y) = q' (b y))
    (x : X ⊕ Y) :
    (Equiv.sumCongr a b) (next p q i j x) =
      next p' q' (i.trans a.toEmbedding) (j.trans b.toEmbedding) ((Equiv.sumCongr a b) x) := by
  change (Equiv.sumCongr a b) ((Equiv.sumCongr p q) (exchange i j x)) = _
  rw [next, Equiv.trans_apply, ← exchange_relabel]
  cases exchange i j x <;> simp [ha, hb]

end ExoticS4.Gl2.Blanchet.PartialSewing
