module

public import ExoticS4.Lib.Gl2.Blanchet.SewingSubdivision

/-!
# Relabeling a subdivided sewing boundary

An explicit bijection of subdivided input pieces transports the selected
exchange and the actual sewn successor (BHPW (2.19), l.597–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SewingSubdivision

variable {A B E : Type} [Fintype E] (s : E ↪ A) (r : Equiv.Perm E) (a : A ≃ B)

open Classical in
/-- Extending the selected exchange commutes with relabeling every
actual segment (BHPW l.597–620). -/
theorem viaEmbedding_relabel [DecidableEq A] [DecidableEq B] (x : A) :
    a (r.viaFintypeEmbedding s x) =
      r.viaFintypeEmbedding (s.trans a.toEmbedding) (a x) := by
  by_cases hx : x ∈ Set.range s
  · obtain ⟨e, rfl⟩ := hx
    exact (congrArg a (Equiv.Perm.viaFintypeEmbedding_apply_image r s e)).trans
      (Equiv.Perm.viaFintypeEmbedding_apply_image r (s.trans a.toEmbedding) e).symm
  · have hy : a x ∉ Set.range (s.trans a.toEmbedding) :=
      fun ⟨e, he⟩ => hx ⟨e, a.injective he⟩
    simp only [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hx,
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hy]

variable [Fintype A] (p : Equiv.Perm A) (n : A → ℕ)

open Classical in
/-- A bijection preserving subdivided input continuation transports
sewing to the actual image selection (BHPW l.597–620). -/
theorem refinedNext_relabel (f : RegularSubdivision.Segment n ≃ B) (p' : Equiv.Perm B)
    (hf : ∀ x, f (RegularSubdivision.next p n x) = p' (f x))
    (x : RegularSubdivision.Segment n) :
    f (refinedNext p s r n x) =
      sewnNext p' ((selected s n).trans f.toEmbedding) r (f x) :=
  (hf ((r.viaFintypeEmbedding (selected s n)) x)).trans
    (congrArg p' (viaEmbedding_relabel (selected s n) r f x))

end ExoticS4.Gl2.Blanchet.SewingSubdivision
