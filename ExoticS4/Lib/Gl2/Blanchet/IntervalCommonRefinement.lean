module

public import ExoticS4.Lib.Gl2.Blanchet.RegularSubdivision
public import Mathlib.Data.Finset.Sort

/-!
# Common refinement of marked closed intervals

A subdivision records the ordered locations of its endpoints. The union
is a common refinement. A selected closed interval remains one piece
exactly when the other subdivision has no mark in its interior. This is
the condition needed before applying marked sewing to a refined boundary;
counts alone do not express it (BHPW (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalCommonRefinement

variable {α : Type} [LinearOrder α]

/-- Consecutive endpoints specify one closed subdivision piece
(BHPW (2.19), l.616–620). -/
def Consecutive (s : Finset α) (a b : α) : Prop :=
  a ∈ s ∧ b ∈ s ∧ a < b ∧ ∀ c ∈ s, ¬ (a < c ∧ c < b)

/-- Actual closed pieces, retaining both ordered endpoints
(BHPW (2.19), l.616–620). -/
abbrev Piece (s : Finset α) := {ab : α × α // Consecutive s ab.1 ab.2}

/-- A common subdivision uses the union of endpoint locations
(BHPW (2.19), l.616–620). -/
def common (s t : Finset α) : Finset α := s ∪ t

/-- The union refines the first endpoint set (BHPW l.616–620). -/
theorem subset_common_left (s t : Finset α) : s ⊆ common s t :=
  Finset.subset_union_left

/-- The union refines the second endpoint set (BHPW l.616–620). -/
theorem subset_common_right (s t : Finset α) : t ⊆ common s t :=
  Finset.subset_union_right

/-- An original piece survives precisely when no added mark splits its
interior. Its two endpoints are retained (BHPW l.616–620). -/
theorem consecutive_common_iff {s t : Finset α} {a b : α}
    (h : Consecutive s a b) :
    Consecutive (common s t) a b ↔ ∀ c ∈ t, ¬ (a < c ∧ c < b) := by
  grind [Consecutive, common]

/-- Each endpoint has its actual ordered finite position
(BHPW (2.19), l.616–620). -/
def position (s : Finset α) : s ≃o Fin s.card := (s.orderIsoOfFin rfl).symm

/-- Inclusion of endpoint sets preserves their complete order, rather
than identifying independent counts (BHPW l.616–620). -/
def endpointInclusion {s t : Finset α} (h : s ⊆ t) : Fin s.card ↪o Fin t.card :=
  (s.orderIsoOfFin rfl).toOrderEmbedding.trans
    (({ toFun := fun a => ⟨a.val, h a.property⟩
        inj' := fun a b he => Subtype.ext (show a.val = b.val from
          congrArg (fun x : t => x.val) he)
        map_rel_iff' := Iff.rfl } : s ↪o t).trans (position t).toOrderEmbedding)

/-- Refinement retains the actual value of every endpoint
(BHPW l.616–620). -/
@[simp] theorem endpointInclusion_value {s t : Finset α} (h : s ⊆ t) (i : Fin s.card) :
    t.orderEmbOfFin rfl (endpointInclusion h i) = s.orderEmbOfFin rfl i :=
  congrArg Subtype.val ((t.orderIsoOfFin rfl).apply_symm_apply _)

/-- Consecutive endpoint locations have consecutive finite positions
(BHPW (2.19), l.616–620). -/
theorem position_succ {s : Finset α} {a b : α} (h : Consecutive s a b) :
    (position s ⟨a, h.1⟩).val + 1 = (position s ⟨b, h.2.1⟩).val := by
  have hab : position s ⟨a, h.1⟩ < position s ⟨b, h.2.1⟩ :=
    (position s).strictMono h.2.2.1
  by_contra hn
  have hi : (position s ⟨a, h.1⟩).val + 1 < (position s ⟨b, h.2.1⟩).val := by omega
  let c := (position s).symm ⟨(position s ⟨a, h.1⟩).val + 1, lt_trans hi (Fin.isLt _)⟩
  have hc : position s c = ⟨(position s ⟨a, h.1⟩).val + 1, lt_trans hi (Fin.isLt _)⟩ :=
    (position s).apply_symm_apply _
  have hac : (⟨a, h.1⟩ : s) < c := (position s).lt_iff_lt.mp
    (by simpa only [hc, Fin.lt_def] using Nat.lt_succ_self (position s ⟨a, h.1⟩).val)
  have hcb : c < (⟨b, h.2.1⟩ : s) := (position s).lt_iff_lt.mp
    (by simpa only [hc, Fin.lt_def] using hi)
  exact h.2.2.2 c.val c.property ⟨hac, hcb⟩

/-- The initial endpoint determines an entire subdivision piece
(BHPW (2.19), l.616–620). -/
theorem piece_fst_injective (s : Finset α) :
    Function.Injective (fun x : Piece s => x.val.1) := by
  rintro ⟨⟨a, b⟩, ha⟩ ⟨⟨c, d⟩, hb⟩ he
  grind [Consecutive, Subtype.ext_iff, Prod.ext_iff]

/-- The oriented finite position of each closed piece is a valid
regular-piece index (BHPW (2.19), l.616–620). -/
def piecePosition (s : Finset α) : Piece s ↪ Fin (s.card - 1) where
  toFun x := ⟨(position s ⟨x.val.1, x.property.1⟩).val, by
    have h := position_succ x.property
    have hb := (position s ⟨x.val.2, x.property.2.1⟩).isLt
    omega⟩
  inj' := by
    intro x y h
    have he : position s ⟨x.val.1, x.property.1⟩ =
        position s ⟨y.val.1, y.property.1⟩ :=
      Fin.ext (congrArg (fun i : Fin (s.card - 1) => i.val) h)
    exact piece_fst_injective s (congrArg Subtype.val ((position s).injective he))

/-- Include a selected family in the common refinement when all of
its closed pieces survive (BHPW (2.19), l.616–620). -/
def selection {s t : Finset α} {I : Type} (ι : I ↪ Piece s)
    (h : ∀ i c, c ∈ t → ¬ ((ι i).val.1 < c ∧ c < (ι i).val.2)) :
    I ↪ Piece (common s t) where
  toFun i := ⟨(ι i).val, (consecutive_common_iff (ι i).property).mpr (h i)⟩
  inj' := fun _ _ he => ι.injective (Subtype.ext (congrArg
    (fun x : Piece (common s t) => x.val) he))

/-- The common refinement retains both ordered endpoints of every
selected interval (BHPW l.616–620). -/
@[simp] theorem selection_endpoints {s t : Finset α} {I : Type} (ι : I ↪ Piece s)
    (h : ∀ i c, c ∈ t → ¬ ((ι i).val.1 < c ∧ c < (ι i).val.2)) (i : I) :
    (selection ι h i).val = (ι i).val := rfl

/-- Separating selected closed intervals is independent of the number
of extra unselected pieces (BHPW (2.19), l.616–620). -/
theorem selection_separated {s t : Finset α} {I : Type} (ι : I ↪ Piece s)
    (h : ∀ i c, c ∈ t → ¬ ((ι i).val.1 < c ∧ c < (ι i).val.2))
    (hsep : ∀ a b, (ι a).val.2 ≠ (ι b).val.1) (a b : I) :
    (selection ι h a).val.2 ≠ (selection ι h b).val.1 := hsep a b

/-- Taking a common endpoint subdivision is associative before finite
reindexing (BHPW l.616–620; F l.1213–1219). -/
theorem common_assoc (s t u : Finset α) : common (common s t) u = common s (common t u) :=
  Finset.union_assoc s t u

/-- Successive piece positions are exactly pieces sharing an ordered
endpoint. This is the separation comparison needed by marked sewing
(BHPW (2.19), l.616–620). -/
theorem piecePosition_succ_iff {s : Finset α} (x y : Piece s) :
    (piecePosition s x).val + 1 = (piecePosition s y).val ↔ x.val.2 = y.val.1 := by
  have hx := position_succ x.property
  change (position s ⟨x.val.1, x.property.1⟩).val + 1 =
    (position s ⟨y.val.1, y.property.1⟩).val ↔ _
  rw [hx, ← Fin.ext_iff, (position s).injective.eq_iff, Subtype.mk.injEq]

end ExoticS4.Gl2.Blanchet.IntervalCommonRefinement
