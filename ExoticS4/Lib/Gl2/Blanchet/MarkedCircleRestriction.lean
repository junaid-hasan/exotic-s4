module

public import ExoticS4.Lib.Gl2.Blanchet.SubdivisionEmbedding
public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionPositions

/-!
# Restricting a marking after selecting whole circles

Removing additional whole regular circles restricts the existing marking
on every remaining edge and circle. The inclusion preserves successors,
endpoints, separation and actual facet attachments
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C S : Type} (circle : C ↪ W.CircleOf red) (selected : S ↪ W.CircleOf red)
  (h : Set.range circle ⊆ Set.range selected)

/-- A circle remaining after the larger whole-circle selection already
remained after the smaller selection (BHPW (2.19), l.616–620). -/
def restrictCircle : UnselectedCircle red selected ↪ UnselectedCircle red circle where
  toFun c := ⟨c.val, fun hc => c.property (h hc)⟩
  inj' _ _ he := Subtype.ext (congrArg (fun z : UnselectedCircle red circle => z.val) he)

/-- Regular components remaining after whole-circle selection retain
their original edge or circle index (BHPW (2.19), l.616–620). -/
def restrictRegular : Regular red selected ↪ Regular red circle :=
  (Function.Embedding.refl _).sumMap (restrictCircle red circle selected h)

/-- The marking is restricted to exactly the remaining regular
components (BHPW (2.19), l.616–620). -/
def restrictedMarks (n : Regular red circle → ℕ) : Regular red selected → ℕ :=
  n ∘ restrictRegular red circle selected h

/-- Include the surviving original segments, keeping every ordered
binding side (BHPW Figure 1, l.478–487, 616–620). -/
def restrictBase : BaseSegment F red selected ↪ BaseSegment F red circle :=
  (Function.Embedding.refl _).sumMap (restrictCircle red circle selected h)

/-- Subdivision counts restrict along the actual original segment
inclusion (BHPW (2.19), l.616–620). -/
theorem restricted_count (n : Regular red circle → ℕ) :
    count F red selected (restrictedMarks red circle selected h n) =
      count F red circle n ∘ restrictBase F red circle selected h := by
  funext x
  rcases x with ((s | e) | c) <;> rfl

/-- The actual marked segments after removing selected whole circles
include at their original finite positions (BHPW (2.19), l.616–620). -/
def restrictSegment (n : Regular red circle → ℕ) :
    Segment F red selected (restrictedMarks red circle selected h n) ↪
      Segment F red circle n :=
  { toFun := fun x => ⟨restrictBase F red circle selected h x.1,
      ⟨x.2.val, by
        have hc : count F red selected (restrictedMarks red circle selected h n) x.1 =
            count F red circle n (restrictBase F red circle selected h x.1) :=
          congrFun (restricted_count F red circle selected h n) x.1
        exact hc ▸ x.2.isLt⟩⟩
    inj' := by
      rintro ⟨a, i⟩ ⟨b, j⟩ he
      obtain rfl := (restrictBase F red circle selected h).injective (congrArg Sigma.fst he)
      exact congrArg (Sigma.mk a) (Fin.ext (congrArg (fun z => z.2.val) he)) }

/-- Ordered sides are finite (BHPW Figure 1, l.478–487). -/
local instance restrictionSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Original corner segments are finite (BHPW l.616–620). -/
local instance restrictionCornerFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- Remaining regular circles are finite (BHPW l.616–620). -/
local instance restrictionCircleFintype (ι : C ↪ W.CircleOf red) :
    Fintype (UnselectedCircle red ι) := Fintype.ofFinite _

/-- Removing whole circles leaves every surviving oriented boundary
step unchanged (BHPW (2.19), l.616–620). -/
theorem restrictSegment_next (n : Regular red circle → ℕ)
    (x : Segment F red selected (restrictedMarks red circle selected h n)) :
    next F red circle n (restrictSegment F red circle selected h n x) =
      restrictSegment F red circle selected h n
        (next F red selected (restrictedMarks red circle selected h n) x) := by
  rcases x with ⟨a, i⟩
  let k := count F red selected (restrictedMarks red circle selected h n)
  let l := count F red circle n
  let j := restrictBase F red circle selected h
  have hc (a) : k a = l (j a) := congrFun (restricted_count F red circle selected h n) a
  have hb (a) : baseNext F red circle (j a) = j (baseNext F red selected a) := by
    rcases a with (a | c) <;> rfl
  change RegularSubdivision.next (baseNext F red circle) l
    ⟨j a, ⟨i.val, _⟩⟩ = restrictSegment F red circle selected h n
      (RegularSubdivision.next (baseNext F red selected) k ⟨a, i⟩)
  by_cases hi : i.val < k a
  · rw [RegularSubdivision.next_of_lt _ k a i hi,
      RegularSubdivision.next_of_lt _ l (j a) _ (by simpa only [hc] using hi)]
    rfl
  · have he : i = Fin.last (k a) := Fin.ext (by
      simp only [Fin.val_last]
      have hi' := i.isLt
      change i.val < k a + 1 at hi'
      omega)
    subst i
    rw [RegularSubdivision.next_last]
    have hj : (⟨(Fin.last (k a)).val, by rw [← hc a]; exact (Fin.last (k a)).isLt⟩ :
        Fin (l (j a) + 1)) = Fin.last (l (j a)) := Fin.ext (by simp only [Fin.val_last, hc])
    rw [hj, RegularSubdivision.next_last, hb]
    rfl

/-- Every surviving piece retains its original regularity; removing
whole circles never turns a binding side into a selectable interval
(BHPW Figure 1, l.478–487, 616–620). -/
theorem restrictSegment_regular (n : Regular red circle → ℕ)
    (x : Segment F red selected (restrictedMarks red circle selected h n)) :
    IsRegular F red circle n (restrictSegment F red circle selected h n x) ↔
      IsRegular F red selected (restrictedMarks red circle selected h n) x := by
  rcases x with ⟨((s | e) | c), i⟩ <;> rfl

/-- Include exactly the remaining marked regular pieces at their
original positions (BHPW (2.19), l.616–620). -/
def restrictPiece (n : Regular red circle → ℕ) :
    RegularPiece F red selected (restrictedMarks red circle selected h n) ↪
      RegularPiece F red circle n where
  toFun x := ⟨restrictSegment F red circle selected h n x.val,
    (restrictSegment_regular F red circle selected h n x.val).mpr x.property⟩
  inj' _ _ he := Subtype.ext ((restrictSegment F red circle selected h n).injective
    (congrArg Subtype.val he))

/-- Trivalent endpoints and regular ports of surviving intervals are
unchanged by the whole-circle restriction (BHPW l.478–487, 616–620). -/
theorem restrictPiece_endpoint (n : Regular red circle → ℕ)
    (x : RegularPiece F red selected (restrictedMarks red circle selected h n)) (b : Bool) :
    endpoint F red circle n (restrictPiece F red circle selected h n x) b =
      endpoint F red selected (restrictedMarks red circle selected h n) x b := by
  rcases x with ⟨⟨((s | e) | c), i⟩, hx⟩
  · exact False.elim hx
  · rfl
  · rfl

/-- Adjacency of actual surviving regular intervals is unchanged,
including the cyclic last-to-first step (BHPW (2.19), l.616–620). -/
theorem restrictPiece_adjacency (n : Regular red circle → ℕ)
    (x y : RegularPiece F red selected (restrictedMarks red circle selected h n)) :
    next F red circle n (restrictPiece F red circle selected h n x).val =
        (restrictPiece F red circle selected h n y).val ↔
      next F red selected (restrictedMarks red circle selected h n) x.val = y.val := by
  rw [show (restrictPiece F red circle selected h n x).val =
    restrictSegment F red circle selected h n x.val from rfl, restrictSegment_next]
  exact (restrictSegment F red circle selected h n).injective.eq_iff

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
