module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRemarking
public import ExoticS4.Lib.Gl2.Blanchet.MarkedRemarkingFacets

/-!
# Actual sewings in the common source subdivision

Apply the independent-marking construction to either original side of a
marked sewing. Separation and both original endpoint incidences are proved
from the original closed intervals; no re-marked sewing is supplied
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary IntervalCommonRefinement

variable {α : Type} [LinearOrder α] {W V : BicoloredWeb}
  {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}

/-- Actual finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance commonSewingSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _

/-- Actual finite first-side marked positions (BHPW l.616–620). -/
local instance commonSewingLeftSegmentFintype
    (D : MarkedSewing F G red) (n : Regular red D.circleLeft → ℕ) :
    Fintype (Segment F red D.circleLeft n) := Fintype.ofFinite _

/-- Actual finite second-side marked positions (BHPW l.616–620). -/
local instance commonSewingRightSegmentFintype
    (D : MarkedSewing F G red) (n : Regular red D.circleRight → ℕ) :
    Fintype (Segment G red D.circleRight n) := Fintype.ofFinite _

section Left

variable (D : MarkedSewing F G red) (m : Regular red D.circleLeft → ℕ)
  (s t : Regular red D.circleLeft → Finset α)
  (hn : ∀ r, (s r).card = D.marksLeft r + 2) (hm : ∀ r, (t r).card = m r + 2)
  {M : Type} (κ : M ↪ RegularPiece F red D.circleLeft m)
  (lo hi : Regular red D.circleLeft → α)
  (hs : ∀ r, Extremes (s r) (lo r) (hi r)) (ht : ∀ r, Extremes (t r) (lo r) (hi r))
  (hdisj : ∀ r i j, i ≠ j →
    (joint (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft r)
      (componentSelection F red D.circleLeft m t hm κ r) i).2 <
      (joint (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft r)
        (componentSelection F red D.circleLeft m t hm κ r) j).1 ∨
    (joint (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft r)
      (componentSelection F red D.circleLeft m t hm κ r) j).2 <
      (joint (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft r)
        (componentSelection F red D.circleLeft m t hm κ r) i).1)
  (hwrap : ∀ c i j, (joint (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft
    (.inr c)) (componentSelection F red D.circleLeft m t hm κ (.inr c)) i).2 = hi (.inr c) →
    (joint (componentSelection F red D.circleLeft D.marksLeft s hn D.intervalLeft (.inr c))
      (componentSelection F red D.circleLeft m t hm κ (.inr c)) j).1 ≠ lo (.inr c))

/-- Construct the actual left-side re-marked sewing in the common
subdivision of two independent original markings (BHPW l.616–620). -/
def commonRemarkLeft : MarkedSewing F G red :=
  D.remarkLeft (commonMarks red D.circleLeft s t (componentSelection F red D.circleLeft
    D.marksLeft s hn D.intervalLeft) (componentSelection F red D.circleLeft m t hm κ))
    (Function.Embedding.inl.trans
      (independentCommonSelection F red D.circleLeft D.marksLeft m s t hn hm D.intervalLeft κ lo
        hi hs ht hdisj))
    (fun a b => independentCommonSelection_separated F red D.circleLeft D.marksLeft m s t hn hm
      D.intervalLeft κ lo hi hs ht hdisj hwrap (.inl a) (.inl b))

/-- The constructed sewing retains the full original endpoint incidence
on its re-marked side (BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
theorem commonRemarkLeft_endpoint (i : D.Interval) (b : Bool) :
    (D.commonRemarkLeft m s t hn hm κ lo hi hs ht hdisj hwrap).endpointLeft i b =
      D.endpointLeft i b :=
  independentCommonSelection_originalEndpoints F red D.circleLeft D.marksLeft m s t hn hm
    D.intervalLeft κ lo hi hs ht hdisj (.inl i) b

/-- Every interval of the constructed sewing stays on its original
regular component (BHPW (2.19), l.616–620). -/
theorem commonRemarkLeft_component (i : D.Interval) :
    (regularPieceEquiv F red D.circleLeft
      (D.commonRemarkLeft m s t hn hm κ lo hi hs ht hdisj hwrap).marksLeft
      ((D.commonRemarkLeft m s t hn hm κ lo hi hs ht hdisj hwrap).intervalLeft i)).1 =
      (regularPieceEquiv F red D.circleLeft D.marksLeft (D.intervalLeft i)).1 :=
  independentCommonSelection_component F red D.circleLeft D.marksLeft m s t hn hm D.intervalLeft κ
    lo hi hs ht hdisj (.inl i)

/-- The actual common-subdivision sewing has the same connected cut
facets as the original sewing, with no proposed quotient supplied
(BHPW (2.18)–(2.19), l.597–620). -/
def commonRemarkLeftFacetEquiv : D.Facet ≃
    (D.commonRemarkLeft m s t hn hm κ lo hi hs ht hdisj hwrap).Facet :=
  D.remarkLeftFacetEquiv _ _ _
    (D.commonRemarkLeft_component m s t hn hm κ lo hi hs ht hdisj hwrap)

/-- The actual common-subdivision sewing retains the componentwise Euler
characteristic of the original sewn surface (BHPW l.597–620). -/
theorem commonRemarkLeft_eulerChar (K : D.Facet) :
    D.sewnSurface.toNilPreFoam.eulerChar K =
      (D.commonRemarkLeft m s t hn hm κ lo hi hs ht hdisj hwrap).sewnSurface.toNilPreFoam.eulerChar
        (D.commonRemarkLeftFacetEquiv m s t hn hm κ lo hi hs ht hdisj hwrap K) :=
  D.remarkLeft_eulerChar _ _ _
    (D.commonRemarkLeft_component m s t hn hm κ lo hi hs ht hdisj hwrap) K

end Left

section Right

variable (D : MarkedSewing F G red) (m : Regular red D.circleRight → ℕ)
  (s t : Regular red D.circleRight → Finset α)
  (hn : ∀ r, (s r).card = D.marksRight r + 2) (hm : ∀ r, (t r).card = m r + 2)
  {M : Type} (κ : M ↪ RegularPiece G red D.circleRight m)
  (lo hi : Regular red D.circleRight → α)
  (hs : ∀ r, Extremes (s r) (lo r) (hi r)) (ht : ∀ r, Extremes (t r) (lo r) (hi r))
  (hdisj : ∀ r i j, i ≠ j →
    (joint (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight r)
      (componentSelection G red D.circleRight m t hm κ r) i).2 <
      (joint (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight r)
        (componentSelection G red D.circleRight m t hm κ r) j).1 ∨
    (joint (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight r)
      (componentSelection G red D.circleRight m t hm κ r) j).2 <
      (joint (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight r)
        (componentSelection G red D.circleRight m t hm κ r) i).1)
  (hwrap : ∀ c i j, (joint (componentSelection G red D.circleRight D.marksRight s hn
    D.intervalRight (.inr c)) (componentSelection G red D.circleRight m t hm κ (.inr c)) i).2 = hi
    (.inr c) →
    (joint (componentSelection G red D.circleRight D.marksRight s hn D.intervalRight (.inr c))
      (componentSelection G red D.circleRight m t hm κ (.inr c)) j).1 ≠ lo (.inr c))

/-- Construct the actual right-side re-marked sewing in the common
subdivision of two independent original markings (BHPW l.616–620). -/
def commonRemarkRight : MarkedSewing F G red :=
  D.remarkRight (commonMarks red D.circleRight s t (componentSelection G red D.circleRight
    D.marksRight s hn D.intervalRight) (componentSelection G red D.circleRight m t hm κ))
    (Function.Embedding.inl.trans
      (independentCommonSelection G red D.circleRight D.marksRight m s t hn hm D.intervalRight κ
        lo hi hs ht hdisj))
    (fun a b => independentCommonSelection_separated G red D.circleRight D.marksRight m s t hn hm
      D.intervalRight κ lo hi hs ht hdisj hwrap (.inl a) (.inl b))

/-- The constructed sewing retains the full original endpoint incidence
on its re-marked side (BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
theorem commonRemarkRight_endpoint (i : D.Interval) (b : Bool) :
    (D.commonRemarkRight m s t hn hm κ lo hi hs ht hdisj hwrap).endpointRight i b =
      D.endpointRight i b :=
  independentCommonSelection_originalEndpoints G red D.circleRight D.marksRight m s t hn hm
    D.intervalRight κ lo hi hs ht hdisj (.inl i) (!b)

/-- Every interval of the constructed sewing stays on its original
regular component (BHPW (2.19), l.616–620). -/
theorem commonRemarkRight_component (i : D.Interval) :
    (regularPieceEquiv G red D.circleRight
      (D.commonRemarkRight m s t hn hm κ lo hi hs ht hdisj hwrap).marksRight
      ((D.commonRemarkRight m s t hn hm κ lo hi hs ht hdisj hwrap).intervalRight i)).1 =
      (regularPieceEquiv G red D.circleRight D.marksRight (D.intervalRight i)).1 :=
  independentCommonSelection_component G red D.circleRight D.marksRight m s t hn hm
    D.intervalRight κ lo hi hs ht hdisj (.inl i)

end Right

end ExoticS4.Gl2.Blanchet.MarkedSewing
