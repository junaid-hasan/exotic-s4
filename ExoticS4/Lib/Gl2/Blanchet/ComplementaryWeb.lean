module

public import ExoticS4.Lib.Gl2.Blanchet.InducedClosedSewing

/-!
# The web of a complementary closing prefoam

Reflect the exterior and sew its unselected boundary to a closing test.
The remaining oriented web is the original input web, with every local
flag retained (BHPW l.597–627, 728–774; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BicoloredWeb.Embedding

variable {W V : BicoloredWeb} (ι : W.Embedding V)

/-- Reflection reverses both occurrences of each oriented flag
(BHPW (2.20), l.621–627). -/
def reverse : W.reverse.Embedding V.reverse where
  vertex := ι.vertex
  edge := ι.edge
  circle := ι.circle
  map_ends v k := congrArg (fun z => (z.1, !z.2)) (ι.map_ends v k)
  red_edge := ι.red_edge
  red_circle := ι.red_circle

/-- Include the full unselected boundary, preserving its flags and
colors (BHPW l.458–487, 597–627). -/
def complement : ι.complementWeb.Embedding V where
  vertex := Function.Embedding.subtype _
  edge := Function.Embedding.subtype _
  circle := Function.Embedding.subtype _
  map_ends _ _ := rfl
  red_edge _ := rfl
  red_circle _ := rfl

end ExoticS4.Gl2.Blanchet.BicoloredWeb.Embedding

namespace ExoticS4.Gl2.Blanchet.ComplementaryWeb

open BicoloredWeb

/-- A finite inclusion and its complementary inclusion retain exactly
the original selected elements (BHPW l.458–487, 597–627). -/
def doubleComplement {A B : Type} (f : A ↪ B) :
    {b : B // b ∉ Set.range (Function.Embedding.subtype (fun b => b ∉ Set.range f))} ≃ A :=
  (Equiv.subtypeEquivRight (fun b => by simp)).trans (Equiv.ofInjective f f.injective).symm

/-- Removing the second summand retains the first, with its original
labels (BHPW l.597–627). -/
def complementInr (A B : Type) :
    {x : A ⊕ B // x ∉ Set.range (Sum.inr : B → A ⊕ B)} ≃ A where
  toFun x := match x with
    | ⟨.inl a, _⟩ => a
    | ⟨.inr b, h⟩ => (h ⟨b, rfl⟩).elim
  invFun a := ⟨.inl a, by simp⟩
  left_inv x := by rcases x with ⟨a | b, h⟩ <;> first | rfl | exact (h ⟨b, rfl⟩).elim
  right_inv _ := rfl

open Classical in
/-- Partition all original elements into selected and unselected ones
(BHPW l.458–487, 597–627). -/
def partition {A B : Type} (f : A ↪ B) : A ⊕ {b : B // b ∉ Set.range f} ≃ B :=
  (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun b => b ∈ Set.range f))

/-- Recovered selected elements have precisely their original image
(BHPW l.458–487, 597–627). -/
theorem doubleComplement_apply {A B : Type} (f : A ↪ B)
    (b : {b : B // b ∉ Set.range (Function.Embedding.subtype (fun b => b ∉ Set.range f))}) :
    f (doubleComplement f b) = b.val :=
  congrArg Subtype.val ((doubleComplement f).symm_apply_apply b)

/-- Recovery inverts the original inclusion (BHPW l.458–487). -/
theorem doubleComplement_mk {A B : Type} (f : A ↪ B) (a : A)
    (h : f a ∉ Set.range (Function.Embedding.subtype (fun b => b ∉ Set.range f))) :
    doubleComplement f ⟨f a, h⟩ = a :=
  f.injective (doubleComplement_apply f _)

variable {W V U : BicoloredWeb} (ι : W.Embedding V) (κ : W.reverse.Embedding U)

/-- The common web for sewing the reflected exterior to a closing test
is its original unselected boundary with reversed orientation
(BHPW (2.20), l.621–627, 728–774). -/
abbrev selection := κ.complement.reverse

/-- The closing test is unreflected in the complementary sewing;
the common-web orientation is reversed twice (BHPW l.621–627, 728–774). -/
def closingSelection : κ.complementWeb.reverse.reverse.Embedding
    (PartialComposition.externalWeb ι κ) where
  vertex := (BicoloredWeb.inr ι.complementWeb κ.complementWeb).vertex
  edge := (BicoloredWeb.inr ι.complementWeb κ.complementWeb).edge
  circle := (BicoloredWeb.inr ι.complementWeb κ.complementWeb).circle
  map_ends v k := ((BicoloredWeb.inr ι.complementWeb κ.complementWeb).map_ends v k).trans
    (congrArg (fun b => (Sum.inr (κ.complementWeb.ends (v, k)).1, b))
      (Bool.not_not (κ.complementWeb.ends (v, k)).2).symm)
  red_edge _ := rfl
  red_circle _ := rfl

/-- The complementary sewing retains a canonical copy of every original
input vertex (BHPW l.597–627, 728–774). -/
def vertexEquiv :
    (PartialComposition.externalWeb (selection κ) (closingSelection ι κ)).Vertex ≃ V.Vertex :=
  (Equiv.sumCongr (doubleComplement κ.vertex)
    (complementInr ι.complementWeb.Vertex κ.complementWeb.Vertex)).trans (partition ι.vertex)

/-- The same recovery preserves every original regular edge
(BHPW l.597–627, 728–774). -/
def edgeEquiv :
    (PartialComposition.externalWeb (selection κ) (closingSelection ι κ)).Edge ≃ V.Edge :=
  (Equiv.sumCongr (doubleComplement κ.edge)
    (complementInr ι.complementWeb.Edge κ.complementWeb.Edge)).trans (partition ι.edge)

/-- The same recovery preserves every vertex-free regular circle
(BHPW l.597–627, 728–774). -/
def circleEquiv :
    (PartialComposition.externalWeb (selection κ) (closingSelection ι κ)).Circle ≃ V.Circle :=
  (Equiv.sumCongr (doubleComplement κ.circle)
    (complementInr ι.complementWeb.Circle κ.complementWeb.Circle)).trans (partition ι.circle)

/-- Recovery of selected vertices uses the original common-web label
(BHPW l.597–627). -/
@[simp] theorem vertexEquiv_inl (v) :
    vertexEquiv ι κ (.inl v) = ι.vertex (doubleComplement κ.vertex v) := rfl

/-- Recovery of selected regular edges uses the original common-web label
(BHPW l.597–627). -/
@[simp] theorem edgeEquiv_inl (a) :
    edgeEquiv ι κ (.inl a) = ι.edge (doubleComplement κ.edge a) := rfl

/-- Recovery retains unselected vertices in the original input
(BHPW l.597–627). -/
@[simp] theorem vertexEquiv_inr (v : ι.complementWeb.Vertex)
    (h : (Sum.inl v) ∉ Set.range
      (BicoloredWeb.inr ι.complementWeb κ.complementWeb).vertex) :
    vertexEquiv ι κ (.inr ⟨.inl v, h⟩) = v.val := rfl

/-- Recovery retains unselected regular edges in the original input
(BHPW l.597–627). -/
@[simp] theorem edgeEquiv_inr (a : ι.complementWeb.Edge)
    (h : (Sum.inl a) ∉ Set.range
      (BicoloredWeb.inr ι.complementWeb κ.complementWeb).edge) :
    edgeEquiv ι κ (.inr ⟨.inl a, h⟩) = a.val := rfl

/-- The recovered flags have exactly their original endpoints and
orientations (BHPW Figure 1, l.478–487, 597–627). -/
theorem map_ends
    (v : (PartialComposition.externalWeb (selection κ) (closingSelection ι κ)).Vertex)
    (k : Fin 3) :
    V.ends (vertexEquiv ι κ v, k) =
      (edgeEquiv ι κ
        ((PartialComposition.externalWeb (selection κ) (closingSelection ι κ)).ends (v, k)).1,
       ((PartialComposition.externalWeb (selection κ) (closingSelection ι κ)).ends (v, k)).2) := by
  rcases v with v | ⟨v | v, h⟩
  · have hv := doubleComplement_apply κ.vertex v
    have hk := (congrArg (fun z => U.reverse.ends (z, k)) hv).symm.trans
      (κ.reverse.map_ends (doubleComplement κ.vertex v) k)
    have hk' : U.reverse.ends (v.val, k) =
        (κ.edge (W.ends (doubleComplement κ.vertex v, k)).1,
          (W.ends (doubleComplement κ.vertex v, k)).2) :=
      hk.trans (Prod.ext rfl (Bool.not_not _))
    change V.ends (ι.vertex (doubleComplement κ.vertex v), k) =
      (ι.edge (doubleComplement κ.edge ⟨(U.reverse.ends (v.val, k)).1, _⟩),
        (U.reverse.ends (v.val, k)).2)
    simpa only [hk', doubleComplement_mk] using
        ι.map_ends (doubleComplement κ.vertex v) k
  · rfl
  · exact (h ⟨v, rfl⟩).elim

/-- The recovered boundary is isomorphic to the entire original input
web as an oriented web with cyclic slots (BHPW l.597–627, 728–774). -/
def iso : (PartialComposition.externalWeb (selection κ)
    (closingSelection ι κ)).toClosedWeb.Iso V.toClosedWeb where
  vertex := vertexEquiv ι κ
  edge := edgeEquiv ι κ
  circle := circleEquiv ι κ
  map_ends x := map_ends ι κ x.1 x.2

/-- The complementary boundary identification preserves regular edge
colors (BHPW l.458–487, 597–627). -/
theorem red_edge (a) : V.redEdge ((iso ι κ).edge a) =
    (PartialComposition.externalWeb (selection κ) (closingSelection ι κ)).redEdge a := by
  rcases a with a | ⟨a | a, h⟩
  · exact (ι.red_edge _).trans ((κ.red_edge _).symm.trans
      (congrArg U.redEdge (doubleComplement_apply κ.edge a)))
  · rfl
  · exact (h ⟨a, rfl⟩).elim

/-- Vertex-free regular circles retain their colors in the complementary
boundary identification (BHPW l.458–487, 597–627). -/
theorem red_circle (a) : V.redCircle ((iso ι κ).circle a) =
    (PartialComposition.externalWeb (selection κ) (closingSelection ι κ)).redCircle a := by
  rcases a with a | ⟨a | a, h⟩
  · exact (ι.red_circle _).trans ((κ.red_circle _).symm.trans
      (congrArg U.redCircle (doubleComplement_apply κ.circle a)))
  · rfl
  · exact (h ⟨a, rfl⟩).elim

end ExoticS4.Gl2.Blanchet.ComplementaryWeb
