/- Smooth geometric completeness and spherical movie descent, F l.582–605. -/
module

public import ExoticS4.Lib.Movie.Completeness.Framed
public import ExoticS4.Lib.Movie.SphericalEvaluation

/-!
# Translation from smooth framed movies to spherical presentations

G is geometric completeness of the smooth framed projection–height relation.
T assigns the actual finite decorated words and realizes each elementary
analytic comparison by the supplied spherical local moves, recuts and pole
changes. A is `SignedSphericalMovies`, with its signed local homotopies and
sweep comparison. The proof of G transports the full normal equation.
The translation T and signed maps A remain inputs.

The normal-germ framing is kept in G and T. Unframed Carter–Saito completeness
alone is insufficient for this construction (F l.596–601, 1272–1302).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Gl2.Tangle
open scoped Manifold ContDiff Topology

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R} {Label : Type} {T : LocalTemplates P k Label} {B : DiagramBoundary Empty}
  {realizesLink : SphericalLinkRealization P k B}

/-- The framed relative geometric theorem, with the source surface allowed
to depend on the cobordism (F l.596–601, 1272–1302). -/
def FramedSmoothCompleteness : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M], FramedSmoothDiagramMovie.Complete (M := M)

/-- The geometric comparison fixes the physical end collars and
transports the prescribed normal germs (F l.596–601, 1272–1302). -/
theorem framedSmoothCompleteness : FramedSmoothCompleteness :=
  fun _ _ _ _ => BranchEnd.framedComplete

/-- Layer T for one comparison of spherical presentations. Its source
surface can vary with genus and component count. `translate` assigns finite
decorated words in the prescribed spherical endpoint diagrams; `step`
retains the local models, unchanged exteriors, and any required pole
changes. These remain explicit geometric construction requirements.

This structure supplies no chain maps or homotopies (F l.582–605). -/
structure SphericalSmoothComparison (D : SphericalMovieData T B realizesLink)
    {ℓ ℓ' : FramedLink} {q : ℤ} (m n : D.Presentation ℓ ℓ' q) where
  /-- A common smooth continued source for the two isotopic surfaces. -/
  Source : Type
  [top : TopologicalSpace Source]
  [charted : ChartedSpace FlagSourcePlane Source]
  [smooth : IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ Source]
  /-- The first actual smooth framed movie. -/
  left : FramedSmoothDiagramMovie Source
  /-- The second actual smooth framed movie. -/
  right : FramedSmoothDiagramMovie Source
  isotopy : left.IsotopicRelEnds right
  /-- The finite decorated word with the prescribed spherical endpoints. -/
  translate : FramedSmoothDiagramMovie Source → D.Presentation ℓ ℓ' q
  initial : translate left = m
  final : translate right = n
  step : ∀ a b, FramedSmoothDiagramMovie.Step a b →
    Relation.EqvGen (fun p q => ∃ kind, D.move kind p q) (translate a) (translate b)

attribute [instance] SphericalSmoothComparison.top SphericalSmoothComparison.charted
  SphericalSmoothComparison.smooth

namespace SphericalSmoothComparison

/-- Translate the finite sequence given by framed smooth completeness
into the spherical move relation (F l.596–605). -/
theorem complete {D : SphericalMovieData T B realizesLink}
    {ℓ ℓ' : FramedLink} {q : ℤ} {m n : D.Presentation ℓ ℓ' q}
    (C : SphericalSmoothComparison D m n) :
    Relation.EqvGen (fun p q => ∃ kind, D.move kind p q) m n := by
  have h := framedSmoothCompleteness C.Source C.left C.right C.isotopy
  have ht : Relation.EqvGen (fun p q => ∃ kind, D.move kind p q)
      (C.translate C.left) (C.translate C.right) := by
    exact Relation.EqvGen.rec (fun a b h => C.step a b h)
      (fun _ => .refl _) (fun _ _ _ ih => .symm _ _ ih)
      (fun _ _ _ _ _ ih₁ ih₂ => .trans _ _ _ ih₁ ih₂) h
  simpa only [C.initial, C.final] using ht

end SphericalSmoothComparison

namespace SphericalMovieData

/-- Use framed completeness to assemble spherical movie geometry from
presentation existence and the relative translation T.
`SignedSphericalMovies.evaluate_eq_of_isotopic` then uses only the algebraic
comparisons A to obtain signed movie invariance (F l.599–605, 1272–1302).
The disk, ball-marking and gluing existence obligations remain separate. -/
def ofSmooth (D : SphericalMovieData T B realizesLink)
    (presents : ∀ (ℓ ℓ') (S : SphericalCobordism ℓ ℓ'),
      ∃ m : D.Presentation ℓ ℓ' (D.quantumDegree S), D.represents m S)
    (hT : ∀ {ℓ ℓ' q} {S S' : SphericalCobordism ℓ ℓ'}
      {m n : D.Presentation ℓ ℓ' q}, D.represents m S → D.represents n S' →
      S.Isotopic S' → Nonempty (SphericalSmoothComparison D m n)) :
    SphericalMovieGeometry T B realizesLink where
  toSphericalMovieData := D
  presents := presents
  complete hm hn h := (Classical.choice (hT hm hn h)).complete

/-- The signed spherical cobordism map is invariant under relative isotopy
given the translation T and signed maps A. This is the movie-move
invariance used by the ordinary ball marking in `DerivedGluingTheory`
(F l.599–605, 1294–1302). -/
theorem ofSmooth_mapCobordism_eq_of_isotopic (D : SphericalMovieData T B realizesLink)
    (presents : ∀ (ℓ ℓ') (S : SphericalCobordism ℓ ℓ'),
      ∃ m : D.Presentation ℓ ℓ' (D.quantumDegree S), D.represents m S)
    (hT : ∀ {ℓ ℓ' q} {S S' : SphericalCobordism ℓ ℓ'}
      {m n : D.Presentation ℓ ℓ' q}, D.represents m S → D.represents n S' →
      S.Isotopic S' → Nonempty (SphericalSmoothComparison D m n))
    (A : SignedSphericalMovies (D.ofSmooth presents hT))
    {ℓ ℓ' : FramedLink} {S S' : SphericalCobordism ℓ ℓ'} (h : S.Isotopic S') :
    A.mapCobordism S = A.mapCobordism S' :=
  A.mapCobordism_eq_of_isotopic h

end SphericalMovieData

end ExoticS4.Movie
