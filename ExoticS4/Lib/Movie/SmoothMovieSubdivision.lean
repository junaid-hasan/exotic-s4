module

public import ExoticS4.Lib.Movie.SmoothMovieMotion

/-! # Subdivision of a generic projection–height family (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M} (D : Motion m n)

open FlagFamily

/-- The intermediate surface, with the original continuation through the two
physical end levels (F l.587–601). -/
def surface (t : I) : SmoothMovieSurface M where
  embed := D.family.embed t
  smooth := D.family.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  embedding := D.family.embedding t
  immersion := D.family.immersion t
  compact_band := by
    change IsCompact {p | D.family.height t p ∈ Icc (0 : ℝ) 1}
    simp only [← D.band, ofPred_mem_eq]
    exact D.family.compact_core
  regular_ends := D.regular_ends t

theorem surface_band (t : I) : (D.surface t).band = D.family.core :=
  Set.ext fun p => (D.band t p).symm

theorem surface_carrier (t : I) :
    (D.surface t).carrier = D.family.embed t '' D.family.core := by
  rw [SmoothMovieSurface.carrier, D.surface_band]
  rfl

theorem stationary (t : I) : (D.surface t).stationary = D.family.freeze t := by
  unfold SmoothMovieSurface.stationary
  simp only [D.surface_band]
  rfl

/-- At a regular cut the intermediate movie satisfies the ordinary incidence
tests on its entire compact band (F l.587–601). -/
def slice (hg : FlagGeneric D.family) (t : I) (ht : D.family.IsNonexceptional t) :
    SmoothDiagramMovie M where
  surface := D.surface t
  generic := by
    rw [D.stationary]
    exact regular_freeze (hg.ordinary_slice _ t.property ht)

variable {a b : ℝ} {l r : SmoothDiagramMovie M}

/-- A subinterval with ordinary ends and at most one exceptional configuration
gives the analytic geometric comparison on the actual surfaces (F l.599–601). -/
def comparison (hg : FlagGeneric D.family) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h₀ : D.family.IsNonexceptional a) (h₁ : D.family.IsNonexceptional b)
    (hu : ∀ p q : ExceptionalPoint D.family, p.parameter ∈ Ioo a b → q.parameter ∈ Ioo a b → p = q)
    (hl : D.family.embed a '' D.family.core = l.surface.carrier)
    (hr : D.family.embed b '' D.family.core = r.surface.carrier) :
    ElementaryComparison l r where
  family := D.family.subinterval a b
  band t ht := D.band ⟨elapsed a b t,
    ⟨ha.trans (elapsed_mem hab ht).1, (elapsed_mem hab ht).2.trans hb⟩⟩
  left := by
    change D.family.embed (elapsed a b 0) '' D.family.core = _
    rwa [elapsed_zero]
  right := by
    change D.family.embed (elapsed a b 1) '' D.family.core = _
    rwa [elapsed_one]
  collars := by
    obtain ⟨ε, he, hε, hc⟩ := D.collars
    refine ⟨ε, he, hε, ?_⟩
    intro t ht p _ hp
    change D.family.height (elapsed a b 0) p ≤ ε ∨ 1 - ε ≤ D.family.height (elapsed a b 0) p at hp
    change D.family.embed (elapsed a b t) p = D.family.embed (elapsed a b 0) p
    rw [elapsed_zero] at hp ⊢
    let u : I := ⟨a, ha, hab.le.trans hb⟩
    let v : I := ⟨elapsed a b t, ha.trans (elapsed_mem hab ht).1, (elapsed_mem hab ht).2.trans hb⟩
    exact (hc u v p hp).trans (hc u u p hp).symm
  generic := generic_subinterval hg ha hab hb h₀ h₁
  unique_exception := one_event ha hab hb hu

/-- The full unframed geometric comparison follows from genericity of
a single continued relative motion. The intermediate movies are constructed
from its slices (CRS Theorem 3.3.3, F l.599–601). -/
theorem eqvGen (hg : FlagGeneric D.family) : Relation.EqvGen Step m n := by
  let P (s t : ℝ) := ∀ l r : SmoothDiagramMovie M,
    D.family.embed s '' D.family.core = l.surface.carrier →
    D.family.embed t '' D.family.core = r.surface.carrier → Relation.EqvGen Step l r
  suffices h : P 0 1 from h m n D.left D.right
  apply subdivide hg P
  · intro a b ha hab hb h₀ h₁ hu l r hl hr
    exact .rel _ _ ⟨D.comparison hg ha hab hb h₀ h₁ hu hl hr⟩
  · intro a t b ha hat htb hb ht hl hr l r hu hv
    let u : I := ⟨t, ha.trans hat.le, htb.le.trans hb⟩
    let x := D.slice hg u ht
    have e : D.family.embed t '' D.family.core = x.surface.carrier :=
      (D.surface_carrier u).symm
    exact .trans _ x _ (hl l x hu e) (hr x r e hv)

end ExoticS4.Movie.SmoothDiagramMovie.Motion
