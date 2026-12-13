module

public import ExoticS4.Lib.Movie.Completeness.Subdivision.Framing

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter
open scoped Manifold ContDiff Topology

/-- Relative general position for the fixed projection and height. The
initial isotopy is stopped on its first and last quarters. The perturbation
is relative to the parameter ends and physical collars (F l.587–601). -/
def RelativeMovieGeneralPosition (M : Type*) [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] : Prop :=
  ∀ (m n : SmoothDiagramMovie M)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace)
    (h : m.surface.RealizesIsotopyRelEnds n.surface Φ),
    (SmoothDiagramMovie.Motion.ofIsotopy Φ h).AdmitsGenericPerturbation

namespace RelativeMovieGeneralPosition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- Unframed completeness from relative general position for the continued
family. This uses the actual analytic incidence tests (F l.587–601). -/
theorem complete (h : RelativeMovieGeneralPosition M) :
    SmoothDiagramMovie.Complete (M := M) := by
  rintro m n ⟨Φ, hΦ⟩
  exact (SmoothDiagramMovie.Motion.ofIsotopy Φ hΦ).eqvGen_of_perturbation (h _ _ Φ hΦ)

/-- Full normal-germ completeness from the same relative general position
theorem. This preserves the entire final ambient diffeomorphism, so no
separate homotopy of normal equations is needed (F l.596–601, 1272–1302). -/
theorem framedComplete (h : RelativeMovieGeneralPosition M) :
    FramedSmoothDiagramMovie.Complete (M := M) := by
  rintro m n ⟨Φ, hΦ, hn⟩
  apply (SmoothDiagramMovie.Motion.ofIsotopy Φ hΦ).framedEqvGen_of_perturbation (h _ _ Φ hΦ)
  simpa only [SmoothDiagramMovie.Motion.ofIsotopy, SmoothDiagramMovie.Motion.stopped_final] using hn

end RelativeMovieGeneralPosition

end ExoticS4.Movie
