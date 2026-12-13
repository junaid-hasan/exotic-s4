/- Standard smooth movie completeness, F l.599–605, 1272–1302. -/
module

public import ExoticS4.Lib.Movie.SmoothMovieFramedSubdivision

@[expose] public section

namespace ExoticS4.External.DiffTop

open ExoticS4.Movie
open scoped Manifold ContDiff

/-- **Smooth geometric movie completeness**, in the supported relative form
with the already generic end collars fixed. J. S. Carter and M. Saito,
*Knotted Surfaces and Their Diagrams*, AMS Mathematical Surveys and
Monographs 55 (1998), Theorem 2.10, p.44; J. S. Carter, J. H. Rieger and
M. Saito, *A combinatorial description of knotted surfaces and their
isotopies*, Advances in Mathematics 127 (1997), Theorem 3.3.3, p.16,
Figures 12–14 and the smooth singularity analysis of §4. Supported
perturbations are made off the prescribed end collars. The fixed flag has
one movie height; no auxiliary height is imposed on its planar stills.

`SmoothDiagramMovie.Step` is the analytic geometric relation: a smooth
family with at most one of the specified fifteen exceptional configurations
or a distant critical-level interchange, including ordinary deformations
with no exceptional configuration. Translating those configurations into
the independently placed decorated clips remains layer T. This theorem
asserts neither a signed Khovanov comparison nor completeness for an
arbitrary supplied syntactic relation.

Paper F 599–605 uses these one-parameter ball changes, exterior isotopies
and distant exchanges; F 1272–1302 uses their independence after the
signed evaluator has been supplied. The consumer for full normal germs
still requires `FramedSmoothCompleteness`; no framed extension is admitted
here. Status: standard, to be discharged. -/
theorem carterSaito_smoothMovie_complete (M : Type) [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] :
    SmoothDiagramMovie.Complete (M := M) := by
  -- Subdivision, intermediate movies and the supported perturbation construction
  -- are proved. It remains to make the projection and height generic relative
  -- to the parameter ends and the physical collars (F l.587–601).
  apply RelativeMovieGeneralPosition.complete
  sorry

end ExoticS4.External.DiffTop
