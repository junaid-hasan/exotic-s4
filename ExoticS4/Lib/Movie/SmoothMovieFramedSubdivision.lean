module

public import ExoticS4.Lib.Movie.SmoothMovieFramedStep

/-! # Subdivision with prescribed normal germs (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

open FlagFamily

variable {m n l r : FramedSmoothDiagramMovie M} (D : Motion m.movie n.movie)
  {a b : I}

/-- The ordinary and the framed movie relations admit the same subdivision
when the ambient family is retained. The latter also requires the prescribed
endpoint normal equation (F l.596–601). -/
theorem framedEqvGen (hg : FlagGeneric D.family)
    (hn : ∀ᶠ x in 𝓝ˢ m.movie.surface.carrier,
      n.framing.equation (D.motion.final x) = m.framing.equation x) :
    Relation.EqvGen FramedSmoothDiagramMovie.Step m n := by
  let P (s t : ℝ) := ∀ a b : I, (a : ℝ) = s → (b : ℝ) = t →
    ∀ l r : FramedSmoothDiagramMovie M, D.Carries a l → D.Carries b r →
      Relation.EqvGen FramedSmoothDiagramMovie.Step l r
  have h₀ : D.Carries 0 m := ⟨D.left, Eventually.of_forall fun x =>
    congrArg m.framing.equation ((D.motion.timeSlice_apply 0 x).trans (D.motion.apply_zero x))⟩
  have h₁ : D.Carries 1 n := ⟨D.right, by rwa [Diffeotopy.final_def] at hn⟩
  suffices h : P 0 1 from h 0 1 rfl rfl m n h₀ h₁
  apply subdivide hg P
  · rintro _ _ _ hab _ hs ht hu a b rfl rfl l r hl hr
    exact .rel _ _ ⟨D.framedStep hg hab hs ht hu hl hr⟩
  · intro a t b ha hat htb hb ht hl hr s v hs hv l r hu hw
    let u : I := ⟨t, ha.trans hat.le, htb.le.trans hb⟩
    let x : FramedSmoothDiagramMovie M :=
      ⟨D.slice hg u ht, D.framing u m.framing⟩
    have he : D.Carries u x :=
      ⟨(D.surface_carrier u).symm, Eventually.of_forall (D.framing_eq u _)⟩
    exact .trans _ x _ (hl s u hs rfl l x hu he) (hr u v rfl hv x r he hw)

theorem framedEqvGen_of_perturbation (hg : D.AdmitsGenericPerturbation)
    (hn : ∀ᶠ x in 𝓝ˢ m.movie.surface.carrier,
      n.framing.equation (D.motion.final x) = m.framing.equation x) :
    Relation.EqvGen FramedSmoothDiagramMovie.Step m n := by
  obtain ⟨u, hu, h⟩ := hg
  apply (D.perturb hu).framedEqvGen h
  simpa only [perturb, final_perturb] using hn

end ExoticS4.Movie.SmoothDiagramMovie.Motion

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
