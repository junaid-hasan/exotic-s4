/-
Unified assembly of collared spherical cobordisms, isotopy quotients, Lee lasagna
evaluation, and signed spherical movies (Paper F l.582–605, 1272–1306; MWW §4–5;
Ren–Willis §2.2, Proposition 2.6 & 2.8; X l.62–80, 269–280).
-/
module

public import ExoticS4.Lib.Gluing.SmallDiskMovieLaws
public import ExoticS4.Lib.Movie.LeeLasagnaTorus
public import ExoticS4.Lib.Movie.SphericalLee

/-!
# Unified spherical cobordism and Lee lasagna assembly

This module unifies the geometric spherical cobordism interface
(`SphericalCobordism`, `SphericalLasagna`, `NullaryShell`, `LeeRoundedRecognition`,
`SmallDiskMovieLaws`), the signed spherical movie descent
(`SphericalEvaluation`, `SphericalLee`), and the concrete Lee lasagna theory over `ℚ`
(`LeeLasagnaTheory`, `LeeLasagnaSphere`, `LeeLasagnaTorus`):

1. **Isotopy equivalence relation and quotient descent:**
   `SphericalCobordism.isotopic_equivalence` and `SphericalCobordism.instSetoid`
   package `SphericalCobordism.Isotopic` as an equivalence relation on collared
   spherical cobordisms, defining the isotopy quotient `SphericalCobordismIso`.
   We prove quotient descent for `eval`, `glue`, `labelledClass`,
   `SphericalMovieGeometry.quantumDegree`, `SignedSphericalMovies.mapCobordism`,
   and `SignedSphericalMovies.mapLeeCobordism`.

2. **Radial cylinder identity and functorial composition laws:**
   For every `LasagnaAlgebra k` (in particular for `leeLasagnaAlgebra`),
   the radial product cylinder acts as `LinearMap.id` under both `eval` and `glue`
   (`eval_radial`, `glue_radial`), and canonical cobordism composition
   `SphericalCobordism.comp` acts functorially (`eval_comp`, `glue_comp`).

3. **Vacuum, puncturing, and closed-manifold Lee lasagna bridge:**
   We prove compatibility of spherical cobordism evaluation and gluing with
   `NullaryShell` puncturing, `capEmpty`, `LeeFilling.evaluate`,
   `LeeLasagnaSphere.evaluateClosed`, `leeLasagnaBallEquiv`,
   `leeLasagnaSphereEquiv`, and the closed-manifold torus-pair theorems
   (`leeLasagnaClosedEval_torusPairs = 4 ^ j`, `leeLasagna_torusPairs_injective`),
   showing in particular that every zero-input filling in a ball chart (and every
   zero-input filling on `S⁴`) realizes its closed-manifold Lee evaluation via a
   spherical cobordism acting on the empty-link vacuum.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

/-! ### Section 1: Isotopy equivalence relation, setoid, and isotopy quotient -/

namespace SphericalCobordism

/-- Ambient isotopy relative to both spherical end collars is an equivalence relation
(F l.582–601, 1294–1306). -/
theorem isotopic_equivalence (source target : FramedLink) :
    Equivalence (@Isotopic source target) where
  refl := Isotopic.refl
  symm := Isotopic.symm
  trans := Isotopic.trans

/-- The setoid on collared spherical cobordisms induced by ambient isotopy relative
to both full radial end collars (F l.582–601). -/
instance instSetoid (source target : FramedLink) :
    Setoid (SphericalCobordism source target) where
  r := Isotopic
  iseqv := isotopic_equivalence source target

end SphericalCobordism

/-- The quotient of collared spherical cobordisms by ambient isotopy relative to
both full radial end collars (F l.582–601, 1294–1306; MWW §4–5). -/
abbrev SphericalCobordismIso (source target : FramedLink) : Type :=
  Quotient (SphericalCobordism.instSetoid source target)

namespace SphericalCobordism

variable {source target : FramedLink}

/-- The isotopy class of a collared spherical cobordism (F l.582–601). -/
def toIso (S : SphericalCobordism source target) : SphericalCobordismIso source target :=
  Quotient.mk (instSetoid source target) S

/-- Two collared spherical cobordisms define the same isotopy class if and only if
they are ambiently isotopic relative to both end collars (F l.582–601). -/
theorem toIso_eq_iff {S T : SphericalCobordism source target} :
    S.toIso = T.toIso ↔ S.Isotopic T :=
  Quotient.eq (r := instSetoid source target)

variable {k : Type} [CommRing k] (A : LasagnaAlgebra k)

/-- The labelled skein class of a spherical cobordism depends only on its relative
ambient isotopy class (Ren–Willis Proposition 2.6; F l.1294–1306). -/
theorem labelledClass_eq_of_isotopic {S S' : SphericalCobordism source target}
    (h : S.Isotopic S') : S.labelledClass A = S'.labelledClass A := by
  refine LinearMap.ext fun v => (Skein.ballEquiv A target).injective ?_
  exact LinearMap.congr_fun (S.eval_eq_of_isotopic A h) v

/-- Shell gluing on four-ball skein modules is invariant under ambient isotopy
relative to both radial end collars (Ren–Willis Proposition 2.6; F l.1294–1306). -/
theorem glue_eq_of_isotopic {S S' : SphericalCobordism source target}
    (h : S.Isotopic S') : S.glue A = S'.glue A := by
  refine LinearMap.ext fun x => (Skein.ballEquiv A target).injective ?_
  rw [S.ballEquiv_glue A x, S'.ballEquiv_glue A x, S.eval_eq_of_isotopic A h]

/-! ### Section 2: Radial cylinder identity and functorial composition laws -/

/-- **Radial cylinder identity law for `eval`:** for any `LasagnaAlgebra k`,
evaluating the radial product cobordism gives the identity map on link homology
(MWW Definition 5.1 & Example 5.4; Ren–Willis Proposition 2.6 & 2.8(5)). -/
theorem eval_radial (ℓ : FramedLink) : (radial ℓ).eval A = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  rw [eval_apply, LinearMap.id_apply, labelled_radial]
  exact A.ev_radial _ v (Filling.radial_isRadial ℓ (1 / 2) (by norm_num) v)

/-- Pointwise radial cylinder identity law for `eval` (MWW Definition 5.1). -/
theorem eval_radial_apply (ℓ : FramedLink) (v : A.H ℓ) :
    (radial ℓ).eval A v = v :=
  LinearMap.congr_fun (eval_radial A ℓ) v

/-- **Radial cylinder identity law for `glue`:** for any `LasagnaAlgebra k`,
gluing the radial product cobordism onto the four-ball skein module is the
identity map (Ren–Willis Proposition 2.6; MWW Example 5.4). -/
theorem glue_radial (ℓ : FramedLink) : (radial ℓ).glue A = LinearMap.id := by
  refine LinearMap.ext fun x => (Skein.ballEquiv A ℓ).injective ?_
  rw [ballEquiv_glue, eval_radial_apply, LinearMap.id_apply]

/-- The labelled skein class of the radial product cobordism is the inverse of the
four-ball evaluation equivalence `Skein.ballEquiv` (MWW Example 5.4). -/
theorem labelledClass_radial (ℓ : FramedLink) :
    (radial ℓ).labelledClass A = (Skein.ballEquiv A ℓ).symm.toLinearMap := by
  refine LinearMap.ext fun v => (Skein.ballEquiv A ℓ).injective ?_
  change (radial ℓ).eval A v = Skein.ballEquiv A ℓ ((Skein.ballEquiv A ℓ).symm v)
  rw [eval_radial_apply, LinearEquiv.apply_symm_apply]

/-- Substituting a labelled spherical cobordism `S₁.labelled v` into `S₂.labelled w`
produces the labelled `rawComp` filling in graft order. -/
private theorem rawComp_labelled_isOrderedSubst {H : FramedLink → Type}
    {ℓ₀ ℓ₁ ℓ₂ : FramedLink} (S₁ : SphericalCobordism ℓ₀ ℓ₁)
    (S₂ : SphericalCobordism ℓ₁ ℓ₂) (v : H ℓ₀) (w : H ℓ₁) :
    (S₂.labelled w).IsOrderedSubst S₂.inputIndex (S₁.labelled v)
      ({ rawComp S₁ S₂ with label := fun _ => v } : BallFilling H ℓ₂) := by
  obtain ⟨⟨N, chart, link, label, surface, hb, hd, hf, hc, he⟩, one, input, ic, iu⟩ := S₂
  dsimp only at one input
  subst one
  have hlink : link = fun _ => ℓ₁ := funext fun i =>
    (congrArg link (Subsingleton.elim i ⟨0, by decide⟩)).trans input
  subst hlink
  let S₂' : SphericalCobordism ℓ₁ ℓ₂ :=
    ⟨⟨1, chart, fun _ => ℓ₁, label, surface, hb, hd, hf, hc, he⟩, rfl, rfl, ic, iu⟩
  obtain ⟨e, he_mono, hout, hin, hcar, hfout, hfin⟩ := rawComp_isOrderedSubst S₁ S₂'
  refine ⟨e, he_mono, fun j => ?_, fun j => ?_, hcar, hfout, hfin⟩
  · exact absurd (Subsingleton.elim (α := Fin 1) j.val S₂'.inputIndex) j.property
  · exact ⟨rfl, (hin j).2⟩

/-- **Functorial composition law for `eval`:** for any `LasagnaAlgebra k`,
evaluating the canonical composition `S₁.comp S₂` of collared spherical cobordisms
equals the composition `(S₂.eval A).comp (S₁.eval A)`
(Ren–Willis Proposition 2.6; MWW §4–5; F l.1294–1306). -/
theorem eval_comp {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    (S₁.comp S₂).eval A = (S₂.eval A).comp (S₁.eval A) := by
  refine LinearMap.ext fun v => ?_
  let R : BallFilling A.H ℓ₂ := { rawComp S₁ S₂ with label := fun _ => v }
  obtain ⟨Φ, e, hsupp, _, hchart, hcar, hframe⟩ := comp_filling_isotopic_rawComp S₁ S₂
  have he_mono : StrictMono e := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    change a.val < b.val at hab
    have h1 : (S₁.comp S₂).filling.n = 1 := (S₁.comp S₂).one
    omega
  have hiso : ((S₁.comp S₂).labelled v).IsotopicAlong R Φ e :=
    ⟨hsupp, fun _ => rfl, hchart, hcar, hframe⟩
  have hcomp_eq : A.ev ((S₁.comp S₂).labelled v) = A.ev R := by
    simpa only [Units.val_one, Int.cast_one, one_smul] using
      A.ev_isotopic ((S₁.comp S₂).labelled v) R (.ordered hiso he_mono)
  have hgraft : S₂.eval A (A.ev (S₁.labelled v)) = A.ev R := by
    simpa only [Units.val_one, Int.cast_one, one_smul] using
      S₂.eval_signed_graft A (S₁.labelled v) R S₁.inUnitBall
        (.ordered (rawComp_labelled_isOrderedSubst S₁ S₂ v (A.ev (S₁.labelled v))))
  rw [eval_apply, hcomp_eq, ← hgraft, LinearMap.comp_apply, S₁.eval_apply]

/-- **Functorial composition law for `glue`:** for any `LasagnaAlgebra k`,
gluing the canonical composition `S₁.comp S₂` equals gluing `S₁` followed by
gluing `S₂` (Ren–Willis Proposition 2.6; MWW §4–5). -/
theorem glue_comp {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    (S₁.comp S₂).glue A = (S₂.glue A).comp (S₁.glue A) := by
  refine LinearMap.ext fun x => (Skein.ballEquiv A ℓ₂).injective ?_
  rw [LinearMap.comp_apply, (S₁.comp S₂).ballEquiv_glue A x, S₂.ballEquiv_glue A,
    S₁.ballEquiv_glue A, eval_comp, LinearMap.comp_apply]

/-! ### Section 3: Nullary vacuum, puncturing, and capping laws -/

/-- Evaluating a nullary spherical cobordism on the empty-ball vacuum equals the
evaluation of its capped-off nullary filling `capEmpty`
(MWW l.1070–1076; F l.1294–1306). -/
theorem eval_capEmpty {dst : FramedLink} (S : SphericalCobordism FramedLink.empty dst) :
    S.eval A (A.ev (Filling.emptyBall A.H)) =
      A.ev ({ S.capEmpty with label := fun i => i.elim0 } : BallFilling A.H dst) := by
  simpa only [Units.val_one, Int.cast_one, one_smul] using
    S.eval_signed_graft A (Filling.emptyBall A.H)
      ({ S.capEmpty with label := fun i => i.elim0 } : BallFilling A.H dst)
      Filling.emptyBall_isInUnitBall
      (.ordered (S.capEmpty_isOrderedSubst (A.ev (Filling.emptyBall A.H))))

/-- Gluing a nullary spherical cobordism onto the empty-ball skein class produces
the skein class of its capped-off nullary filling `capEmpty` (MWW l.1070–1076). -/
theorem glue_capEmpty {dst : FramedLink} (S : SphericalCobordism FramedLink.empty dst) :
    S.glue A (Skein.mk (Filling.emptyBall A.H)) =
      Skein.mk ({ S.capEmpty with label := fun i => i.elim0 } : BallFilling A.H dst) :=
  S.glue_mk_of_substitution A (Filling.emptyBall A.H)
    ({ S.capEmpty with label := fun i => i.elim0 } : BallFilling A.H dst)
    Filling.emptyBall_isInUnitBall
    (S.capEmpty_isOrderedSubst (A.ev (Filling.emptyBall A.H)))

/-- Puncturing a nullary filling in the unit ball recovers its evaluation by
applying the punctured spherical cobordism to the empty-ball vacuum
(MWW l.1050–1052, 1070–1076). -/
theorem eval_puncture_emptyBall {ℓ : FramedLink} (F : BallFilling A.H ℓ)
    (hn : F.n = 0) (hF : F.IsInUnitBall) {r : ℝ} (hr : 1 / 2 < r) (hr' : r < 1)
    (h : Disjoint F.surface.carrier (closedBall 0 r)) :
    (puncture F hn hF hr hr' h).eval A (A.ev (Filling.emptyBall A.H)) = A.ev F := by
  simpa only [Units.val_one, Int.cast_one, one_smul] using
    (puncture F hn hF hr hr' h).eval_signed_graft A (Filling.emptyBall A.H) F
      Filling.emptyBall_isInUnitBall
      (.ordered (puncture_graft F hn hF hr hr' h (A.ev (Filling.emptyBall A.H))))

/-- Puncturing a nullary filling in the unit ball recovers its skein class by
gluing the punctured spherical cobordism onto the empty-ball class
(MWW l.1050–1052, 1070–1076). -/
theorem glue_puncture_emptyBall {ℓ : FramedLink} (F : BallFilling A.H ℓ)
    (hn : F.n = 0) (hF : F.IsInUnitBall) {r : ℝ} (hr : 1 / 2 < r) (hr' : r < 1)
    (h : Disjoint F.surface.carrier (closedBall 0 r)) :
    (puncture F hn hF hr hr' h).glue A (Skein.mk (Filling.emptyBall A.H)) = Skein.mk F :=
  (puncture F hn hF hr hr' h).glue_mk_of_substitution A (Filling.emptyBall A.H) F
    Filling.emptyBall_isInUnitBall
    (puncture_graft F hn hF hr hr' h (A.ev (Filling.emptyBall A.H)))

/-- The empty radial cobordism fixes the empty-ball vacuum class under `eval`
(MWW l.1045–1052). -/
theorem eval_radial_emptyBall :
    (radial FramedLink.empty).eval A (A.ev (Filling.emptyBall A.H)) =
      A.ev (Filling.emptyBall A.H) :=
  eval_radial_apply A FramedLink.empty _

/-- The empty radial cobordism fixes the empty-ball skein class under `glue`
(MWW l.1045–1052). -/
theorem glue_radial_emptyBall :
    (radial FramedLink.empty).glue A (Skein.mk (Filling.emptyBall A.H)) =
      Skein.mk (Filling.emptyBall A.H) :=
  LinearMap.congr_fun (glue_radial A FramedLink.empty) _

/-- Every nullary filling in the unit ball is realized simultaneously under `eval`
and `glue` by some nullary spherical cobordism acting on the empty-ball vacuum
(MWW l.1070–1076; F l.1294–1306). -/
theorem exists_nullary_shell_eval {ℓ : FramedLink} (F : BallFilling A.H ℓ)
    (hn : F.n = 0) (hF : F.IsInUnitBall) :
    ∃ S : SphericalCobordism FramedLink.empty ℓ,
      S.eval A (A.ev (Filling.emptyBall A.H)) = A.ev F ∧
        S.glue A (Skein.mk (Filling.emptyBall A.H)) = Skein.mk F := by
  obtain ⟨G, S, ⟨Φ, e, hmotion, _⟩, hgraft⟩ := exists_nullary_shell F hn hF
  have he_mono : StrictMono e := fun i => (Fin.cast hn i).elim0
  have hevFG : A.ev F = A.ev G := by
    simpa only [Units.val_one, Int.cast_one, one_smul] using
      A.ev_isotopic F G (.ordered hmotion he_mono)
  have hmkFG : Skein.mk (A := A) F = Skein.mk G :=
    Skein.mk_eq_of_isotopic hmotion he_mono
  refine ⟨S, ?_, ?_⟩
  · have hSg : S.eval A (A.ev (Filling.emptyBall A.H)) = A.ev G := by
      simpa only [Units.val_one, Int.cast_one, one_smul] using
        S.eval_signed_graft A (Filling.emptyBall A.H) G Filling.emptyBall_isInUnitBall
          (.ordered (hgraft (A.ev (Filling.emptyBall A.H))))
    exact hSg.trans hevFG.symm
  · exact (S.glue_mk_of_substitution A (Filling.emptyBall A.H) G Filling.emptyBall_isInUnitBall
      (hgraft (A.ev (Filling.emptyBall A.H)))).trans hmkFG.symm

end SphericalCobordism

/-! ### Section 4: Quotient descent on `SphericalCobordismIso` -/

namespace SphericalCobordismIso

variable {source target : FramedLink}

/-- The isotopy class of the radial product cobordism (MWW l.1045–1048). -/
def radial (ℓ : FramedLink) : SphericalCobordismIso ℓ ℓ :=
  (SphericalCobordism.radial ℓ).toIso

variable {k : Type} [CommRing k] (A : LasagnaAlgebra k)

/-- Descend spherical cobordism evaluation `eval` to the relative isotopy quotient
`SphericalCobordismIso` (F l.1294–1306; Ren–Willis Proposition 2.6). -/
def eval : SphericalCobordismIso source target → (A.H source →ₗ[k] A.H target) :=
  Quotient.lift (fun S : SphericalCobordism source target => S.eval A)
    (fun S _ h => S.eval_eq_of_isotopic A h)

@[simp] theorem eval_toIso (S : SphericalCobordism source target) :
    S.toIso.eval A = S.eval A :=
  rfl

/-- Descend four-ball shell gluing `glue` to the relative isotopy quotient
`SphericalCobordismIso` (Ren–Willis Proposition 2.6; F l.1294–1306). -/
def glue : SphericalCobordismIso source target →
    (Skein A E4 stdOrientation source.toSurfaceData →ₗ[k]
      Skein A E4 stdOrientation target.toSurfaceData) :=
  Quotient.lift (fun S : SphericalCobordism source target => S.glue A)
    (fun _ _ h => SphericalCobordism.glue_eq_of_isotopic A h)

@[simp] theorem glue_toIso (S : SphericalCobordism source target) :
    S.toIso.glue A = S.glue A :=
  rfl

/-- Descend the labelled skein class map `labelledClass` to the relative isotopy
quotient `SphericalCobordismIso` (Ren–Willis Proposition 2.6). -/
def labelledClass : SphericalCobordismIso source target →
    (A.H source →ₗ[k] Skein A E4 stdOrientation target.toSurfaceData) :=
  Quotient.lift (fun S : SphericalCobordism source target => S.labelledClass A)
    (fun _ _ h => SphericalCobordism.labelledClass_eq_of_isotopic A h)

@[simp] theorem labelledClass_toIso (S : SphericalCobordism source target) :
    S.toIso.labelledClass A = S.labelledClass A :=
  rfl

/-- The four-ball equivalences intertwine descended gluing and descended evaluation
on isotopy classes (Ren–Willis Proposition 2.6). -/
theorem ballEquiv_glue (q : SphericalCobordismIso source target)
    (x : Skein A E4 stdOrientation source.toSurfaceData) :
    Skein.ballEquiv A target (q.glue A x) = q.eval A (Skein.ballEquiv A source x) :=
  Quotient.inductionOn q fun S => S.ballEquiv_glue A x

/-- Radial identity law on `SphericalCobordismIso` for `eval`. -/
theorem eval_radial (ℓ : FramedLink) : (radial ℓ).eval A = LinearMap.id :=
  SphericalCobordism.eval_radial A ℓ

/-- Radial identity law on `SphericalCobordismIso` for `glue`. -/
theorem glue_radial (ℓ : FramedLink) : (radial ℓ).glue A = LinearMap.id :=
  SphericalCobordism.glue_radial A ℓ

/-- The radial isotopy class acts by the inverse of `Skein.ballEquiv` on labels. -/
theorem labelledClass_radial (ℓ : FramedLink) :
    (radial ℓ).labelledClass A = (Skein.ballEquiv A ℓ).symm.toLinearMap :=
  SphericalCobordism.labelledClass_radial A ℓ

/-- Descended evaluation respects canonical cobordism composition. -/
theorem eval_comp_toIso {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    (S₁.comp S₂).toIso.eval A = (S₂.toIso.eval A).comp (S₁.toIso.eval A) :=
  SphericalCobordism.eval_comp A S₁ S₂

/-- Descended gluing respects canonical cobordism composition. -/
theorem glue_comp_toIso {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    (S₁.comp S₂).toIso.glue A = (S₂.toIso.glue A).comp (S₁.toIso.glue A) :=
  SphericalCobordism.glue_comp A S₁ S₂

/-- The radial empty isotopy class fixes the empty-ball vacuum under `eval`. -/
theorem eval_radial_emptyBall :
    (radial FramedLink.empty).eval A (A.ev (Filling.emptyBall A.H)) =
      A.ev (Filling.emptyBall A.H) :=
  SphericalCobordism.eval_radial_emptyBall A

/-- The radial empty isotopy class fixes the empty-ball skein class under `glue`. -/
theorem glue_radial_emptyBall :
    (radial FramedLink.empty).glue A (Skein.mk (Filling.emptyBall A.H)) =
      Skein.mk (Filling.emptyBall A.H) :=
  SphericalCobordism.glue_radial_emptyBall A

end SphericalCobordismIso

/-! ### Section 5: Quotient descent for `SphericalMovieGeometry` and `SignedSphericalMovies` -/

namespace SphericalMovieGeometry

open Gl2.Tangle

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R} {Label : Type} {T : LocalTemplates P k Label} {B : DiagramBoundary Empty}
  {realizesLink : SphericalLinkRealization P k B}
  (G : SphericalMovieGeometry T B realizesLink) {ℓ ℓ' : FramedLink}

/-- The exterior quantum degree descends to the relative isotopy quotient
`SphericalCobordismIso` (F l.582–605, 1272–1283). -/
def quantumDegreeIso : SphericalCobordismIso ℓ ℓ' → ℤ :=
  Quotient.lift (fun S : SphericalCobordism ℓ ℓ' => G.quantumDegree S)
    (fun _ _ h => G.quantumDegree_isotopic h)

@[simp] theorem quantumDegreeIso_toIso (S : SphericalCobordism ℓ ℓ') :
    G.quantumDegreeIso S.toIso = G.quantumDegree S :=
  rfl

end SphericalMovieGeometry

namespace SignedSphericalMovies

open Gl2 Gl2.Tangle

section ReducedDescent

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {Label : Type} {T : LocalTemplates P k Label} {B : DiagramBoundary Empty}
  {realizesLink : SphericalLinkRealization P k B}
  {G : SphericalMovieGeometry T B realizesLink} (M : SignedSphericalMovies G)
  {ℓ ℓ' : FramedLink}

/-- The signed spherical cobordism map descends to the relative isotopy quotient
`SphericalCobordismIso` (F l.582–605, 1272–1302). -/
def mapCobordismIso : SphericalCobordismIso ℓ ℓ' →
    ((G.diagram ℓ).diagram.linkComplex.H →ₗ[k] (G.diagram ℓ').diagram.linkComplex.H) :=
  Quotient.lift (fun S : SphericalCobordism ℓ ℓ' => M.mapCobordism S)
    (fun _ _ h => M.mapCobordism_eq_of_isotopic h)

@[simp] theorem mapCobordismIso_toIso (S : SphericalCobordism ℓ ℓ') :
    M.mapCobordismIso S.toIso = M.mapCobordism S :=
  rfl

/-- The descended signed cobordism map shifts quantum degree by the descended
exterior degree `G.quantumDegreeIso q` (F l.1272–1283). -/
theorem mapCobordismIso_mem (q : SphericalCobordismIso ℓ ℓ') {h r : ℤ}
    {x : (G.diagram ℓ).diagram.linkComplex.H}
    (hx : x ∈ (G.diagram ℓ).diagram.linkComplex.Hdeg h r) :
    M.mapCobordismIso q x ∈
      (G.diagram ℓ').diagram.linkComplex.Hdeg h (G.quantumDegreeIso q + r) :=
  Quotient.inductionOn q fun S => M.evaluate_mem (G.presents ℓ ℓ' S).choose hx

end ReducedDescent

section LeeDescent

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
  {P : Pigments R} {Label : Type} {T : LocalTemplates P k Label} {B : DiagramBoundary Empty}
  {realizesLink : SphericalLinkRealization P k B}
  {G : SphericalMovieGeometry T B realizesLink} (M : SignedSphericalMovies G)
  (φ : R →ₐ[k] S) {ℓ ℓ' : FramedLink}

/-- Relative ambient isotopy preserves the specialized Lee spherical cobordism map
`mapLeeCobordism` (F l.1294–1306). -/
theorem mapLeeCobordism_eq_of_isotopic {F F' : SphericalCobordism ℓ ℓ'} (h : F.Isotopic F') :
    M.mapLeeCobordism φ F = M.mapLeeCobordism φ F' :=
  M.leeEvaluate_eq_of_isotopic φ h (G.presents ℓ ℓ' F).choose_spec
    (G.presents ℓ ℓ' F').choose_spec

/-- The specialized Lee spherical cobordism map descends to the relative isotopy
quotient `SphericalCobordismIso` (F l.1294–1306). -/
def mapLeeCobordismIso : SphericalCobordismIso ℓ ℓ' →
    ((leeVacuumHom φ (G.diagram ℓ).diagram).H →ₗ[k]
      (leeVacuumHom φ (G.diagram ℓ').diagram).H) :=
  Quotient.lift (fun F : SphericalCobordism ℓ ℓ' => M.mapLeeCobordism φ F)
    (fun _ _ h => M.mapLeeCobordism_eq_of_isotopic φ h)

@[simp] theorem mapLeeCobordismIso_toIso (F : SphericalCobordism ℓ ℓ') :
    M.mapLeeCobordismIso φ F.toIso = M.mapLeeCobordism φ F :=
  rfl

/-- The descended specialized Lee map preserves homological degree of vacuum labels
(F l.203–210, 1294–1306). -/
theorem mapLeeCobordismIso_mem (q : SphericalCobordismIso ℓ ℓ') {h : ℤ}
    {x : (leeVacuumHom φ (G.diagram ℓ).diagram).H}
    (hx : x ∈ (leeVacuumHom φ (G.diagram ℓ).diagram).Hdeg h 0) :
    M.mapLeeCobordismIso φ q x ∈ (leeVacuumHom φ (G.diagram ℓ').diagram).Hdeg h 0 :=
  Quotient.inductionOn q fun F => M.leeEvaluate_mem φ (G.presents ℓ ℓ' F).choose hx

/-- Any family of `ℚ`-linear equivalences intertwining `M.mapLeeCobordism φ` with
geometric Lee spherical cobordism evaluation `S.eval leeLasagnaAlgebra` transfers
the radial cylinder identity law directly to `M.mapLeeCobordismIso φ`
(F l.1294–1306; Ren–Willis Proposition 2.8). -/
theorem mapLeeCobordismIso_radial_of_intertwine
    {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    [Invertible (2 : R)] [Invertible (2 : S)] {P : Pigments R} {Label : Type}
    {T : LocalTemplates P ℚ Label} {B : DiagramBoundary Empty}
    {realizesLink : SphericalLinkRealization P ℚ B}
    {G : SphericalMovieGeometry T B realizesLink} (M : SignedSphericalMovies G)
    (φ : R →ₐ[ℚ] S)
    (e : ∀ ℓ : FramedLink,
      (leeVacuumHom φ (G.diagram ℓ).diagram).H ≃ₗ[ℚ] leeLasagnaAlgebra.H ℓ)
    (hintertwine : ∀ {ℓ ℓ' : FramedLink} (C : SphericalCobordism ℓ ℓ'),
      (e ℓ').toLinearMap.comp (M.mapLeeCobordism φ C) =
        (C.eval leeLasagnaAlgebra).comp (e ℓ).toLinearMap)
    (ℓ : FramedLink) :
    M.mapLeeCobordismIso φ (SphericalCobordismIso.radial ℓ) = LinearMap.id := by
  refine LinearMap.ext fun x => (e ℓ).injective ?_
  have h := LinearMap.congr_fun (hintertwine (SphericalCobordism.radial ℓ)) x
  simpa only [mapLeeCobordismIso_toIso, SphericalCobordismIso.radial, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, SphericalCobordism.eval_radial_apply, LinearMap.id_apply] using h

/-- Any family of `ℚ`-linear equivalences intertwining `M.mapLeeCobordism φ` with
geometric Lee spherical cobordism evaluation transfers functorial composition
`SphericalCobordism.comp` directly to `M.mapLeeCobordismIso φ`
(F l.1294–1306; Ren–Willis Proposition 2.6 & 2.8). -/
theorem mapLeeCobordismIso_comp_of_intertwine
    {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    [Invertible (2 : R)] [Invertible (2 : S)] {P : Pigments R} {Label : Type}
    {T : LocalTemplates P ℚ Label} {B : DiagramBoundary Empty}
    {realizesLink : SphericalLinkRealization P ℚ B}
    {G : SphericalMovieGeometry T B realizesLink} (M : SignedSphericalMovies G)
    (φ : R →ₐ[ℚ] S)
    (e : ∀ ℓ : FramedLink,
      (leeVacuumHom φ (G.diagram ℓ).diagram).H ≃ₗ[ℚ] leeLasagnaAlgebra.H ℓ)
    (hintertwine : ∀ {ℓ ℓ' : FramedLink} (C : SphericalCobordism ℓ ℓ'),
      (e ℓ').toLinearMap.comp (M.mapLeeCobordism φ C) =
        (C.eval leeLasagnaAlgebra).comp (e ℓ).toLinearMap)
    {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    M.mapLeeCobordismIso φ (S₁.comp S₂).toIso =
      (M.mapLeeCobordismIso φ S₂.toIso).comp (M.mapLeeCobordismIso φ S₁.toIso) := by
  refine LinearMap.ext fun x => (e ℓ₂).injective ?_
  have h12 := LinearMap.congr_fun (hintertwine (S₁.comp S₂)) x
  have h1 := LinearMap.congr_fun (hintertwine S₁) x
  have h2 := LinearMap.congr_fun (hintertwine S₂) (M.mapLeeCobordism φ S₁ x)
  simp only [mapLeeCobordismIso_toIso, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap] at h12 h1 h2 ⊢
  rw [h12, h2, h1, SphericalCobordism.eval_comp, LinearMap.comp_apply]

end LeeDescent

end SignedSphericalMovies

end ExoticS4.Movie

/-! ### Section 6: Unified Lee lasagna, ball-chart pullback, and closed-manifold bridge -/

namespace ExoticS4

open Movie Movie.LeeFilling Metric Set Filter
open scoped BigOperators ContDiff Manifold Topology

section LeeSphericalBridge

/-- Spherical cobordism evaluation for `leeLasagnaAlgebra` is literally geometric
Lee evaluation `LeeFilling.evaluate` on the labelled shell (F l.1294–1306). -/
theorem leeLasagna_eval_apply {source target : FramedLink}
    (S : SphericalCobordism source target) (v : LeeFilling.Label source) :
    S.eval leeLasagnaAlgebra v = LeeFilling.evaluate (S.labelled v) :=
  S.eval_apply leeLasagnaAlgebra v

/-- Radial cylinder identity law for `leeLasagnaAlgebra` under `eval`
(MWW Definition 5.1; Ren–Willis Proposition 2.8(5)). -/
theorem leeLasagna_eval_radial (ℓ : FramedLink) :
    (SphericalCobordism.radial ℓ).eval leeLasagnaAlgebra = LinearMap.id :=
  SphericalCobordism.eval_radial leeLasagnaAlgebra ℓ

/-- Radial cylinder identity law for `leeLasagnaAlgebra` under `glue`
(Ren–Willis Proposition 2.6 & 2.8(5)). -/
theorem leeLasagna_glue_radial (ℓ : FramedLink) :
    (SphericalCobordism.radial ℓ).glue leeLasagnaAlgebra = LinearMap.id :=
  SphericalCobordism.glue_radial leeLasagnaAlgebra ℓ

/-- Functorial composition law for `leeLasagnaAlgebra` under `eval`
(Ren–Willis Proposition 2.6 & 2.8). -/
theorem leeLasagna_eval_comp {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    (S₁.comp S₂).eval leeLasagnaAlgebra =
      (S₂.eval leeLasagnaAlgebra).comp (S₁.eval leeLasagnaAlgebra) :=
  SphericalCobordism.eval_comp leeLasagnaAlgebra S₁ S₂

/-- Functorial composition law for `leeLasagnaAlgebra` under `glue`
(Ren–Willis Proposition 2.6 & 2.8). -/
theorem leeLasagna_glue_comp {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    (S₁.comp S₂).glue leeLasagnaAlgebra =
      (S₂.glue leeLasagnaAlgebra).comp (S₁.glue leeLasagnaAlgebra) :=
  SphericalCobordism.glue_comp leeLasagnaAlgebra S₁ S₂

/-- The Lee four-ball evaluation equivalence `leeLasagnaBallEquiv` intertwines
shell gluing with spherical cobordism evaluation (Ren–Willis Proposition 2.6). -/
theorem leeLasagnaBallEquiv_glue {source target : FramedLink}
    (S : SphericalCobordism source target)
    (x : Skein leeLasagnaAlgebra E4 stdOrientation source.toSurfaceData) :
    leeLasagnaBallEquiv target (S.glue leeLasagnaAlgebra x) =
      S.eval leeLasagnaAlgebra (leeLasagnaBallEquiv source x) :=
  S.ballEquiv_glue leeLasagnaAlgebra x

/-- Quotient-descended intertwining between `leeLasagnaBallEquiv` and
`SphericalCobordismIso.glue` / `SphericalCobordismIso.eval`. -/
theorem leeLasagnaBallEquiv_glue_iso {source target : FramedLink}
    (q : SphericalCobordismIso source target)
    (x : Skein leeLasagnaAlgebra E4 stdOrientation source.toSurfaceData) :
    leeLasagnaBallEquiv target (q.glue leeLasagnaAlgebra x) =
      q.eval leeLasagnaAlgebra (leeLasagnaBallEquiv source x) :=
  q.ballEquiv_glue leeLasagnaAlgebra x

/-- Under `leeLasagnaBallEmptyEquiv`, gluing the empty radial cobordism onto the
empty-ball vacuum evaluates to `1` (Ren–Willis Proposition 2.8(1)). -/
theorem leeLasagnaBallEmptyEquiv_glue_radial :
    leeLasagnaBallEmptyEquiv
        ((SphericalCobordism.radial FramedLink.empty).glue leeLasagnaAlgebra
          (Skein.mk (Filling.emptyBall leeLasagnaAlgebra.H))) = 1 := by
  rw [SphericalCobordism.glue_radial_emptyBall, leeLasagnaBallEmptyEquiv_emptyBall]

/-- The Lee evaluation of the empty radial cobordism on the empty-ball vacuum is
nonzero (Ren–Willis Proposition 2.8(1)). -/
theorem leeLasagna_eval_radial_emptyBall_ne_zero :
    (SphericalCobordism.radial FramedLink.empty).eval leeLasagnaAlgebra
      (leeLasagnaAlgebra.ev (Filling.emptyBall leeLasagnaAlgebra.H)) ≠ 0 := by
  rw [SphericalCobordism.eval_radial_apply]
  exact LeeFilling.evaluate_emptyBall_ne_zero

/-- Puncturing a nullary Lee ball filling recovers `LeeFilling.evaluate F` via the
punctured spherical cobordism applied to the Lee empty-ball vacuum
(MWW l.1050–1052, 1070–1076). -/
theorem leeLasagna_eval_puncture_emptyBall {ℓ : FramedLink}
    (F : BallFilling LeeFilling.Label ℓ) (hn : F.n = 0) (hF : F.IsInUnitBall)
    {r : ℝ} (hr : 1 / 2 < r) (hr' : r < 1)
    (h : Disjoint F.surface.carrier (closedBall 0 r)) :
    (SphericalCobordism.puncture F hn hF hr hr' h).eval leeLasagnaAlgebra
      (LeeFilling.evaluate (Filling.emptyBall LeeFilling.Label)) =
        LeeFilling.evaluate F :=
  SphericalCobordism.eval_puncture_emptyBall leeLasagnaAlgebra F hn hF hr hr' h

/-- Evaluating a nullary spherical cobordism on the Lee empty-ball vacuum agrees
with `LeeFilling.evaluate` on its capped-off nullary filling `capEmpty`
(MWW l.1070–1076). -/
theorem leeLasagna_eval_capEmpty {dst : FramedLink}
    (S : SphericalCobordism FramedLink.empty dst) :
    S.eval leeLasagnaAlgebra (LeeFilling.evaluate (Filling.emptyBall LeeFilling.Label)) =
      LeeFilling.evaluate
        ({ S.capEmpty with label := fun i => i.elim0 } : BallFilling LeeFilling.Label dst) :=
  S.eval_capEmpty leeLasagnaAlgebra

/-- **Closed-to-ball Lee skein compatibility:** for any Lee filling `F` of a
compact oriented smooth four-manifold `(W, o)` supported inside an oriented ball
chart `β`, the closed-manifold Lee skein evaluation `leeSkeinEval W o c (Skein.mk F)`
equals the four-ball empty-link equivalence `leeLasagnaBallEmptyEquiv` applied to
the pullback filling `F.pullback` (X l.62–64; Ren–Willis Proposition 2.8). -/
theorem leeSkeinEval_eq_ballEmptyEquiv_pullback
    {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F : Filling leeLasagnaAlgebra.H W o c)
    {β : E4 → W} (hβ : IsBallChart o β) {ρ : ℝ} (hρ : ρ < 1)
    (hsurf : F.surface.carrier ⊆ β '' ball (0 : E4) ρ) (γ : Fin F.n → E4 → E4)
    (hγ : ∀ i, IsBallChart stdOrientation (γ i))
    (hγρ : ∀ i, γ i '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) ρ)
    (hγβ : ∀ i, ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), F.chart i y = β (γ i y)) :
    leeSkeinEval W o c (Skein.mk F) =
      leeLasagnaBallEmptyEquiv (Skein.mk (F.pullback hβ hρ hsurf γ hγ hγρ hγβ)) := by
  rw [leeSkeinEval_mk]
  simp only [leeLasagnaBallEmptyEquiv, LinearEquiv.trans_apply, leeLasagnaBallEquiv_mk]
  exact evaluateClosed_eq_evaluate_pullback F hβ hρ hsurf γ hγ hγρ hγβ

/-- **Spherical cobordism realization of closed-manifold Lee evaluation in a ball
chart:** every zero-input Lee filling `F` inside an oriented ball chart on a
compact oriented smooth four-manifold `(W, o)` admits an empty-to-empty collared
spherical cobordism `S` whose action on the empty-ball Lee vacuum computes
`evaluateClosed F` (MWW l.1070–1076; Ren–Willis Proposition 2.8; X l.62–64). -/
theorem exists_sphericalCobordism_eval_eq_evaluateClosed_of_ballChart
    {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F : Filling leeLasagnaAlgebra.H W o c) (hn : F.n = 0)
    {β : E4 → W} (hβ : IsBallChart o β) {ρ : ℝ} (hρ : ρ < 1)
    (hsurf : F.surface.carrier ⊆ β '' ball (0 : E4) ρ) (γ : Fin F.n → E4 → E4)
    (hγ : ∀ i, IsBallChart stdOrientation (γ i))
    (hγρ : ∀ i, γ i '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) ρ)
    (hγβ : ∀ i, ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), F.chart i y = β (γ i y)) :
    ∃ S : SphericalCobordism FramedLink.empty FramedLink.empty,
      leeLasagnaBallEmptyEquiv
          (S.glue leeLasagnaAlgebra (Skein.mk (Filling.emptyBall leeLasagnaAlgebra.H))) =
        evaluateClosed F := by
  let B := F.pullback hβ hρ hsurf γ hγ hγρ hγβ
  obtain ⟨S, _, hglue⟩ := SphericalCobordism.exists_nullary_shell_eval leeLasagnaAlgebra B hn
    (F.pullback_isInUnitBall hβ hρ hsurf γ hγ hγρ hγβ)
  refine ⟨S, ?_⟩
  rw [hglue]
  exact ((leeSkeinEval_mk W o c F).symm.trans
    (leeSkeinEval_eq_ballEmptyEquiv_pullback F hβ hρ hsurf γ hγ hγρ hγβ)).symm

/-- **Spherical cobordism realization on `S⁴`:** every zero-input Lee filling `F`
of `standardS4` admits an empty-to-empty collared spherical cobordism `S` whose
gluing onto the empty-ball vacuum matches `leeLasagnaSphereEquiv o (cls F)`
(MWW §5; X l.62–64). -/
theorem exists_sphericalCobordism_eval_eq_leeLasagnaSphereEquiv
    (o : standardS4.Orientation)
    (F : Filling LeeFilling.Label standardS4 o (SurfaceData.empty standardS4)) (hn : F.n = 0) :
    ∃ S : SphericalCobordism FramedLink.empty FramedLink.empty,
      leeLasagnaBallEmptyEquiv
          (S.glue leeLasagnaAlgebra (Skein.mk (Filling.emptyBall leeLasagnaAlgebra.H))) =
        leeLasagnaSphereEquiv o (leeLasagnaTheory.cls F) := by
  obtain ⟨p, hp, _⟩ := F.exists_notMem
  have hKc : IsCompact F.surface.carrier := F.isFramedSurface.isClosed.isCompact
  obtain ⟨β, hβ, hKβ⟩ := exists_isBallChart_sphere o hKc (p := p) hp
  have hE : IsEmpty (Fin F.n) := hn ▸ inferInstanceAs (IsEmpty (Fin 0))
  obtain ⟨S, hS⟩ := exists_sphericalCobordism_eval_eq_evaluateClosed_of_ballChart F hn hβ
    (by norm_num : (1 / 2 : ℝ) < 1) hKβ (fun i => hE.elim i) (fun i => hE.elim i)
    (fun i => hE.elim i) (fun i => hE.elim i)
  exact ⟨S, hS.trans (leeLasagnaSphereEquiv_cls o F).symm⟩

end LeeSphericalBridge

section UnifiedAssemblyPackage

/-- **Spherical cobordism and Lee lasagna summary** (Paper F l.582–605, 1272–1306; MWW §4–5;
Ren–Willis §2.2, Proposition 2.6 & 2.8; X l.62–80, 269–280): packages the spherical cobordism
isotopy quotient, radial identity and functorial composition laws, four-ball and `S⁴`
equivalences, and closed-manifold torus-pair evaluation theorems for `leeLasagnaTheory`. -/
structure SphericalLeeLasagnaAssembly where
  /-- The underlying concrete Lee lasagna algebra over `ℚ`. -/
  algebra : LasagnaAlgebra ℚ
  /-- The underlying concrete Lee skein lasagna theory over `ℚ`. -/
  theory : LasagnaTheory ℚ
  /-- Compatibility between the algebra and theory fields. -/
  theoryAlgebraEq : theory.algebra = algebra
  /-- Isotopy equivalence relation on collared spherical cobordisms. -/
  isotopicEquiv : ∀ source target : FramedLink,
    Equivalence (@SphericalCobordism.Isotopic source target)
  /-- Radial cylinder identity law for `eval` on isotopy classes. -/
  evalRadial : ∀ ℓ : FramedLink,
    (SphericalCobordismIso.radial ℓ).eval algebra = LinearMap.id
  /-- Radial cylinder identity law for `glue` on isotopy classes. -/
  glueRadial : ∀ ℓ : FramedLink,
    (SphericalCobordismIso.radial ℓ).glue algebra = LinearMap.id
  /-- Functorial composition law for `eval` on canonical cobordism composition. -/
  evalComp : ∀ {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂),
    (S₁.comp S₂).toIso.eval algebra =
      (S₂.toIso.eval algebra).comp (S₁.toIso.eval algebra)
  /-- Functorial composition law for `glue` on canonical cobordism composition. -/
  glueComp : ∀ {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂),
    (S₁.comp S₂).toIso.glue algebra =
      (S₂.toIso.glue algebra).comp (S₁.toIso.glue algebra)
  /-- Exact one-dimensionality of `S₀(S⁴)` over `ℚ`. -/
  sphereFinrankEqOne : ∀ o : standardS4.Orientation,
    Module.finrank ℚ (theory.S standardS4 o) = 1
  /-- Exact Lee evaluation `4 ^ j` of `j` parallel framed torus pairs on every
  closed oriented smooth four-manifold. -/
  torusPairsEval : ∀ (X : ClosedSmooth4) (o : X.Orientation) (cap : TorusCap X) (j : ℕ),
    leeLasagnaClosedEval X o (leeLasagnaTheory.torusPairs X o cap j) = (4 : ℚ) ^ j
  /-- Pairwise distinctness of the parallel framed torus-pair classes on every
  closed oriented smooth four-manifold. -/
  torusPairsInjective : ∀ (X : ClosedSmooth4) (o : X.Orientation) (cap : TorusCap X),
    Function.Injective (leeLasagnaTheory.torusPairs X o cap)
  /-- Exact scalar multiple identity for parallel framed torus pairs on `S⁴`. -/
  sphereTorusPairsEqSmul : ∀ (o : standardS4.Orientation) (cap : TorusCap standardS4) (j : ℕ),
    leeLasagnaTheory.torusPairs standardS4 o cap j =
      ((4 : ℚ) ^ j) •
        leeLasagnaTheory.cls
          (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty standardS4) (by simp))

/-- Canonical instance of `SphericalLeeLasagnaAssembly` combining `SphericalCobordism`,
`SphericalCobordismIso`, `leeLasagnaAlgebra`, `leeLasagnaTheory`, `S⁴`, and closed-manifold
torus-pair evaluations (Paper F l.582–605, 1272–1306; MWW §4–5; Ren–Willis §2.2 & Proposition 2.8;
X l.62–80, 269–280). -/
def sphericalLeeLasagnaAssembly : SphericalLeeLasagnaAssembly where
  algebra := leeLasagnaAlgebra
  theory := leeLasagnaTheory
  theoryAlgebraEq := rfl
  isotopicEquiv := SphericalCobordism.isotopic_equivalence
  evalRadial := SphericalCobordismIso.eval_radial leeLasagnaAlgebra
  glueRadial := SphericalCobordismIso.glue_radial leeLasagnaAlgebra
  evalComp := SphericalCobordismIso.eval_comp_toIso leeLasagnaAlgebra
  glueComp := SphericalCobordismIso.glue_comp_toIso leeLasagnaAlgebra
  sphereFinrankEqOne := leeLasagna_sphere_finrank_eq_one
  torusPairsEval := leeLasagnaClosedEval_torusPairs
  torusPairsInjective := leeLasagna_torusPairs_injective
  sphereTorusPairsEqSmul := leeLasagna_sphere_torusPairs_eq_smul

end UnifiedAssemblyPackage

end ExoticS4
