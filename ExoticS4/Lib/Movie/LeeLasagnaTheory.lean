/-
Concrete, nontrivial lasagna algebra and skein lasagna theory for unfiltered Lee homology over `ℚ`
(MWW Definition 5.1–5.3; Ren–Willis Proposition 2.8; F l.199–210, 1294–1306).
-/
module

public import ExoticS4.External.DiffTopSurfaceCapping
public import ExoticS4.Lib.Lasagna.Module
public import ExoticS4.Lib.Movie.LeeMultiGraft
public import ExoticS4.Lib.Movie.LeeRadialUnit

/-!
# The Lee skein lasagna algebra and theory

This module constructs the concrete, nontrivial `LasagnaAlgebra ℚ` and `LasagnaTheory ℚ` for
unfiltered Lee homology from the geometric Lee evaluation on collared ball fillings
(`ExoticS4.Movie.LeeFilling.evaluate`):

* **Label modules and grading:** `Label ℓ = (LinkComponent ℓ → Bool) → ℚ`, placed
  in homological degree `0` (`grade ℓ h := if h = 0 then ⊤ else ⊥`), giving a
  valid internal direct-sum grading (`grade_internal`) on which all Koszul signs
  on nonzero homogeneous inputs are `+1` (F l.199–210).
* **Multilinearity:** directly from `evaluate_update_add` and
  `evaluate_update_smul` in `LeeOrientationSum.lean`.
* **Radial evaluation:** `operation_radial`, wired directly from
  `evaluate_of_isRadial` (`LeeRadialUnit.lean`, using `LeeRadial.lean`).
* **Signed isotopy invariance:** `evaluate_signedIsotopy`, discharging
  `LasagnaAlgebra.ev_isotopic` directly from `evaluate_isotopic` (`LeeIsotopy.lean`).
* **Signed ball substitution:** `evaluate_signedSubst`, proving
  `LasagnaAlgebra.ev_subst` from `operation_graft_of_surfaceCapping` (`LeeMultiGraft.lean`) and
  the surface-capping theorem `External.DiffTop.exists_cappedSurface`
  (`DiffTopSurfaceCapping.lean`).
* **Empty-link vacuum:** `span_empty` and `evaluate_emptyBall_ne_zero`, showing
  that `Label FramedLink.empty` is one-dimensional and spanned by the nonzero
  evaluation of `Filling.emptyBall Label` (Ren–Willis Proposition 2.8(1),
  HTML l.406–410).

As direct corollaries we obtain `leeLasagnaAlgebra : LasagnaAlgebra ℚ`,
`leeLasagnaTheory : LasagnaTheory ℚ`, nontriviality of the empty-ball
evaluation, diffeomorphism invariance of Lee skein lasagna modules, and the
rank-at-most-one bound on `S⁴`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open scoped BigOperators Manifold ContDiff Topology

/-- Homological grading of Lee label modules, concentrated in degree `0`
(F l.203–207; Ren–Willis HTML l.403–421). -/
def grade (L : FramedLink) (h : ℤ) : Submodule ℚ (Label L) :=
  if h = 0 then ⊤ else ⊥

/-- The degree-zero homological grading of `Label L` is an internal direct sum
(F l.203–207). -/
theorem grade_internal (L : FramedLink) : DirectSum.IsInternal (grade L) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro h
    by_cases hh : h = 0
    · subst hh
      have hsup : (⨆ j, ⨆ (_ : j ≠ (0 : ℤ)), grade L j) = ⊥ :=
        iSup₂_eq_bot.mpr fun j hj => by simp [grade, hj]
      rw [hsup]
      exact disjoint_bot_right
    · rw [grade, ite_eq_right hh]
      exact disjoint_bot_left
  · apply top_unique
    have h0 : (⊤ : Submodule ℚ (Label L)) = grade L 0 := by simp [grade]
    rw [h0]
    exact le_iSup (grade L) 0

/-- Every Koszul sign computed from even homological degrees is `1` (F l.203–210). -/
theorem signOfPositions_eq_one_of_even {B : Type*} [Fintype B] {h : B → ℤ}
    (heven : ∀ x, h x % 2 = 0) (a b : B → ℕ) :
    Lasagna.SignedInputs.signOfPositions h a b = 1 := by
  unfold Lasagna.SignedInputs.signOfPositions
  refine Finset.prod_eq_one fun p _ => ?_
  refine p.ind fun x y => ?_
  simp only [Lasagna.SignedInputs.pairSignOfPositions, Sym2.lift_mk]
  rw [ite_eq_right]
  intro hcond
  have hx := heven x
  omega

/-- Vanishing of a single input label annihilates the multilinear Lee operation
(Ren–Willis equations (11)–(12)). -/
theorem evaluate_eq_zero_of_label_eq_zero {L : FramedLink} (G : BallFilling Label L)
    {i : Fin G.n} (hi : G.label i = 0) : evaluate G = 0 :=
  (operation G).map_coord_zero i hi

/-- The Lee operation respects the degree-zero homological grading (F l.203–207). -/
theorem evaluate_mem_grade {L : FramedLink} (G : BallFilling Label L) (degree : Fin G.n → ℤ)
    (hd : ∀ i, G.label i ∈ grade (G.link i) (degree i)) :
    evaluate G ∈ grade L (∑ i, degree i) := by
  by_cases hall : ∀ i, degree i = 0
  · have hsum : ∑ i, degree i = 0 := Finset.sum_eq_zero fun i _ => hall i
    rw [hsum, grade, ite_eq_left rfl]
    trivial
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hzero : G.label i = 0 := by
      have hmem := hd i
      rw [grade, ite_eq_right hi, Submodule.mem_bot] at hmem
      exact hmem
    rw [evaluate_eq_zero_of_label_eq_zero G hzero]
    exact Submodule.zero_mem _

/-- Radial evaluation identity for Lee homology: any radial ball filling with
label `v` evaluates to `v` (MWW Definition 5.1, fifth item; Ren–Willis
Proposition 2.8(5), HTML l.428–438). -/
theorem operation_radial {L : FramedLink} (G : BallFilling Label L) (v : Label L)
    (h : G.IsRadial v) : operation G G.label = v :=
  evaluate_of_isRadial G v h

/-- Signed isotopy invariance of Lee evaluation (MWW Definition 5.1, third item;
F l.203–207, 1302–1306). -/
theorem evaluate_signedIsotopy {L : FramedLink} (G G' : BallFilling Label L) {ε : ℤˣ}
    (h : G.SignedIsotopy grade G' ε) :
    evaluate G = ((ε : ℤ) : ℚ) • evaluate G' := by
  cases h with
  | ordered hiso _ =>
    simpa using evaluate_isotopic hiso
  | homogeneous hiso degree hd =>
    have heq : evaluate G = evaluate G' := evaluate_isotopic hiso
    by_cases hall : ∀ j, degree j = 0
    · rw [signOfPositions_eq_one_of_even (fun j => by simp [hall j])]
      simpa using heq
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hzero : G.label j = 0 := by
        have hmem := hd j
        rw [grade, ite_eq_right hj, Submodule.mem_bot] at hmem
        exact hmem
      have hG0 : evaluate G = 0 := evaluate_eq_zero_of_label_eq_zero G hzero
      have hG'0 : evaluate G' = 0 := heq.symm.trans hG0
      rw [hG0, hG'0, smul_zero]

/-- Ball substitution for Lee evaluation along any index bijection `e`, given
`hG₀ : G₀.IsInUnitBall`, `h : G.IsSubstAlong i G₀ G' e`, and `hv : evaluate G₀ = G.label i`
(proving sheet-exponent parity via `External.DiffTop.exists_cappedSurface`;
MWW Definition 5.1, sixth item; Ren–Willis Proposition 2.8(5);
F l.590–598, 1294–1306, 1351–1354). -/
theorem evaluate_substAlong {L : FramedLink} (G : BallFilling Label L) (i : Fin G.n)
    (G₀ : BallFilling Label (G.link i)) (G' : BallFilling Label L)
    {e : Fin G'.n ≃ {j : Fin G.n // j ≠ i} ⊕ Fin G₀.n}
    (hG₀ : G₀.IsInUnitBall) (h : G.IsSubstAlong i G₀ G' e) (hv : evaluate G₀ = G.label i) :
    evaluate G = evaluate G' := by
  have hgraft :
      operation G' G'.label = operation G (Function.update G.label i (operation G₀ G₀.label)) :=
    operation_graft_of_surfaceCapping h hG₀
      (fun N _ _ _ _ _ _ _ o => External.DiffTop.exists_cappedSurface N o)
  change operation G G.label = operation G' G'.label
  rw [hgraft]
  change operation G G.label = operation G (Function.update G.label i (evaluate G₀))
  rw [hv, Function.update_eq_self]

/-- Signed ball substitution for Lee evaluation (MWW Definition 5.1, sixth item;
F l.207–210, 1294–1306, 1351–1354; Ren–Willis Proposition 2.8(5)). -/
theorem evaluate_signedSubst {L : FramedLink} (G : BallFilling Label L) (i : Fin G.n)
    (G₀ : BallFilling Label (G.link i)) (G' : BallFilling Label L) {ε : ℤˣ}
    (hG₀ : G₀.IsInUnitBall) (h : G.SignedSubst grade i G₀ G' ε) (hv : evaluate G₀ = G.label i) :
    evaluate G = ((ε : ℤ) : ℚ) • evaluate G' := by
  cases h with
  | ordered hord =>
    obtain ⟨e, _, hs⟩ := hord
    simpa using evaluate_substAlong G i G₀ G' hG₀ hs hv
  | homogeneous hs outer inner ho hi =>
    have heq : evaluate G = evaluate G' := evaluate_substAlong G i G₀ G' hG₀ hs hv
    by_cases hall : (∀ j, outer j = 0) ∧ (∀ k, inner k = 0)
    · rw [signOfPositions_eq_one_of_even (fun x => by
        cases x with
        | inl j => simp [hall.1 j.val]
        | inr k => simp [hall.2 k])]
      simpa using heq
    · have hG0 : evaluate G = 0 := by
        rw [not_and_or] at hall
        rcases hall with houter | hinner
        · push Not at houter
          obtain ⟨j, hj⟩ := houter
          have hmem := ho j
          rw [grade, ite_eq_right hj, Submodule.mem_bot] at hmem
          exact evaluate_eq_zero_of_label_eq_zero G hmem
        · push Not at hinner
          obtain ⟨k, hk⟩ := hinner
          have hmem := hi k
          rw [grade, ite_eq_right hk, Submodule.mem_bot] at hmem
          have hG₀0 : evaluate G₀ = 0 := evaluate_eq_zero_of_label_eq_zero G₀ hmem
          exact evaluate_eq_zero_of_label_eq_zero G (hv.symm.trans hG₀0)
      have hG'0 : evaluate G' = 0 := heq.symm.trans hG0
      rw [hG0, hG'0, smul_zero]

/-- The empty-ball Lee evaluation is nonzero (Ren–Willis Proposition 2.8(1),
HTML l.406–410). -/
theorem evaluate_emptyBall_ne_zero : evaluate (Filling.emptyBall Label) ≠ 0 := by
  rw [evaluate_emptyBall]
  intro h
  have h1 : (1 : ℚ) = 0 := congrFun h (fun _ => false)
  exact one_ne_zero h1

/-- The Lee homology of the empty link is spanned by the evaluation of the empty
ball filling (Ren–Willis Proposition 2.8(1), HTML l.406–410). -/
theorem span_empty (v : Label FramedLink.empty) :
    ∃ a : ℚ, v = a • evaluate (Filling.emptyBall Label) := by
  have hempty : IsEmpty (LinkComponent FramedLink.empty) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr ⟨fun z => z.property.1⟩
  refine ⟨v (fun _ => false), ?_⟩
  rw [evaluate_emptyBall]
  funext o
  have ho : o = fun _ => false := funext fun c => hempty.elim c
  rw [ho]
  simp

end ExoticS4.Movie.LeeFilling

namespace ExoticS4

open Movie.LeeFilling

/-- **The Lee lasagna algebra over `ℚ`** (MWW Definition 5.1; Ren–Willis
Proposition 2.8, equations (11)–(12); F l.199–210, 1294–1306): a concrete, nontrivial algebra for
the lasagna operad whose label spaces are the Lee orientation-coordinate spaces
`Label ℓ = (LinkComponent ℓ → Bool) → ℚ` in homological degree `0`. -/
def leeLasagnaAlgebra : LasagnaAlgebra ℚ where
  H := Label
  addCommGroup _ := inferInstance
  module _ := inferInstance
  grade := grade
  grade_internal := grade_internal
  ev := evaluate
  ev_update_add := evaluate_update_add
  ev_update_smul := evaluate_update_smul
  ev_isotopic := evaluate_signedIsotopy
  ev_radial := operation_radial
  ev_subst := evaluate_signedSubst
  ev_mem_grade := evaluate_mem_grade

/-- **The Lee skein lasagna theory over `ℚ`** (MWW Definition 5.1–5.3;
Ren–Willis Proposition 2.8; X l.202–210): the concrete, nontrivial `LasagnaTheory ℚ` built from
`leeLasagnaAlgebra`. -/
def leeLasagnaTheory : LasagnaTheory ℚ where
  algebra := leeLasagnaAlgebra
  span_empty := span_empty
  empty_ne_zero := evaluate_emptyBall_ne_zero

/-- Nontriviality of the Lee lasagna algebra: the empty ball filling evaluates
to a nonzero class in `leeLasagnaAlgebra.H FramedLink.empty`
(Ren–Willis Proposition 2.8(1), HTML l.406–410). -/
theorem leeLasagnaAlgebra_empty_ne_zero :
    leeLasagnaAlgebra.ev (Filling.emptyBall leeLasagnaAlgebra.H) ≠ 0 :=
  evaluate_emptyBall_ne_zero

/-- The Lee homology of the empty link is one-dimensional over `ℚ`. -/
theorem leeLasagnaTheory_finrank_empty :
    Module.finrank ℚ (leeLasagnaAlgebra.H FramedLink.empty) = 1 :=
  leeLasagnaTheory.finrank_empty

/-- Diffeomorphism invariance of Lee skein lasagna modules of closed smooth
four-manifolds (MWW Definition 5.3; X l.62–64). -/
theorem leeLasagna_diffeo_invariance (X Y : ClosedSmooth4) (o : X.Orientation)
    (φ : X.Diffeo Y) :
    ∃ o' : Y.Orientation, Nonempty (leeLasagnaTheory.S X o ≃ₗ[ℚ] leeLasagnaTheory.S Y o') :=
  leeLasagnaTheory.invariance X Y o φ

/-- The Lee skein lasagna module of `S⁴` has rank at most one over `ℚ`
(X l.62–64). -/
theorem leeLasagna_sphere_rank (o : standardS4.Orientation) :
    Module.rank ℚ (leeLasagnaTheory.S standardS4 o) ≤ 1 :=
  leeLasagnaTheory.sphere_rank o

/-- The Lee skein lasagna module of `S⁴` has `finrank` at most one over `ℚ`
(X l.62–64). -/
theorem leeLasagna_sphere_finrank (o : standardS4.Orientation) :
    Module.finrank ℚ (leeLasagnaTheory.S standardS4 o) ≤ 1 := by
  have hrank : Module.rank ℚ (leeLasagnaTheory.S standardS4 o) ≤ (1 : Cardinal) :=
    leeLasagnaTheory.sphere_rank o
  have h1 : (1 : Cardinal) < Cardinal.aleph0 := Cardinal.one_lt_aleph0
  simpa [Module.finrank] using Cardinal.toNat_le_toNat hrank h1

end ExoticS4
