module

public import ExoticS4.Lib.Homological.TensorEndHomotopy
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Polynomial.Module.AEval
import all ExoticS4.Lib.Homological.DirectedComplex

/-!
# The endomorphism telescope computes ordinary fractions

Section F:5.3 (F l.3155–3179) inverts an end action `f` by the telescope
`A → A → ⋯` along `f`, and reads its cohomology as ordinary fractions
`ξ / fⁿ` of classes of `A`. This file proves that reading over every
commutative ring.

* **Stages.** Every class of a filtered chain colimit is inserted from a
  finite stage, and an inserted class vanishes exactly when it dies under a
  transition (`DirectedComplex.exists_intoColimit_mapH`,
  `DirectedComplex.intoColimit_mapH_eq_zero_iff`).
* **The inverted end action.** `f` induces a chain endomorphism
  `telescopeEnd f` of the telescope. It sends the numerator `x` at stage
  `i + 1` to the numerator `x` at stage `i`, so on cohomology it is
  bijective, and the class `x / fⁿ` is the numerator `x` at stage `n`
  (`telescopeEnd_mapH_bijective`, `telescopeEnd_mapH_pow_intoColimit`).
* **Fractions.** Make `H(A)` a `k[X]`-module with `X` acting by `f`, and the
  telescope cohomology one with `X` acting by `telescopeEnd f`. Insertion at
  stage zero is `k[X]`-linear and is the localization at the powers of `X`
  (`isLocalizedModule_telescope`). In particular a class becomes zero exactly
  when some power of `f` kills it, and every class is `ξ / fⁿ`
  (`telescope_exists_fraction`, `telescopeIncl_mapH_eq_zero_iff f 0`).

The geometric Hom telescopes of F.24 and the cap Kan comparison remain inputs.
-/

public section

namespace ExoticS4.GComplex

open Module Module.DirectLimit Polynomial

variable {k : Type} [CommRing k]

/-! ### Stages of a filtered chain colimit -/

namespace DirectedComplex

variable {ι : Type} [Preorder ι] (P : DirectedComplex k ι)

/-- On the stage cohomologies the transitions form a directed system. -/
theorem directedSystem_mapH :
    DirectedSystem (fun i => (P.stage i).H) (fun i j h => (P.transition i j h).mapH) where
  map_self {i} ξ := by
    refine (Hom.mapH_congr (ψ := Hom.id _) (fun x => ?_) ξ).trans (Hom.mapH_id _ ξ)
    exact P.directedSystem.map_self x
  map_map {t s r} hrs hst ξ := by
    rw [← Hom.mapH_comp]
    exact Hom.mapH_congr (fun x => P.directedSystem.map_map hrs hst x) ξ

variable [DecidableEq ι] [Nonempty ι] [IsDirectedOrder ι]

/-- The cohomology comparison is insertion of a stage class. -/
theorem cohomologyMap_of (i : ι) (ξ : (P.stage i).H) :
    P.cohomologyMap (of k ι _ (fun i j h => (P.transition i j h).mapH) i ξ) =
      (P.intoColimit i).mapH ξ := by
  unfold cohomologyMap
  simp

/-- Every class of the colimit is inserted from a finite stage
(F l.3160–3166). -/
theorem exists_intoColimit_mapH (η : P.colimit.H) :
    ∃ (i : ι) (ξ : (P.stage i).H), (P.intoColimit i).mapH ξ = η := by
  obtain ⟨w, rfl⟩ := P.cohomologyMap_bijective.2 η
  obtain ⟨i, ξ, rfl⟩ := Module.DirectLimit.exists_of w
  exact ⟨i, ξ, (P.cohomologyMap_of i ξ).symm⟩

/-- An inserted class vanishes exactly when it dies at a later stage
(F l.3175–3179). -/
theorem intoColimit_mapH_eq_zero_iff (i : ι) (ξ : (P.stage i).H) :
    (P.intoColimit i).mapH ξ = 0 ↔
      ∃ (j : ι) (h : i ≤ j), (P.transition i j h).mapH ξ = 0 := by
  have := P.directedSystem_mapH
  rw [← P.cohomologyMap_of, ← map_zero P.cohomologyMap,
    P.cohomologyMap_bijective.1.eq_iff]
  constructor
  · intro h0
    obtain ⟨j, hij, hj⟩ := Module.DirectLimit.of.zero_exact h0
    exact ⟨j, hij, hj⟩
  · rintro ⟨j, hij, hj⟩
    rw [← Module.DirectLimit.of_f (hij := hij), hj, map_zero]

end DirectedComplex

/-! ### The inverted end action on the telescope -/

variable {A : GComplex k} (f : Hom A A)

/-- Insertion of the numerators at stage `i` of the telescope of `f`. -/
@[expose] noncomputable def telescopeIncl (i : ℕ) : Hom A (endTelescope f).colimit :=
  (endTelescope f).intoColimit i

theorem telescopeIncl_eq (i : ℕ) : telescopeIncl f i = (endTelescope f).intoColimit i :=
  rfl

/-- Numerators at a later stage represent the same point of the telescope. -/
theorem telescopeIncl_iter (i n : ℕ) (x : A.V) :
    (telescopeIncl f (i + n)).f ((f.iter n).f x) = (telescopeIncl f i).f x := by
  have h := (endTelescope f).intoColimit_transition (Nat.le_add_right i n) x
  rw [endTelescope_transition, Nat.add_sub_cancel_left] at h
  exact h

/-- Every telescope class is inserted from a finite stage. -/
theorem exists_telescopeIncl_mapH (η : (endTelescope f).colimit.H) :
    ∃ (i : ℕ) (ξ : A.H), (telescopeIncl f i).mapH ξ = η :=
  (endTelescope f).exists_intoColimit_mapH η

/-- An inserted class vanishes exactly when a power of `f` kills it. -/
theorem telescopeIncl_mapH_eq_zero_iff (i : ℕ) (ξ : A.H) :
    (telescopeIncl f i).mapH ξ = 0 ↔ ∃ n : ℕ, (f.mapH ^ n) ξ = 0 := by
  have key := (endTelescope f).intoColimit_mapH_eq_zero_iff i ξ
  refine key.trans ⟨?_, ?_⟩
  · rintro ⟨j, hij, hj⟩
    refine ⟨j - i, ?_⟩
    have e : ((endTelescope f).transition i j hij).mapH ξ = (f.mapH ^ (j - i)) ξ :=
      LinearMap.congr_fun (Hom.iter_mapH f (j - i)) ξ
    exact e ▸ hj
  · rintro ⟨n, hn⟩
    refine ⟨i + n, Nat.le_add_right i n, ?_⟩
    have e : ((endTelescope f).transition i (i + n) (Nat.le_add_right i n)).mapH ξ =
        (f.mapH ^ (i + n - i)) ξ :=
      LinearMap.congr_fun (Hom.iter_mapH f (i + n - i)) ξ
    rw [e, Nat.add_sub_cancel_left]
    exact hn

private theorem iter_comm (n : ℕ) (x : A.V) :
    (f.iter n).f (f.f x) = f.f ((f.iter n).f x) := by
  rw [Hom.iter_apply, Hom.iter_apply]
  exact LinearMap.congr_fun (pow_mul_comm' f.f n) x

/-- The linear endomorphism of the telescope applying `f` at every stage. -/
private noncomputable def telescopeEndLin :
    (endTelescope f).colimit.V →ₗ[k] (endTelescope f).colimit.V :=
  lift k ℕ (fun i => ((endTelescope f).stage i).V)
    (fun i j h => ((endTelescope f).transition i j h).f)
    (fun i => (telescopeIncl f i).f ∘ₗ f.f) fun i j h (x : A.V) => by
      change (telescopeIncl f j).f (f.f ((f.iter (j - i)).f x)) = (telescopeIncl f i).f (f.f x)
      rw [← iter_comm]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      exact telescopeIncl_iter f i n (f.f x)

private theorem telescopeEndLin_incl (i : ℕ) (x : A.V) :
    telescopeEndLin f ((telescopeIncl f i).f x) = (telescopeIncl f i).f (f.f x) :=
  lift_of (G := fun i => ((endTelescope f).stage i).V)
    (f := fun i j h => ((endTelescope f).transition i j h).f) _ _ x

private theorem exists_telescopeIncl_f (z : (endTelescope f).colimit.V) :
    ∃ (i : ℕ) (x : A.V), (telescopeIncl f i).f x = z := by
  obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of
    (show Module.DirectLimit (fun i => ((endTelescope f).stage i).V)
      (fun i j h => ((endTelescope f).transition i j h).f) from z)
  exact ⟨i, x, rfl⟩

/-- The chain endomorphism of the telescope induced by `f` stagewise. -/
noncomputable def telescopeEnd : Hom (endTelescope f).colimit (endTelescope f).colimit where
  f := telescopeEndLin f
  comm := LinearMap.ext fun z => by
    obtain ⟨i, x, rfl⟩ := exists_telescopeIncl_f f z
    simp only [LinearMap.comp_apply]
    rw [← Hom.comm_apply, telescopeEndLin_incl, telescopeEndLin_incl,
      ← Hom.comm_apply, f.comm_apply]
  deg_le h q := (endTelescope f).degree_le (h, q) _ fun i (x : A.V) hx => by
    change telescopeEndLin f ((telescopeIncl f i).f x) ∈ (endTelescope f).colimit.deg h q
    rw [telescopeEndLin_incl]
    exact (telescopeIncl f i).deg_le h q (f.deg_le h q hx)

theorem telescopeEnd_incl (i : ℕ) (x : A.V) :
    (telescopeEnd f).f ((telescopeIncl f i).f x) = (telescopeIncl f i).f (f.f x) :=
  telescopeEndLin_incl f i x

/-- `f` sends the numerator at stage `i + 1` to the same numerator at stage `i`:
on the telescope it is the inverse of the shift (F l.3160–3166). -/
theorem telescopeEnd_incl_succ (i : ℕ) (x : A.V) :
    (telescopeEnd f).f ((telescopeIncl f (i + 1)).f x) = (telescopeIncl f i).f x := by
  rw [telescopeEnd_incl, ← telescopeIncl_iter f i 1 x, Hom.iter_apply, pow_one]

theorem telescopeEnd_mapH_incl (i : ℕ) (ξ : A.H) :
    (telescopeEnd f).mapH ((telescopeIncl f i).mapH ξ) =
      (telescopeIncl f i).mapH (f.mapH ξ) := by
  rw [← Hom.mapH_comp, ← Hom.mapH_comp]
  exact Hom.mapH_congr (telescopeEnd_incl f i) ξ

theorem telescopeEnd_mapH_incl_succ (i : ℕ) (ξ : A.H) :
    (telescopeEnd f).mapH ((telescopeIncl f (i + 1)).mapH ξ) = (telescopeIncl f i).mapH ξ := by
  rw [← Hom.mapH_comp]
  exact Hom.mapH_congr (telescopeEnd_incl_succ f i) ξ

/-- The class `ξ / fⁿ` is the numerator `ξ` at stage `n`. -/
theorem telescopeEnd_mapH_pow_incl (n : ℕ) (ξ : A.H) :
    ((telescopeEnd f).mapH ^ n) ((telescopeIncl f n).mapH ξ) = (telescopeIncl f 0).mapH ξ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, telescopeEnd_mapH_incl_succ, ih]

/-- The induced end action on telescope cohomology is invertible
(F l.3155–3166). -/
theorem telescopeEnd_mapH_bijective : Function.Bijective (telescopeEnd f).mapH := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun η hη => ?_, fun η => ?_⟩
  · obtain ⟨i, ξ, rfl⟩ := exists_telescopeIncl_mapH f η
    rw [telescopeEnd_mapH_incl, telescopeIncl_mapH_eq_zero_iff] at hη
    obtain ⟨n, hn⟩ := hη
    rw [telescopeIncl_mapH_eq_zero_iff]
    exact ⟨n + 1, by rwa [pow_succ, mul_apply_eq_comp]⟩
  · obtain ⟨i, ξ, rfl⟩ := exists_telescopeIncl_mapH f η
    exact ⟨_, telescopeEnd_mapH_incl_succ f i ξ⟩

/-- Every telescope class is an ordinary fraction `ξ / fⁿ`. -/
theorem telescope_exists_fraction (η : (endTelescope f).colimit.H) :
    ∃ (n : ℕ) (ξ : A.H), ((telescopeEnd f).mapH ^ n) η = (telescopeIncl f 0).mapH ξ := by
  obtain ⟨n, ξ, rfl⟩ := exists_telescopeIncl_mapH f η
  exact ⟨n, ξ, telescopeEnd_mapH_pow_incl f n ξ⟩

/-! ### The fraction module -/

/-- Insertion at stage zero as a `k[X]`-linear map, with `X` acting by `f`
on `H(A)` and by the inverted end action on the telescope. -/
noncomputable def telescopeFractionMap :
    AEval' f.mapH →ₗ[k[X]] AEval' (telescopeEnd f).mapH :=
  LinearMap.ofAEval _ ((AEval'.of (telescopeEnd f).mapH).toLinearMap ∘ₗ
      (telescopeIncl f 0).mapH) fun ξ => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AEval'.X_smul_of,
      Module.End.smul_def, telescopeEnd_mapH_incl]

theorem telescopeFractionMap_of (ξ : A.H) :
    telescopeFractionMap f (AEval'.of f.mapH ξ) =
      AEval'.of (telescopeEnd f).mapH ((telescopeIncl f 0).mapH ξ) := by
  simp [telescopeFractionMap, LinearMap.ofAEval]

/-- Given a polynomial action defined by `φ`, the scalar `Xⁿ` acts by `φⁿ`
(F l.3161–3163). -/
theorem X_pow_smul_aeval {M : Type} [AddCommGroup M] [Module k M]
    (φ : Module.End k M) (n : ℕ) (m : AEval' φ) :
    (X ^ n : k[X]) • m = AEval'.of φ ((φ ^ n) ((AEval'.of φ).symm m)) := by
  obtain ⟨m, rfl⟩ := (AEval'.of φ).surjective m
  rw [AEval'.X_pow_smul_of, LinearEquiv.symm_apply_apply, Module.End.smul_def]

/-- The cohomology of the telescope of `f` is the localization of `H(A)` at
the powers of `f`: ordinary fractions `ξ / fⁿ` (F l.3155–3179). -/
theorem isLocalizedModule_telescope :
    IsLocalizedModule (Submonoid.powers (X : k[X])) (telescopeFractionMap f) where
  map_units := by
    rintro ⟨_, n, rfl⟩
    rw [Module.End.isUnit_iff]
    have hb := (telescopeEnd_mapH_bijective f).iterate n
    rw [← FunLike.coe_pow_eq_iterate] at hb
    have he : ⇑(algebraMap k[X] (Module.End k[X] (AEval' (telescopeEnd f).mapH))
        (X ^ n)) = (AEval'.of (telescopeEnd f).mapH) ∘ ((telescopeEnd f).mapH ^ n) ∘
          (AEval'.of (telescopeEnd f).mapH).symm := by
      funext m
      exact X_pow_smul_aeval _ n m
    rw [he]
    exact (AEval'.of _).bijective.comp (hb.comp (AEval'.of _).symm.bijective)
  surj y := by
    obtain ⟨n, ξ, hξ⟩ := telescope_exists_fraction f ((AEval'.of _).symm y)
    refine ⟨⟨AEval'.of f.mapH ξ, ⟨X ^ n, n, rfl⟩⟩, ?_⟩
    change (X ^ n : k[X]) • y = _
    rw [X_pow_smul_aeval, hξ, telescopeFractionMap_of]
  exists_of_eq {x₁ x₂} h := by
    obtain ⟨ξ₁, rfl⟩ := (AEval'.of f.mapH).surjective x₁
    obtain ⟨ξ₂, rfl⟩ := (AEval'.of f.mapH).surjective x₂
    rw [telescopeFractionMap_of, telescopeFractionMap_of,
      (AEval'.of _).injective.eq_iff, ← sub_eq_zero, ← map_sub,
      telescopeIncl_mapH_eq_zero_iff f 0] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨⟨X ^ n, n, rfl⟩, ?_⟩
    change (X ^ n : k[X]) • AEval'.of f.mapH ξ₁ = (X ^ n : k[X]) • AEval'.of f.mapH ξ₂
    rw [AEval'.X_pow_smul_of, AEval'.X_pow_smul_of, Module.End.smul_def,
      Module.End.smul_def, ← sub_eq_zero, ← map_sub, ← map_sub, hn, map_zero]

end ExoticS4.GComplex
