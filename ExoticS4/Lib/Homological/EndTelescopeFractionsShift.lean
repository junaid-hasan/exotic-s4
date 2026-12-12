module

public import ExoticS4.Lib.Homological.EndTelescopeFractions
import all ExoticS4.Lib.Homological.DirectedComplex

/-!
# Telescopes along shifted transitions compute ordinary fractions

Given a graded complex and an even shifted chain endomorphism, this file computes
the cohomology of its telescope as an ordinary localization. The first jets of
X l.6042–6063 multiply by a class of nonzero bidegree, so the
telescope of F l.3155–3166 inverting such a jet places its stages in shifted
bidegrees: stage `n` is `A` shifted by `n` times the bidegree of the jet, and
every transition is of bidegree zero (compare `Handles.jetStage`). This file
extends `isLocalizedModule_telescope` to that situation.

* **Even shifts.** `A.evenBidegreeShift c b` has `(h, q)` part `A^{h + 2c, q + b}` and
  the differential and parity of `A`. Its cohomology is that of `A`. A map
  `f : Hom A (A.evenBidegreeShift c b)` is a chain endomorphism of `A` of bidegree
  `(2c, b)`.
* **The shifted telescope.** `shiftTelescope f` has stages
  `A.evenBidegreeShift (n c) (n b)` and transitions the powers of `f`. Every class
  comes from a finite stage and an inserted class vanishes exactly when a power
  of `f` kills it (`exists_shiftIncl_mapH`, `shiftIncl_mapH_eq_zero_iff`).
* **Stagewise actions.** A shifted chain endomorphism `ψ` commuting with `f`
  acts on the telescope by `ψ` at every stage (`shiftTelescopeMap`). For
  `ψ = f` this action moves the numerator at stage `i + 1` to stage `i`, so it
  is bijective on cohomology (`shiftTelescopeEndH_bijective`).
* **Fractions.** With `X` acting by `f` on `H(A)` and by the stagewise action of
  `f` on the telescope cohomology, insertion at stage zero is the localization
  at the powers of `X` (`isLocalizedModule_shiftTelescope`).

Several commuting denominators are in `EndTelescopeFractionsMulti`. The
geometric Hom telescopes and the cap Kan comparison remain inputs.
-/

public section

namespace ExoticS4.GComplex

open Module Module.DirectLimit Polynomial

variable {k : Type} [CommRing k]

/-! ### Even bidegree shifts -/

/-- The even bidegree shift `A[2c]{-b}`: the `(h, q)` part is `A^{h + 2c, q + b}`.
The differential and the parity are those of `A`, so the cohomology is that
of `A`. -/
@[expose, reducible] def evenBidegreeShift (A : GComplex k) (c b : ℤ) : GComplex k where
  V := A.V
  deg h q := A.deg (h + 2 * c) (q + b)
  d := A.d
  sgn := A.sgn
  isInternal := A.isInternal_reindex
    ⟨fun p => (p.1 + 2 * c, p.2 + b), fun p => (p.1 - 2 * c, p.2 - b),
      fun p => by simp, fun p => by simp⟩
  d_sq := A.d_sq
  d_deg h q x hx := by
    simpa only [show h + 2 * c + 1 = h + 1 + 2 * c by omega] using A.d_deg _ _ x hx
  sgn_deg h q x hx := by
    rw [A.sgn_deg _ _ _ hx, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

/-- Membership in a homogeneous part depends only on the bidegree. -/
theorem mem_deg_congr {A : GComplex k} {h q h' q' : ℤ} {x : A.V}
    (hx : x ∈ A.deg h q) (eh : h = h') (eq : q = q') : x ∈ A.deg h' q' := by
  subst eh eq
  exact hx

variable {A : GComplex k} {c b : ℤ}

/-- A shifted chain endomorphism commutes with the differential of `A`. -/
theorem commute_d (f : Hom A (A.evenBidegreeShift c b)) : Commute f.f A.d :=
  f.comm

/-- The `n`-th power of a shifted chain endomorphism of bidegree `(2c, b)` has
bidegree `(2nc, nb)`. -/
theorem evenBidegreeShift_pow_mem (f : Hom A (A.evenBidegreeShift c b)) (n : ℕ) {h q : ℤ} {x : A.V}
    (hx : x ∈ A.deg h q) :
    (f.f ^ n) x ∈ A.deg (h + 2 * ((n : ℤ) * c)) (q + (n : ℤ) * b) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h1 : f.f ((f.f ^ n) x) ∈ A.deg (h + 2 * ((n : ℤ) * c) + 2 * c) (q + (n : ℤ) * b + b) :=
      f.deg_le _ _ ih
    rw [pow_succ', mul_apply_eq_comp]
    exact mem_deg_congr h1 (by push_cast; ring) (by push_cast; ring)

/-- Powers of a shifted chain endomorphism preserve cocycles. -/
theorem pow_closed (f : Hom A (A.evenBidegreeShift c b)) (n : ℕ) {x : A.V} (hx : A.d x = 0) :
    A.d ((f.f ^ n) x) = 0 := by
  rw [← mul_apply_eq_comp, ← ((commute_d f).pow_left n).eq, mul_apply_eq_comp, hx,
    map_zero]

/-! ### The shifted telescope -/

variable (f : Hom A (A.evenBidegreeShift c b))

/-- The power `f^(j - i)` as a bidegree-zero map from stage `i` to stage `j`. -/
@[expose] def shiftStep {i j : ℕ} (hij : i ≤ j) :
    Hom (A.evenBidegreeShift ((i : ℤ) * c) ((i : ℤ) * b))
      (A.evenBidegreeShift ((j : ℤ) * c) ((j : ℤ) * b)) where
  f := f.f ^ (j - i)
  comm := ((commute_d f).pow_left (j - i)).eq
  deg_le h q x hx := by
    have h1 := evenBidegreeShift_pow_mem f (j - i)
      (h := h + 2 * ((i : ℤ) * c)) (q := q + (i : ℤ) * b) hx
    change (f.f ^ (j - i)) x ∈ A.deg (h + 2 * ((j : ℤ) * c)) (q + (j : ℤ) * b)
    exact mem_deg_congr h1 (by rw [Nat.cast_sub hij]; ring) (by rw [Nat.cast_sub hij]; ring)

/-- The telescope `A → A[2c]{-b} → A[4c]{-2b} → ⋯` along the powers of `f`.
Stage `n` is `A` shifted by `n` times the bidegree of `f`, so the transitions
have bidegree zero (F l.3155–3166, X l.6042–6063). -/
@[expose] def shiftTelescope : DirectedComplex k ℕ where
  stage n := A.evenBidegreeShift ((n : ℤ) * c) ((n : ℤ) * b)
  transition _ _ h := shiftStep f h
  directedSystem :=
    { map_self := fun {i} x => by
        change (f.f ^ (i - i)) x = x
        rw [Nat.sub_self, pow_zero, one_apply_eq_self]
      map_map := fun {t s r} hrs hst x => by
        change (f.f ^ (t - s)) ((f.f ^ (s - r)) x) = (f.f ^ (t - r)) x
        rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_sub_cancel hst hrs] }

theorem shiftTelescope_transition_f {i j : ℕ} (h : i ≤ j) :
    ((shiftTelescope f).transition i j h).f = f.f ^ (j - i) :=
  rfl

/-- Insertion of the numerators at stage `i` of the shifted telescope. -/
@[expose] noncomputable def shiftIncl (i : ℕ) :
    Hom (A.evenBidegreeShift ((i : ℤ) * c) ((i : ℤ) * b)) (shiftTelescope f).colimit :=
  (shiftTelescope f).intoColimit i

/-- Numerators at a later stage represent the same point of the telescope. -/
theorem shiftIncl_pow (i n : ℕ) (x : A.V) :
    (shiftIncl f (i + n)).f ((f.f ^ n) x) = (shiftIncl f i).f x := by
  have h := (shiftTelescope f).intoColimit_transition (Nat.le_add_right i n) x
  rw [shiftTelescope_transition_f, Nat.add_sub_cancel_left] at h
  exact h

private theorem exists_shiftIncl_f (z : (shiftTelescope f).colimit.V) :
    ∃ (i : ℕ) (x : A.V), (shiftIncl f i).f x = z := by
  obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of
    (show Module.DirectLimit (fun i => ((shiftTelescope f).stage i).V)
      (fun i j h => ((shiftTelescope f).transition i j h).f) from z)
  exact ⟨i, x, rfl⟩

/-! ### Cohomology of the stages -/

/-- A shifted chain endomorphism on cohomology, as an endomorphism of `H(A)`. -/
@[expose] noncomputable def shiftMapH {c' b' : ℤ} (ψ : Hom A (A.evenBidegreeShift c' b')) :
    Module.End k A.H :=
  ψ.mapH

theorem shiftMapH_cls {c' b' : ℤ} (ψ : Hom A (A.evenBidegreeShift c' b'))
    (x : A.V) (hx : A.d x = 0) :
    shiftMapH ψ (A.cls x hx) = A.cls (ψ.f x) (ψ.map_closed hx) :=
  rfl

theorem shiftMapH_pow_cls (n : ℕ) (x : A.V) (hx : A.d x = 0) :
    (shiftMapH f ^ n) (A.cls x hx) = A.cls ((f.f ^ n) x) (pow_closed f n hx) := by
  induction n with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact A.cls_congr _ _ (by rw [pow_zero, one_apply_eq_self])
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, shiftMapH_cls]
    exact A.cls_congr _ _ (by rw [pow_succ', mul_apply_eq_comp])

theorem shiftTelescope_transition_mapH {i j : ℕ} (h : i ≤ j) (ξ : A.H) :
    ((shiftTelescope f).transition i j h).mapH ξ = (shiftMapH f ^ (j - i)) ξ := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rw [shiftMapH_pow_cls]
  rfl

/-- Every class of the shifted telescope is inserted from a finite stage. -/
theorem exists_shiftIncl_mapH (η : (shiftTelescope f).colimit.H) :
    ∃ (i : ℕ) (ξ : A.H), (shiftIncl f i).mapH ξ = η :=
  (shiftTelescope f).exists_intoColimit_mapH η

/-- An inserted class vanishes exactly when a power of `f` kills it
(F l.3175–3179). -/
theorem shiftIncl_mapH_eq_zero_iff (i : ℕ) (ξ : A.H) :
    (shiftIncl f i).mapH ξ = 0 ↔ ∃ n : ℕ, (shiftMapH f ^ n) ξ = 0 := by
  refine ((shiftTelescope f).intoColimit_mapH_eq_zero_iff i ξ).trans ⟨?_, ?_⟩
  · rintro ⟨j, hij, hj⟩
    exact ⟨j - i, (shiftTelescope_transition_mapH f hij ξ).symm.trans hj⟩
  · rintro ⟨n, hn⟩
    refine ⟨i + n, Nat.le_add_right i n, ?_⟩
    rw [shiftTelescope_transition_mapH, Nat.add_sub_cancel_left]
    exact hn

/-! ### Stagewise actions on the shifted telescope -/

variable {c' b' : ℤ} (ψ : Hom A (A.evenBidegreeShift c' b')) (hψ : Commute ψ.f f.f)

private noncomputable def shiftTelescopeMapLin :
    (shiftTelescope f).colimit.V →ₗ[k] (shiftTelescope f).colimit.V :=
  lift k ℕ (fun i => ((shiftTelescope f).stage i).V)
    (fun i j h => ((shiftTelescope f).transition i j h).f)
    (fun i => (shiftIncl f i).f ∘ₗ ψ.f) fun i j h (x : A.V) => by
      change (shiftIncl f j).f (ψ.f ((f.f ^ (j - i)) x)) = (shiftIncl f i).f (ψ.f x)
      rw [← mul_apply_eq_comp, (hψ.pow_right (j - i)).eq, mul_apply_eq_comp]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      exact shiftIncl_pow f i n (ψ.f x)

private theorem shiftTelescopeMapLin_incl (i : ℕ) (x : A.V) :
    shiftTelescopeMapLin f ψ hψ ((shiftIncl f i).f x) = (shiftIncl f i).f (ψ.f x) :=
  lift_of (G := fun i => ((shiftTelescope f).stage i).V)
    (f := fun i j h => ((shiftTelescope f).transition i j h).f) _ _ x

/-- A shifted chain endomorphism `ψ` of bidegree `(2c', b')` commuting with `f`
acts on the telescope of `f` by `ψ` at every stage, with bidegree `(2c', b')`. -/
noncomputable def shiftTelescopeMap :
    Hom (shiftTelescope f).colimit ((shiftTelescope f).colimit.evenBidegreeShift c' b') where
  f := shiftTelescopeMapLin f ψ hψ
  comm := LinearMap.ext fun z => by
    obtain ⟨i, x, rfl⟩ := exists_shiftIncl_f f z
    change shiftTelescopeMapLin f ψ hψ ((shiftTelescope f).colimit.d ((shiftIncl f i).f x)) =
      (shiftTelescope f).colimit.d (shiftTelescopeMapLin f ψ hψ ((shiftIncl f i).f x))
    rw [← Hom.comm_apply, shiftTelescopeMapLin_incl, shiftTelescopeMapLin_incl,
      ← Hom.comm_apply]
    exact congrArg (shiftIncl f i).f (ψ.comm_apply x)
  deg_le h q := (shiftTelescope f).degree_le (h, q) _ fun i (x : A.V) hx => by
    change shiftTelescopeMapLin f ψ hψ ((shiftIncl f i).f x) ∈
      (shiftTelescope f).colimit.deg (h + 2 * c') (q + b')
    rw [shiftTelescopeMapLin_incl]
    have h1 : ψ.f x ∈ A.deg (h + 2 * ((i : ℤ) * c) + 2 * c') (q + (i : ℤ) * b + b') :=
      ψ.deg_le (h + 2 * ((i : ℤ) * c)) (q + (i : ℤ) * b) hx
    have h2 : ψ.f x ∈ A.deg (h + 2 * c' + 2 * ((i : ℤ) * c)) (q + b' + (i : ℤ) * b) :=
      mem_deg_congr h1 (by ring) (by ring)
    exact (shiftIncl f i).deg_le (h + 2 * c') (q + b') h2

theorem shiftTelescopeMap_incl (i : ℕ) (x : A.V) :
    (shiftTelescopeMap f ψ hψ).f ((shiftIncl f i).f x) = (shiftIncl f i).f (ψ.f x) :=
  shiftTelescopeMapLin_incl f ψ hψ i x

/-- The stagewise action of `ψ` on telescope cohomology, as an endomorphism. -/
@[expose] noncomputable def shiftTelescopeMapH : Module.End k (shiftTelescope f).colimit.H :=
  (shiftTelescopeMap f ψ hψ).mapH

theorem shiftTelescopeMapH_incl (i : ℕ) (ξ : A.H) :
    shiftTelescopeMapH f ψ hψ ((shiftIncl f i).mapH ξ) = (shiftIncl f i).mapH (shiftMapH ψ ξ) := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  exact (shiftTelescope f).colimit.cls_congr _ _ (shiftTelescopeMap_incl f ψ hψ i x)

/-! ### The inverted action of `f` -/

/-- The stagewise action of `f` on its own telescope, of bidegree `(2c, b)`. -/
noncomputable def shiftTelescopeEnd :
    Hom (shiftTelescope f).colimit ((shiftTelescope f).colimit.evenBidegreeShift c b) :=
  shiftTelescopeMap f f (Commute.refl f.f)

/-- The stagewise action of `f` on telescope cohomology. -/
@[expose] noncomputable def shiftTelescopeEndH : Module.End k (shiftTelescope f).colimit.H :=
  shiftTelescopeMapH f f (Commute.refl f.f)

theorem shiftTelescopeEnd_incl (i : ℕ) (x : A.V) :
    (shiftTelescopeEnd f).f ((shiftIncl f i).f x) = (shiftIncl f i).f (f.f x) :=
  shiftTelescopeMap_incl f f _ i x

/-- `f` sends the numerator at stage `i + 1` to the same numerator at stage `i`
(F l.3160–3166). -/
theorem shiftTelescopeEnd_incl_succ (i : ℕ) (x : A.V) :
    (shiftTelescopeEnd f).f ((shiftIncl f (i + 1)).f x) = (shiftIncl f i).f x := by
  rw [shiftTelescopeEnd_incl, ← shiftIncl_pow f i 1 x, pow_one]

theorem shiftTelescopeEndH_incl (i : ℕ) (ξ : A.H) :
    shiftTelescopeEndH f ((shiftIncl f i).mapH ξ) = (shiftIncl f i).mapH (shiftMapH f ξ) :=
  shiftTelescopeMapH_incl f f _ i ξ

theorem shiftTelescopeEndH_incl_succ (i : ℕ) (ξ : A.H) :
    shiftTelescopeEndH f ((shiftIncl f (i + 1)).mapH ξ) = (shiftIncl f i).mapH ξ := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  exact (shiftTelescope f).colimit.cls_congr _ _ (shiftTelescopeEnd_incl_succ f i x)

/-- The class `ξ / fⁿ` is the numerator `ξ` at stage `n`. -/
theorem shiftTelescopeEndH_pow_incl (n : ℕ) (ξ : A.H) :
    (shiftTelescopeEndH f ^ n) ((shiftIncl f n).mapH ξ) = (shiftIncl f 0).mapH ξ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, shiftTelescopeEndH_incl_succ, ih]

/-- The stagewise action of `f` is invertible on telescope cohomology
(F l.3155–3166). -/
theorem shiftTelescopeEndH_bijective : Function.Bijective (shiftTelescopeEndH f) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun η hη => ?_, fun η => ?_⟩
  · obtain ⟨i, ξ, rfl⟩ := exists_shiftIncl_mapH f η
    rw [shiftTelescopeEndH_incl, shiftIncl_mapH_eq_zero_iff] at hη
    obtain ⟨n, hn⟩ := hη
    rw [shiftIncl_mapH_eq_zero_iff]
    exact ⟨n + 1, by rwa [pow_succ, mul_apply_eq_comp]⟩
  · obtain ⟨i, ξ, rfl⟩ := exists_shiftIncl_mapH f η
    exact ⟨_, shiftTelescopeEndH_incl_succ f i ξ⟩

/-- Every class of the shifted telescope is an ordinary fraction `ξ / fⁿ`. -/
theorem shiftTelescope_exists_fraction (η : (shiftTelescope f).colimit.H) :
    ∃ (n : ℕ) (ξ : A.H), (shiftTelescopeEndH f ^ n) η = (shiftIncl f 0).mapH ξ := by
  obtain ⟨n, ξ, rfl⟩ := exists_shiftIncl_mapH f η
  exact ⟨n, ξ, shiftTelescopeEndH_pow_incl f n ξ⟩

/-! ### The fraction module -/

/-- Insertion at stage zero on cohomology, as a map from `H(A)`. -/
@[expose] noncomputable def shiftInclH : A.H →ₗ[k] (shiftTelescope f).colimit.H :=
  (shiftIncl f 0).mapH

/-- Insertion at stage zero as a `k[X]`-linear map, with `X` acting by `f` on
`H(A)` and by the stagewise action of `f` on the telescope. -/
@[expose] noncomputable def shiftFractionMap :
    AEval' (shiftMapH f) →ₗ[k[X]] AEval' (shiftTelescopeEndH f) :=
  LinearMap.ofAEval _ ((AEval'.of (shiftTelescopeEndH f)).toLinearMap ∘ₗ shiftInclH f)
    fun ξ => by
      change AEval'.of _ ((shiftIncl f 0).mapH (shiftMapH f ξ)) =
        (X : k[X]) • AEval'.of _ ((shiftIncl f 0).mapH ξ)
      rw [AEval'.X_smul_of, shiftTelescopeEndH_incl]

theorem shiftFractionMap_of (ξ : A.H) :
    shiftFractionMap f (AEval'.of (shiftMapH f) ξ) =
      AEval'.of (shiftTelescopeEndH f) (shiftInclH f ξ) :=
  rfl

/-- Given an even shifted chain endomorphism `f`, the cohomology of its telescope is
the localization of `H(A)` at the powers of `f`: ordinary fractions `ξ / fⁿ`
(F l.3155–3179, X l.6042–6063). -/
theorem isLocalizedModule_shiftTelescope :
    IsLocalizedModule (Submonoid.powers (X : k[X])) (shiftFractionMap f) where
  map_units := by
    rintro ⟨_, n, rfl⟩
    rw [Module.End.isUnit_iff]
    have hb := (shiftTelescopeEndH_bijective f).iterate n
    rw [← FunLike.coe_pow_eq_iterate] at hb
    have he : ⇑(algebraMap k[X] (Module.End k[X] (AEval' (shiftTelescopeEndH f)))
        (X ^ n)) = (AEval'.of (shiftTelescopeEndH f)) ∘ (shiftTelescopeEndH f ^ n) ∘
          (AEval'.of (shiftTelescopeEndH f)).symm := by
      funext m
      exact X_pow_smul_aeval _ n m
    rw [he]
    exact (AEval'.of _).bijective.comp (hb.comp (AEval'.of _).symm.bijective)
  surj y := by
    obtain ⟨n, ξ, hξ⟩ := shiftTelescope_exists_fraction f ((AEval'.of _).symm y)
    refine ⟨⟨AEval'.of (shiftMapH f) ξ, ⟨X ^ n, n, rfl⟩⟩, ?_⟩
    change (X ^ n : k[X]) • y = _
    rw [X_pow_smul_aeval]
    exact (congrArg _ hξ).trans (shiftFractionMap_of f ξ).symm
  exists_of_eq {x₁ x₂} h := by
    obtain ⟨ξ₁, rfl⟩ := (AEval'.of (shiftMapH f)).surjective x₁
    obtain ⟨ξ₂, rfl⟩ := (AEval'.of (shiftMapH f)).surjective x₂
    rw [shiftFractionMap_of, shiftFractionMap_of,
      (AEval'.of _).injective.eq_iff, ← sub_eq_zero, ← map_sub] at h
    obtain ⟨n, hn⟩ := (shiftIncl_mapH_eq_zero_iff f 0 (ξ₁ - ξ₂)).1 h
    refine ⟨⟨X ^ n, n, rfl⟩, ?_⟩
    change (X ^ n : k[X]) • AEval'.of (shiftMapH f) ξ₁ =
      (X ^ n : k[X]) • AEval'.of (shiftMapH f) ξ₂
    rw [AEval'.X_pow_smul_of, AEval'.X_pow_smul_of, Module.End.smul_def,
      Module.End.smul_def, ← sub_eq_zero, ← map_sub, ← map_sub, hn, map_zero]

end ExoticS4.GComplex
