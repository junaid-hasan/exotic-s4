/-
Paper X, Section 7 (Proposition 7.2(2)–(3), lines 4178–4201):
passing from tensor powers to pure labels via padding quotients and multiexact
`H_δ^j` injections along mapping cones.
-/
module

public import ExoticS4.Lib.Homological.Quotient
public import ExoticS4.Lib.Homological.Filtration
public import ExoticS4.Lib.Homological.UpperBound
public import ExoticS4.Paper.Heart.Placement
public import ExoticS4.Paper.Heart.QuantumLayer
public import ExoticS4.Paper.Heart.ExactStacking

/-!
# From tensor powers to pure labels (Paper X, lines 4178–4201)

In the proof of Proposition 7.2(2)–(3) (Paper X, lines 4178–4201), Hom complexes between
pure labels are *not* themselves modeled by a power-level cut complex `CutComplexModel`:
for irreducibles of highest weight `≥ 2`, the power-level cut complex has `(0, 0)` Catalan
rank `C_n ≥ 2` rather than `1`. Instead, the paper argues in two stages:

1. **Padding quotients (X 4178–4183):** contracting the adjacent-pair and short-arc padding
   resolutions identifies `Hom(std, costd)` with a graded quotient `C / K` of a power-level
   cut complex `C` (which has chains in `h ≤ 0` and `δ = h + q ≥ 0`). Passing to a graded
   quotient preserves both chain bounds, hence `CohHLE 0` and `CohGE 0`, and finite
   extensions (cones) and retracts propagate both bounds across projective/injective
   resolutions to pure labels.
2. **Multiexact `H_δ^j` injections from powers (X 4185–4201):** every pure label embeds in
   and is a quotient of a finite sum of tensor powers. Whenever a Hom or placement-cofiber
   construction has lower bound `j`, its `H_δ^j` injects into that of powers one argument
   at a time via the long exact sequence of the mapping cone:
   * for Hom (`j = 0`), this transfers `δ = 0` concentration at `q = 0` from powers to pure
     labels (`boundary_of_Hδ_zero_injective`, `SimpleLabels.ofPowerComparison`);
   * for the placement cofiber (`cone (F.map a b)`), both source and target Hom complexes
     already have bound `0`, so the cone has bound `-1`; applying the square-cone isomorphism
     `cone (coneMap φ φ' u v) ≃ cone (coneMap u v φ φ')` first at `j = -1` upgrades the
     cofiber bound to `0`, and a second pass at `j = 0` upgrades it to `δ ≥ 1`
     (`PlacementCofiber.ofPowerComparison`).
-/

@[expose] public section

noncomputable section

namespace ExoticS4

namespace GComplex

section QuotientBounds

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- A graded quotient inherits chain vanishing in any bidegree where the ambient complex
vanishes (X 4178–4180). -/
theorem Subcomplex.quotient_deg_eq_bot (S : A.Subcomplex) {h q : ℤ}
    (hA : A.deg h q = ⊥) : S.quotient.deg h q = ⊥ := by
  change (A.deg h q).map S.carrier.mkQ = ⊥
  rw [hA, Submodule.map_bot]

/-- A graded quotient of a complex with chains in `h ≤ 0` has cohomology in `h ≤ 0`
(X 4178–4180). -/
theorem Subcomplex.quotient_cohHLE (S : A.Subcomplex) {n : ℤ}
    (hdeg : ∀ h q : ℤ, n < h → A.deg h q = ⊥) : S.quotient.CohHLE n := by
  intro h q hh
  rw [Hdeg, S.quotient_deg_eq_bot (hdeg h q hh), Submodule.comap_bot, Submodule.ker_subtype,
    Submodule.map_bot]

/-- A graded quotient of a complex with chains in `δ = h + q ≥ n` has cohomology in `δ ≥ n`
(X 4178–4180). -/
theorem Subcomplex.quotient_cohGE (S : A.Subcomplex) {n : ℤ}
    (hdeg : ∀ h q : ℤ, h + q < n → A.deg h q = ⊥) : S.quotient.CohGE n := by
  intro m hm
  rw [Hδ, iSup_eq_bot]
  intro h
  rw [Hdeg, S.quotient_deg_eq_bot (hdeg h (m - h) (by omega)), Submodule.comap_bot,
    Submodule.ker_subtype, Submodule.map_bot]

/-- Lower bound `CohGE n` passes to any complex with a chain map that is injective on
cohomology (in particular, any retract). -/
theorem CohGE.of_retract {n : ℤ} (i : Hom A B) (r : Hom B A)
    (hri : ∀ ξ : A.H, r.mapH (i.mapH ξ) = ξ) (hB : B.CohGE n) : A.CohGE n :=
  CohGE.of_injective i (Function.LeftInverse.injective hri) hB

/-- Upper bound `CohHLE n` transfers along `QuasiIsomorphic`. -/
theorem CohHLE.of_quasiIsomorphic (h : QuasiIsomorphic A B) {n : ℤ} (hA : A.CohHLE n) :
    B.CohHLE n := by
  obtain ⟨Z, f, g, hf, hg⟩ := h
  exact CohHLE.of_surjective g hg.2 (CohHLE.of_injective f hf.1 hA)

/-- Upper bound `CohHLE n` passes to any retract. -/
theorem CohHLE.of_retract {n : ℤ} (i : Hom A B) (r : Hom B A)
    (hri : ∀ ξ : A.H, r.mapH (i.mapH ξ) = ξ) (hB : B.CohHLE n) : A.CohHLE n :=
  CohHLE.of_injective i (Function.LeftInverse.injective hri) hB

/-- In the mapping cone `cone φ` of `φ : A → B`, if `A` has `CohHLE (n + 1)` and `B` has
`CohHLE n`, then `cone φ` has `CohHLE n`. -/
theorem cone_cohHLE (φ : Hom A B) {n : ℤ} (hA : A.CohHLE (n + 1)) (hB : B.CohHLE n) :
    (cone φ).CohHLE n := by
  intro h q hh
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨⟨a, b⟩, hcyc, hdeg, rfl⟩ := (cone φ).exists_cls_of_mem_Hdeg hξ
  have hdeg' : a ∈ A.deg (h + 1) q ∧ b ∈ B.deg h q := (mem_cone_deg φ).mp hdeg
  have hd : -A.d a = 0 ∧ φ.f a + B.d b = 0 := by
    have h0 := hcyc
    rw [cone_d_apply] at h0
    exact Prod.mk_eq_zero.mp h0
  have ha : A.d a = 0 := neg_eq_zero.mp hd.1
  have ha0 : A.cls a ha = 0 := by
    have hm : A.cls a ha ∈ A.Hdeg (h + 1) q := A.cls_mem_Hdeg ha hdeg'.1
    rw [hA (h + 1) q (by omega), Submodule.mem_bot] at hm
    exact hm
  obtain ⟨a', ha'⟩ := (A.cls_eq_zero_iff_exists a ha).mp ha0
  obtain ⟨a₀, ha₀_deg, ha₀⟩ := A.exists_primitive_of_mem_deg hdeg'.1 a' ha'
  have hb_cyc : B.d (b + φ.f a₀) = 0 := by
    rw [map_add, ← φ.comm_apply, ha₀, add_comm]
    exact hd.2
  have hb_deg : b + φ.f a₀ ∈ B.deg h q :=
    Submodule.add_mem _ hdeg'.2 (φ.deg_le h q (by simpa using ha₀_deg))
  have hb0 : B.cls (b + φ.f a₀) hb_cyc = 0 := by
    have hm : B.cls (b + φ.f a₀) hb_cyc ∈ B.Hdeg h q := B.cls_mem_Hdeg hb_cyc hb_deg
    rw [hB h q hh, Submodule.mem_bot] at hm
    exact hm
  obtain ⟨b', hb'⟩ := (B.cls_eq_zero_iff_exists _ hb_cyc).mp hb0
  rw [Submodule.mem_bot, (cone φ).cls_eq_zero_iff_exists]
  refine ⟨(-a₀, b'), ?_⟩
  rw [cone_d_apply]
  apply Prod.ext
  · simp [map_neg, ha₀]
  · simp only [map_neg, hb']
    abel

/-- In the mapping cone `cone φ` of `φ : A → B`, if `A` has `CohGE (n + 1)` and `B` has
`CohGE n`, then `cone φ` has `CohGE n` (in particular, `A.CohGE 0` and `B.CohGE 0` give
`(cone φ).CohGE (-1)`, Paper X lines 4199–4200). -/
theorem cone_cohGE (φ : Hom A B) {n : ℤ} (hA : A.CohGE (n + 1)) (hB : B.CohGE n) :
    (cone φ).CohGE n := by
  intro m hm
  rw [Hδ, iSup_eq_bot]
  intro h
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨⟨a, b⟩, hcyc, hdeg, rfl⟩ := (cone φ).exists_cls_of_mem_Hdeg hξ
  have hdeg' : a ∈ A.deg (h + 1) (m - h) ∧ b ∈ B.deg h (m - h) := (mem_cone_deg φ).mp hdeg
  have hd : -A.d a = 0 ∧ φ.f a + B.d b = 0 := by
    have h0 := hcyc
    rw [cone_d_apply] at h0
    exact Prod.mk_eq_zero.mp h0
  have ha : A.d a = 0 := neg_eq_zero.mp hd.1
  have ha0 : A.cls a ha = 0 := by
    have hm' : A.cls a ha ∈ A.Hdeg (h + 1) (m - h) := A.cls_mem_Hdeg ha hdeg'.1
    rw [hA.Hdeg_eq_bot (by omega), Submodule.mem_bot] at hm'
    exact hm'
  obtain ⟨a', ha'⟩ := (A.cls_eq_zero_iff_exists a ha).mp ha0
  obtain ⟨a₀, ha₀_deg, ha₀⟩ := A.exists_primitive_of_mem_deg hdeg'.1 a' ha'
  have hb_cyc : B.d (b + φ.f a₀) = 0 := by
    rw [map_add, ← φ.comm_apply, ha₀, add_comm]
    exact hd.2
  have hb_deg : b + φ.f a₀ ∈ B.deg h (m - h) :=
    Submodule.add_mem _ hdeg'.2 (φ.deg_le h (m - h) (by simpa using ha₀_deg))
  have hb0 : B.cls (b + φ.f a₀) hb_cyc = 0 := by
    have hm' : B.cls (b + φ.f a₀) hb_cyc ∈ B.Hdeg h (m - h) := B.cls_mem_Hdeg hb_cyc hb_deg
    rw [hB.Hdeg_eq_bot (by omega), Submodule.mem_bot] at hm'
    exact hm'
  obtain ⟨b', hb'⟩ := (B.cls_eq_zero_iff_exists _ hb_cyc).mp hb0
  rw [Submodule.mem_bot, (cone φ).cls_eq_zero_iff_exists]
  refine ⟨(-a₀, b'), ?_⟩
  rw [cone_d_apply]
  apply Prod.ext
  · simp [map_neg, ha₀]
  · simp only [map_neg, hb']
    abel

end QuotientBounds

/-! ### Square-cone isomorphism and multiexact `H_δ^j` injections (X 4195–4201) -/

section SquareConeInjection

variable {k : Type} [Field k]

/-- The chain map on mapping cones induced by a commutative square of chain maps. -/
def squareConeMap {A B A' B' : GComplex k} (φ : Hom A B) (φ' : Hom A' B')
    (u : Hom A A') (v : Hom B B') (hsq : ∀ x : A.V, v.f (φ.f x) = φ'.f (u.f x)) :
    Hom (cone φ) (cone φ') where
  f := LinearMap.prodMap u.f v.f
  comm := by
    refine LinearMap.ext fun ⟨a, b⟩ => ?_
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply]
    change (u.f ((cone φ).d (a, b)).1, v.f ((cone φ).d (a, b)).2) =
      (cone φ').d (u.f a, v.f b)
    rw [cone_d_apply, cone_d_apply]
    exact Prod.ext (by rw [map_neg, u.comm_apply])
      (by rw [map_add, hsq, v.comm_apply])
  deg_le := fun _ _ ⟨_, _⟩ ⟨ha, hb⟩ => ⟨u.deg_le _ _ ha, v.deg_le _ _ hb⟩

/-- Explicit chain isomorphism `cone (squareConeMap φ φ' u v) ≃ cone (squareConeMap u v φ φ')`
given by `((a, b), (a', b')) ↦ ((-a, a'), (b, b'))`, switching the horizontal and vertical
cone directions of a commutative square (used for the `j = -1` and `j = 0` cofiber transfers
of Paper X, lines 4199–4201). -/
def coneSquareConeMapTo {A B A' B' : GComplex k} (φ : Hom A B) (φ' : Hom A' B')
    (u : Hom A A') (v : Hom B B') (hsq : ∀ x : A.V, v.f (φ.f x) = φ'.f (u.f x)) :
    Hom (cone (squareConeMap φ φ' u v hsq))
      (cone (squareConeMap u v φ φ' fun x => (hsq x).symm)) where
  f :=
    { toFun := fun p => ((-p.1.1, p.2.1), (p.1.2, p.2.2))
      map_add' := fun _ _ => by simp; abel
      map_smul' := fun _ _ => by simp }
  comm := by
    refine LinearMap.ext fun ⟨⟨a, b⟩, ⟨a', b'⟩⟩ => ?_
    change ((-((cone (squareConeMap φ φ' u v hsq)).d ((a, b), (a', b'))).1.1,
        ((cone (squareConeMap φ φ' u v hsq)).d ((a, b), (a', b'))).2.1),
      (((cone (squareConeMap φ φ' u v hsq)).d ((a, b), (a', b'))).1.2,
        ((cone (squareConeMap φ φ' u v hsq)).d ((a, b), (a', b'))).2.2)) =
      (cone (squareConeMap u v φ φ' fun x => (hsq x).symm)).d ((-a, a'), (b, b'))
    simp only [squareConeMap]
    apply Prod.ext <;> apply Prod.ext
    · simp
    · simp; abel
    · simp; abel
    · simp; abel
  deg_le := fun h q ⟨⟨a, b⟩, ⟨a', b'⟩⟩ hmem => by
    rcases hmem with ⟨⟨ha, hb⟩, ⟨ha', hb'⟩⟩
    exact ⟨⟨neg_mem ha, ha'⟩, ⟨hb, hb'⟩⟩

/-- Inverse chain isomorphism to `coneSquareConeMapTo`. -/
def coneSquareConeMapFrom {A B A' B' : GComplex k} (φ : Hom A B) (φ' : Hom A' B')
    (u : Hom A A') (v : Hom B B') (hsq : ∀ x : A.V, v.f (φ.f x) = φ'.f (u.f x)) :
    Hom (cone (squareConeMap u v φ φ' fun x => (hsq x).symm))
      (cone (squareConeMap φ φ' u v hsq)) where
  f :=
    { toFun := fun p => ((-p.1.1, p.2.1), (p.1.2, p.2.2))
      map_add' := fun _ _ => by simp; abel
      map_smul' := fun _ _ => by simp }
  comm := by
    refine LinearMap.ext fun ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ => ?_
    change ((-((cone (squareConeMap u v φ φ' fun x => (hsq x).symm)).d ((a, a'), (b, b'))).1.1,
        ((cone (squareConeMap u v φ φ' fun x => (hsq x).symm)).d ((a, a'), (b, b'))).2.1),
      (((cone (squareConeMap u v φ φ' fun x => (hsq x).symm)).d ((a, a'), (b, b'))).1.2,
        ((cone (squareConeMap u v φ φ' fun x => (hsq x).symm)).d ((a, a'), (b, b'))).2.2)) =
      (cone (squareConeMap φ φ' u v hsq)).d ((-a, b), (a', b'))
    simp only [squareConeMap]
    apply Prod.ext <;> apply Prod.ext
    · simp
    · simp; abel
    · simp; abel
    · simp; abel
  deg_le := fun h q ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ hmem => by
    rcases hmem with ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩
    exact ⟨⟨neg_mem ha, hb⟩, ⟨ha', hb'⟩⟩

theorem coneSquareConeMapTo_bijective {A B A' B' : GComplex k} (φ : Hom A B) (φ' : Hom A' B')
    (u : Hom A A') (v : Hom B B') (hsq : ∀ x : A.V, v.f (φ.f x) = φ'.f (u.f x)) :
    Function.Bijective (coneSquareConeMapTo φ φ' u v hsq).f := by
  refine Function.bijective_iff_has_inverse.mpr ⟨(coneSquareConeMapFrom φ φ' u v hsq).f, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩
    change ((-(-a), b), (a', b')) = ((a, b), (a', b'))
    rw [neg_neg]
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
    change ((-(-a), a'), (b, b')) = ((a, a'), (b, b'))
    rw [neg_neg]

/-- `cone (squareConeMap φ φ' u v)` and `cone (squareConeMap u v φ φ')` satisfy identical
`CohGE` bounds. -/
theorem cone_squareConeMap_cohGE_iff {A B A' B' : GComplex k} (φ : Hom A B) (φ' : Hom A' B')
    (u : Hom A A') (v : Hom B B') (hsq : ∀ x : A.V, v.f (φ.f x) = φ'.f (u.f x)) (j : ℤ) :
    (cone (squareConeMap φ φ' u v hsq)).CohGE j ↔
      (cone (squareConeMap u v φ φ' fun x => (hsq x).symm)).CohGE j := by
  have hqi := (coneSquareConeMapTo φ φ' u v hsq).quasiIso_of_bijective
    (coneSquareConeMapTo_bijective φ φ' u v hsq)
  exact ⟨CohGE.of_surjective _ hqi.2, CohGE.of_injective _ hqi.1⟩

/-- **Upgrading a `CohGE` bound by one along an `H_δ^j`-injective map** (Paper X, lines
4195–4201): if `A` has `CohGE j`, `f : A → B` has `(cone f).CohGE j` (so `f` is injective on
`H_δ^j`), and `B.Hδ j = ⊥`, then `A` has `CohGE (j + 1)`. -/
theorem cohGE_succ_of_cone_cohGE {A B : GComplex k} (f : Hom A B) {j : ℤ}
    (hA : A.CohGE j) (hcone : (cone f).CohGE j) (hB : B.Hδ j = ⊥) : A.CohGE (j + 1) := by
  intro m hm
  by_cases hmj : m = j
  · subst hmj
    rw [eq_bot_iff]
    intro ξ hξ
    have h0 : f.mapH ξ = 0 := by
      have hm' := f.mapH_mem_Hδ hξ
      rw [hB, Submodule.mem_bot] at hm'
      exact hm'
    rw [Submodule.mem_bot]
    exact injective_of_cone_cohGE f hcone ξ hξ h0
  · exact hA m (by omega)

/-- **Transferring `δ = 0` concentration at `q = 0` along a map injective on `H_δ^0`**
(Paper X, lines 4195–4199): if `f : A → B` is injective on `H_δ^0` (for example because
`(cone f).CohGE 0`), and `B` is concentrated at `q = 0` on `δ = 0`, then so is `A`. -/
theorem boundary_of_Hδ_zero_injective {A B : GComplex k} (f : Hom A B)
    (hinj : ∀ ξ ∈ A.Hδ 0, f.mapH ξ = 0 → ξ = 0)
    (hB : ∀ h q : ℤ, h + q = 0 → q ≠ 0 → B.Hdeg h q = ⊥) :
    ∀ h q : ℤ, h + q = 0 → q ≠ 0 → A.Hdeg h q = ⊥ := by
  intro h q hhq hq
  rw [eq_bot_iff]
  intro ξ hξ
  have h0 : f.mapH ξ = 0 := by
    have hm := f.mapH_mem_Hdeg hξ
    rw [hB h q hhq hq, Submodule.mem_bot] at hm
    exact hm
  rw [Submodule.mem_bot]
  exact hinj ξ (A.Hdeg_le_Hδ hhq hξ) h0

/-- **One-step square-cone upgrade** (Paper X, lines 4199–4201): for a commutative square
`v ∘ φ = φ' ∘ u`, if `cone φ` has `CohGE j`, the comparison cone `cone (squareConeMap u v φ φ')`
has `CohGE j`, and `(cone φ').Hδ j = ⊥`, then `cone φ` has `CohGE (j + 1)`. -/
theorem cone_cohGE_succ_of_square {A B A' B' : GComplex k} (φ : Hom A B) (φ' : Hom A' B')
    (u : Hom A A') (v : Hom B B') (hsq : ∀ x : A.V, v.f (φ.f x) = φ'.f (u.f x)) {j : ℤ}
    (hφ : (cone φ).CohGE j)
    (hcomp : (cone (squareConeMap u v φ φ' fun x => (hsq x).symm)).CohGE j)
    (hφ' : (cone φ').Hδ j = ⊥) :
    (cone φ).CohGE (j + 1) :=
  cohGE_succ_of_cone_cohGE (squareConeMap φ φ' u v hsq) hφ
    ((cone_squareConeMap_cohGE_iff φ φ' u v hsq j).mpr hcomp) hφ'

/-- **Stage 1 (`j = -1 → 0`) of the placement-cofiber transfer** (Paper X, lines 4199–4200):
if `A`, `B`, `cone u`, and `cone v` all have `CohGE 0`, and `cone φ'` has `CohGE 0`, then
`cone φ` has `CohGE 0`. -/
theorem cone_cohGE_zero_of_square {A B A' B' : GComplex k} (φ : Hom A B) (φ' : Hom A' B')
    (u : Hom A A') (v : Hom B B') (hsq : ∀ x : A.V, v.f (φ.f x) = φ'.f (u.f x))
    (hA : A.CohGE 0) (hB : B.CohGE 0)
    (hu : (cone u).CohGE 0) (hv : (cone v).CohGE 0)
    (hφ' : (cone φ').CohGE 0) :
    (cone φ).CohGE 0 := by
  have hA' : A.CohGE (-1 + 1) := by rw [neg_add_cancel]; exact hA
  have hu' : (cone u).CohGE (-1 + 1) := by rw [neg_add_cancel]; exact hu
  have h1 : (cone φ).CohGE (-1) := cone_cohGE φ hA' (hB.mono (by omega))
  have h2 : (cone (squareConeMap u v φ φ' fun x => (hsq x).symm)).CohGE (-1) :=
    cone_cohGE _ hu' (hv.mono (by omega))
  have h3 : (cone φ).CohGE (-1 + 1) :=
    cone_cohGE_succ_of_square φ φ' u v hsq h1 h2 (hφ' (-1) (by omega))
  rwa [neg_add_cancel] at h3

/-- **Stage 2 (`j = 0 → 1`) of the placement-cofiber transfer** (Paper X, lines 4199–4201):
given `(cone φ).CohGE 0`, `(cone (squareConeMap u v φ φ')).CohGE 0` (obtained by applying
Stage 1 to the kernel/cokernel map), and `(cone φ').CohGE 1`, we conclude `(cone φ).CohGE 1`. -/
theorem cone_cohGE_one_of_square {A B A' B' : GComplex k} (φ : Hom A B) (φ' : Hom A' B')
    (u : Hom A A') (v : Hom B B') (hsq : ∀ x : A.V, v.f (φ.f x) = φ'.f (u.f x))
    (hφ : (cone φ).CohGE 0)
    (hcomp : (cone (squareConeMap u v φ φ' fun x => (hsq x).symm)).CohGE 0)
    (hφ' : (cone φ').CohGE 1) :
    (cone φ).CohGE 1 :=
  cone_cohGE_succ_of_square φ φ' u v hsq hφ hcomp (hφ' 0 (by omega))

end SquareConeInjection

end GComplex

/-! ### DG-categorical Hom and PlacementCofiber transfers (Proposition 7.2(2)–(3)) -/

namespace DGCat

variable {k : Type} [Field k]

/-- A dg functor intertwines `postcompHom` on Hom complexes. -/
theorem DGFunctor.map_postcompHom {A C : DGCat k} (F : A.DGFunctor C) (a : A.Obj)
    {b b' : A.Obj} (ι : (A.Hom b b').V) (hι : (A.Hom b b').d ι = 0)
    (hι_deg : ι ∈ (A.Hom b b').deg 0 0) (x : (A.Hom a b).V) :
    (DGCat.postcompHom _ (F.obj a) ((F.map b b').f ι) ((F.map b b').map_closed hι)
        ((F.map b b').deg_le 0 0 hι_deg)).f ((F.map a b).f x) =
      (F.map a b').f ((DGCat.postcompHom _ a ι hι hι_deg).f x) :=
  (F.map_comp a b b' x ι).symm

/-- A dg functor intertwines `precompHom` on Hom complexes. -/
theorem DGFunctor.map_precompHom {A C : DGCat k} (F : A.DGFunctor C) {a' a : A.Obj}
    (b : A.Obj) (π : (A.Hom a' a).V) (hπ : (A.Hom a' a).d π = 0)
    (hπ_deg : π ∈ (A.Hom a' a).deg 0 0) (x : (A.Hom a b).V) :
    (DGCat.precompHom _ (F.obj b) ((F.map a' a).f π) ((F.map a' a).map_closed hπ)
        ((F.map a' a).deg_le 0 0 hπ_deg)).f ((F.map a b).f x) =
      (F.map a' b).f ((DGCat.precompHom _ b π hπ hπ_deg).f x) :=
  (F.map_comp a' a b π x).symm

/-- **Two-argument Hom `H_δ^0`-injection from a covariant inclusion and contravariant
surjection into tensor powers** (Paper X, lines 4195–4199): given `ι : b → Pb` with
`(cone (postcomp ι)).CohGE 0` and `π : Pa → a` with `(cone (precomp π)).CohGE 0`, the
composite `Hom(a, b) → Hom(Pa, Pb)` is injective on `H_δ^0`. -/
theorem hom_Hδ_zero_injective_of_power_embeddings {C : DGCat k} {a b Pa Pb : C.Obj}
    (ι : (C.Hom b Pb).V) (hι : (C.Hom b Pb).d ι = 0) (hι_deg : ι ∈ (C.Hom b Pb).deg 0 0)
    (π : (C.Hom Pa a).V) (hπ : (C.Hom Pa a).d π = 0) (hπ_deg : π ∈ (C.Hom Pa a).deg 0 0)
    (hι_cone : (GComplex.cone (DGCat.postcompHom _ a ι hι hι_deg)).CohGE 0)
    (hπ_cone : (GComplex.cone (DGCat.precompHom _ Pb π hπ hπ_deg)).CohGE 0) :
    ∀ ξ ∈ (C.Hom a b).Hδ 0,
      ((DGCat.precompHom _ Pb π hπ hπ_deg).comp (DGCat.postcompHom _ a ι hι hι_deg)).mapH ξ = 0 → ξ = 0 := by
  intro ξ hξ h0
  rw [GComplex.Hom.mapH_comp] at h0
  have h1 : (DGCat.postcompHom _ a ι hι hι_deg).mapH ξ = 0 :=
    GComplex.injective_of_cone_cohGE (DGCat.precompHom _ Pb π hπ hπ_deg) hπ_cone _
      ((DGCat.postcompHom _ a ι hι hι_deg).mapH_mem_Hδ hξ) h0
  exact GComplex.injective_of_cone_cohGE (DGCat.postcompHom _ a ι hι hι_deg) hι_cone ξ hξ h1

/-- **Faithful Proposition 7.2(2) (`SimpleLabels`) from padding quotients and power
embeddings** (Paper X, lines 4178–4201): unlike `PureLabelCutTensorModel`, this requires no
`CutComplexTensorModel` on the pure-label Hom complexes themselves. It derives `boundary`
(`δ = 0` concentration at `q = 0`) from `H_δ^0`-injective comparison into power-level
`PlanarBounds`, `lower` from `CohGE 0` (e.g. padding quotients), and `scalar`/`orthogonal`
from the `(0, 0)` Hom ranks. -/
theorem SimpleLabels.ofPowerComparison {C : DGCat k} {γ ι : Type} {gen : γ → C.Obj}
    {L : ι → C.Obj} (P : C.PlanarBounds gen)
    (lower : ∀ μ ν, (C.Hom (L μ) (L ν)).CohGE 0)
    (powerEmbed : ∀ μ ν, ∃ (a b : γ) (f : GComplex.Hom (C.Hom (L μ) (L ν)) (C.Hom (gen a) (gen b))),
      ∀ ξ ∈ (C.Hom (L μ) (L ν)).Hδ 0, f.mapH ξ = 0 → ξ = 0)
    (scalar : ∀ μ, (C.Hom (L μ) (L μ)).Hdeg 0 0 =
      Submodule.span k {(C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ))})
    (id_ne_zero : ∀ μ, (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0)
    (orthogonal : ∀ μ ν, μ ≠ ν → (C.Hom (L μ) (L ν)).Hdeg 0 0 = ⊥) :
    C.SimpleLabels L where
  lower := lower
  boundary μ ν h q hhq hq := by
    obtain ⟨a, b, f, hinj⟩ := powerEmbed μ ν
    exact GComplex.boundary_of_Hδ_zero_injective f hinj (P.boundary a b) h q hhq hq
  scalar := scalar
  id_ne_zero := id_ne_zero
  orthogonal := orthogonal

/-- **Faithful Proposition 7.2(2) + `QuantumSemiorthogonal` from padding quotients and
power embeddings**: when `C.Hom (L μ) (L ν)` also satisfies `CohHLE 0` (from the padding
quotient `Subcomplex.quotient_cohHLE`), pure labels satisfy both `PlanarBounds` and
`QuantumSemiorthogonal`. -/
theorem PlanarBounds.ofPowerComparison {C : DGCat k} {γ ι : Type} {gen : γ → C.Obj}
    {L : ι → C.Obj} (P : C.PlanarBounds gen)
    (upper : ∀ μ ν, (C.Hom (L μ) (L ν)).CohHLE 0)
    (lower : ∀ μ ν, (C.Hom (L μ) (L ν)).CohGE 0)
    (powerEmbed : ∀ μ ν, ∃ (a b : γ) (f : GComplex.Hom (C.Hom (L μ) (L ν)) (C.Hom (gen a) (gen b))),
      ∀ ξ ∈ (C.Hom (L μ) (L ν)).Hδ 0, f.mapH ξ = 0 → ξ = 0) :
    C.PlanarBounds L where
  upper := upper
  lower := lower
  boundary μ ν h q hhq hq := by
    obtain ⟨a, b, f, hinj⟩ := powerEmbed μ ν
    exact GComplex.boundary_of_Hδ_zero_injective f hinj (P.boundary a b) h q hhq hq

/-- **Faithful Proposition 7.2(3) (`PlacementCofiber`) transfer from powers to pure labels**
(Paper X, lines 4199–4201): if `F : A → C` has `PlacementCofiber` (`CohGE 1`) on `power`
objects, and every pair of `pure` objects admits a two-argument comparison (`postcomp ι`
followed by `precomp π`) into `power` objects whose kernel/cokernel complexes have `CohGE 0`
in both `A` and `C` and satisfy the Stage-1 cofiber bound `CohGE 0`, then `F` satisfies
`PlacementCofiber F pure`. -/
theorem PlacementCofiber.ofPowerComparison {A C : DGCat k} (F : A.DGFunctor C)
    {power pure : A.Obj → Prop}
    (hPow : PlacementCofiber F power)
    (hHomA : ∀ a b, pure a → pure b → (A.Hom a b).CohGE 0)
    (hHomC : ∀ a b, pure a → pure b → (C.Hom (F.obj a) (F.obj b)).CohGE 0)
    (hEmbed : ∀ a b, pure a → pure b →
      ∃ (pa pb : A.Obj), power pa ∧ power pb ∧
        ∃ (u : GComplex.Hom (A.Hom a b) (A.Hom pa pb))
          (v : GComplex.Hom (C.Hom (F.obj a) (F.obj b)) (C.Hom (F.obj pa) (F.obj pb)))
          (hsq : ∀ x, v.f ((F.map a b).f x) = (F.map pa pb).f (u.f x)),
          (GComplex.cone u).CohGE 0 ∧
          (GComplex.cone v).CohGE 0 ∧
          (GComplex.cone (GComplex.squareConeMap u v (F.map a b) (F.map pa pb)
            fun x => (hsq x).symm)).CohGE 0) :
    PlacementCofiber F pure where
  cofiber a b ha hb := by
    obtain ⟨pa, pb, hpa, hpb, u, v, hsq, hu, hv, hcomp⟩ := hEmbed a b ha hb
    have h0 : (GComplex.cone (F.map a b)).CohGE 0 :=
      GComplex.cone_cohGE_zero_of_square (F.map a b) (F.map pa pb) u v hsq
        (hHomA a b ha hb) (hHomC a b ha hb) hu hv
        ((hPow.cofiber pa pb hpa hpb).mono (by omega))
    exact GComplex.cone_cohGE_one_of_square (F.map a b) (F.map pa pb) u v hsq
      h0 hcomp (hPow.cofiber pa pb hpa hpb)

/-- **Bootstrap Proposition 7.2(3) (`PlacementCofiber`) from powers to a class of labels
closed under covariant embedding cokernels and contravariant surjection kernels**
(Paper X, lines 4195–4201):
*"If a multiexact Hom or cofiber construction has lower bound `j`, its `H_δ^j` injects into
that for powers, one argument at a time, by a surjection onto a contravariant input and an
inclusion of a covariant input. ... For the placement cofiber, both complexes already have
bound zero, so begin at `j = -1`, then apply the argument at `j = 0`."*

Unlike `PlacementCofiber.ofPowerComparison`, the Stage-1 cofiber bound on the kernel/cokernel
is discharged automatically by running the two-argument `j = -1 → 0` pass uniformly over
`cls` before running the `j = 0 → 1` pass. -/
theorem PlacementCofiber.ofPowerResolutions {A C : DGCat k} (F : A.DGFunctor C)
    {power cls : A.Obj → Prop}
    (hPow : PlacementCofiber F power)
    (hPowCls : ∀ p, power p → cls p)
    (hHomA : ∀ a b, cls a → cls b → (A.Hom a b).CohGE 0)
    (hHomC : ∀ a b, cls a → cls b → (C.Hom (F.obj a) (F.obj b)).CohGE 0)
    (covEmbed : ∀ a b, cls a → cls b →
      ∃ (pb kb : A.Obj), power pb ∧ cls kb ∧
        ∃ (ι : (A.Hom b pb).V) (hι : (A.Hom b pb).d ι = 0)
          (hι_deg : ι ∈ (A.Hom b pb).deg 0 0),
          (GComplex.cone (DGCat.postcompHom _ a ι hι hι_deg)).CohGE 0 ∧
          (GComplex.cone (DGCat.postcompHom _ (F.obj a) ((F.map b pb).f ι)
            ((F.map b pb).map_closed hι) ((F.map b pb).deg_le 0 0 hι_deg))).CohGE 0 ∧
          ∀ j : ℤ, (GComplex.cone (F.map a kb)).CohGE j →
            (GComplex.cone (GComplex.squareConeMap
              (DGCat.postcompHom _ a ι hι hι_deg)
              (DGCat.postcompHom _ (F.obj a) ((F.map b pb).f ι)
                ((F.map b pb).map_closed hι) ((F.map b pb).deg_le 0 0 hι_deg))
              (F.map a b) (F.map a pb)
              fun x => (F.map_postcompHom a ι hι hι_deg x).symm)).CohGE j)
    (contraSurj : ∀ a b, cls a → cls b →
      ∃ (pa ka : A.Obj), power pa ∧ cls ka ∧
        ∃ (π : (A.Hom pa a).V) (hπ : (A.Hom pa a).d π = 0)
          (hπ_deg : π ∈ (A.Hom pa a).deg 0 0),
          (GComplex.cone (DGCat.precompHom _ b π hπ hπ_deg)).CohGE 0 ∧
          (GComplex.cone (DGCat.precompHom _ (F.obj b) ((F.map pa a).f π)
            ((F.map pa a).map_closed hπ) ((F.map pa a).deg_le 0 0 hπ_deg))).CohGE 0 ∧
          ∀ j : ℤ, (GComplex.cone (F.map ka b)).CohGE j →
            (GComplex.cone (GComplex.squareConeMap
              (DGCat.precompHom _ b π hπ hπ_deg)
              (DGCat.precompHom _ (F.obj b) ((F.map pa a).f π)
                ((F.map pa a).map_closed hπ) ((F.map pa a).deg_le 0 0 hπ_deg))
              (F.map a b) (F.map pa b)
              fun x => (F.map_precompHom b π hπ hπ_deg x).symm)).CohGE j) :
    PlacementCofiber F cls where
  cofiber := by
    -- Stage 1a (j = -1 → 0, covariant argument, contravariant input a power):
    have stage1a : ∀ a b, power a → cls b → (GComplex.cone (F.map a b)).CohGE 0 := by
      intro a b ha hb
      obtain ⟨pb, kb, hpb, -, ι, hι, hι_deg, hu, hv, -⟩ := covEmbed a b (hPowCls a ha) hb
      exact GComplex.cone_cohGE_zero_of_square (F.map a b) (F.map a pb)
        (DGCat.postcompHom _ a ι hι hι_deg)
        (DGCat.postcompHom _ (F.obj a) ((F.map b pb).f ι)
          ((F.map b pb).map_closed hι) ((F.map b pb).deg_le 0 0 hι_deg))
        (F.map_postcompHom a ι hι hι_deg)
        (hHomA a b (hPowCls a ha) hb) (hHomC a b (hPowCls a ha) hb)
        hu hv ((hPow.cofiber a pb ha hpb).mono (by omega))
    -- Stage 1b (j = -1 → 0, contravariant argument, all pairs in cls):
    have stage1 : ∀ a b, cls a → cls b → (GComplex.cone (F.map a b)).CohGE 0 := by
      intro a b ha hb
      obtain ⟨pa, ka, hpa, -, π, hπ, hπ_deg, hu, hv, -⟩ := contraSurj a b ha hb
      exact GComplex.cone_cohGE_zero_of_square (F.map a b) (F.map pa b)
        (DGCat.precompHom _ b π hπ hπ_deg)
        (DGCat.precompHom _ (F.obj b) ((F.map pa a).f π)
          ((F.map pa a).map_closed hπ) ((F.map pa a).deg_le 0 0 hπ_deg))
        (F.map_precompHom b π hπ hπ_deg)
        (hHomA a b ha hb) (hHomC a b ha hb)
        hu hv (stage1a pa b hpa hb)
    -- Stage 2a (j = 0 → 1, covariant argument, contravariant input a power):
    have stage2a : ∀ a b, power a → cls b → (GComplex.cone (F.map a b)).CohGE 1 := by
      intro a b ha hb
      obtain ⟨pb, kb, hpb, hkb, ι, hι, hι_deg, -, -, hcomp⟩ := covEmbed a b (hPowCls a ha) hb
      exact GComplex.cone_cohGE_one_of_square (F.map a b) (F.map a pb)
        (DGCat.postcompHom _ a ι hι hι_deg)
        (DGCat.postcompHom _ (F.obj a) ((F.map b pb).f ι)
          ((F.map b pb).map_closed hι) ((F.map b pb).deg_le 0 0 hι_deg))
        (F.map_postcompHom a ι hι hι_deg)
        (stage1 a b (hPowCls a ha) hb)
        (hcomp 0 (stage1 a kb (hPowCls a ha) hkb))
        (hPow.cofiber a pb ha hpb)
    -- Stage 2b (j = 0 → 1, contravariant argument, all pairs in cls):
    intro a b ha hb
    obtain ⟨pa, ka, hpa, hka, π, hπ, hπ_deg, -, -, hcomp⟩ := contraSurj a b ha hb
    exact GComplex.cone_cohGE_one_of_square (F.map a b) (F.map pa b)
      (DGCat.precompHom _ b π hπ hπ_deg)
      (DGCat.precompHom _ (F.obj b) ((F.map pa a).f π)
        ((F.map pa a).map_closed hπ) ((F.map pa a).deg_le 0 0 hπ_deg))
      (F.map_precompHom b π hπ hπ_deg)
      (stage1 a b ha hb)
      (hcomp 0 (stage1 ka b hka hb))
      (stage2a pa b hpa hb)

end DGCat

end ExoticS4
