/-
Neutral rooted sewing, charge-zero sign-invariant descent, root projector splitting,
and bank-local sweep placement assembly (C8/C10; X l.2491–3070, F l.254–266, 2467–2496,
3227–3486).
-/
import ExoticS4.Paper.NeutralSewing.CyclicPage
import ExoticS4.Paper.NeutralSewing.NeutralSector
import ExoticS4.Paper.NeutralSewing.RootDescent
import ExoticS4.Paper.NeutralSewing.RootProjectors
import ExoticS4.Paper.NeutralSewing.SweepPlacement

/-!
# Neutral Sewing Assembly

This module assembles the algebraic and homological components of neutral rooted sewing
(nodes C8/C10; Paper X l.2491–3070; Paper F l.254–266, 2467–2496, 3227–3486):

1. **`NeutralDescentPackage` (Charge-zero sign-invariant descent, X l.3016–3070)**:
   Over any commutative ring (in particular any field) `k` with `Invertible (2 : k)`, we bundle
   explicit bigraded chain isomorphisms (`BigradedChainIso`) and compose
   `RootPresentation.descent_bijective` (`RootDescent`) with
   `zeroSectorInvariants_toNeutral_bijective` (`NeutralSector`) to construct the explicit
   bigraded chain isomorphism `C ≃ (Wgraded 0)^{sign} ≃ neutral` and the induced bigraded
   cohomology equivalence `C.H ≃ₗ[k] neutral.H` preserving `Hdeg h q`, `Hδ n`, `CohGE`, and
   `CohHLE`. Given `Invertible (2 : k)` and `RootPresentation`, we also construct the chain
   retraction, cohomology splitting, and `NeutralDescentPackage` on the neutral subcomplex of `C`.
2. **`RootProjectorSplitting` (Trace-free transport projectors & neutral projection agreement,
   X l.2491–2504; F l.3227–3234, 3318–3347)**:
   Lifts `RootProjectors.traceFreeTransport_sq` and its positive/negative idempotents
   `positiveWeight` to direct-sum decompositions of modules and bigraded cohomology spaces with
   commuting left/right trace-free actions, proves the exact four-way and diagonal/anti-diagonal
   splittings and transport eigenvalue equations, lifts `nilpotentRootSigns` to module splittings,
   and proves exact equality between the finite-product sign-averaging idempotent projector and
   the sign-invariant neutral subcomplex `M.neutralSubcomplex`.
3. **`BankSweepNeutralBridge` (Cyclic page, appended Hom bar, sweep placement, and interface
   charge bridge, X l.2675–2792, 2874–3070; F l.254–266, 2467–2496)**:
   Combines `CyclicPage.pageCoefficient`, `AppendedHom.HomReading`, `SweepPlacement`, and
   `InterfaceCharge` to transport `CohGE` and `CohHLE` bounds, sweep regularity/vanishing,
   band-morphism balancing, and neutral charge-zero grading across bank-local sweep readings on
   appended Hom bars and into the descended neutral sewing model.
-/

noncomputable section

namespace ExoticS4.NeutralSewing

open ExoticS4 DGCat GComplex TensorProduct

/-! ## Section 1: Bigraded chain isomorphisms and `NeutralDescentPackage` -/

section BigradedIso

variable {k : Type} [CommRing k]

/-- An explicit bigraded chain isomorphism between two `GComplex k` objects, recording mutually
inverse degree-preserving chain maps. -/
structure BigradedChainIso (A B : GComplex k) where
  /-- The forward bigraded chain map. -/
  toHom : GComplex.Hom A B
  /-- The inverse bigraded chain map. -/
  invHom : GComplex.Hom B A
  /-- Left inverse identity on underlying chains. -/
  leftInv : ∀ x : A.V, invHom.f (toHom.f x) = x
  /-- Right inverse identity on underlying chains. -/
  rightInv : ∀ y : B.V, toHom.f (invHom.f y) = y

namespace BigradedChainIso

variable {A B C : GComplex k}

/-- The identity bigraded chain isomorphism. -/
def refl (A : GComplex k) : BigradedChainIso A A where
  toHom := GComplex.Hom.id A
  invHom := GComplex.Hom.id A
  leftInv _ := rfl
  rightInv _ := rfl

/-- The inverse of a bigraded chain isomorphism. -/
def symm (e : BigradedChainIso A B) : BigradedChainIso B A where
  toHom := e.invHom
  invHom := e.toHom
  leftInv := e.rightInv
  rightInv := e.leftInv

/-- Composition of two bigraded chain isomorphisms. -/
def trans (e₁ : BigradedChainIso A B) (e₂ : BigradedChainIso B C) : BigradedChainIso A C where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  leftInv x := by
    change e₁.invHom.f (e₂.invHom.f (e₂.toHom.f (e₁.toHom.f x))) = x
    rw [e₂.leftInv, e₁.leftInv]
  rightInv z := by
    change e₂.toHom.f (e₁.toHom.f (e₁.invHom.f (e₂.invHom.f z))) = z
    rw [e₁.rightInv, e₂.rightInv]

/-- Construct a bigraded chain isomorphism from any bijective bigraded chain map via
`GComplex.Hom.inverse`. -/
def ofBijective (φ : GComplex.Hom A B) (hφ : Function.Bijective φ.f) : BigradedChainIso A B where
  toHom := φ
  invHom := φ.inverse hφ
  leftInv := φ.inverse_apply hφ
  rightInv := φ.apply_inverse hφ

/-- The forward map of a bigraded chain isomorphism is bijective on chains. -/
theorem toHom_bijective (e : BigradedChainIso A B) : Function.Bijective e.toHom.f :=
  ⟨Function.LeftInverse.injective e.leftInv, Function.RightInverse.surjective e.rightInv⟩

/-- The inverse map of a bigraded chain isomorphism is bijective on chains. -/
theorem invHom_bijective (e : BigradedChainIso A B) : Function.Bijective e.invHom.f :=
  e.symm.toHom_bijective

/-- The underlying `k`-linear equivalence of total chain modules. -/
def toLinearEquiv (e : BigradedChainIso A B) : A.V ≃ₗ[k] B.V :=
  LinearEquiv.ofLinearMap e.toHom.f e.invHom.f
    (LinearMap.ext e.rightInv) (LinearMap.ext e.leftInv)

/-- The induced `k`-linear equivalence on each bidegree `(h, q)` chain summand. -/
def degEquiv (e : BigradedChainIso A B) (h q : ℤ) : A.deg h q ≃ₗ[k] B.deg h q :=
  LinearEquiv.ofLinearMap
    (e.toHom.f.restrict (p := A.deg h q) (q := B.deg h q) fun _ hx => e.toHom.deg_le h q hx)
    (e.invHom.f.restrict (p := B.deg h q) (q := A.deg h q) fun _ hy => e.invHom.deg_le h q hy)
    (LinearMap.ext fun y => Subtype.ext (e.rightInv y.val))
    (LinearMap.ext fun x => Subtype.ext (e.leftInv x.val))

/-- The left inverse identity on total cohomology. -/
theorem mapH_leftInv (e : BigradedChainIso A B) (ξ : A.H) :
    e.invHom.mapH (e.toHom.mapH ξ) = ξ := by
  rw [← GComplex.Hom.mapH_comp,
    GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id A) e.leftInv, GComplex.Hom.mapH_id]

/-- The right inverse identity on total cohomology. -/
theorem mapH_rightInv (e : BigradedChainIso A B) (η : B.H) :
    e.toHom.mapH (e.invHom.mapH η) = η := by
  rw [← GComplex.Hom.mapH_comp,
    GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id B) e.rightInv, GComplex.Hom.mapH_id]

/-- The induced `k`-linear equivalence on total cohomology `A.H ≃ₗ[k] B.H`. -/
def cohomologyEquiv (e : BigradedChainIso A B) : A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofLinearMap e.toHom.mapH e.invHom.mapH
    (LinearMap.ext e.mapH_rightInv) (LinearMap.ext e.mapH_leftInv)

/-- Evaluating `cohomologyEquiv` applies `toHom.mapH`. -/
theorem cohomologyEquiv_apply (e : BigradedChainIso A B) (ξ : A.H) :
    e.cohomologyEquiv ξ = e.toHom.mapH ξ := rfl

/-- Evaluating `cohomologyEquiv.symm` applies `invHom.mapH`. -/
theorem cohomologyEquiv_symm_apply (e : BigradedChainIso A B) (η : B.H) :
    e.cohomologyEquiv.symm η = e.invHom.mapH η := rfl

/-- The forward map is a quasi-isomorphism. -/
theorem toHom_quasiIso (e : BigradedChainIso A B) : e.toHom.QuasiIso :=
  ⟨Function.LeftInverse.injective e.mapH_leftInv, Function.RightInverse.surjective e.mapH_rightInv⟩

/-- The inverse map is a quasi-isomorphism. -/
theorem invHom_quasiIso (e : BigradedChainIso A B) : e.invHom.QuasiIso :=
  e.symm.toHom_quasiIso

/-- Bigraded chain isomorphic complexes are quasi-isomorphic. -/
theorem quasiIsomorphic (e : BigradedChainIso A B) : GComplex.QuasiIsomorphic A B :=
  ⟨A, GComplex.Hom.id A, e.toHom,
    GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id, e.toHom_quasiIso⟩

/-- The induced `k`-linear equivalence on each bidegree `(h, q)` cohomology group `Hdeg h q`. -/
def hdegEquiv (e : BigradedChainIso A B) (h q : ℤ) : A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  LinearEquiv.ofLinearMap
    (e.toHom.mapH.restrict (p := A.Hdeg h q) (q := B.Hdeg h q) fun _ hx =>
      e.toHom.mapH_mem_Hdeg hx)
    (e.invHom.mapH.restrict (p := B.Hdeg h q) (q := A.Hdeg h q) fun _ hy =>
      e.invHom.mapH_mem_Hdeg hy)
    (LinearMap.ext fun y => Subtype.ext (e.mapH_rightInv y.val))
    (LinearMap.ext fun x => Subtype.ext (e.mapH_leftInv x.val))

/-- Evaluating `hdegEquiv` applies `toHom.mapH` on the underlying class. -/
theorem hdegEquiv_apply (e : BigradedChainIso A B) (h q : ℤ) (ξ : A.Hdeg h q) :
    (e.hdegEquiv h q ξ).val = e.toHom.mapH ξ.val := rfl

/-- The induced `k`-linear equivalence on each diagonal degree cohomology group `Hδ n`. -/
def hδEquiv (e : BigradedChainIso A B) (n : ℤ) : A.Hδ n ≃ₗ[k] B.Hδ n :=
  LinearEquiv.ofLinearMap
    (e.toHom.mapH.restrict (p := A.Hδ n) (q := B.Hδ n) fun _ hx => e.toHom.mapH_mem_Hδ hx)
    (e.invHom.mapH.restrict (p := B.Hδ n) (q := A.Hδ n) fun _ hy => e.invHom.mapH_mem_Hδ hy)
    (LinearMap.ext fun y => Subtype.ext (e.mapH_rightInv y.val))
    (LinearMap.ext fun x => Subtype.ext (e.mapH_leftInv x.val))

/-- Vanishing of `Hdeg h q` is preserved across a bigraded chain isomorphism. -/
theorem Hdeg_eq_bot_iff (e : BigradedChainIso A B) (h q : ℤ) :
    A.Hdeg h q = ⊥ ↔ B.Hdeg h q = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (e.hdegEquiv h q).toEquiv.subsingleton_congr

/-- Vanishing of `Hδ n` is preserved across a bigraded chain isomorphism. -/
theorem Hδ_eq_bot_iff (e : BigradedChainIso A B) (n : ℤ) :
    A.Hδ n = ⊥ ↔ B.Hδ n = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (e.hδEquiv n).toEquiv.subsingleton_congr

/-- The diagonal lower bound `CohGE n` is preserved across a bigraded chain isomorphism. -/
theorem cohGE_iff (e : BigradedChainIso A B) (n : ℤ) : A.CohGE n ↔ B.CohGE n :=
  ⟨fun hA m hm => (e.Hδ_eq_bot_iff m).mp (hA m hm),
    fun hB m hm => (e.Hδ_eq_bot_iff m).mpr (hB m hm)⟩

/-- The homological upper bound `CohHLE n` is preserved across a bigraded chain isomorphism. -/
theorem cohHLE_iff (e : BigradedChainIso A B) (n : ℤ) : A.CohHLE n ↔ B.CohHLE n :=
  ⟨fun hA h q hh => (e.Hdeg_eq_bot_iff h q).mp (hA h q hh),
    fun hB h q hh => (e.Hdeg_eq_bot_iff h q).mpr (hB h q hh)⟩

/-- Over a field, a bigraded chain isomorphism preserves the `finrank` of every `Hdeg h q`. -/
theorem finrank_Hdeg {K : Type} [Field K] {P Q : GComplex K}
    (e : BigradedChainIso P Q) (h q : ℤ) :
    Module.finrank K ↥(P.Hdeg h q) = Module.finrank K ↥(Q.Hdeg h q) :=
  (e.hdegEquiv h q).finrank_eq

end BigradedChainIso

end BigradedIso

section NeutralDescent

variable {k : Type} [CommRing k]

/-- A root presentation of the charge-zero sector `M.sector 0` of a `RootedModel` as a multi-root
extension `S ⊗[k] C` compatible with the restricted sign involutions `M.zeroSign`
(X l.3046–3070; F l.3469–3486). -/
structure ZeroSectorRootPresentation {S : Type} [CommRing S] [Algebra k S]
    (M : RootedModel k) [DecidableEq M.PageCut] {D : M.PageCut ⊕ Fin 4 → k}
    (R : MultiRootExt k S D) (C : GComplex k) where
  /-- The identification of the charge-zero sector with `S ⊗[k] C`. -/
  equiv : GComplex.Hom (M.sector 0) (R.complex C)
  /-- Bijectivity of the identification on chains. -/
  bijective : Function.Bijective equiv.f
  /-- Compatibility of the restricted root signs with `R.sign`. -/
  signComm : ∀ s x, equiv.f ((M.zeroSign s).f x) = R.sign s (equiv.f x)

namespace ZeroSectorRootPresentation

variable {S : Type} [CommRing S] [Algebra k S]
  {M : RootedModel k} [DecidableEq M.PageCut] {D : M.PageCut ⊕ Fin 4 → k}
  {R : MultiRootExt k S D} {C : GComplex k}

/-- The chain descent map `C → (Wgraded 0)^{sign}` for a zero-sector root presentation. -/
def descent (P : ZeroSectorRootPresentation M R C) :
    GComplex.Hom C M.zeroSectorInvariants.complex :=
  descentHom R C M.zeroSign P.equiv P.bijective P.signComm

/-- With `2` a unit, the zero-sector descent map is a bijection on chains. -/
theorem descent_bijective (P : ZeroSectorRootPresentation M R C) (h2 : IsUnit (2 : k)) :
    Function.Bijective P.descent.f :=
  descentHom_bijective R C M.zeroSign P.equiv P.bijective P.signComm h2

/-- With `Invertible (2 : k)`, the zero-sector descent is an explicit bigraded chain
isomorphism `C ≃ (Wgraded 0)^{sign}`. -/
def toZeroSectorIso [Invertible (2 : k)] (P : ZeroSectorRootPresentation M R C) :
    BigradedChainIso C M.zeroSectorInvariants.complex :=
  BigradedChainIso.ofBijective P.descent (P.descent_bijective (isUnit_of_invertible (2 : k)))

end ZeroSectorRootPresentation

namespace RootedModel

/-- The explicit bigraded chain isomorphism `(Wgraded 0)^{sign} ≃ M.neutral` built from
`NeutralSector.zeroSectorInvariants_toNeutral_bijective` (X l.3016–3070). -/
def zeroSectorToNeutralIso (M : RootedModel k) :
    BigradedChainIso M.zeroSectorInvariants.complex M.neutral where
  toHom := M.sectorToNeutral
  invHom := M.neutralToSector
  leftInv := M.neutralToSector_sectorToNeutral
  rightInv := M.sectorToNeutral_neutralToSector

/-- The forward map of `zeroSectorToNeutralIso` is bijective by `NeutralSector`. -/
theorem zeroSectorToNeutralIso_bijective (M : RootedModel k) :
    Function.Bijective M.zeroSectorToNeutralIso.toHom.f :=
  zeroSectorInvariants_toNeutral_bijective M.sector M.sign M.sign_zeroSector

/-- When every sign-invariant chain of `M.rooted` already has total quotient charge zero, the
neutral projection identifies `M.unrooted` with `M.neutral` as bigraded complexes. -/
def unrootedToNeutralIso (M : RootedModel k)
    (hNeutral : ∀ z : M.unrooted.V, M.project.f z.val = z.val) :
    BigradedChainIso M.unrooted M.neutral where
  toHom := M.projectNeutral
  invHom := M.inclNeutral
  leftInv z := Subtype.ext (hNeutral z)
  rightInv := M.project_include

/-- Given `M : RootedModel k`, the neutral subcomplex `M.neutral` is a chain retract of
`M.unrooted`, hence inherits every diagonal lower bound `CohGE n`. -/
theorem cohGE_neutral_of_unrooted (M : RootedModel k) {n : ℤ} (hU : M.unrooted.CohGE n) :
    M.neutral.CohGE n :=
  GComplex.CohGE.of_surjective M.projectNeutral
    (Function.RightInverse.surjective fun ξ => by
      rw [← GComplex.Hom.mapH_comp,
        GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id M.neutral) M.project_include,
        GComplex.Hom.mapH_id])
    hU

/-- Given `M : RootedModel k`, the neutral subcomplex `M.neutral` inherits every homological
upper bound `CohHLE n` from `M.unrooted`. -/
theorem cohHLE_neutral_of_unrooted (M : RootedModel k) {n : ℤ} (hU : M.unrooted.CohHLE n) :
    M.neutral.CohHLE n := by
  intro h q hh
  rw [eq_bot_iff]
  intro ξ hξ
  have hinc : M.inclNeutral.mapH ξ ∈ M.unrooted.Hdeg h q := M.inclNeutral.mapH_mem_Hdeg hξ
  rw [hU h q hh, Submodule.mem_bot] at hinc
  have hret : M.projectNeutral.mapH (M.inclNeutral.mapH ξ) = ξ := by
    rw [← GComplex.Hom.mapH_comp,
      GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id M.neutral) M.project_include,
      GComplex.Hom.mapH_id]
  rw [Submodule.mem_bot, ← hret, hinc, map_zero]

namespace RootPresentation

variable {S : Type} [CommRing S] [Algebra k S]
  {M : RootedModel k} [DecidableEq M.PageCut] {D : M.PageCut ⊕ Fin 4 → k}
  {R : MultiRootExt k S D} {C : GComplex k}

/-- With `Invertible (2 : k)`, `RootPresentation.descent_bijective` gives an explicit bigraded
chain isomorphism `C ≃ M.unrooted` (X l.3052–3070). -/
def unrootedIso [Invertible (2 : k)] (P : RootPresentation M R C) :
    BigradedChainIso C M.unrooted :=
  BigradedChainIso.ofBijective P.descent (P.descent_bijective (isUnit_of_invertible (2 : k)))

/-- The canonical chain retraction `C → M.neutral` obtained by composing descent with the neutral
charge-zero projection. -/
def toNeutralRetract (P : RootPresentation M R C) : GComplex.Hom C M.neutral :=
  M.projectNeutral.comp P.descent

/-- The canonical chain section `M.neutral → C` obtained by ascending the neutral inclusion back to
`C`. -/
def fromNeutralSection [Invertible (2 : k)] (P : RootPresentation M R C) :
    GComplex.Hom M.neutral C :=
  P.unrootedIso.invHom.comp M.inclNeutral

/-- `toNeutralRetract` is a left inverse to `fromNeutralSection` on chains. -/
theorem toNeutralRetract_fromNeutralSection [Invertible (2 : k)]
    (P : RootPresentation M R C) (x : M.neutral.V) :
    P.toNeutralRetract.f (P.fromNeutralSection.f x) = x := by
  change M.projectNeutral.f (P.unrootedIso.toHom.f (P.unrootedIso.invHom.f (M.inclNeutral.f x))) =
    x
  rw [P.unrootedIso.rightInv, M.project_include]

/-- The induced charge-zero chain idempotent on `C` corresponding to `M.inclNeutral ∘
M.projectNeutral` under descent. -/
def neutralIdempotent [Invertible (2 : k)] (P : RootPresentation M R C) : GComplex.Hom C C :=
  P.fromNeutralSection.comp P.toNeutralRetract

/-- The induced neutral projector on `C` is idempotent on chains. -/
theorem neutralIdempotent_idem [Invertible (2 : k)] (P : RootPresentation M R C) (x : C.V) :
    P.neutralIdempotent.f (P.neutralIdempotent.f x) = P.neutralIdempotent.f x := by
  change P.fromNeutralSection.f
    (P.toNeutralRetract.f (P.fromNeutralSection.f (P.toNeutralRetract.f x))) =
    P.fromNeutralSection.f (P.toNeutralRetract.f x)
  rw [P.toNeutralRetract_fromNeutralSection]

/-- The charge-zero subcomplex of `C` cut out by `neutralIdempotent`. -/
def neutralSubcomplex [Invertible (2 : k)] (P : RootPresentation M R C) : GComplex.Subcomplex C :=
  fixedSubcomplex fun _ : Unit => P.neutralIdempotent

/-- Given `Invertible (2 : k)` and `P : RootPresentation M R C`, every diagonal lower bound
`CohGE n` on `C` descends to `M.neutral`. -/
theorem cohGE_neutral_of_cohGE [Invertible (2 : k)] (P : RootPresentation M R C)
    {n : ℤ} (hC : C.CohGE n) : M.neutral.CohGE n :=
  M.cohGE_neutral_of_unrooted ((P.unrootedIso.cohGE_iff n).mp hC)

/-- Given `Invertible (2 : k)` and `P : RootPresentation M R C`, every homological upper bound
`CohHLE n` on `C` descends to `M.neutral`. -/
theorem cohHLE_neutral_of_cohHLE [Invertible (2 : k)] (P : RootPresentation M R C)
    {n : ℤ} (hC : C.CohHLE n) : M.neutral.CohHLE n :=
  M.cohHLE_neutral_of_unrooted ((P.unrootedIso.cohHLE_iff n).mp hC)

/-- Given `Invertible (2 : k)` and `P : RootPresentation M R C`, cohomology direct-sum splitting
`C.H ≃ₗ[k] M.neutral.H × ker(toNeutralRetract)` induced by the chain retraction
`P.toNeutralRetract` / `P.fromNeutralSection`. -/
def cohomologySplitting [Invertible (2 : k)] (P : RootPresentation M R C) :
    C.H ≃ₗ[k] M.neutral.H × LinearMap.ker P.toNeutralRetract.mapH := by
  have hret : ∀ η : M.neutral.H, P.toNeutralRetract.mapH (P.fromNeutralSection.mapH η) = η := by
    intro η
    rw [← GComplex.Hom.mapH_comp,
      GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id M.neutral)
        P.toNeutralRetract_fromNeutralSection,
      GComplex.Hom.mapH_id]
  let toFun : C.H →ₗ[k] M.neutral.H × LinearMap.ker P.toNeutralRetract.mapH :=
    P.toNeutralRetract.mapH.prod
      ((LinearMap.id - P.fromNeutralSection.mapH ∘ₗ P.toNeutralRetract.mapH).codRestrict
        (LinearMap.ker P.toNeutralRetract.mapH) fun ξ => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
            map_sub, hret, sub_self])
  let invFun : M.neutral.H × LinearMap.ker P.toNeutralRetract.mapH →ₗ[k] C.H :=
    P.fromNeutralSection.mapH.coprod (LinearMap.ker P.toNeutralRetract.mapH).subtype
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · refine LinearMap.ext fun ⟨η, ⟨ζ, hζ⟩⟩ => Prod.ext ?_ (Subtype.ext ?_)
    · change P.toNeutralRetract.mapH (P.fromNeutralSection.mapH η + ζ) = η
      rw [map_add, hret, LinearMap.mem_ker.mp hζ, add_zero]
    · change (P.fromNeutralSection.mapH η + ζ) -
        P.fromNeutralSection.mapH (P.toNeutralRetract.mapH (P.fromNeutralSection.mapH η + ζ)) = ζ
      rw [map_add, hret, LinearMap.mem_ker.mp hζ, add_zero, add_sub_cancel_left]
  · refine LinearMap.ext fun ξ => ?_
    change P.fromNeutralSection.mapH (P.toNeutralRetract.mapH ξ) +
      (ξ - P.fromNeutralSection.mapH (P.toNeutralRetract.mapH ξ)) = ξ
    exact add_sub_cancel _ ξ

/-- If `M.rooted` is supported in total charge zero, any `RootPresentation M R C` restricts to a
`ZeroSectorRootPresentation M R C`. -/
def toZeroSectorPresentation (P : RootPresentation M R C)
    (hZeroOnly : ∀ γ : M.Charge, γ ≠ 0 → ∀ x : (M.sector γ).V, x = 0) :
    ZeroSectorRootPresentation M R C where
  equiv := P.equiv.comp (GComplex.sumInclHom M.sector 0)
  bijective := by
    have hincl : Function.Bijective (GComplex.sumInclHom M.sector 0).f := by
      refine ⟨fun x y hxy => ?_, fun z => ⟨(GComplex.sumProjHom M.sector 0).f z, ?_⟩⟩
      · have h := congrArg (GComplex.sumProjHom M.sector 0).f hxy
        change (GComplex.sumProjHom M.sector 0).f (GComplex.sumIncl M.sector 0 x) =
          (GComplex.sumProjHom M.sector 0).f (GComplex.sumIncl M.sector 0 y) at h
        rwa [sumProjHom_sumIncl, sumProjHom_sumIncl] at h
      · have h0 : (zeroProject M.sector).f z = z := by
          refine LinearMap.congr_fun (GComplex.sum_ext (A := M.sector)
            (f := (zeroProject M.sector).f) (g := LinearMap.id) fun γ x => ?_) z
          by_cases hγ : γ = 0
          · subst hγ
            simp
          · have hx : x = 0 := hZeroOnly γ hγ x
            subst hx
            simp
        exact (zeroProject_eq_sumIncl M.sector z).symm.trans h0
    exact P.bijective.comp hincl
  signComm s x := by
    change P.equiv.f (GComplex.sumIncl M.sector 0 ((M.zeroSign s).f x)) =
      R.sign s (P.equiv.f (GComplex.sumIncl M.sector 0 x))
    rw [M.sumIncl_zeroSign, P.sign_comm]

end RootPresentation

end RootedModel

/-- **Neutral Rooted Sewing Descent Package** (Deliverable 1; X l.3016–3070; F l.3398–3416,
3469–3486). Records the explicit composite bigraded chain isomorphism
`C ≃ (Wgraded 0)^{sign} ≃ M.neutral` and provides the induced bigraded cohomology equivalence
preserving `Hdeg h q`, `Hδ n`, `CohGE`, and `CohHLE`. -/
structure NeutralDescentPackage (M : RootedModel k) (C : GComplex k) where
  /-- The bigraded chain isomorphism `C ≃ (Wgraded 0)^{sign}` onto the charge-zero sign
  invariants. -/
  toZeroSector : BigradedChainIso C M.zeroSectorInvariants.complex
  /-- The bigraded chain isomorphism `(Wgraded 0)^{sign} ≃ M.neutral` from `NeutralSector`. -/
  zeroSectorToNeutral : BigradedChainIso M.zeroSectorInvariants.complex M.neutral

namespace NeutralDescentPackage

variable {M : RootedModel k} {C : GComplex k}

/-- The composite bigraded chain isomorphism `C ≃ M.neutral` obtained by composing
`toZeroSector` with `zeroSectorToNeutral`. -/
def toNeutral (D : NeutralDescentPackage M C) : BigradedChainIso C M.neutral :=
  D.toZeroSector.trans D.zeroSectorToNeutral

/-- The induced `k`-linear equivalence of total chain modules `C.V ≃ₗ[k] M.neutral.V`. -/
def chainEquiv (D : NeutralDescentPackage M C) : C.V ≃ₗ[k] M.neutral.V :=
  D.toNeutral.toLinearEquiv

/-- The induced `k`-linear equivalence on total cohomology `C.H ≃ₗ[k] M.neutral.H`. -/
def cohomologyEquiv (D : NeutralDescentPackage M C) : C.H ≃ₗ[k] M.neutral.H :=
  D.toNeutral.cohomologyEquiv

/-- The induced `k`-linear equivalence on each bidegree `(h, q)` cohomology group
`C.Hdeg h q ≃ₗ[k] M.neutral.Hdeg h q`. -/
def hdegEquiv (D : NeutralDescentPackage M C) (h q : ℤ) :
    C.Hdeg h q ≃ₗ[k] M.neutral.Hdeg h q :=
  D.toNeutral.hdegEquiv h q

/-- The induced `k`-linear equivalence on each diagonal degree cohomology group
`C.Hδ n ≃ₗ[k] M.neutral.Hδ n`. -/
def hδEquiv (D : NeutralDescentPackage M C) (n : ℤ) :
    C.Hδ n ≃ₗ[k] M.neutral.Hδ n :=
  D.toNeutral.hδEquiv n

/-- `CohGE n` is preserved between `C` and `M.neutral`. -/
theorem cohGE_iff (D : NeutralDescentPackage M C) (n : ℤ) :
    C.CohGE n ↔ M.neutral.CohGE n :=
  D.toNeutral.cohGE_iff n

/-- `CohHLE n` is preserved between `C` and `M.neutral`. -/
theorem cohHLE_iff (D : NeutralDescentPackage M C) (n : ℤ) :
    C.CohHLE n ↔ M.neutral.CohHLE n :=
  D.toNeutral.cohHLE_iff n

/-- `C` and `M.neutral` are quasi-isomorphic. -/
theorem quasiIsomorphic (D : NeutralDescentPackage M C) :
    GComplex.QuasiIsomorphic C M.neutral :=
  D.toNeutral.quasiIsomorphic

/-- Over a field, `NeutralDescentPackage` preserves the `finrank` of every `Hdeg h q`. -/
theorem finrank_Hdeg {K : Type} [Field K] {M : RootedModel K} {C : GComplex K}
    (D : NeutralDescentPackage M C) (h q : ℤ) :
    Module.finrank K ↥(C.Hdeg h q) = Module.finrank K ↥(M.neutral.Hdeg h q) :=
  D.toNeutral.finrank_Hdeg h q

/-- Construct a `NeutralDescentPackage` from a `ZeroSectorRootPresentation` over a ring `k` with
`Invertible (2 : k)`, composing `descentHom_bijective` with
`zeroSectorInvariants_toNeutral_bijective`. -/
def ofZeroSectorPresentation {S : Type} [CommRing S] [Algebra k S]
    [DecidableEq M.PageCut] [Invertible (2 : k)] {D : M.PageCut ⊕ Fin 4 → k}
    {R : MultiRootExt k S D} (P : ZeroSectorRootPresentation M R C) :
    NeutralDescentPackage M C where
  toZeroSector := P.toZeroSectorIso
  zeroSectorToNeutral := M.zeroSectorToNeutralIso

/-- Construct a `NeutralDescentPackage` from a full `RootedModel.RootPresentation` over `k` with
`Invertible (2 : k)` when the sign invariants lie in total quotient charge zero, explicitly
composing `RootPresentation.descent_bijective` (`RootDescent`) with
`zeroSectorInvariants_toNeutral_bijective` (`NeutralSector`). -/
def ofRootPresentation {S : Type} [CommRing S] [Algebra k S]
    [DecidableEq M.PageCut] [Invertible (2 : k)] {D : M.PageCut ⊕ Fin 4 → k}
    {R : MultiRootExt k S D} (P : RootedModel.RootPresentation M R C)
    (hNeutral : ∀ z : M.unrooted.V, M.project.f z.val = z.val) :
    NeutralDescentPackage M C where
  toZeroSector :=
    (P.unrootedIso.trans (M.unrootedToNeutralIso hNeutral)).trans M.zeroSectorToNeutralIso.symm
  zeroSectorToNeutral := M.zeroSectorToNeutralIso

/-- For `ofRootPresentation`, the composite forward map `C → M.neutral` agrees on chains with
`M.projectNeutral ∘ P.descent`. -/
theorem ofRootPresentation_toNeutral_apply {S : Type} [CommRing S] [Algebra k S]
    [DecidableEq M.PageCut] [Invertible (2 : k)] {D : M.PageCut ⊕ Fin 4 → k}
    {R : MultiRootExt k S D} (P : RootedModel.RootPresentation M R C)
    (hNeutral : ∀ z : M.unrooted.V, M.project.f z.val = z.val) (x : C.V) :
    ((ofRootPresentation P hNeutral).toNeutral.toHom.f x) = M.projectNeutral.f (P.descent.f x) := by
  change M.sectorToNeutral.f (M.neutralToSector.f (M.projectNeutral.f (P.descent.f x))) = _
  exact M.sectorToNeutral_neutralToSector _

/-- `NeutralDescentPackage` on the neutral-projected subcomplex `P.neutralSubcomplex` of `C`,
given `Invertible (2 : k)` and `P : RootPresentation M R C` (without assuming `M.unrooted` is
neutral). -/
def ofRootPresentationNeutralPart {S : Type} [CommRing S] [Algebra k S]
    [DecidableEq M.PageCut] [Invertible (2 : k)] {D : M.PageCut ⊕ Fin 4 → k}
    {R : MultiRootExt k S D} (P : RootedModel.RootPresentation M R C) :
    NeutralDescentPackage M P.neutralSubcomplex.complex where
  toZeroSector :=
    { toHom := M.neutralToSector.comp (P.toNeutralRetract.comp P.neutralSubcomplex.incl)
      invHom :=
        { f := (P.fromNeutralSection.f ∘ₗ M.sectorToNeutral.f).codRestrict
            P.neutralSubcomplex.carrier fun y => (Submodule.mem_iInf _).mpr fun _ => by
              change P.neutralIdempotent.f (P.fromNeutralSection.f (M.sectorToNeutral.f y)) =
                P.fromNeutralSection.f (M.sectorToNeutral.f y)
              change P.fromNeutralSection.f
                (P.toNeutralRetract.f (P.fromNeutralSection.f (M.sectorToNeutral.f y))) = _
              rw [P.toNeutralRetract_fromNeutralSection]
          comm := LinearMap.ext fun y => Subtype.ext <| by
            change P.fromNeutralSection.f (M.sectorToNeutral.f
              (M.zeroSectorInvariants.complex.d y)) =
              C.d (P.fromNeutralSection.f (M.sectorToNeutral.f y))
            rw [M.sectorToNeutral.comm_apply, P.fromNeutralSection.comm_apply]
          deg_le h q _ hy := P.fromNeutralSection.deg_le h q (M.sectorToNeutral.deg_le h q hy) }
      leftInv x := Subtype.ext <| by
        change P.fromNeutralSection.f (M.sectorToNeutral.f
          (M.neutralToSector.f (P.toNeutralRetract.f x.val))) = x.val
        rw [M.sectorToNeutral_neutralToSector]
        exact (Submodule.mem_iInf _).mp x.property ()
      rightInv y := by
        change M.neutralToSector.f (P.toNeutralRetract.f
          (P.fromNeutralSection.f (M.sectorToNeutral.f y))) = y
        rw [P.toNeutralRetract_fromNeutralSection, M.neutralToSector_sectorToNeutral] }
  zeroSectorToNeutral := M.zeroSectorToNeutralIso

end NeutralDescentPackage

end NeutralDescent

/-! ## Section 2: `RootProjectorSplitting` — Trace-Free Projectors and Neutral Agreement -/

section ChainAlgebra

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- Addition of two bigraded chain maps. -/
def addHom (f g : GComplex.Hom A B) : GComplex.Hom A B where
  f := f.f + g.f
  comm := by
    rw [LinearMap.add_comp, LinearMap.comp_add, f.comm, g.comm]
  deg_le h q x hx := add_mem (f.deg_le h q hx) (g.deg_le h q hx)

/-- Negation of a bigraded chain map. -/
def negHom (f : GComplex.Hom A B) : GComplex.Hom A B where
  f := -f.f
  comm := by
    rw [LinearMap.neg_comp, LinearMap.comp_neg, f.comm]
  deg_le h q x hx := neg_mem (f.deg_le h q hx)

/-- Subtraction of two bigraded chain maps. -/
def subHom (f g : GComplex.Hom A B) : GComplex.Hom A B where
  f := f.f - g.f
  comm := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, f.comm, g.comm]
  deg_le h q x hx := sub_mem (f.deg_le h q hx) (g.deg_le h q hx)

/-- Scalar multiple of a bigraded chain map. -/
def smulHom (c : k) (f : GComplex.Hom A B) : GComplex.Hom A B where
  f := c • f.f
  comm := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm]
  deg_le h q x hx := Submodule.smul_mem _ c (f.deg_le h q hx)

/-- The fixed subcomplex of a chain idempotent `e`. -/
def idempotentPosSubcomplex (e : GComplex.Hom A A) : GComplex.Subcomplex A :=
  fixedSubcomplex fun _ : Unit => e

/-- The complementary subcomplex `ker(e) = fixed(1 - e)` of a chain idempotent `e`. -/
def idempotentNegSubcomplex (e : GComplex.Hom A A) : GComplex.Subcomplex A :=
  fixedSubcomplex fun _ : Unit => subHom (GComplex.Hom.id A) e

/-- For a chain idempotent `e`, the carrier of `idempotentPosSubcomplex e` equals `range e.f`. -/
theorem idempotentPosSubcomplex_carrier (e : GComplex.Hom A A)
    (he : ∀ x : A.V, e.f (e.f x) = e.f x) :
    (idempotentPosSubcomplex e).carrier = LinearMap.range e.f := by
  ext x
  simp only [idempotentPosSubcomplex, fixedSubcomplex, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearMap.id_apply, LinearMap.mem_range]
  constructor
  · intro h
    exact ⟨x, h ()⟩
  · rintro ⟨y, rfl⟩ _
    exact he y

/-- For a chain idempotent `e`, the carrier of `idempotentNegSubcomplex e` equals `ker e.f`. -/
theorem idempotentNegSubcomplex_carrier (e : GComplex.Hom A A) :
    (idempotentNegSubcomplex e).carrier = LinearMap.ker e.f := by
  ext x
  simp only [idempotentNegSubcomplex, fixedSubcomplex, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearMap.id_apply, LinearMap.mem_ker, subHom, LinearMap.sub_apply, GComplex.Hom.id]
  constructor
  · intro h
    have h1 : x - e.f x = x := h ()
    exact sub_eq_self.mp h1
  · intro hx _
    rw [hx, sub_zero]

/-- Projection from `A` onto the positive subcomplex of a chain idempotent `e`. -/
def idempotentPosProj (e : GComplex.Hom A A) (he : ∀ x : A.V, e.f (e.f x) = e.f x) :
    GComplex.Hom A (idempotentPosSubcomplex e).complex where
  f := e.f.codRestrict (idempotentPosSubcomplex e).carrier fun x =>
    (Submodule.mem_iInf _).mpr fun _ => he x
  comm := LinearMap.ext fun x => Subtype.ext (e.comm_apply x)
  deg_le h q _ hx := e.deg_le h q hx

/-- Projection from `A` onto the complementary subcomplex of a chain idempotent `e`. -/
def idempotentNegProj (e : GComplex.Hom A A) (he : ∀ x : A.V, e.f (e.f x) = e.f x) :
    GComplex.Hom A (idempotentNegSubcomplex e).complex where
  f := (subHom (GComplex.Hom.id A) e).f.codRestrict (idempotentNegSubcomplex e).carrier fun x =>
    (Submodule.mem_iInf _).mpr fun _ => by
      change (x - e.f x) - e.f (x - e.f x) = x - e.f x
      rw [map_sub, he, sub_self, sub_zero]
  comm := LinearMap.ext fun x => Subtype.ext ((subHom (GComplex.Hom.id A) e).comm_apply x)
  deg_le h q _ hx := (subHom (GComplex.Hom.id A) e).deg_le h q hx

/-- A chain idempotent splits `A.V` as the direct sum of its positive and complementary
subcomplexes. -/
def chainIdempotentEquiv (e : GComplex.Hom A A) (he : ∀ x : A.V, e.f (e.f x) = e.f x) :
    A.V ≃ₗ[k] (idempotentPosSubcomplex e).complex.V × (idempotentNegSubcomplex e).complex.V :=
  LinearEquiv.ofLinearMap
    ((idempotentPosProj e he).f.prod (idempotentNegProj e he).f)
    ((idempotentPosSubcomplex e).incl.f.coprod (idempotentNegSubcomplex e).incl.f)
    (LinearMap.ext fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => Prod.ext (Subtype.ext <| by
        have hx' : e.f x = x := (Submodule.mem_iInf _).mp hx ()
        have hy' : e.f y = 0 := LinearMap.mem_ker.mp ((idempotentNegSubcomplex_carrier e) ▸ hy)
        change e.f (x + y) = x
        rw [map_add, hx', hy', add_zero])
      (Subtype.ext <| by
        have hx' : e.f x = x := (Submodule.mem_iInf _).mp hx ()
        have hy' : e.f y = 0 := LinearMap.mem_ker.mp ((idempotentNegSubcomplex_carrier e) ▸ hy)
        change (x + y) - e.f (x + y) = y
        rw [map_add, hx', hy', add_zero, add_sub_cancel_left]))
    (LinearMap.ext fun x => by
      change e.f x + (x - e.f x) = x
      exact add_sub_cancel (e.f x) x)

/-- A chain idempotent induces a bigraded direct-sum equivalence on total cohomology. -/
def cohomologyIdempotentEquiv (e : GComplex.Hom A A) (he : ∀ x : A.V, e.f (e.f x) = e.f x) :
    A.H ≃ₗ[k] (idempotentPosSubcomplex e).complex.H × (idempotentNegSubcomplex e).complex.H := by
  have h1 : ∀ x : (idempotentPosSubcomplex e).complex.V,
      (idempotentPosProj e he).f ((idempotentPosSubcomplex e).incl.f x) = x := fun x =>
    Subtype.ext ((Submodule.mem_iInf _).mp x.property ())
  have h2 : ∀ y : (idempotentNegSubcomplex e).complex.V,
      (idempotentPosProj e he).f ((idempotentNegSubcomplex e).incl.f y) = 0 := fun y =>
    Subtype.ext (LinearMap.mem_ker.mp ((idempotentNegSubcomplex_carrier e) ▸ y.property))
  have h3 : ∀ x : (idempotentPosSubcomplex e).complex.V,
      (idempotentNegProj e he).f ((idempotentPosSubcomplex e).incl.f x) = 0 := fun x =>
    Subtype.ext <| by
      have hx : e.f x.val = x.val := (Submodule.mem_iInf _).mp x.property ()
      change x.val - e.f x.val = 0
      rw [hx, sub_self]
  have h4 : ∀ y : (idempotentNegSubcomplex e).complex.V,
      (idempotentNegProj e he).f ((idempotentNegSubcomplex e).incl.f y) = y := fun y =>
    Subtype.ext <| by
      have hy : e.f y.val = 0 :=
        LinearMap.mem_ker.mp ((idempotentNegSubcomplex_carrier e) ▸ y.property)
      change y.val - e.f y.val = y.val
      rw [hy, sub_zero]
  have hsum : ∀ ξ : A.H,
      (idempotentPosSubcomplex e).incl.mapH ((idempotentPosProj e he).mapH ξ) +
        (idempotentNegSubcomplex e).incl.mapH ((idempotentNegProj e he).mapH ξ) = ξ := by
    intro ξ
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
    rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
      GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
    change (Submodule.mkQ _ : A.cocycles →ₗ[k] A.H) ⟨e.f x, _⟩ +
      (Submodule.mkQ _ : A.cocycles →ₗ[k] A.H) ⟨x - e.f x, _⟩ =
      (Submodule.mkQ _ : A.cocycles →ₗ[k] A.H) ⟨x, hx⟩
    rw [← map_add]
    exact congrArg (Submodule.mkQ _) (Subtype.ext (add_sub_cancel (e.f x) x))
  have hm1 : ∀ ξ, (idempotentPosProj e he).mapH ((idempotentPosSubcomplex e).incl.mapH ξ) = ξ :=
    fun ξ => by
      rw [← GComplex.Hom.mapH_comp,
        GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _) h1, GComplex.Hom.mapH_id]
  have hm2 : ∀ η, (idempotentPosProj e he).mapH ((idempotentNegSubcomplex e).incl.mapH η) = 0 :=
    fun η => by
      obtain ⟨y, hy, rfl⟩ := GComplex.exists_cls η
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
      exact (GComplex.cls_congr _ _ (map_zero _) (h2 y)).trans
        (map_zero (Submodule.mkQ _))
  have hm3 : ∀ ξ, (idempotentNegProj e he).mapH ((idempotentPosSubcomplex e).incl.mapH ξ) = 0 :=
    fun ξ => by
      obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
      exact (GComplex.cls_congr _ _ (map_zero _) (h3 x)).trans
        (map_zero (Submodule.mkQ _))
  have hm4 : ∀ η, (idempotentNegProj e he).mapH ((idempotentNegSubcomplex e).incl.mapH η) = η :=
    fun η => by
      rw [← GComplex.Hom.mapH_comp,
        GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _) h4, GComplex.Hom.mapH_id]
  refine LinearEquiv.ofLinearMap
    ((idempotentPosProj e he).mapH.prod (idempotentNegProj e he).mapH)
    ((idempotentPosSubcomplex e).incl.mapH.coprod (idempotentNegSubcomplex e).incl.mapH)
    (LinearMap.ext fun ⟨ξ, η⟩ => Prod.ext
      (by
        change (idempotentPosProj e he).mapH
          ((idempotentPosSubcomplex e).incl.mapH ξ + (idempotentNegSubcomplex e).incl.mapH η) = ξ
        rw [map_add, hm1, hm2, add_zero])
      (by
        change (idempotentNegProj e he).mapH
          ((idempotentPosSubcomplex e).incl.mapH ξ + (idempotentNegSubcomplex e).incl.mapH η) = η
        rw [map_add, hm3, hm4, zero_add]))
    (LinearMap.ext fun ξ => hsum ξ)

/-- A chain idempotent induces a direct-sum equivalence on every bidegree cohomology group
`Hdeg h q`. -/
def hdegIdempotentEquiv (e : GComplex.Hom A A) (he : ∀ x : A.V, e.f (e.f x) = e.f x) (h q : ℤ) :
    A.Hdeg h q ≃ₗ[k]
      (idempotentPosSubcomplex e).complex.Hdeg h q ×
        (idempotentNegSubcomplex e).complex.Hdeg h q := by
  let eqv := cohomologyIdempotentEquiv e he
  let toFun : A.Hdeg h q →ₗ[k]
      (idempotentPosSubcomplex e).complex.Hdeg h q ×
        (idempotentNegSubcomplex e).complex.Hdeg h q :=
    ((idempotentPosProj e he).mapH.restrict (p := A.Hdeg h q)
      (q := (idempotentPosSubcomplex e).complex.Hdeg h q)
      fun _ hx => (idempotentPosProj e he).mapH_mem_Hdeg hx).prod
    ((idempotentNegProj e he).mapH.restrict (p := A.Hdeg h q)
      (q := (idempotentNegSubcomplex e).complex.Hdeg h q)
      fun _ hx => (idempotentNegProj e he).mapH_mem_Hdeg hx)
  let invFun :
      (idempotentPosSubcomplex e).complex.Hdeg h q ×
        (idempotentNegSubcomplex e).complex.Hdeg h q →ₗ[k] A.Hdeg h q :=
    ((idempotentPosSubcomplex e).incl.mapH.restrict
      (p := (idempotentPosSubcomplex e).complex.Hdeg h q) (q := A.Hdeg h q)
      fun _ hx => (idempotentPosSubcomplex e).incl.mapH_mem_Hdeg hx).coprod
    ((idempotentNegSubcomplex e).incl.mapH.restrict
      (p := (idempotentNegSubcomplex e).complex.Hdeg h q) (q := A.Hdeg h q)
      fun _ hy => (idempotentNegSubcomplex e).incl.mapH_mem_Hdeg hy)
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · refine LinearMap.ext fun ⟨ξ, η⟩ => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact congrArg Prod.fst (eqv.apply_symm_apply (ξ.val, η.val))
    · exact congrArg Prod.snd (eqv.apply_symm_apply (ξ.val, η.val))
  · refine LinearMap.ext fun ξ => Subtype.ext ?_
    exact eqv.symm_apply_apply ξ.val

/-- The projections of a chain idempotent are jointly quasi-isomorphic onto the two subcomplexes,
so `A.CohGE n` holds iff both summands satisfy `CohGE n`. -/
theorem cohGE_iff_idempotent_split (e : GComplex.Hom A A)
    (he : ∀ x : A.V, e.f (e.f x) = e.f x) (n : ℤ) :
    A.CohGE n ↔
      (idempotentPosSubcomplex e).complex.CohGE n ∧
        (idempotentNegSubcomplex e).complex.CohGE n := by
  let eqv := cohomologyIdempotentEquiv e he
  have hJoint : GComplex.JointlyQuasiIso (idempotentPosProj e he) (idempotentNegProj e he) :=
    eqv.bijective
  constructor
  · intro hA
    refine ⟨GComplex.CohGE.of_surjective (idempotentPosProj e he) ?_ hA,
      GComplex.CohGE.of_surjective (idempotentNegProj e he) ?_ hA⟩
    · intro ξ
      exact ⟨eqv.symm (ξ, 0), congrArg Prod.fst (eqv.apply_symm_apply (ξ, 0))⟩
    · intro η
      exact ⟨eqv.symm (0, η), congrArg Prod.snd (eqv.apply_symm_apply (0, η))⟩
  · rintro ⟨hPos, hNeg⟩
    exact GComplex.CohGE.of_jointlyQuasiIso hJoint hPos hNeg

/-- `A.CohHLE n` holds iff both idempotent summands satisfy `CohHLE n`. -/
theorem cohHLE_iff_idempotent_split (e : GComplex.Hom A A)
    (he : ∀ x : A.V, e.f (e.f x) = e.f x) (n : ℤ) :
    A.CohHLE n ↔
      (idempotentPosSubcomplex e).complex.CohHLE n ∧
        (idempotentNegSubcomplex e).complex.CohHLE n := by
  constructor
  · intro hA
    refine ⟨fun h q hh => ?_, fun h q hh => ?_⟩
    · have hsub := (hdegIdempotentEquiv e he h q).toEquiv.subsingleton_congr
      have hA' : Subsingleton (A.Hdeg h q) := (Submodule.subsingleton_iff_eq_bot).mpr (hA h q hh)
      have hp : Subsingleton ((idempotentPosSubcomplex e).complex.Hdeg h q ×
          (idempotentNegSubcomplex e).complex.Hdeg h q) := hsub.mp hA'
      exact (Submodule.subsingleton_iff_eq_bot).mp
        ⟨fun x y => congrArg Prod.fst
          (@Subsingleton.elim _ hp (x, (0 : (idempotentNegSubcomplex e).complex.Hdeg h q))
            (y, (0 : (idempotentNegSubcomplex e).complex.Hdeg h q)))⟩
    · have hsub := (hdegIdempotentEquiv e he h q).toEquiv.subsingleton_congr
      have hA' : Subsingleton (A.Hdeg h q) := (Submodule.subsingleton_iff_eq_bot).mpr (hA h q hh)
      have hp : Subsingleton ((idempotentPosSubcomplex e).complex.Hdeg h q ×
          (idempotentNegSubcomplex e).complex.Hdeg h q) := hsub.mp hA'
      exact (Submodule.subsingleton_iff_eq_bot).mp
        ⟨fun x y => congrArg Prod.snd
          (@Subsingleton.elim _ hp ((0 : (idempotentPosSubcomplex e).complex.Hdeg h q), x)
            ((0 : (idempotentPosSubcomplex e).complex.Hdeg h q), y))⟩
  · rintro ⟨hPos, hNeg⟩ h q hh
    have h1 : Subsingleton ((idempotentPosSubcomplex e).complex.Hdeg h q) :=
      (Submodule.subsingleton_iff_eq_bot).mpr (hPos h q hh)
    have h2 : Subsingleton ((idempotentNegSubcomplex e).complex.Hdeg h q) :=
      (Submodule.subsingleton_iff_eq_bot).mpr (hNeg h q hh)
    have hprod : Subsingleton ((idempotentPosSubcomplex e).complex.Hdeg h q ×
        (idempotentNegSubcomplex e).complex.Hdeg h q) := inferInstance
    exact (Submodule.subsingleton_iff_eq_bot).mp
      ((hdegIdempotentEquiv e he h q).toEquiv.subsingleton_congr.mpr hprod)

end ChainAlgebra

section RootProjectorLifting

/-- An idempotent linear endomorphism splits any module as `range e × ker e` with
`IsCompl (range e) (ker e)`. -/
def moduleIdempotentEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : Module.End R M) (he : e ∘ₗ e = e) :
    M ≃ₗ[R] LinearMap.range e × LinearMap.ker e :=
  LinearEquiv.ofLinearMap
    ((e.rangeRestrict).prod
      ((LinearMap.id - e).codRestrict (LinearMap.ker e) fun x => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
          show e (e x) = e x from LinearMap.congr_fun he x, sub_self]))
    ((LinearMap.range e).subtype.coprod (LinearMap.ker e).subtype)
    (LinearMap.ext fun ⟨⟨x, ⟨z, hz⟩⟩, ⟨y, hy⟩⟩ => Prod.ext
      (Subtype.ext <| by
        subst hz
        change e (e z + y) = e z
        rw [map_add, LinearMap.mem_ker.mp hy, add_zero]
        exact LinearMap.congr_fun he z)
      (Subtype.ext <| by
        subst hz
        change (e z + y) - e (e z + y) = y
        rw [map_add, LinearMap.mem_ker.mp hy, add_zero,
          show e (e z) = e z from LinearMap.congr_fun he z, add_sub_cancel_left]))
    (LinearMap.ext fun x => by
      change e x + (x - e x) = x
      exact add_sub_cancel (e x) x)

/-- For an idempotent endomorphism `e`, `range e` and `ker e` are complementary submodules. -/
theorem moduleIdempotent_isCompl {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : Module.End R M) (he : e ∘ₗ e = e) :
    IsCompl (LinearMap.range e) (LinearMap.ker e) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨z, rfl⟩ hx
    rw [LinearMap.mem_ker] at hx
    exact (LinearMap.congr_fun he z).symm.trans hx
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hmem : e x + (x - e x) ∈ LinearMap.range e ⊔ LinearMap.ker e :=
      Submodule.add_mem_sup ⟨x, rfl⟩ (by
        rw [LinearMap.mem_ker, map_sub, show e (e x) = e x from LinearMap.congr_fun he x, sub_self])
    simpa [add_sub_cancel] using hmem

/-- For an idempotent endomorphism `e`, `range e = eqLocus e id`. -/
theorem moduleIdempotent_range_eq_eqLocus {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : Module.End R M) (he : e ∘ₗ e = e) :
    LinearMap.range e = LinearMap.eqLocus e LinearMap.id := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_eqLocus, LinearMap.id_apply]
  exact ⟨fun ⟨z, hz⟩ => by rw [← hz]; exact LinearMap.congr_fun he z, fun hx => ⟨x, hx⟩⟩

/-- Algebraic data for a discriminant-normalized trace-free transport operator in a commutative
ring `R` (X l.1844, 2491–2504; F l.3227–3234, 3318–3331). -/
structure TraceFreeTransportData (R : Type*) [CommRing R] where
  /-- Scalar inverse of `2` in `R`. -/
  half : R
  /-- Witness that `2 * half = 1`. -/
  twoHalf : 2 * half = 1
  /-- The trace scalar `t`. -/
  traceVal : R
  /-- The discriminant square root `d` with `d^2 = t(t - 4)`. -/
  discRoot : R
  /-- The inverse `d⁻¹` of the discriminant root. -/
  discRootInv : R
  /-- The normalized transport `N = M / tr(M)` satisfying Cayley–Hamilton. -/
  normTransport : R
  /-- The discriminant root equation `d^2 = t(t - 4)`. -/
  rootSq : discRoot ^ 2 = traceVal * (traceVal - 4)
  /-- The normalized Cayley–Hamilton identity `t N^2 - t N + 1 = 0`. -/
  cayleyHamilton : traceVal * normTransport ^ 2 - traceVal * normTransport + 1 = 0
  /-- Witness that `d * d⁻¹ = 1`. -/
  discMulInv : discRoot * discRootInv = 1

namespace TraceFreeTransportData

variable {R : Type*} [CommRing R] (T : TraceFreeTransportData R)

/-- The discriminant-normalized trace-free involution `J = d⁻¹ * t * (2N - 1)` (X l.2491–2495). -/
def involution : R :=
  T.discRootInv * (T.traceVal * (2 * T.normTransport - 1))

/-- `J^2 = 1`, lifted directly from `RootProjectors.traceFreeTransport_sq`. -/
theorem involution_sq : T.involution ^ 2 = 1 := by
  unfold involution
  rw [mul_pow,
    traceFreeTransport_sq T.traceVal T.discRoot T.normTransport T.rootSq T.cayleyHamilton,
    ← mul_pow, mul_comm, T.discMulInv, one_pow]

/-- The positive spectral projector `p₊ = (1 + J)/2` (X l.2491–2495). -/
def posIdem : R :=
  positiveWeight T.half T.involution

/-- The negative spectral projector `p₋ = (1 - J)/2` (X l.2491–2495). -/
def negIdem : R :=
  positiveWeight T.half (-T.involution)

/-- The positive and negative projectors sum to `1`. -/
theorem posIdem_add_negIdem : T.posIdem + T.negIdem = 1 :=
  positiveWeight_add_negative T.half T.involution T.twoHalf

/-- The positive and negative projectors are orthogonal. -/
theorem posIdem_mul_negIdem : T.posIdem * T.negIdem = 0 :=
  positiveWeight_mul_negative T.half T.involution T.involution_sq

/-- The positive projector is idempotent. -/
theorem posIdem_idempotent : IsIdempotentElem T.posIdem :=
  positiveWeight_idempotent T.half T.involution T.twoHalf T.involution_sq

/-- The negative projector is idempotent. -/
theorem negIdem_idempotent : IsIdempotentElem T.negIdem :=
  positiveWeight_idempotent T.half (-T.involution) T.twoHalf (by rw [neg_sq]; exact T.involution_sq)

/-- The involution acts as `+1` on the positive spectral summand. -/
theorem involution_mul_posIdem : T.involution * T.posIdem = T.posIdem := by
  unfold posIdem positiveWeight
  linear_combination T.half * T.involution_sq

/-- The involution acts as `-1` on the negative spectral summand. -/
theorem involution_mul_negIdem : T.involution * T.negIdem = -T.negIdem := by
  unfold negIdem positiveWeight
  linear_combination -T.half * T.involution_sq

/-- Exact positive eigenvalue equation `(2 t N - (t + d)) p₊ = 0` (i.e. `N = (1 + d/t)/2`,
X l.2491–2495). -/
theorem eigenvalue_pos :
    (2 * T.traceVal * T.normTransport - (T.traceVal + T.discRoot)) * T.posIdem = 0 := by
  have h1 : T.discRoot * T.involution = T.traceVal * (2 * T.normTransport - 1) := by
    unfold involution
    rw [← mul_assoc, T.discMulInv, one_mul]
  have h2 := congrArg (T.discRoot * ·) T.involution_mul_posIdem
  rw [← mul_assoc, h1] at h2
  linear_combination h2

/-- Exact negative eigenvalue equation `(2 t N - (t - d)) p₋ = 0` (i.e. `N = (1 - d/t)/2`,
X l.2491–2495). -/
theorem eigenvalue_neg :
    (2 * T.traceVal * T.normTransport - (T.traceVal - T.discRoot)) * T.negIdem = 0 := by
  have h1 : T.discRoot * T.involution = T.traceVal * (2 * T.normTransport - 1) := by
    unfold involution
    rw [← mul_assoc, T.discMulInv, one_mul]
  have h2 := congrArg (T.discRoot * ·) T.involution_mul_negIdem
  rw [← mul_assoc, h1] at h2
  linear_combination h2

end TraceFreeTransportData

/-- **Root Projector Splitting** (Deliverable 2; X l.2491–2504; F l.3227–3234, 3318–3331).
Lifts commuting left and right trace-free transport data in a commutative `k`-algebra `R` acting
on a `k`-module `M` (such as a cohomology space `A.H`) to four-way and diagonal/anti-diagonal
direct-sum decompositions. -/
structure RootProjectorSplitting {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (M : Type*) [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] where
  /-- Left trace-free transport data in `R`. -/
  left : TraceFreeTransportData R
  /-- Right trace-free transport data in `R`. -/
  right : TraceFreeTransportData R

/-- The `k`-linear endomorphism of `M` given by scalar action of `r : R`. -/
def scalarEnd (k : Type*) {R M : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] (r : R) :
    Module.End k M where
  toFun x := r • x
  map_add' := smul_add r
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← algebraMap_smul R c x, smul_comm, algebraMap_smul]

/-- The scalar action map `R → Module.End k M` respects multiplication. -/
theorem scalarEnd_mul (k : Type*) {R M : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] (r s : R) :
    scalarEnd k (M := M) (r * s) = scalarEnd k (M := M) r ∘ₗ scalarEnd k (M := M) s := by
  ext x
  exact mul_smul r s x

/-- The scalar action map `R → Module.End k M` sends `1` to `id`. -/
theorem scalarEnd_one (k : Type*) {R M : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] :
    scalarEnd k (M := M) (1 : R) = LinearMap.id := by
  ext x
  exact one_smul R x

namespace RootProjectorSplitting

variable {k R M : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  (S : RootProjectorSplitting (k := k) (R := R) M)

/-- The left trace-free involution `J_L` acting on `M`. -/
def leftInvolution : Module.End k M :=
  scalarEnd k S.left.involution

/-- The right trace-free involution `J_R` acting on `M`. -/
def rightInvolution : Module.End k M :=
  scalarEnd k S.right.involution

/-- The diagonal (equal-sign) involution `J_diag = J_L J_R` acting on `M`. -/
def diagInvolution : Module.End k M :=
  scalarEnd k (S.left.involution * S.right.involution)

/-- The left and right trace-free involutions commute on `M`. -/
theorem left_right_commute :
    S.leftInvolution ∘ₗ S.rightInvolution = S.rightInvolution ∘ₗ S.leftInvolution := by
  rw [leftInvolution, rightInvolution, ← scalarEnd_mul, ← scalarEnd_mul, mul_comm]

/-- `J_L^2 = id` on `M`. -/
theorem leftInvolution_sq : S.leftInvolution ∘ₗ S.leftInvolution = LinearMap.id := by
  rw [leftInvolution, ← scalarEnd_mul, ← sq, S.left.involution_sq, scalarEnd_one]

/-- `J_R^2 = id` on `M`. -/
theorem rightInvolution_sq : S.rightInvolution ∘ₗ S.rightInvolution = LinearMap.id := by
  rw [rightInvolution, ← scalarEnd_mul, ← sq, S.right.involution_sq, scalarEnd_one]

/-- `J_diag^2 = id` on `M`. -/
theorem diagInvolution_sq : S.diagInvolution ∘ₗ S.diagInvolution = LinearMap.id := by
  rw [diagInvolution, ← scalarEnd_mul, ← sq, mul_pow, S.left.involution_sq, S.right.involution_sq,
    one_mul, scalarEnd_one]

/-- The four joint left/right spectral idempotents in `R`: `(true, true)` is `(+, +)`, etc. -/
def jointIdem (sL sR : Bool) : R :=
  (if sL then S.left.posIdem else S.left.negIdem) *
    (if sR then S.right.posIdem else S.right.negIdem)

/-- The four joint spectral projectors on `M`. -/
def jointProj (sL sR : Bool) : Module.End k M :=
  scalarEnd k (S.jointIdem sL sR)

/-- The diagonal (equal-sign) idempotent `p_diag = (1 + J_L J_R)/2` in `R`. -/
def diagIdem : R :=
  positiveWeight S.left.half (S.left.involution * S.right.involution)

/-- The anti-diagonal (opposite-sign) idempotent `p_anti = (1 - J_L J_R)/2` in `R`. -/
def antiDiagIdem : R :=
  positiveWeight S.left.half (-(S.left.involution * S.right.involution))

/-- The diagonal (equal-sign) projector on `M`. -/
def diagProj : Module.End k M :=
  scalarEnd k S.diagIdem

/-- The anti-diagonal (opposite-sign) projector on `M`. -/
def antiDiagProj : Module.End k M :=
  scalarEnd k S.antiDiagIdem

/-- Both `TraceFreeTransportData` records share the unique inverse of `2` in `R`. -/
theorem left_half_eq_right_half : S.left.half = S.right.half := by
  calc S.left.half = S.left.half * (2 * S.right.half) := by rw [S.right.twoHalf, mul_one]
    _ = (2 * S.left.half) * S.right.half := by ring
    _ = S.right.half := by rw [S.left.twoHalf, one_mul]

/-- The diagonal idempotent is the exact sum of the `(+, +)` and `(-, -)` joint projectors. -/
theorem diagIdem_eq_sum : S.diagIdem = S.jointIdem true true + S.jointIdem false false := by
  have hh := S.left_half_eq_right_half
  unfold diagIdem jointIdem TraceFreeTransportData.posIdem TraceFreeTransportData.negIdem
    positiveWeight
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [← hh]
  linear_combination -(S.left.half * (1 + S.left.involution * S.right.involution)) * S.left.twoHalf

/-- The anti-diagonal idempotent is the exact sum of the `(+, -)` and `(-, +)` joint projectors. -/
theorem antiDiagIdem_eq_sum :
    S.antiDiagIdem = S.jointIdem true false + S.jointIdem false true := by
  have hh := S.left_half_eq_right_half
  unfold antiDiagIdem jointIdem TraceFreeTransportData.posIdem TraceFreeTransportData.negIdem
    positiveWeight
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [← hh]
  linear_combination -(S.left.half * (1 - S.left.involution * S.right.involution)) * S.left.twoHalf

/-- `p_diag + p_anti = 1`. -/
theorem diagIdem_add_antiDiagIdem : S.diagIdem + S.antiDiagIdem = 1 :=
  positiveWeight_add_negative S.left.half _ S.left.twoHalf

/-- `p_diag` is idempotent. -/
theorem diagIdem_idempotent : IsIdempotentElem S.diagIdem :=
  positiveWeight_idempotent S.left.half _ S.left.twoHalf
    (by rw [mul_pow, S.left.involution_sq, S.right.involution_sq, one_mul])

/-- `p_diag` is an idempotent endomorphism on `M`. -/
theorem diagProj_idem : S.diagProj ∘ₗ S.diagProj = S.diagProj := by
  rw [diagProj, ← scalarEnd_mul]
  exact congrArg (scalarEnd k) S.diagIdem_idempotent

/-- `p_anti = id - p_diag` on `M`. -/
theorem antiDiagProj_eq_id_sub : S.antiDiagProj = LinearMap.id - S.diagProj := by
  ext x
  change S.antiDiagIdem • x = x - S.diagIdem • x
  have h : S.antiDiagIdem = 1 - S.diagIdem := by linear_combination S.diagIdem_add_antiDiagIdem
  rw [h, sub_smul, one_smul]

/-- Each of the four joint projectors is idempotent. -/
theorem jointProj_idem (sL sR : Bool) :
    S.jointProj sL sR ∘ₗ S.jointProj sL sR = S.jointProj sL sR := by
  rw [jointProj, ← scalarEnd_mul]
  apply congrArg (scalarEnd k)
  unfold jointIdem
  cases sL <;> cases sR <;> simp only [↓reduceIte, Bool.false_eq_true]
  · calc S.left.negIdem * S.right.negIdem * (S.left.negIdem * S.right.negIdem)
        = (S.left.negIdem * S.left.negIdem) * (S.right.negIdem * S.right.negIdem) := by ring
      _ = S.left.negIdem * S.right.negIdem := by
          rw [S.left.negIdem_idempotent.eq, S.right.negIdem_idempotent.eq]
  · calc S.left.negIdem * S.right.posIdem * (S.left.negIdem * S.right.posIdem)
        = (S.left.negIdem * S.left.negIdem) * (S.right.posIdem * S.right.posIdem) := by ring
      _ = S.left.negIdem * S.right.posIdem := by
          rw [S.left.negIdem_idempotent.eq, S.right.posIdem_idempotent.eq]
  · calc S.left.posIdem * S.right.negIdem * (S.left.posIdem * S.right.negIdem)
        = (S.left.posIdem * S.left.posIdem) * (S.right.negIdem * S.right.negIdem) := by ring
      _ = S.left.posIdem * S.right.negIdem := by
          rw [S.left.posIdem_idempotent.eq, S.right.negIdem_idempotent.eq]
  · calc S.left.posIdem * S.right.posIdem * (S.left.posIdem * S.right.posIdem)
        = (S.left.posIdem * S.left.posIdem) * (S.right.posIdem * S.right.posIdem) := by ring
      _ = S.left.posIdem * S.right.posIdem := by
          rw [S.left.posIdem_idempotent.eq, S.right.posIdem_idempotent.eq]

/-- Distinct joint projectors are orthogonal. -/
theorem jointIdem_orthogonal {sL sR tL tR : Bool} (h : (sL, sR) ≠ (tL, tR)) :
    S.jointIdem sL sR * S.jointIdem tL tR = 0 := by
  unfold jointIdem
  have hL : S.left.posIdem * S.left.negIdem = 0 := S.left.posIdem_mul_negIdem
  have hR : S.right.posIdem * S.right.negIdem = 0 := S.right.posIdem_mul_negIdem
  by_cases h1 : sL = tL
  · subst h1
    have h2 : sR ≠ tR := fun heq => h (Prod.ext rfl heq)
    cases sR <;> cases tR
    · exact absurd rfl h2
    · simp only [↓reduceIte, Bool.false_eq_true]
      linear_combination ((if sL then S.left.posIdem else S.left.negIdem) ^ 2) * hR
    · simp only [↓reduceIte, Bool.false_eq_true]
      linear_combination ((if sL then S.left.posIdem else S.left.negIdem) ^ 2) * hR
    · exact absurd rfl h2
  · cases sL <;> cases tL
    · exact absurd rfl h1
    · simp only [↓reduceIte, Bool.false_eq_true]
      linear_combination
        ((if sR then S.right.posIdem else S.right.negIdem) *
          (if tR then S.right.posIdem else S.right.negIdem)) * hL
    · simp only [↓reduceIte, Bool.false_eq_true]
      linear_combination
        ((if sR then S.right.posIdem else S.right.negIdem) *
          (if tR then S.right.posIdem else S.right.negIdem)) * hL
    · exact absurd rfl h1

/-- The four joint idempotents sum to `1`. -/
theorem jointIdem_sum_eq_one :
    S.jointIdem true true + S.jointIdem false false +
      (S.jointIdem true false + S.jointIdem false true) = 1 := by
  rw [← S.diagIdem_eq_sum, ← S.antiDiagIdem_eq_sum, S.diagIdem_add_antiDiagIdem]

/-- Direct-sum decomposition `M ≃ₗ[k] range(p_diag) × range(p_anti)` into equal-sign and
opposite-sign summands (X l.2491–2504). -/
def diagDirectSumEquiv :
    M ≃ₗ[k] LinearMap.range S.diagProj × LinearMap.range S.antiDiagProj := by
  have hker : LinearMap.ker S.diagProj = LinearMap.range S.antiDiagProj := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range, S.antiDiagProj_eq_id_sub]
    constructor
    · intro hx
      exact ⟨x, by simp [hx]⟩
    · rintro ⟨y, rfl⟩
      simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
      rw [show S.diagProj (S.diagProj y) = S.diagProj y from LinearMap.congr_fun S.diagProj_idem y,
        sub_self]
  exact (moduleIdempotentEquiv S.diagProj S.diagProj_idem).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl k _) (LinearEquiv.ofEq _ _ hker))

/-- Exact characterization of the diagonal summand: `range(p_diag)` is precisely the equal-sign
subspace `{x ∈ M | J_L x = J_R x}` (X l.2491–2504). -/
theorem range_diagProj_eq_equalSign :
    LinearMap.range S.diagProj = LinearMap.eqLocus S.leftInvolution S.rightInvolution := by
  rw [moduleIdempotent_range_eq_eqLocus S.diagProj S.diagProj_idem]
  ext x
  simp only [LinearMap.mem_eqLocus, LinearMap.id_apply]
  constructor
  · intro hx
    have hdiag : S.diagInvolution x = x := by
      have h1 : S.left.involution * S.right.involution * S.diagIdem = S.diagIdem := by
        unfold diagIdem positiveWeight
        have hsq : (S.left.involution * S.right.involution) ^ 2 = 1 := by
          rw [mul_pow, S.left.involution_sq, S.right.involution_sq, one_mul]
        linear_combination S.left.half * hsq
      calc S.diagInvolution x = S.diagInvolution (S.diagProj x) := by rw [hx]
        _ = (S.left.involution * S.right.involution * S.diagIdem) • x := by
            change (S.left.involution * S.right.involution) • (S.diagIdem • x) = _
            rw [smul_smul]
        _ = S.diagProj x := by rw [h1]; rfl
        _ = x := hx
    have hL := congrArg S.leftInvolution hdiag
    change (S.leftInvolution ∘ₗ S.diagInvolution) x = S.leftInvolution x at hL
    have hcomp : S.leftInvolution ∘ₗ S.diagInvolution = S.rightInvolution := by
      rw [leftInvolution, diagInvolution, ← scalarEnd_mul, ← mul_assoc, ← sq,
        S.left.involution_sq, one_mul]
      rfl
    rw [hcomp] at hL
    exact hL.symm
  · intro heq
    have hdiag : S.diagInvolution x = x := by
      have hcomp : S.diagInvolution = S.leftInvolution ∘ₗ S.rightInvolution := by
        rw [diagInvolution, leftInvolution, rightInvolution, ← scalarEnd_mul]
      rw [hcomp, LinearMap.comp_apply, ← heq]
      exact LinearMap.congr_fun S.leftInvolution_sq x
    change S.diagIdem • x = x
    unfold diagIdem positiveWeight
    rw [mul_smul, add_smul, one_smul]
    change S.left.half • (x + S.diagInvolution x) = x
    rw [hdiag, ← two_smul R x, smul_smul, mul_comm, S.left.twoHalf, one_smul]

/-- The diagonal summand `range(p_diag)` is equivalently the fixed space of `J_diag = J_L J_R`. -/
theorem range_diagProj_eq_fixed_diag :
    LinearMap.range S.diagProj = LinearMap.eqLocus S.diagInvolution LinearMap.id := by
  rw [S.range_diagProj_eq_equalSign]
  ext x
  simp only [LinearMap.mem_eqLocus, LinearMap.id_apply]
  have hcomp : S.diagInvolution = S.leftInvolution ∘ₗ S.rightInvolution := by
    rw [diagInvolution, leftInvolution, rightInvolution, ← scalarEnd_mul]
  constructor
  · intro h
    rw [hcomp, LinearMap.comp_apply, ← h]
    exact LinearMap.congr_fun S.leftInvolution_sq x
  · intro h
    have hL := congrArg S.leftInvolution h
    rw [hcomp, LinearMap.comp_apply] at hL
    have hsq : S.leftInvolution (S.leftInvolution (S.rightInvolution x)) = S.rightInvolution x :=
      LinearMap.congr_fun S.leftInvolution_sq (S.rightInvolution x)
    rw [hsq] at hL
    exact hL.symm

/-- Four-way direct-sum decomposition of `M` into the joint `(±, ±)` spectral summands of the
commuting left and right trace-free actions (X l.2491–2504). -/
def fourWayEquiv :
    M ≃ₗ[k]
      (LinearMap.range (S.jointProj true true) × LinearMap.range (S.jointProj false false)) ×
        (LinearMap.range (S.jointProj true false) × LinearMap.range (S.jointProj false true)) := by
  let pPP := S.jointProj true true
  let pMM := S.jointProj false false
  let pPM := S.jointProj true false
  let pMP := S.jointProj false true
  let toFun : M →ₗ[k]
      (LinearMap.range pPP × LinearMap.range pMM) ×
        (LinearMap.range pPM × LinearMap.range pMP) :=
    (pPP.rangeRestrict.prod pMM.rangeRestrict).prod (pPM.rangeRestrict.prod pMP.rangeRestrict)
  let invFun :
      (LinearMap.range pPP × LinearMap.range pMM) ×
        (LinearMap.range pPM × LinearMap.range pMP) →ₗ[k] M :=
    ((LinearMap.range pPP).subtype.coprod (LinearMap.range pMM).subtype).coprod
      ((LinearMap.range pPM).subtype.coprod (LinearMap.range pMP).subtype)
  have hact (sL sR tL tR : Bool) (z : M) :
      S.jointProj sL sR (S.jointProj tL tR z) =
        if (sL, sR) = (tL, tR) then S.jointProj tL tR z else 0 := by
    by_cases h : (sL, sR) = (tL, tR)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact LinearMap.congr_fun (S.jointProj_idem sL sR) z
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      change (S.jointProj sL sR ∘ₗ S.jointProj tL tR) z = 0
      rw [jointProj, jointProj, ← scalarEnd_mul, S.jointIdem_orthogonal h]
      change (0 : R) • z = 0
      exact zero_smul R z
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · refine LinearMap.ext fun ⟨⟨⟨x₁, ⟨z₁, hz₁⟩⟩, ⟨x₂, ⟨z₂, hz₂⟩⟩⟩,
        ⟨⟨x₃, ⟨z₃, hz₃⟩⟩, ⟨x₄, ⟨z₄, hz₄⟩⟩⟩⟩ => ?_
    subst hz₁ hz₂ hz₃ hz₄
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change pPP ((pPP z₁ + pMM z₂) + (pPM z₃ + pMP z₄)) = pPP z₁
      simp only [map_add, pPP, pMM, pPM, pMP, hact]
      simp
    · change pMM ((pPP z₁ + pMM z₂) + (pPM z₃ + pMP z₄)) = pMM z₂
      simp only [map_add, pPP, pMM, pPM, pMP, hact]
      simp
    · change pPM ((pPP z₁ + pMM z₂) + (pPM z₃ + pMP z₄)) = pPM z₃
      simp only [map_add, pPP, pMM, pPM, pMP, hact]
      simp
    · change pMP ((pPP z₁ + pMM z₂) + (pPM z₃ + pMP z₄)) = pMP z₄
      simp only [map_add, pPP, pMM, pPM, pMP, hact]
      simp
  · refine LinearMap.ext fun x => ?_
    change (S.jointIdem true true • x + S.jointIdem false false • x) +
      (S.jointIdem true false • x + S.jointIdem false true • x) = x
    rw [← add_smul, ← add_smul, ← add_smul, S.jointIdem_sum_eq_one, one_smul]

/-- Left normalized transport eigenvalue relation on the `(true, sR)` and `(false, sR)` summands. -/
theorem left_eigenvalue_on_joint (sL sR : Bool) (x : M) :
    (2 * S.left.traceVal * S.left.normTransport -
      (if sL then S.left.traceVal + S.left.discRoot
       else S.left.traceVal - S.left.discRoot)) • S.jointProj sL sR x = 0 := by
  change (2 * S.left.traceVal * S.left.normTransport -
      (if sL then S.left.traceVal + S.left.discRoot
       else S.left.traceVal - S.left.discRoot)) • (S.jointIdem sL sR • x) = 0
  rw [smul_smul]
  unfold jointIdem
  cases sL
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← mul_assoc, S.left.eigenvalue_neg, zero_mul, zero_smul]
  · simp only [↓reduceIte]
    rw [← mul_assoc, S.left.eigenvalue_pos, zero_mul, zero_smul]

/-- Right normalized transport eigenvalue relation on the `(sL, true)` and `(sL, false)`
summands. -/
theorem right_eigenvalue_on_joint (sL sR : Bool) (x : M) :
    (2 * S.right.traceVal * S.right.normTransport -
      (if sR then S.right.traceVal + S.right.discRoot
       else S.right.traceVal - S.right.discRoot)) • S.jointProj sL sR x = 0 := by
  change (2 * S.right.traceVal * S.right.normTransport -
      (if sR then S.right.traceVal + S.right.discRoot
       else S.right.traceVal - S.right.discRoot)) • (S.jointIdem sL sR • x) = 0
  rw [smul_smul]
  unfold jointIdem
  cases sR
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (2 * S.right.traceVal * S.right.normTransport -
        (S.right.traceVal - S.right.discRoot)) *
        ((if sL then S.left.posIdem else S.left.negIdem) * S.right.negIdem) =
      (if sL then S.left.posIdem else S.left.negIdem) *
        ((2 * S.right.traceVal * S.right.normTransport -
          (S.right.traceVal - S.right.discRoot)) * S.right.negIdem) by ring,
      S.right.eigenvalue_neg, mul_zero, zero_smul]
  · simp only [↓reduceIte]
    rw [show (2 * S.right.traceVal * S.right.normTransport -
        (S.right.traceVal + S.right.discRoot)) *
        ((if sL then S.left.posIdem else S.left.negIdem) * S.right.posIdem) =
      (if sL then S.left.posIdem else S.left.negIdem) *
        ((2 * S.right.traceVal * S.right.normTransport -
          (S.right.traceVal + S.right.discRoot)) * S.right.posIdem) by ring,
      S.right.eigenvalue_pos, mul_zero, zero_smul]

/-- A simultaneous root sign flip `σ` that anticommutes with both `J_L` and `J_R` commutes with
the diagonal projector `p_diag` and its averaging projector `(1 + σ)/2` cuts out the joint
equal-sign `σ`-invariant subspace (F l.3398–3416, 3469–3486; X l.2491–2504). -/
theorem simultaneous_signFlip_neutral_agreement
    (σ : Module.End k M) (hσ_sq : σ ∘ₗ σ = LinearMap.id)
    (hσ_L : σ ∘ₗ S.leftInvolution = -S.leftInvolution ∘ₗ σ)
    (hσ_R : σ ∘ₗ S.rightInvolution = -S.rightInvolution ∘ₗ σ)
    (hσ_half : σ ∘ₗ scalarEnd k (M := M) S.left.half =
      scalarEnd k (M := M) S.left.half ∘ₗ σ) :
    let avg : Module.End k M := scalarEnd k (M := M) S.left.half ∘ₗ (LinearMap.id + σ)
    (σ ∘ₗ S.diagProj = S.diagProj ∘ₗ σ) ∧
      (avg ∘ₗ S.diagProj = S.diagProj ∘ₗ avg) ∧
      LinearMap.range (avg ∘ₗ S.diagProj) =
        LinearMap.eqLocus S.leftInvolution S.rightInvolution ⊓
          LinearMap.eqLocus σ LinearMap.id := by
  have hσ_sq' : ∀ x : M, σ (σ x) = x := fun x => LinearMap.congr_fun hσ_sq x
  have hσ_L' : ∀ x : M, σ (S.leftInvolution x) = -(S.leftInvolution (σ x)) :=
    fun x => LinearMap.congr_fun hσ_L x
  have hσ_R' : ∀ x : M, σ (S.rightInvolution x) = -(S.rightInvolution (σ x)) :=
    fun x => LinearMap.congr_fun hσ_R x
  have hσ_half' : ∀ x : M, σ (S.left.half • x) = S.left.half • σ x :=
    fun x => LinearMap.congr_fun hσ_half x
  have hσ_diag : ∀ x : M, σ (S.diagInvolution x) = S.diagInvolution (σ x) := by
    have hcomp : S.diagInvolution = S.leftInvolution ∘ₗ S.rightInvolution := by
      rw [diagInvolution, leftInvolution, rightInvolution, ← scalarEnd_mul]
    intro x
    rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply, hσ_L', hσ_R', map_neg, neg_neg]
  have hdiag_def : ∀ x : M, S.diagProj x = S.left.half • (x + S.diagInvolution x) := by
    intro x
    change S.diagIdem • x = S.left.half • (x + (S.left.involution * S.right.involution) • x)
    unfold diagIdem positiveWeight
    rw [mul_smul, add_smul, one_smul]
  have hσ_pdiag : σ ∘ₗ S.diagProj = S.diagProj ∘ₗ σ := LinearMap.ext fun x => by
    change σ (S.diagProj x) = S.diagProj (σ x)
    rw [hdiag_def, hdiag_def, hσ_half', map_add, hσ_diag]
  let avg : Module.End k M := scalarEnd k (M := M) S.left.half ∘ₗ (LinearMap.id + σ)
  have hhalf_diag : ∀ x : M, S.left.half • S.diagProj x = S.diagProj (S.left.half • x) := by
    intro x
    change S.left.half • (S.diagIdem • x) = S.diagIdem • (S.left.half • x)
    rw [smul_smul, smul_smul, mul_comm]
  have havg_comm : avg ∘ₗ S.diagProj = S.diagProj ∘ₗ avg := LinearMap.ext fun x => by
    change S.left.half • (S.diagProj x + σ (S.diagProj x)) =
      S.diagProj (S.left.half • (x + σ x))
    have hsp : σ (S.diagProj x) = S.diagProj (σ x) := LinearMap.congr_fun hσ_pdiag x
    rw [hsp, ← map_add, hhalf_diag]
  have havg_idem : avg ∘ₗ avg = avg := LinearMap.ext fun x => by
    change S.left.half • ((S.left.half • (x + σ x)) + σ (S.left.half • (x + σ x))) =
      S.left.half • (x + σ x)
    rw [hσ_half', ← smul_add, map_add, hσ_sq', add_comm (σ x) x, ← two_smul R (x + σ x),
      smul_smul, smul_smul,
      show S.left.half * S.left.half * 2 = S.left.half * (2 * S.left.half) by ring,
      S.left.twoHalf, mul_one]
  have hcomp_idem : (avg ∘ₗ S.diagProj) ∘ₗ (avg ∘ₗ S.diagProj) = avg ∘ₗ S.diagProj := by
    calc (avg ∘ₗ S.diagProj) ∘ₗ (avg ∘ₗ S.diagProj)
        = avg ∘ₗ (S.diagProj ∘ₗ avg) ∘ₗ S.diagProj := by
            simp only [LinearMap.comp_assoc]
      _ = avg ∘ₗ (avg ∘ₗ S.diagProj) ∘ₗ S.diagProj := by rw [← havg_comm]
      _ = (avg ∘ₗ avg) ∘ₗ (S.diagProj ∘ₗ S.diagProj) := by
            simp only [LinearMap.comp_assoc]
      _ = avg ∘ₗ S.diagProj := by rw [havg_idem, S.diagProj_idem]
  refine ⟨hσ_pdiag, havg_comm, ?_⟩
  rw [moduleIdempotent_range_eq_eqLocus _ hcomp_idem]
  ext x
  simp only [LinearMap.mem_eqLocus, LinearMap.id_apply, Submodule.mem_inf]
  constructor
  · intro hx
    have hdx : S.diagProj x = x := by
      calc S.diagProj x = S.diagProj ((avg ∘ₗ S.diagProj) x) := congrArg S.diagProj hx.symm
        _ = (S.diagProj ∘ₗ avg ∘ₗ S.diagProj) x := rfl
        _ = (avg ∘ₗ (S.diagProj ∘ₗ S.diagProj)) x := by
            rw [← LinearMap.comp_assoc, ← havg_comm, LinearMap.comp_assoc]
        _ = (avg ∘ₗ S.diagProj) x := by rw [S.diagProj_idem]
        _ = x := hx
    have hax : avg x = x := by
      calc avg x = avg (S.diagProj x) := by rw [hdx]
        _ = x := hx
    have hσx : σ x = x := by
      have h1 : σ (avg x) = avg x := by
        change σ (S.left.half • (x + σ x)) = S.left.half • (x + σ x)
        rw [hσ_half', map_add, hσ_sq', add_comm]
      rw [← hax, h1]
    have hmem : x ∈ LinearMap.range S.diagProj := ⟨x, hdx⟩
    rw [S.range_diagProj_eq_equalSign] at hmem
    exact ⟨hmem, hσx⟩
  · rintro ⟨heq, hσx⟩
    have hmem : x ∈ LinearMap.range S.diagProj := by
      rw [S.range_diagProj_eq_equalSign]
      exact heq
    rw [moduleIdempotent_range_eq_eqLocus S.diagProj S.diagProj_idem] at hmem
    have hdx : S.diagProj x = x := hmem
    change avg (S.diagProj x) = x
    rw [hdx]
    change S.left.half • (x + σ x) = x
    rw [hσx, ← two_smul R x, smul_smul, mul_comm, S.left.twoHalf, one_smul]

end RootProjectorSplitting

/-- Lifting `RootProjectors.nilpotentRootSigns` to an explicit direct-sum splitting of any
`R`-module `M`: there exist `n` and a unique idempotent `e ∈ R` splitting `M ≃ₗ[R] range(e) ×
ker(e)` such that `(a - b)^n` kills the first summand and `(a + b)^n` kills the second
(F l.3318–3327). -/
theorem nilpotentRootSigns_module_splitting {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a b : R) (htwo : IsUnit (2 : R)) (ha : IsUnit a) (hsq : IsNilpotent (a ^ 2 - b ^ 2)) :
    ∃ (n : ℕ) (e : R), IsIdempotentElem e ∧
      Nonempty (M ≃ₗ[R]
        LinearMap.range (Algebra.lsmul R R M e) × LinearMap.ker (Algebra.lsmul R R M e)) ∧
      (∀ x ∈ LinearMap.range (Algebra.lsmul R R M e), (a - b) ^ n • x = 0) ∧
      (∀ y ∈ LinearMap.ker (Algebra.lsmul R R M e), (a + b) ^ n • y = 0) := by
  obtain ⟨n, e, ⟨heid, hdiff, hsum⟩, _⟩ := nilpotentRootSigns a b htwo ha hsq
  have he : Algebra.lsmul R R M e ∘ₗ Algebra.lsmul R R M e = Algebra.lsmul R R M e := by
    ext x
    change e • (e • x) = e • x
    rw [smul_smul, heid.eq]
  refine ⟨n, e, heid, ⟨moduleIdempotentEquiv (Algebra.lsmul R R M e) he⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    change (a - b) ^ n • (e • x) = 0
    rw [smul_smul, hdiff, zero_smul]
  · intro y hy
    have hey : e • y = 0 := LinearMap.mem_ker.mp hy
    have h1 : (1 - e) • y = y := by rw [sub_smul, one_smul, hey, sub_zero]
    rw [← h1, smul_smul, hsum, zero_smul]

/-! ### Chain-level sign averaging and exact agreement with the neutral projection -/

section SignAveraging

variable {k : Type} [CommRing k] [Invertible (2 : k)]

/-- The positive averaging chain projector `(1 + τ)/2` for a single chain map `τ`. -/
def singleSignProj {A : GComplex k} (τ : GComplex.Hom A A) : GComplex.Hom A A :=
  smulHom (⅟(2 : k)) (addHom (GComplex.Hom.id A) τ)

/-- Pointwise formula for `singleSignProj`. -/
theorem singleSignProj_apply {A : GComplex k} (τ : GComplex.Hom A A) (x : A.V) :
    (singleSignProj τ).f x = (⅟(2 : k)) • (x + τ.f x) := rfl

/-- For a chain involution `τ`, `singleSignProj τ` is idempotent. -/
theorem singleSignProj_idem {A : GComplex k} (τ : GComplex.Hom A A)
    (hτ : ∀ x : A.V, τ.f (τ.f x) = x) (x : A.V) :
    (singleSignProj τ).f ((singleSignProj τ).f x) = (singleSignProj τ).f x := by
  rw [singleSignProj_apply, singleSignProj_apply, map_smul, map_add, hτ, add_comm (τ.f x) x,
    ← smul_add, ← two_smul k (x + τ.f x), smul_smul, smul_smul, mul_assoc, invOf_mul_self,
    mul_one]

/-- For a chain involution `τ`, the image of `singleSignProj τ` equals the fixed subcomplex of
`τ`. -/
theorem range_singleSignProj_eq_fixed {A : GComplex k} (τ : GComplex.Hom A A)
    (hτ : ∀ x : A.V, τ.f (τ.f x) = x) :
    LinearMap.range (singleSignProj τ).f = (fixedSubcomplex fun _ : Unit => τ).carrier := by
  ext x
  simp only [LinearMap.mem_range, fixedSubcomplex, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearMap.id_apply]
  constructor
  · rintro ⟨y, rfl⟩ _
    rw [singleSignProj_apply, map_smul, map_add, hτ, add_comm]
  · intro hx
    refine ⟨x, ?_⟩
    rw [singleSignProj_apply, hx (), ← two_smul k x, smul_smul, invOf_mul_self, one_smul]

/-- Folded product of `singleSignProj` over a list of chain maps. -/
def listSignAvgProj {A : GComplex k} : List (GComplex.Hom A A) → GComplex.Hom A A
  | [] => GComplex.Hom.id A
  | τ :: ts => (singleSignProj τ).comp (listSignAvgProj ts)

/-- Every chain map commuting with all elements of `ts` commutes with `listSignAvgProj ts`. -/
theorem listSignAvgProj_comm_of_comm {A : GComplex k} (ts : List (GComplex.Hom A A))
    (g : GComplex.Hom A A) (hg : ∀ τ ∈ ts, ∀ x, g.f (τ.f x) = τ.f (g.f x)) :
    ∀ x, g.f ((listSignAvgProj ts).f x) = (listSignAvgProj ts).f (g.f x) := by
  induction ts with
  | nil => intro _; rfl
  | cons τ ts ih =>
    intro x
    change g.f ((singleSignProj τ).f ((listSignAvgProj ts).f x)) =
      (singleSignProj τ).f ((listSignAvgProj ts).f (g.f x))
    rw [singleSignProj_apply, singleSignProj_apply, map_smul, map_add,
      hg τ (List.mem_cons_self ..), ih (fun t ht => hg t (List.mem_cons_of_mem _ ht))]

/-- `listSignAvgProj` fixes any vector fixed by every involution in the list. -/
theorem listSignAvgProj_apply_of_fixed {A : GComplex k} (ts : List (GComplex.Hom A A))
    (x : A.V) (hx : ∀ τ ∈ ts, τ.f x = x) :
    (listSignAvgProj ts).f x = x := by
  induction ts with
  | nil => rfl
  | cons τ ts ih =>
    change (singleSignProj τ).f ((listSignAvgProj ts).f x) = x
    rw [ih (fun t ht => hx t (List.mem_cons_of_mem _ ht)), singleSignProj_apply,
      hx τ (List.mem_cons_self ..), ← two_smul k x, smul_smul, invOf_mul_self, one_smul]

/-- For a list of pairwise commuting chain involutions, every element in the image of
`listSignAvgProj` is fixed by every involution in the list. -/
theorem listSignAvgProj_fixed {A : GComplex k} (ts : List (GComplex.Hom A A))
    (hinv : ∀ τ ∈ ts, ∀ x, τ.f (τ.f x) = x)
    (hcomm : ∀ τ₁ ∈ ts, ∀ τ₂ ∈ ts, ∀ x, τ₁.f (τ₂.f x) = τ₂.f (τ₁.f x)) :
    ∀ τ ∈ ts, ∀ x, τ.f ((listSignAvgProj ts).f x) = (listSignAvgProj ts).f x := by
  induction ts with
  | nil => intro _ h; cases h
  | cons σ ts ih =>
    intro τ hτ x
    rcases List.mem_cons.mp hτ with rfl | hmem
    · change τ.f ((singleSignProj τ).f ((listSignAvgProj ts).f x)) =
        (singleSignProj τ).f ((listSignAvgProj ts).f x)
      rw [singleSignProj_apply, map_smul, map_add, hinv τ (List.mem_cons_self ..), add_comm]
    · change τ.f ((singleSignProj σ).f ((listSignAvgProj ts).f x)) =
        (singleSignProj σ).f ((listSignAvgProj ts).f x)
      rw [singleSignProj_apply, map_smul, map_add,
        hcomm τ (List.mem_cons_of_mem _ hmem) σ (List.mem_cons_self ..),
        ih (fun t ht => hinv t (List.mem_cons_of_mem _ ht))
          (fun t₁ h₁ t₂ h₂ => hcomm t₁ (List.mem_cons_of_mem _ h₁) t₂ (List.mem_cons_of_mem _ h₂))
          τ hmem]

/-- The finite-family sign-averaging projector `∏ s, (1 + σ s)/2` on a bigraded complex `A` for
any finite type `ι` of commuting chain involutions (X l.3052–3070; F l.3398–3416). -/
def finiteSignAvgProj {A : GComplex k} {ι : Type} [Fintype ι]
    (σ : ι → GComplex.Hom A A) : GComplex.Hom A A :=
  listSignAvgProj ((Finset.univ.toList).map σ)

/-- The finite-family sign-averaging projector is idempotent and its range equals
`(fixedSubcomplex σ).carrier`. -/
theorem finiteSignAvgProj_spec {A : GComplex k} {ι : Type} [Fintype ι]
    (σ : ι → GComplex.Hom A A)
    (hinv : ∀ s x, (σ s).f ((σ s).f x) = x)
    (hcomm : ∀ s t x, (σ s).f ((σ t).f x) = (σ t).f ((σ s).f x)) :
    (∀ x : A.V, (finiteSignAvgProj σ).f ((finiteSignAvgProj σ).f x) = (finiteSignAvgProj σ).f x) ∧
      LinearMap.range (finiteSignAvgProj σ).f = (fixedSubcomplex σ).carrier := by
  let ts := (Finset.univ.toList).map σ
  have hmem : ∀ s : ι, σ s ∈ ts := fun s =>
    List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), rfl⟩
  have hinv' : ∀ τ ∈ ts, ∀ x, τ.f (τ.f x) = x := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨s, _, rfl⟩
    exact hinv s
  have hcomm' : ∀ τ₁ ∈ ts, ∀ τ₂ ∈ ts, ∀ x, τ₁.f (τ₂.f x) = τ₂.f (τ₁.f x) := by
    intro τ₁ h₁ τ₂ h₂
    rcases List.mem_map.mp h₁ with ⟨s, _, rfl⟩
    rcases List.mem_map.mp h₂ with ⟨t, _, rfl⟩
    exact hcomm s t
  have hfixed : ∀ s x, (σ s).f ((finiteSignAvgProj σ).f x) = (finiteSignAvgProj σ).f x :=
    fun s x => listSignAvgProj_fixed ts hinv' hcomm' (σ s) (hmem s) x
  have hidem : ∀ x, (finiteSignAvgProj σ).f ((finiteSignAvgProj σ).f x) =
      (finiteSignAvgProj σ).f x := fun x =>
    listSignAvgProj_apply_of_fixed ts _ fun τ hτ => by
      rcases List.mem_map.mp hτ with ⟨s, _, rfl⟩
      exact hfixed s x
  refine ⟨hidem, ?_⟩
  ext x
  simp only [LinearMap.mem_range, fixedSubcomplex, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearMap.id_apply]
  constructor
  · rintro ⟨y, rfl⟩ s
    exact hfixed s y
  · intro hx
    refine ⟨x, listSignAvgProj_apply_of_fixed ts x fun τ hτ => ?_⟩
    rcases List.mem_map.mp hτ with ⟨s, _, rfl⟩
    exact hx s

/-- The composite neutral averaging chain projector `M.project ∘ ∏ s, (1 + M.sign s)/2` on a
`RootedModel` with finitely many page cuts (X l.3016–3070). -/
def RootedModel.neutralAvgProj (M : RootedModel k) [Fintype M.PageCut] :
    GComplex.Hom M.rooted M.rooted :=
  M.project.comp (finiteSignAvgProj M.sign)

/-- **Exact agreement with the sign-invariant neutral projection** (Deliverable 2; X l.2491–2504,
3016–3070): `M.neutralAvgProj` is a chain idempotent whose image is identically equal to
`M.neutralSubcomplex.carrier`. -/
theorem RootedModel.neutralAvgProj_spec (M : RootedModel k) [Fintype M.PageCut] :
    (∀ x : M.rooted.V, M.neutralAvgProj.f (M.neutralAvgProj.f x) = M.neutralAvgProj.f x) ∧
      LinearMap.range M.neutralAvgProj.f = M.neutralSubcomplex.carrier := by
  obtain ⟨hSignIdem, hSignRange⟩ :=
    finiteSignAvgProj_spec M.sign M.sign_involution M.sign_commute
  have hcommProj : ∀ x, M.project.f ((finiteSignAvgProj M.sign).f x) =
      (finiteSignAvgProj M.sign).f (M.project.f x) :=
    listSignAvgProj_comm_of_comm _ M.project fun τ hτ => by
      rcases List.mem_map.mp hτ with ⟨s, _, rfl⟩
      exact M.project_sign s
  have hidem : ∀ x, M.neutralAvgProj.f (M.neutralAvgProj.f x) = M.neutralAvgProj.f x := by
    intro x
    change M.project.f ((finiteSignAvgProj M.sign).f
      (M.project.f ((finiteSignAvgProj M.sign).f x))) =
      M.project.f ((finiteSignAvgProj M.sign).f x)
    rw [← hcommProj, hSignIdem, zeroProject_idem]
  refine ⟨hidem, ?_⟩
  ext x
  simp only [LinearMap.mem_range, RootedModel.neutralSubcomplex, fixedSubcomplex,
    Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply]
  constructor
  · rintro ⟨y, rfl⟩ o
    cases o with
    | none =>
      exact zeroProject_idem M.sector ((finiteSignAvgProj M.sign).f y)
    | some s =>
      change (M.sign s).f (M.project.f ((finiteSignAvgProj M.sign).f y)) =
        M.project.f ((finiteSignAvgProj M.sign).f y)
      rw [← M.project_sign]
      have hfix : (M.sign s).f ((finiteSignAvgProj M.sign).f y) =
          (finiteSignAvgProj M.sign).f y := by
        have hmem : (finiteSignAvgProj M.sign).f y ∈ (fixedSubcomplex M.sign).carrier := by
          rw [← hSignRange]
          exact ⟨y, rfl⟩
        exact (Submodule.mem_iInf _).mp hmem s
      rw [hfix]
  · intro hx
    have h0 : M.project.f x = x := hx none
    have hsig : x ∈ LinearMap.range (finiteSignAvgProj M.sign).f := by
      rw [hSignRange]
      exact (Submodule.mem_iInf _).mpr fun s => hx (some s)
    rcases hsig with ⟨y, rfl⟩
    refine ⟨(finiteSignAvgProj M.sign).f y, ?_⟩
    change M.project.f ((finiteSignAvgProj M.sign).f ((finiteSignAvgProj M.sign).f y)) = _
    rw [hSignIdem, h0]

/-- Bigraded chain isomorphism identifying the positive subcomplex of `M.neutralAvgProj` with
`M.neutral`, yielding a direct-sum decomposition of `M.rooted.H` with `M.neutral.H` as a
bigraded summand. -/
def RootedModel.neutralAvgPosIso (M : RootedModel k) [Fintype M.PageCut] :
    BigradedChainIso (idempotentPosSubcomplex M.neutralAvgProj).complex M.neutral := by
  obtain ⟨hidem, hrange⟩ := M.neutralAvgProj_spec
  have hcar : (idempotentPosSubcomplex M.neutralAvgProj).carrier = M.neutralSubcomplex.carrier :=
    (idempotentPosSubcomplex_carrier M.neutralAvgProj hidem).trans hrange
  exact
    { toHom := (idempotentPosSubcomplex M.neutralAvgProj).mapTo M.neutralSubcomplex hcar.le
      invHom := M.neutralSubcomplex.mapTo (idempotentPosSubcomplex M.neutralAvgProj) hcar.ge
      leftInv x := Subtype.ext rfl
      rightInv y := Subtype.ext rfl }

/-- Direct-sum splitting `M.rooted.H ≃ₗ[k] M.neutral.H × ker(M.neutralAvgProj)` induced by
the sign-averaging neutral projector. -/
def RootedModel.rootedCohomologyNeutralSplitting (M : RootedModel k) [Fintype M.PageCut] :
    M.rooted.H ≃ₗ[k]
      M.neutral.H × (idempotentNegSubcomplex M.neutralAvgProj).complex.H :=
  (cohomologyIdempotentEquiv M.neutralAvgProj M.neutralAvgProj_spec.1).trans
    (LinearEquiv.prodCongr M.neutralAvgPosIso.cohomologyEquiv (LinearEquiv.refl k _))

/-- If a `GComplex k` `A` carries a `RootProjectorSplitting` on `A.H` whose diagonal involution
`J_diag` agrees with the cohomology map of a chain involution `τ`, then the trace-free diagonal
projector `S.diagProj` on `A.H` agrees identically with `(singleSignProj τ).mapH` on cohomology. -/
theorem RootProjectorSplitting.diagProj_eq_singleSignProj_mapH
    {R : Type*} [CommRing R] [Algebra k R] {A : GComplex k}
    [Module R A.H] [IsScalarTower k R A.H]
    (S : RootProjectorSplitting (k := k) (R := R) A.H)
    (τ : GComplex.Hom A A)
    (hDiag : S.diagInvolution = τ.mapH) :
    S.diagProj = (singleSignProj τ).mapH := by
  have hhalf : S.left.half = algebraMap k R (⅟(2 : k)) := by
    have h2 : (2 : R) * algebraMap k R (⅟(2 : k)) = 1 := by
      rw [← map_ofNat (algebraMap k R) 2, ← map_mul, mul_invOf_self, map_one]
    calc S.left.half = S.left.half * ((2 : R) * algebraMap k R (⅟(2 : k))) := by rw [h2, mul_one]
      _ = (2 * S.left.half) * algebraMap k R (⅟(2 : k)) := by ring
      _ = algebraMap k R (⅟(2 : k)) := by rw [S.left.twoHalf, one_mul]
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  change S.diagIdem • (A.cls x hx) =
    A.cls ((⅟(2 : k)) • (x + τ.f x)) ((singleSignProj τ).map_closed hx)
  unfold RootProjectorSplitting.diagIdem positiveWeight
  rw [mul_smul, add_smul, one_smul, hhalf, algebraMap_smul]
  have hτ : (S.left.involution * S.right.involution) • A.cls x hx =
      A.cls (τ.f x) (τ.map_closed hx) := by
    change S.diagInvolution (A.cls x hx) = _
    rw [hDiag]
    rfl
  rw [hτ]
  change (⅟(2 : k)) • ((Submodule.mkQ _ : A.cocycles →ₗ[k] A.H) ⟨x, hx⟩ +
      (Submodule.mkQ _ : A.cocycles →ₗ[k] A.H) ⟨τ.f x, τ.map_closed hx⟩) =
    (Submodule.mkQ _ : A.cocycles →ₗ[k] A.H) ⟨(⅟(2 : k)) • (x + τ.f x), _⟩
  rw [← map_add, ← map_smul]
  rfl

end SignAveraging

end RootProjectorLifting

/-! ## Section 3: `BankSweepNeutralBridge` — CyclicPage, AppendedHom, SweepPlacement & Charge -/

section BankSweepBridge

/-! ### Part 3A: `CohGE` and `Hdeg` transport for `CyclicPage` and `AppendedHom` -/

section CyclicAndAppendedTransport

variable {K : Type} [Field K]

/-- Transport of `CohGE` across a cyclic pants-page disk comparison (`CyclicPage.pageCoefficient`,
`CyclicPage.comparePageDisks`, X l.2675–2687; F l.263–266). -/
theorem cyclicPage_cohGE_iff_disks {B : Strict.DGBicat K} (N : B.BimoduleFamily)
    (u v : Σ p : B.Conf, (N.Cat p p).Obj) {E : DGCat K}
    (I : DGFunctor E (B.Cat u.1 v.1)) {Q : Strict.Bimodule E E}
    (recut : Strict.Bimodule.Hom Q (Strict.DGBicat.pageCoefficient N u v I))
    {V : GComplex K} (glue : GComplex.Hom (Strict.DGBicat.traceHom N u v) V)
    (hGlue : glue.QuasiIso)
    (hBands : (Strict.DGBicat.pageBandComparison N u v I).QuasiIso)
    (hDisk : ∀ a b, (recut.app a b).QuasiIso) (d : ℤ) :
    (Strict.Trace.complex Q).CohGE d ↔ V.CohGE d := by
  have hComp : (Strict.DGBicat.comparePageDisks N u v I recut).QuasiIso :=
    Strict.DGBicat.comparePageDisks_quasiIso N u v I recut hDisk hBands
  constructor
  · intro hQ
    exact GComplex.CohGE.of_surjective glue hGlue.2
      (GComplex.CohGE.of_surjective (Strict.DGBicat.comparePageDisks N u v I recut) hComp.2 hQ)
  · intro hV
    exact GComplex.CohGE.of_injective (Strict.DGBicat.comparePageDisks N u v I recut) hComp.1
      (GComplex.CohGE.of_injective glue hGlue.1 hV)

/-- Transport of `CohGE` from `Trace.complex (pageCoefficient N u v I)` to `V`. -/
theorem cyclicPage_cohGE_iff_pageCoefficient {B : Strict.DGBicat K} (N : B.BimoduleFamily)
    (u v : Σ p : B.Conf, (N.Cat p p).Obj) {E : DGCat K}
    (I : DGFunctor E (B.Cat u.1 v.1))
    {V : GComplex K} (glue : GComplex.Hom (Strict.DGBicat.traceHom N u v) V)
    (hGlue : glue.QuasiIso)
    (hBands : (Strict.DGBicat.pageBandComparison N u v I).QuasiIso) (d : ℤ) :
    (Strict.Trace.complex (Strict.DGBicat.pageCoefficient N u v I)).CohGE d ↔ V.CohGE d :=
  ⟨fun hP => GComplex.CohGE.of_surjective glue hGlue.2
      (GComplex.CohGE.of_surjective (Strict.DGBicat.pageBandComparison N u v I) hBands.2 hP),
    fun hV => GComplex.CohGE.of_injective (Strict.DGBicat.pageBandComparison N u v I) hBands.1
      (GComplex.CohGE.of_injective glue hGlue.1 hV)⟩

/-- `CohGE` equivalence between the appended Hom bar `barTensor (x.right y) (x.left y)` and the
uncut face Hom `F.C.Hom (F.obj a) (F.obj b)`, given `MarkedExcision.HomReading`s `x, y`
(F l.254–266). -/
theorem homReading_cohGE_iff_barTensor {X : ClosedSmooth4} {cut : Cut X}
    {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
    {F : FaceTheory K o cut T} {C : S.ProductCollar} {E : MarkedExcision F C}
    {a b : F.Link} (x : MarkedExcision.HomReading E a) (y : MarkedExcision.HomReading E b)
    (d : ℤ) :
    (DGCat.barTensor (x.right y) (x.left y)).CohGE d ↔ (F.C.Hom (F.obj a) (F.obj b)).CohGE d :=
  ⟨fun hB => GComplex.CohGE.of_surjective (x.compareHom y) (x.compareHom_quasiIso y).2 hB,
    fun hF => GComplex.CohGE.of_injective (x.compareHom y) (x.compareHom_quasiIso y).1 hF⟩

/-- `CohGE` equivalence between a recut disk bar `barTensor R L` and the uncut face Hom
(F l.254–266, X l.2675–2687). -/
theorem homReading_cohGE_iff_recut {X : ClosedSmooth4} {cut : Cut X}
    {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
    {F : FaceTheory K o cut T} {C : S.ProductCollar} {E : MarkedExcision F C}
    {a b : F.Link} (x : MarkedExcision.HomReading E a) (y : MarkedExcision.HomReading E b)
    {D : DGCat K} (J : DGFunctor D (E.bands.Cat x.profile y.profile))
    {R : D.RightModule} {L : D.LeftModule}
    (r : R.Hom (J.restrictRight (x.right y)))
    (l : L.Hom (J.restrictLeft (x.left y)))
    (hj : (J.restrictedBarComparison (x.right y) (x.left y)).QuasiIso)
    (hr : ∀ c, (r.app c).QuasiIso) (hl : ∀ c, (l.app c).QuasiIso) (d : ℤ) :
    (DGCat.barTensor R L).CohGE d ↔ (F.C.Hom (F.obj a) (F.obj b)).CohGE d :=
  ⟨fun hB => GComplex.CohGE.of_surjective (x.compareRecut y J r l)
      (x.compareRecut_quasiIso y J r l hj hr hl).2 hB,
    fun hF => GComplex.CohGE.of_injective (x.compareRecut y J r l)
      (x.compareRecut_quasiIso y J r l hj hr hl).1 hF⟩

/-! ### Part 3B: Pushforward, diagonal degree, and regularity of `SignedSweepReading` -/

/-- Push a `SignedSweepReading` forward along any bigraded chain map `φ : Hom E₁ E₂`. -/
def pushSweepReading {E₁ E₂ : GComplex K} (φ : GComplex.Hom E₁ E₂)
    (R : SignedSweepReading E₁) : SignedSweepReading E₂ where
  cutCategory := R.cutCategory
  exterior := R.exterior
  place := φ.comp R.place
  cycle := R.cycle
  cycle_deg := R.cycle_deg

/-- The Laurent coefficients of a pushed-forward sweep reading are the images under `φ.mapH`. -/
theorem pushSweepReading_coeff {E₁ E₂ : GComplex K} (φ : GComplex.Hom E₁ E₂)
    (R : SignedSweepReading E₁) (n : ℤ) :
    (pushSweepReading φ R).coeff n = φ.mapH (R.coeff n) :=
  GComplex.Hom.mapH_comp φ R.place _

/-- Every centered paired sweep coefficient `R.coeff n` lies in diagonal degree `δ = 0`
(since `-2n + 2n = 0`, F l.2479, 2492–2494). -/
theorem sweepCoeff_mem_Hδ_zero {E : GComplex K} (R : SignedSweepReading E) (n : ℤ) :
    R.coeff n ∈ E.Hδ 0 :=
  E.Hdeg_le_Hδ (by omega) (R.coeff_deg n)

/-- Any diagonal lower bound `CohGE d` with `0 < d` forces all sweep coefficients to vanish. -/
theorem sweepCoeff_eq_zero_of_cohGE {E : GComplex K} (R : SignedSweepReading E)
    {d : ℤ} (hd : 0 < d) (hE : E.CohGE d) (n : ℤ) :
    R.coeff n = 0 := by
  have hmem := sweepCoeff_mem_Hδ_zero R n
  rw [hE 0 hd, Submodule.mem_bot] at hmem
  exact hmem

/-- **Regularity from nonpositive cohomology**: `CohHLE 0` forces every negative Laurent
coefficient (`n < 0`) of any `SignedSweepReading` to vanish (F l.2489–2490; X l.2675–2687). -/
theorem sweepCoeff_eq_zero_of_cohHLE_zero {E : GComplex K} (R : SignedSweepReading E)
    (hE : E.CohHLE 0) {n : ℤ} (hn : n < 0) :
    R.coeff n = 0 := by
  have hmem := R.coeff_deg n
  rw [hE (-2 * n) (2 * n) (by omega), Submodule.mem_bot] at hmem
  exact hmem

end CyclicAndAppendedTransport

/-! ### Part 3C: Neutral charge-zero grading via `InterfaceCharge` -/

section NeutralChargeGrading

variable {Cuff Pants Slot Seam Match : Type} [Fintype Slot]
  (pages : Interface Cuff Pants) (exterior : Interface Slot Seam)
  (marks : Interface.MatchMarks Slot Match)

/-- A `SewingCharge` class is neutral iff both its page incidence charge and its exterior match
charge vanish (X l.2790, 3046–3051). -/
theorem sewingCharge_neutral_iff (γ : SewingCharge pages exterior marks) :
    γ = 0 ↔ γ.1 = 0 ∧ γ.2 = 0 :=
  Prod.ext_iff

/-- Every representative `(nPage, (nExt, b))` of the neutral class `0 : SewingCharge` has even
physical offsets at every page cuff bank and every exterior seam bank (X l.2726–2733,
2786–2790). -/
theorem sewingCharge_neutral_even_offsets
    (nPage : pages.offsets) (nExt : exterior.offsets) (b : Match → EvenCharge)
    (hNeutral :
      ((QuotientAddGroup.mk' pages.incidenceRelation.range nPage,
        QuotientAddGroup.mk' (exterior.jointRelation marks).range (nExt, b)) :
        SewingCharge pages exterior marks) = 0) :
    (∀ l : Cuff × Bool, Even (nPage.val l)) ∧ (∀ l : Slot × Bool, Even (nExt.val l)) := by
  rcases (sewingCharge_neutral_iff pages exterior marks _).mp hNeutral with ⟨hP, hE⟩
  have hInc : QuotientAddGroup.mk' exterior.incidenceRelation.range nExt = 0 := by
    have hF := congrArg (exterior.forgetMatches marks) hE
    simpa [Interface.forgetMatches] using hF
  exact ⟨pages.even_of_incidence_neutral hP, exterior.even_of_incidence_neutral hInc⟩

/-- When the exterior incidence offsets are zero and the two marked slot axes jointly detect
slot charges, a neutral `SewingCharge` forces the match label `b` to be the vacuum `0`
(X l.2786–2789, 3046–3051). -/
theorem sewingCharge_neutral_vacuum_match
    (detect : ∀ s v, exterior.offset s false v = 0 → exterior.offset s true v = 0 → v = 0)
    (nPage : pages.offsets) (b : Match → EvenCharge)
    (hNeutral :
      ((QuotientAddGroup.mk' pages.incidenceRelation.range nPage,
        exterior.matchInclusion marks b) : SewingCharge pages exterior marks) = 0) :
    b = 0 := by
  rcases (sewingCharge_neutral_iff pages exterior marks _).mp hNeutral with ⟨_, hE⟩
  exact (exterior.matchInclusion_eq_zero_iff marks detect b).mp hE

/-- Absorbing a slot letter on the negative (`false`) vs positive (`true`) bank preserves the
total `SewingCharge` class, matching band-morphism balancing across the joining collar
(X l.2887–2905). -/
theorem sewingCharge_absorb_invariant
    (γPage : pages.IncidenceCharge) (nExt : exterior.offsets × (Match → EvenCharge))
    (s : Slot) (v : EvenCharge) :
    ((γPage, QuotientAddGroup.mk' (exterior.jointRelation marks).range
        (nExt + exterior.absorb marks s false v)) : SewingCharge pages exterior marks) =
      (γPage, QuotientAddGroup.mk' (exterior.jointRelation marks).range
        (nExt + exterior.absorb marks s true v)) :=
  Prod.ext rfl (exterior.absorb_same_charge marks nExt s v)

end NeutralChargeGrading

/-! ### Part 3D: Unified `BankSweepNeutralBridge` -/

/-- **Bank-Local Sweep & Neutral Sewing Bridge** (Deliverable 3; C8/C10; X l.2675–2792,
2874–3070; F l.254–266, 2467–2496). Combines:
- a `CyclicPage` disk-cut presentation via `pageCoefficient` and `comparePageDisks`,
- a `MarkedExcision.HomReading` appended Hom bar with bank-local `SweepPlacement`, and
- a `RootedModel` equipped with a `NeutralDescentPackage` (`C ≃ (Wgraded 0)^{sign} ≃ neutral`),
transporting `CohGE`, `CohHLE`, sweep regularity/vanishing, band-morphism balancing, and
`InterfaceCharge` neutrality across all layers. -/
structure BankSweepNeutralBridge {k : Type} [Field k]
    {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
    {F : FaceTheory k o cut T} {C : S.ProductCollar} (E : MarkedExcision F C)
    (a b : F.Link) where
  /-- Marked collared tangle reading for the source link `a`. -/
  srcReading : MarkedExcision.HomReading E a
  /-- Marked collared tangle reading for the target link `b`. -/
  tgtReading : MarkedExcision.HomReading E b
  /-- Joining band tangle between the lifted profiles of `a` and `b`. -/
  band : C.BandTangle (E.profile srcReading.profile) (E.profile tgtReading.profile)
  /-- Ambient strict dg bicategory for the cyclic pants-page self-cut. -/
  pageBicat : Strict.DGBicat k
  /-- Bimodule family on the cyclic pants page. -/
  pageFamily : pageBicat.BimoduleFamily
  /-- Source object pair for the self-cut trace. -/
  pageSrc : Σ p : pageBicat.Conf, (pageFamily.Cat p p).Obj
  /-- Target object pair for the self-cut trace. -/
  pageTgt : Σ p : pageBicat.Conf, (pageFamily.Cat p p).Obj
  /-- Planar-band index dg category on the common pants page. -/
  pageIndex : DGCat k
  /-- Inclusion functor of planar page bands into the full page Hom category. -/
  pageFunctor : DGFunctor pageIndex (pageBicat.Cat pageSrc.1 pageTgt.1)
  /-- Disk-cut bimodule over the planar page bands. -/
  diskBimodule : Strict.Bimodule pageIndex pageIndex
  /-- Comparison map from the disk bimodule to `CyclicPage.pageCoefficient`. -/
  diskRecut : Strict.Bimodule.Hom diskBimodule
    (Strict.DGBicat.pageCoefficient pageFamily pageSrc pageTgt pageFunctor)
  /-- Self-cut gluing map from `traceHom` into the uncut face Hom `F.C.Hom (F.obj a) (F.obj b)`. -/
  pageGlue : GComplex.Hom (Strict.DGBicat.traceHom pageFamily pageSrc pageTgt)
    (F.C.Hom (F.obj a) (F.obj b))
  /-- Quasi-isomorphism witness for the self-cut gluing map. -/
  pageGlueQuasiIso : pageGlue.QuasiIso
  /-- Quasi-isomorphism witness for the planar-band comparison. -/
  pageBandsQuasiIso :
    (Strict.DGBicat.pageBandComparison pageFamily pageSrc pageTgt pageFunctor).QuasiIso
  /-- Objectwise quasi-isomorphism witness for the disk recut comparison. -/
  diskRecutQuasiIso : ∀ p q, (diskRecut.app p q).QuasiIso
  /-- The graded rooted sewing model carrying `SewingCharge`. -/
  model : RootedModel k
  /-- The descended unrooted/neutral chain complex `C` of the `NeutralDescentPackage`. -/
  descended : GComplex k
  /-- Charge-zero sign-invariant descent package `descended ≃ (Wgraded 0)^{sign} ≃ neutral`. -/
  descent : NeutralDescentPackage model descended
  /-- Comparison chain map from the uncut face Hom to the neutral sewing model `model.neutral`. -/
  toNeutral : GComplex.Hom (F.C.Hom (F.obj a) (F.obj b)) model.neutral
  /-- Quasi-isomorphism witness for the neutral comparison. -/
  toNeutralQuasiIso : toNeutral.QuasiIso

namespace BankSweepNeutralBridge

variable {k : Type} [Field k]
  {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
  {F : FaceTheory k o cut T} {C : S.ProductCollar} {E : MarkedExcision F C}
  {a b : F.Link} (B : BankSweepNeutralBridge E a b)

/-- The active negative-bank Hom complex at the bridge's joining band. -/
abbrev activeBankHom : GComplex k :=
  (B.srcReading.right B.tgtReading).obj (E.bandObj _ _ B.band)

/-- The spectator positive-bank Hom complex at the bridge's joining band. -/
abbrev spectatorBankHom : GComplex k :=
  (B.srcReading.left B.tgtReading).obj (E.bandObj _ _ B.band)

/-- The cyclic page coefficient bimodule of the bridge. -/
abbrev cyclicCoeff : Strict.Bimodule B.pageIndex B.pageIndex :=
  Strict.DGBicat.pageCoefficient B.pageFamily B.pageSrc B.pageTgt B.pageFunctor

/-- `CohGE d` equivalence between the cyclic disk trace and the uncut face Hom. -/
theorem cohGE_iff_cyclicDisks (d : ℤ) :
    (Strict.Trace.complex B.diskBimodule).CohGE d ↔ (F.C.Hom (F.obj a) (F.obj b)).CohGE d :=
  cyclicPage_cohGE_iff_disks B.pageFamily B.pageSrc B.pageTgt B.pageFunctor
    B.diskRecut B.pageGlue B.pageGlueQuasiIso B.pageBandsQuasiIso B.diskRecutQuasiIso d

/-- `CohGE d` equivalence between the cyclic `pageCoefficient` trace and the uncut face Hom. -/
theorem cohGE_iff_pageCoefficient (d : ℤ) :
    (Strict.Trace.complex B.cyclicCoeff).CohGE d ↔ (F.C.Hom (F.obj a) (F.obj b)).CohGE d :=
  cyclicPage_cohGE_iff_pageCoefficient B.pageFamily B.pageSrc B.pageTgt B.pageFunctor
    B.pageGlue B.pageGlueQuasiIso B.pageBandsQuasiIso d

/-- `CohGE d` equivalence between the appended Hom bar and the uncut face Hom. -/
theorem cohGE_iff_appendedBar (d : ℤ) :
    (DGCat.barTensor (B.srcReading.right B.tgtReading) (B.srcReading.left B.tgtReading)).CohGE d ↔
      (F.C.Hom (F.obj a) (F.obj b)).CohGE d :=
  homReading_cohGE_iff_barTensor B.srcReading B.tgtReading d

/-- `CohGE d` equivalence between the uncut face Hom and `B.model.neutral`. -/
theorem cohGE_iff_neutral (d : ℤ) :
    (F.C.Hom (F.obj a) (F.obj b)).CohGE d ↔ B.model.neutral.CohGE d :=
  ⟨fun hF => GComplex.CohGE.of_surjective B.toNeutral B.toNeutralQuasiIso.2 hF,
    fun hN => GComplex.CohGE.of_injective B.toNeutral B.toNeutralQuasiIso.1 hN⟩

/-- Combined `CohGE d` equivalence given `B : BankSweepNeutralBridge`, linking the cyclic disk
trace, the appended Hom bar, the charge-zero sign invariants `(Wgraded 0)^{sign}`,
`B.model.neutral`, and `B.descended`. -/
theorem cohGE_all_iff (d : ℤ) :
    ((Strict.Trace.complex B.diskBimodule).CohGE d ↔ B.descended.CohGE d) ∧
      ((DGCat.barTensor (B.srcReading.right B.tgtReading)
        (B.srcReading.left B.tgtReading)).CohGE d ↔ B.descended.CohGE d) ∧
      (B.model.zeroSectorInvariants.complex.CohGE d ↔ B.descended.CohGE d) := by
  have h1 : (F.C.Hom (F.obj a) (F.obj b)).CohGE d ↔ B.descended.CohGE d :=
    (B.cohGE_iff_neutral d).trans (B.descent.cohGE_iff d).symm
  exact ⟨(B.cohGE_iff_cyclicDisks d).trans h1,
    (B.cohGE_iff_appendedBar d).trans h1,
    (B.descent.toZeroSector.cohGE_iff d).symm⟩

/-- Nonpositive cyclic disk bounds (`CyclicPage.pageCohHLE_of_disks`) transport all the way to
`CohHLE 0` on `F.C.Hom (F.obj a) (F.obj b)`, `B.model.neutral`,
`B.model.zeroSectorInvariants.complex`, and `B.descended`. -/
theorem cohHLE_zero_all_of_disks
    (hPage : ∀ p q, (B.pageIndex.Hom p q).CohHLE 0)
    (hCoeff : ∀ p q, (B.diskBimodule.obj p q).CohHLE 0) :
    (F.C.Hom (F.obj a) (F.obj b)).CohHLE 0 ∧ B.model.neutral.CohHLE 0 ∧
      B.model.zeroSectorInvariants.complex.CohHLE 0 ∧ B.descended.CohHLE 0 := by
  have hFace : (F.C.Hom (F.obj a) (F.obj b)).CohHLE 0 :=
    Strict.DGBicat.pageCohHLE_of_disks B.pageFamily B.pageSrc B.pageTgt B.pageFunctor
      B.diskRecut B.pageGlue B.pageGlueQuasiIso B.pageBandsQuasiIso B.diskRecutQuasiIso
      hPage hCoeff
  have hNeu : B.model.neutral.CohHLE 0 := fun h q hh =>
    (B.toNeutralQuasiIso.Hdeg_eq_bot_iff h q).mp (hFace h q hh)
  have hZero : B.model.zeroSectorInvariants.complex.CohHLE 0 :=
    (B.descent.zeroSectorToNeutral.cohHLE_iff 0).mpr hNeu
  have hDesc : B.descended.CohHLE 0 := (B.descent.cohHLE_iff 0).mpr hNeu
  exact ⟨hFace, hNeu, hZero, hDesc⟩

/-- Transport a bank-local sweep reading `R` on the active negative bank (with spectator cocycle
`v`) through `SweepPlacement.sewSweep` into the neutral sewing model `B.model.neutral`. -/
def neutralSweep (v : B.spectatorBankHom.cocycles) (hv : v.val ∈ B.spectatorBankHom.deg 0 0)
    (R : SignedSweepReading B.activeBankHom) :
    SignedSweepReading B.model.neutral :=
  pushSweepReading B.toNeutral (B.srcReading.sewSweep B.tgtReading B.band v hv R)

/-- Transport a bank-local sweep reading all the way into the descended complex `B.descended`. -/
def descendedSweep (v : B.spectatorBankHom.cocycles) (hv : v.val ∈ B.spectatorBankHom.deg 0 0)
    (R : SignedSweepReading B.activeBankHom) :
    SignedSweepReading B.descended :=
  pushSweepReading B.descent.toNeutral.invHom (B.neutralSweep v hv R)

/-- Explicit formula for the Laurent coefficients of `neutralSweep` via `sewSweep_coeff`. -/
theorem neutralSweep_coeff (v : B.spectatorBankHom.cocycles)
    (hv : v.val ∈ B.spectatorBankHom.deg 0 0)
    (R : SignedSweepReading B.activeBankHom) (n : ℤ) :
    (B.neutralSweep v hv R).coeff n =
      B.toNeutral.mapH
        ((B.srcReading.sweepPair B.tgtReading B.band).mapH₂
          (R.coeff n) (B.spectatorBankHom.cls v.val v.property)) := by
  rw [neutralSweep, pushSweepReading_coeff, B.srcReading.sewSweep_coeff]

/-- Explicit formula for the Laurent coefficients of `descendedSweep` via
`NeutralDescentPackage.cohomologyEquiv.symm`. -/
theorem descendedSweep_coeff (v : B.spectatorBankHom.cocycles)
    (hv : v.val ∈ B.spectatorBankHom.deg 0 0)
    (R : SignedSweepReading B.activeBankHom) (n : ℤ) :
    (B.descendedSweep v hv R).coeff n =
      B.descent.cohomologyEquiv.symm ((B.neutralSweep v hv R).coeff n) := by
  rw [descendedSweep, pushSweepReading_coeff]
  rfl

/-- Under nonpositive cyclic disk bounds, every negative Laurent coefficient (`n < 0`) of a
bank-local sweep reading vanishes in the face Hom, in `B.model.neutral`, and in `B.descended`
(F l.2489–2490; X l.2675–2687). -/
theorem neutralSweep_regular_of_disks
    (hPage : ∀ p q, (B.pageIndex.Hom p q).CohHLE 0)
    (hCoeff : ∀ p q, (B.diskBimodule.obj p q).CohHLE 0)
    (v : B.spectatorBankHom.cocycles) (hv : v.val ∈ B.spectatorBankHom.deg 0 0)
    (R : SignedSweepReading B.activeBankHom) {n : ℤ} (hn : n < 0) :
    (B.srcReading.sewSweep B.tgtReading B.band v hv R).coeff n = 0 ∧
      (B.neutralSweep v hv R).coeff n = 0 ∧
      (B.descendedSweep v hv R).coeff n = 0 := by
  obtain ⟨hFace, hNeu, _, hDesc⟩ := B.cohHLE_zero_all_of_disks hPage hCoeff
  exact ⟨sweepCoeff_eq_zero_of_cohHLE_zero _ hFace hn,
    sweepCoeff_eq_zero_of_cohHLE_zero _ hNeu hn,
    sweepCoeff_eq_zero_of_cohHLE_zero _ hDesc hn⟩

/-- Any positive diagonal lower bound `CohGE d` (`0 < d`) on the cyclic disk trace (or
equivalently on the appended Hom bar or descended complex) forces all Laurent coefficients of
bank-local sweep readings to vanish across all three models. -/
theorem neutralSweep_vanish_of_disk_cohGE {d : ℤ} (hd : 0 < d)
    (hDisk : (Strict.Trace.complex B.diskBimodule).CohGE d)
    (v : B.spectatorBankHom.cocycles) (hv : v.val ∈ B.spectatorBankHom.deg 0 0)
    (R : SignedSweepReading B.activeBankHom) (n : ℤ) :
    (B.srcReading.sewSweep B.tgtReading B.band v hv R).coeff n = 0 ∧
      (B.neutralSweep v hv R).coeff n = 0 ∧
      (B.descendedSweep v hv R).coeff n = 0 := by
  have hFace : (F.C.Hom (F.obj a) (F.obj b)).CohGE d := (B.cohGE_iff_cyclicDisks d).mp hDisk
  have hNeu : B.model.neutral.CohGE d := (B.cohGE_iff_neutral d).mp hFace
  have hDesc : B.descended.CohGE d := (B.descent.cohGE_iff d).mpr hNeu
  exact ⟨sweepCoeff_eq_zero_of_cohGE _ hd hFace n,
    sweepCoeff_eq_zero_of_cohGE _ hd hNeu n,
    sweepCoeff_eq_zero_of_cohGE _ hd hDesc n⟩

/-- Moving a band morphism from the spectator bank to the active bank (`sweepPair_balance`) gives
the same cohomology class in `B.model.neutral.H` and in `B.descended.H`
(F l.254–266, 2564–2574). -/
theorem neutral_sweepPair_balance
    (band' : C.BandTangle (E.profile B.srcReading.profile) (E.profile B.tgtReading.profile))
    (m : ((B.srcReading.right B.tgtReading).obj (E.bandObj _ _ band')).H)
    (f : ((E.bands.Cat B.srcReading.profile B.tgtReading.profile).Hom
      (E.bandObj _ _ B.band) (E.bandObj _ _ band')).H)
    (v : B.spectatorBankHom.H) :
    B.descent.cohomologyEquiv.symm
      (B.toNeutral.mapH
        ((B.srcReading.sweepPair B.tgtReading band').mapH₂ m
          (((B.srcReading.left B.tgtReading).act _ _).mapH₂ f v))) =
      B.descent.cohomologyEquiv.symm
        (B.toNeutral.mapH
          ((B.srcReading.sweepPair B.tgtReading B.band).mapH₂
            (((B.srcReading.right B.tgtReading).act _ _).mapH₂ m f) v)) := by
  rw [B.srcReading.sweepPair_balance B.tgtReading B.band band' m f v]

/-- Charge-zero grading properties for the bridge's `RootedModel`: a neutral `SewingCharge`
representative has even page and exterior offsets, forces vacuum match labels under axis
detection, and is invariant under swapping left/right slot bank absorptions. -/
theorem model_chargeZero_properties
    (nPage : B.model.pages.offsets) (nExt : B.model.exterior.offsets)
    (bMatch : B.model.Match → EvenCharge)
    (hNeutral :
      ((QuotientAddGroup.mk' B.model.pages.incidenceRelation.range nPage,
        QuotientAddGroup.mk' (B.model.exterior.jointRelation B.model.marks).range (nExt, bMatch)) :
        B.model.Charge) = 0)
    (s : Fin 11) (v : EvenCharge) :
    (∀ l : B.model.Cuff × Bool, Even (nPage.val l)) ∧
      (∀ l : Fin 11 × Bool, Even (nExt.val l)) ∧
      ((QuotientAddGroup.mk' B.model.pages.incidenceRelation.range nPage,
        QuotientAddGroup.mk' (B.model.exterior.jointRelation B.model.marks).range
          ((nExt, bMatch) + B.model.exterior.absorb B.model.marks s false v)) :
        B.model.Charge) =
        (QuotientAddGroup.mk' B.model.pages.incidenceRelation.range nPage,
          QuotientAddGroup.mk' (B.model.exterior.jointRelation B.model.marks).range
            ((nExt, bMatch) + B.model.exterior.absorb B.model.marks s true v)) := by
  obtain ⟨hP, hE⟩ :=
    sewingCharge_neutral_even_offsets B.model.pages B.model.exterior B.model.marks
      nPage nExt bMatch hNeutral
  exact ⟨hP, hE,
    sewingCharge_absorb_invariant B.model.pages B.model.exterior B.model.marks
      (QuotientAddGroup.mk' B.model.pages.incidenceRelation.range nPage) (nExt, bMatch) s v⟩

/-- For an endomorphism bridge (`a = b`, `srcReading = tgtReading`), transport a negative-bank
endomorphism sweep reading (`SweepPlacement.negativeSweep`) into `B.model.neutral` and
`B.descended`, preserving all Laurent coefficients and regularity. -/
def negativeBankNeutralSweep
    {a : F.Link} (B : BankSweepNeutralBridge E a a)
    (R : SignedSweepReading
      ((E.negative.Cat B.srcReading.profile).Hom B.srcReading.obj.2.1 B.srcReading.obj.2.1)) :
    SignedSweepReading B.model.neutral :=
  pushSweepReading B.toNeutral (B.srcReading.negativeSweep R)

/-- Formula for the Laurent coefficients of `negativeBankNeutralSweep`. -/
theorem negativeBankNeutralSweep_coeff
    {a : F.Link} (B : BankSweepNeutralBridge E a a)
    (R : SignedSweepReading
      ((E.negative.Cat B.srcReading.profile).Hom B.srcReading.obj.2.1 B.srcReading.obj.2.1))
    (n : ℤ) :
    (negativeBankNeutralSweep B R).coeff n =
      B.toNeutral.mapH (B.srcReading.negativeSweepPlace.mapH (R.coeff n)) := by
  rw [negativeBankNeutralSweep, pushSweepReading_coeff, B.srcReading.negativeSweep_coeff]

/-- Regularity of `negativeBankNeutralSweep` from nonpositive cyclic disk bounds: all negative
Laurent coefficients vanish in `B.model.neutral` and in `B.descended`. -/
theorem negativeBankNeutralSweep_regular_of_disks
    {a : F.Link} (B : BankSweepNeutralBridge E a a)
    (hPage : ∀ p q, (B.pageIndex.Hom p q).CohHLE 0)
    (hCoeff : ∀ p q, (B.diskBimodule.obj p q).CohHLE 0)
    (R : SignedSweepReading
      ((E.negative.Cat B.srcReading.profile).Hom B.srcReading.obj.2.1 B.srcReading.obj.2.1))
    {n : ℤ} (hn : n < 0) :
    (negativeBankNeutralSweep B R).coeff n = 0 ∧
      (pushSweepReading B.descent.toNeutral.invHom (negativeBankNeutralSweep B R)).coeff n = 0 := by
  obtain ⟨_, hNeu, _, hDesc⟩ := B.cohHLE_zero_all_of_disks hPage hCoeff
  exact ⟨sweepCoeff_eq_zero_of_cohHLE_zero _ hNeu hn,
    sweepCoeff_eq_zero_of_cohHLE_zero _ hDesc hn⟩

end BankSweepNeutralBridge

end BankSweepBridge

end ExoticS4.NeutralSewing
