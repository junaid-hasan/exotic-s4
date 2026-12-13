module

public import ExoticS4.Lib.Gl2.Blanchet.BindingMatrixFactorization
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Evaluation radicals for webs with binding intervals

Fix the order of the two blue sides at every boundary vertex. The actual
reflected whole-web closure defines a bilinear pairing on finite linear
combinations of all compatible prefoams. Quotient its two arguments by
their respective evaluation radicals (BHPW (2.23), l.728–747;
F l.1213–1219). No symmetry of the pairing or partial-composition
preservation is assumed.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

variable {W : BicoloredWeb} (P : WebPrefoam W)

/-- Prefoams with the specified ordered blue sides at every boundary
vertex. Binding matchings, facet genera, dots and internal circular
bindings remain arbitrary (BHPW Figure 1, l.478–487, 728–747). -/
abbrev CompatiblePrefoam := {F : WebPrefoam W // P.BlueCornersCompatible F}

variable (R : Type*) [CommRing R]

/-- Finite linear combinations with fixed ordered blue boundary sides
(BHPW l.478–487, 728–747). -/
abbrev WebCombinations := P.CompatiblePrefoam →₀ Coeff R

/-- The actual reflected whole-boundary gluing evaluation, extended
linearly in both prefoams (BHPW l.597–627, 728–747). -/
def webClosurePairing :
    P.WebCombinations R →ₗ[Coeff R] P.WebCombinations R →ₗ[Coeff R] Coeff R :=
  Finsupp.lift _ _ _ fun F => Finsupp.lift _ _ _ fun G =>
    (F.val.closedWebComposite G.val
      (fun v j => (F.property v j).symm.trans (G.property v j))).eval R

/-- On generators this is the evaluation of the constructed closed
prefoam, including all ordered binding attachments (BHPW l.728–747). -/
@[simp] theorem webClosurePairing_single (F G : P.CompatiblePrefoam) (a b : Coeff R) :
    P.webClosurePairing R (Finsupp.single F a) (Finsupp.single G b) =
      a * b * (F.val.closedWebComposite G.val
        (fun v j => (F.property v j).symm.trans (G.property v j))).eval R := by
  simp [webClosurePairing, Finsupp.lift_apply, Finsupp.sum_single_index, mul_assoc]

/-- The left evaluation radical consists of combinations vanishing
against every compatible closing prefoam (BHPW l.728–747). -/
def webRadical : Submodule (Coeff R) (P.WebCombinations R) :=
  LinearMap.ker (P.webClosurePairing R)

/-- The right evaluation radical uses the same actual reflected
pairing with its arguments exchanged (BHPW l.597–627, 728–747). -/
def webClosingRadical : Submodule (Coeff R) (P.WebCombinations R) :=
  LinearMap.ker (P.webClosurePairing R).flip

/-- Universal states on an abstract web with its specified blue-side
order. No identification with embedded foams is asserted
(BHPW l.728–747; F l.1213–1219). -/
abbrev WebStateSpace := P.WebCombinations R ⧸ P.webRadical R

/-- Universal closing states for the right argument of the reflected
closure pairing (BHPW l.597–627, 728–747). -/
abbrev WebClosingStateSpace := P.WebCombinations R ⧸ P.webClosingRadical R

/-- Whole-boundary evaluation descends in both arguments through their
evaluation radicals, without a symmetry hypothesis (BHPW l.728–747). -/
def webStatePairing :
    P.WebStateSpace R →ₗ[Coeff R] P.WebClosingStateSpace R →ₗ[Coeff R] Coeff R :=
  (P.webClosurePairing R).liftQ₂ (P.webRadical R) (P.webClosingRadical R) le_rfl le_rfl

/-- The universal state of a compatible prefoam (BHPW l.728–747). -/
def webState (F : P.CompatiblePrefoam) : P.WebStateSpace R :=
  (P.webRadical R).mkQ (Finsupp.single F 1)

/-- The universal closing state of a compatible prefoam
(BHPW l.597–627, 728–747). -/
def webClosingState (F : P.CompatiblePrefoam) : P.WebClosingStateSpace R :=
  (P.webClosingRadical R).mkQ (Finsupp.single F 1)

/-- Quotient pairing reproduces the actual whole-boundary evaluation
on arbitrary linear combinations (BHPW l.728–747). -/
@[simp] theorem webStatePairing_mk (x y : P.WebCombinations R) :
    P.webStatePairing R (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      P.webClosurePairing R x y := rfl

/-- A state vanishes exactly when every compatible closing generator
has zero evaluation (BHPW l.728–747). -/
theorem webStateSpace_mk_eq_zero_iff (x : P.WebCombinations R) :
    (P.webRadical R).mkQ x = 0 ↔
      ∀ G : P.CompatiblePrefoam, P.webClosurePairing R x (Finsupp.single G 1) = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change P.webClosurePairing R x = 0 ↔ _
  rw [← (Finsupp.lift (Coeff R) (Coeff R) P.CompatiblePrefoam).symm.injective.eq_iff]
  exact funext_iff

/-- Equality of universal states is equality in all actual compatible
closures (BHPW l.728–747). -/
theorem webStateSpace_mk_eq_iff (x y : P.WebCombinations R) :
    (P.webRadical R).mkQ x = (P.webRadical R).mkQ y ↔
      ∀ G : P.CompatiblePrefoam, P.webClosurePairing R x (Finsupp.single G 1) =
        P.webClosurePairing R y (Finsupp.single G 1) := by
  rw [← sub_eq_zero, ← map_sub, webStateSpace_mk_eq_zero_iff]
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero]

/-- The quotient pairing detects every universal state by compatible
closing states (BHPW l.728–747). -/
theorem webStatePairing_separating (x : P.WebStateSpace R)
    (h : ∀ y, P.webStatePairing R x y = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := (P.webRadical R).mkQ_surjective x
  exact (P.webStateSpace_mk_eq_zero_iff R x).mpr (fun G => h (P.webClosingState R G))

/-- A scalar relation holds in the universal state space exactly when
it holds in every compatible closed evaluation (BHPW l.728–747). -/
theorem webState_eq_smul_iff (F G : P.CompatiblePrefoam) (a : Coeff R) :
    P.webState R F = a • P.webState R G ↔
      ∀ H : P.CompatiblePrefoam,
        (F.val.closedWebComposite H.val
          (fun v j => (F.property v j).symm.trans (H.property v j))).eval R =
        a * (G.val.closedWebComposite H.val
          (fun v j => (G.property v j).symm.trans (H.property v j))).eval R := by
  change (P.webRadical R).mkQ (Finsupp.single F 1) =
    a • (P.webRadical R).mkQ (Finsupp.single G 1) ↔ _
  rw [← map_smul, webStateSpace_mk_eq_iff]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, webClosurePairing_single, one_mul]

end ExoticS4.Gl2.Blanchet.WebPrefoam
