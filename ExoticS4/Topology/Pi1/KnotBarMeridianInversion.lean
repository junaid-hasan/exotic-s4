import ExoticS4.Topology.Pi1.KnotBarPushout

/-!
# Reversing the attaching meridian of a knot bar

Reversing the two pants generators and exchanging their order inverts
their product. The associated knot-bar equivalence fixes the exterior
factor (X, lines 857–898).
-/

namespace ExoticS4.Pi1.KnotBarGroup

/-- Exchange the two free generators and invert both. This inverts the
ordered attaching word (X, lines 857–898). -/
def reversePantsGenerators : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift (Fin.cases (FreeGroup.of 1)⁻¹ (fun _ ↦ (FreeGroup.of 0)⁻¹))

@[simp] theorem reversePantsGenerators_zero :
    reversePantsGenerators (FreeGroup.of 0) = (FreeGroup.of 1)⁻¹ := by
  simp [reversePantsGenerators]

@[simp] theorem reversePantsGenerators_one :
    reversePantsGenerators (FreeGroup.of 1) = (FreeGroup.of 0)⁻¹ := by
  rw [reversePantsGenerators, FreeGroup.lift_apply_of,
    show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl, Fin.cases_succ]

variable {G : Type*} [Group G] {μ ν : G}

private def reverseMeridianHom (h : ν = μ⁻¹) : KnotBarGroup G ν →* KnotBarGroup G μ :=
  lift ν ((pants μ).comp reversePantsGenerators) (exterior μ) (by
    simp only [MonoidHom.comp_apply, map_mul, reversePantsGenerators_zero,
      reversePantsGenerators_one, map_inv, h]
    simpa only [map_mul, mul_inv_rev] using congrArg Inv.inv (pants_ab μ))

private theorem reverseMeridianHom_pants (h : ν = μ⁻¹) (g : FreeGroup (Fin 2)) :
    reverseMeridianHom h (pants ν g) = pants μ (reversePantsGenerators g) :=
  lift_pants _ _ _ _ _

private theorem reverseMeridianHom_exterior (h : ν = μ⁻¹) (g : G) :
    reverseMeridianHom h (exterior ν g) = exterior μ g :=
  lift_exterior _ _ _ _ _

private theorem reverseMeridianHom_comp (h : ν = μ⁻¹) (h' : μ = ν⁻¹) :
    (reverseMeridianHom h').comp (reverseMeridianHom h) = MonoidHom.id (KnotBarGroup G ν) := by
  apply hom_ext ν
  · apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change reverseMeridianHom h' (reverseMeridianHom h (pants ν (FreeGroup.of 0))) =
        pants ν (FreeGroup.of 0)
      rw [reverseMeridianHom_pants, reverseMeridianHom_pants, reversePantsGenerators_zero,
        map_inv, reversePantsGenerators_one, inv_inv]
    · change reverseMeridianHom h' (reverseMeridianHom h (pants ν (FreeGroup.of 1))) =
        pants ν (FreeGroup.of 1)
      rw [reverseMeridianHom_pants, reverseMeridianHom_pants, reversePantsGenerators_one,
        map_inv, reversePantsGenerators_zero, inv_inv]
  · apply MonoidHom.ext
    intro g
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, reverseMeridianHom_exterior]

/-- Given `ν = μ⁻¹` in an arbitrary group `G`, reverse the attaching meridian while preserving
the map of the exterior group (X, (2.6), lines 857–898). -/
def meridianInversion (h : ν = μ⁻¹) : KnotBarGroup G ν ≃* KnotBarGroup G μ :=
  have h' : μ = ν⁻¹ := by rw [h, inv_inv]
  MonoidHom.toMulEquiv (reverseMeridianHom h) (reverseMeridianHom h')
    (reverseMeridianHom_comp h h') (reverseMeridianHom_comp h' h)

/-- Given `ν = μ⁻¹` and `μ = ν⁻¹`, the inverse of `meridianInversion h` is
`meridianInversion h'` (X, (2.6), lines 857–898). -/
theorem meridianInversion_symm (h : ν = μ⁻¹) (h' : μ = ν⁻¹) :
    (meridianInversion h).symm = meridianInversion h' := rfl

/-- Given `ν = μ⁻¹` and `μ = ν⁻¹`, applying `meridianInversion` in both directions fixes each
knot-bar group element (X, (2.6), lines 857–898). -/
theorem meridianInversion_apply_twice (h : ν = μ⁻¹) (h' : μ = ν⁻¹) (g : KnotBarGroup G ν) :
    meridianInversion h' (meridianInversion h g) = g := by
  rw [← meridianInversion_symm h h', MulEquiv.symm_apply_apply]

/-- Given `ν = μ⁻¹`, on the pants group `meridianInversion h` exchanges and inverts the two free
generators (X, (2.6), lines 857–898). -/
theorem meridianInversion_pants (h : ν = μ⁻¹) (g : FreeGroup (Fin 2)) :
    meridianInversion h (pants ν g) = pants μ (reversePantsGenerators g) :=
  reverseMeridianHom_pants h g

/-- Given `ν = μ⁻¹`, `meridianInversion h` sends the first self circle to the inverse of the
second (X, (2.6), lines 857–898). -/
theorem meridianInversion_selfA (h : ν = μ⁻¹) :
    meridianInversion h (pants ν (FreeGroup.of 0)) = (pants μ (FreeGroup.of 1))⁻¹ := by
  rw [meridianInversion_pants, reversePantsGenerators_zero, map_inv]

/-- Given `ν = μ⁻¹`, `meridianInversion h` sends the second self circle to the inverse of the
first (X, (2.6), lines 857–898). -/
theorem meridianInversion_selfB (h : ν = μ⁻¹) :
    meridianInversion h (pants ν (FreeGroup.of 1)) = (pants μ (FreeGroup.of 0))⁻¹ := by
  rw [meridianInversion_pants, reversePantsGenerators_one, map_inv]

/-- Given `ν = μ⁻¹`, `meridianInversion h` fixes the exterior group factor
(X, (2.6), lines 857–898). -/
theorem meridianInversion_exterior (h : ν = μ⁻¹) (g : G) :
    meridianInversion h (exterior ν g) = exterior μ g :=
  reverseMeridianHom_exterior h g

end ExoticS4.Pi1.KnotBarGroup
