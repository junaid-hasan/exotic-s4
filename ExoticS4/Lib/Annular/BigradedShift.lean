module

public import ExoticS4.Lib.Annular.EvenShift

/-!
# Bigraded shifts of derived right modules

Shifts in homological and quantum degree, with the differential sign, descend
to the localization at objectwise quasi-isomorphisms (X 3865–3871, 4325–4329).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4

open CategoryTheory

variable {k : Type} [CommRing k]

private theorem negOnePow_mul_self (a : ℤ) : a.negOnePow * a.negOnePow = 1 := by
  rw [← Int.negOnePow_add, show a + a = 2 * a by omega, Int.negOnePow_two_mul]

private theorem negOnePow_cast_sq (a : ℤ) :
    ((a.negOnePow : ℤ) : k) * ((a.negOnePow : ℤ) : k) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, negOnePow_mul_self, Units.val_one, Int.cast_one]

namespace GComplex

/-- Translate a bigraded complex by `(a, b)` in `(h, q)`, scaling the
differential and parity by `(-1)^a` so the Leibniz sign matches the new
homological degree (X 3865–3871, 4325–4329). -/
@[reducible] def bidegShift (A : GComplex k) (a b : ℤ) : GComplex k where
  V := A.V
  deg h q := A.deg (h + a) (q + b)
  d := ((a.negOnePow : ℤ) : k) • A.d
  sgn := ((a.negOnePow : ℤ) : k) • A.sgn
  isInternal := A.isInternal_reindex
    ⟨fun p => (p.1 + a, p.2 + b), fun p => (p.1 - a, p.2 - b),
      fun _ => by simp, fun _ => by simp⟩
  d_sq := by
    ext x
    change ((a.negOnePow : ℤ) : k) • A.d (((a.negOnePow : ℤ) : k) • A.d x) = 0
    have hdx : A.d (A.d x) = 0 := LinearMap.congr_fun A.d_sq x
    rw [map_smul, hdx, smul_zero, smul_zero]
  d_deg h q x hx := by
    change ((a.negOnePow : ℤ) : k) • A.d x ∈ A.deg (h + 1 + a) (q + b)
    have hmem : A.d x ∈ A.deg (h + 1 + a) (q + b) := by
      simpa only [add_right_comm h 1 a] using A.d_deg (h + a) (q + b) x hx
    exact Submodule.smul_mem _ _ hmem
  sgn_deg h q x hx := by
    change ((a.negOnePow : ℤ) : k) • A.sgn x = (h.negOnePow : ℤ) • x
    rw [A.sgn_deg (h + a) (q + b) x hx, ← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k,
      smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
      show a + (h + a) = h + 2 * a by omega, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

theorem bidegShift_cocycles (A : GComplex k) (a b : ℤ) :
    (A.bidegShift a b).cocycles = A.cocycles := by
  ext x
  change ((a.negOnePow : ℤ) : k) • A.d x = 0 ↔ A.d x = 0
  constructor
  · intro h
    have h' := congrArg (fun y => ((a.negOnePow : ℤ) : k) • y) h
    rw [smul_smul, negOnePow_cast_sq, one_smul, smul_zero] at h'
    exact h'
  · intro h
    rw [h, smul_zero]

theorem bidegShift_coboundaries (A : GComplex k) (a b : ℤ) :
    (A.bidegShift a b).coboundaries = A.coboundaries := by
  ext y
  change (∃ x, ((a.negOnePow : ℤ) : k) • A.d x = y) ↔ ∃ x, A.d x = y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨((a.negOnePow : ℤ) : k) • x, map_smul A.d _ x⟩
  · rintro ⟨x, rfl⟩
    refine ⟨((a.negOnePow : ℤ) : k) • x, ?_⟩
    rw [map_smul, smul_smul, negOnePow_cast_sq, one_smul]

/-- Canonical linear equivalence identifying the total cohomology of
`A.bidegShift a b` with that of `A`. -/
def bidegShiftHEquiv (A : GComplex k) (a b : ℤ) : (A.bidegShift a b).H ≃ₗ[k] A.H :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (A.bidegShift_cocycles a b)) (by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨y, hy, hmem, hxy⟩
      have heq : y = x := congrArg Subtype.val hxy
      subst heq
      exact (A.bidegShift_coboundaries a b).le hmem
    · intro hmem
      refine ⟨x, (A.bidegShift_cocycles a b).ge hx,
        (A.bidegShift_coboundaries a b).ge hmem, rfl⟩)

theorem bidegShiftHEquiv_cls (A : GComplex k) (a b : ℤ) (x : A.V)
    (hx : (A.bidegShift a b).d x = 0) :
    A.bidegShiftHEquiv a b ((A.bidegShift a b).cls x hx) =
      A.cls x ((A.bidegShift_cocycles a b).le hx) := rfl

theorem bidegShiftHEquiv_symm_cls (A : GComplex k) (a b : ℤ) (x : A.V)
    (hx : A.d x = 0) :
    (A.bidegShiftHEquiv a b).symm (A.cls x hx) =
      (A.bidegShift a b).cls x ((A.bidegShift_cocycles a b).ge hx) := rfl

/-- On bigraded cohomology, `bidegShift a b` translates `(h, q)` to
`(h + a, q + b)` (X 3865–3871). -/
def bidegShiftHdegEquiv (A : GComplex k) (a b h q : ℤ) :
    (A.bidegShift a b).Hdeg h q ≃ₗ[k] A.Hdeg (h + a) (q + b) :=
  (LinearEquiv.submoduleMap (A.bidegShiftHEquiv a b) ((A.bidegShift a b).Hdeg h q)).trans
    (LinearEquiv.ofEq _ _ (by
      ext ξ
      simp only [Submodule.mem_map]
      constructor
      · rintro ⟨η, hη, rfl⟩
        obtain ⟨x, dx, hx, rfl⟩ := (A.bidegShift a b).exists_cls_of_mem_Hdeg hη
        change A.bidegShiftHEquiv a b ((A.bidegShift a b).cls x dx) ∈ A.Hdeg (h + a) (q + b)
        rw [A.bidegShiftHEquiv_cls]
        exact A.cls_mem_Hdeg _ hx
      · intro hξ
        obtain ⟨x, dx, hx, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
        refine ⟨(A.bidegShift a b).cls x ((A.bidegShift_cocycles a b).ge dx),
          (A.bidegShift a b).cls_mem_Hdeg _ hx, rfl⟩))

/-- Apply `bidegShift a b` to a chain map; the underlying linear map is unchanged. -/
def Hom.bidegShift {A B : GComplex k} (φ : Hom A B) (a b : ℤ) :
    Hom (A.bidegShift a b) (B.bidegShift a b) where
  f := φ.f
  comm := by
    ext x
    change φ.f (((a.negOnePow : ℤ) : k) • A.d x) = ((a.negOnePow : ℤ) : k) • B.d (φ.f x)
    rw [map_smul, φ.comm_apply]
  deg_le h q := φ.deg_le (h + a) (q + b)

theorem Hom.bidegShift_mapH {A B : GComplex k} (φ : Hom A B) (a b : ℤ)
    (ξ : (A.bidegShift a b).H) :
    B.bidegShiftHEquiv a b ((φ.bidegShift a b).mapH ξ) =
      φ.mapH (A.bidegShiftHEquiv a b ξ) := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  rfl

theorem Hom.bidegShift_quasiIso {A B : GComplex k} {φ : Hom A B} (hφ : φ.QuasiIso) (a b : ℤ) :
    (φ.bidegShift a b).QuasiIso := by
  have heq : (φ.bidegShift a b).mapH =
      (B.bidegShiftHEquiv a b).symm.toLinearMap ∘ₗ φ.mapH ∘ₗ (A.bidegShiftHEquiv a b).toLinearMap :=
    LinearMap.ext fun ξ => (B.bidegShiftHEquiv a b).injective (by
      simp [φ.bidegShift_mapH a b ξ])
  change Function.Bijective (φ.bidegShift a b).mapH
  rw [heq]
  exact (B.bidegShiftHEquiv a b).symm.bijective.comp (hφ.comp (A.bidegShiftHEquiv a b).bijective)

end GComplex

namespace DGCat

variable {C : DGCat k}

/-- Bigraded shift `(a, b)` of a right dg module, preserving the underlying
action and scaling the module differential and parity by `(-1)^a`. -/
@[reducible] def RightModule.bidegShift (M : C.RightModule) (a b : ℤ) : C.RightModule where
  obj c := (M.obj c).bidegShift a b
  act c d :=
    { f := (M.act c d).f
      comm := TensorProduct.ext' fun x f => by
        let r : k := ((a.negOnePow : ℤ) : k)
        have h1 : (r • (M.obj d).d x) ⊗ₜ[k] f = r • ((M.obj d).d x ⊗ₜ[k] f) :=
          TensorProduct.smul_tmul' r ((M.obj d).d x) f
        have h2 : (r • (M.obj d).sgn x) ⊗ₜ[k] (C.Hom c d).d f =
            r • ((M.obj d).sgn x ⊗ₜ[k] (C.Hom c d).d f) :=
          TensorProduct.smul_tmul' r ((M.obj d).sgn x) ((C.Hom c d).d f)
        change (M.act c d).f ((r • (M.obj d).d x) ⊗ₜ[k] f +
            (r • (M.obj d).sgn x) ⊗ₜ[k] (C.Hom c d).d f) =
          r • (M.obj c).d ((M.act c d).f (x ⊗ₜ[k] f))
        rw [h1, h2, ← smul_add, map_smul]
        exact congrArg (r • ·) ((M.act c d).comm_apply (x ⊗ₜ[k] f))
      deg_le h q := GComplex.tensorDeg_le _ _ fun h₁ q₁ x f hx hf =>
        M.actR_mem c d (h₁ := h₁ + a) (q₁ := q₁ + b) hx hf (by omega) (by omega) }
  act_id := M.act_id
  act_act := M.act_act

/-- The strict bigraded shift endofunctor on right dg modules. -/
def bidegShiftFunctor (C : DGCat k) (a b : ℤ) : C.RightModule ⥤ C.RightModule where
  obj M := M.bidegShift a b
  map f := ⟨fun c => (f.app c).bidegShift a b, f.natural⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem bidegShiftFunctor_preserves_quasiIso (C : DGCat k) (a b : ℤ) :
    C.rightModuleQuasiIso.IsInvertedBy (C.bidegShiftFunctor a b ⋙ C.rightModuleQuasiIso.Q) :=
  fun _ _ _ hf => C.rightModuleQuasiIso.Q_inverts _ fun c =>
    GComplex.Hom.bidegShift_quasiIso (hf c) a b

/-- Combining two successive bigraded shifts on right dg modules. -/
def bidegShiftCompIso (C : DGCat k) (a b c d : ℤ) :
    C.bidegShiftFunctor a b ⋙ C.bidegShiftFunctor c d ≅ C.bidegShiftFunctor (a + c) (b + d) :=
  NatIso.ofComponents (fun M =>
    { hom :=
        { app := fun x =>
            { f := LinearMap.id
              comm := by
                ext v
                change ((c.negOnePow : ℤ) : k) • ((a.negOnePow : ℤ) : k) • (M.obj x).d v =
                  (((a + c).negOnePow : ℤ) : k) • (M.obj x).d v
                rw [smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, add_comm c a]
              deg_le := fun h q v hv => by
                change v ∈ (M.obj x).deg (h + c + a) (q + d + b) at hv
                change v ∈ (M.obj x).deg (h + (a + c)) (q + (b + d))
                simpa only [show h + c + a = h + (a + c) by omega,
                  show q + d + b = q + (b + d) by omega] using hv }
          natural := fun _ _ _ _ => rfl }
      inv :=
        { app := fun x =>
            { f := LinearMap.id
              comm := by
                ext v
                change (((a + c).negOnePow : ℤ) : k) • (M.obj x).d v =
                  ((c.negOnePow : ℤ) : k) • ((a.negOnePow : ℤ) : k) • (M.obj x).d v
                rw [smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, add_comm c a]
              deg_le := fun h q v hv => by
                change v ∈ (M.obj x).deg (h + (a + c)) (q + (b + d)) at hv
                change v ∈ (M.obj x).deg (h + c + a) (q + d + b)
                simpa only [show h + c + a = h + (a + c) by omega,
                  show q + d + b = q + (b + d) by omega] using hv }
          natural := fun _ _ _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl })
    (fun _ => rfl)

/-- The zero bigraded shift is naturally isomorphic to the identity functor. -/
def bidegShiftZeroIso (C : DGCat k) : C.bidegShiftFunctor 0 0 ≅ 𝟭 C.RightModule :=
  NatIso.ofComponents (fun M =>
    { hom :=
        { app := fun x =>
            { f := LinearMap.id
              comm := by
                ext v
                change (((0 : ℤ).negOnePow : ℤ) : k) • (M.obj x).d v = (M.obj x).d v
                simp
              deg_le := fun h q v hv => by
                change v ∈ (M.obj x).deg (h + 0) (q + 0) at hv
                change v ∈ (M.obj x).deg h q
                simpa only [add_zero] using hv }
          natural := fun _ _ _ _ => rfl }
      inv :=
        { app := fun x =>
            { f := LinearMap.id
              comm := by
                ext v
                change (M.obj x).d v = (((0 : ℤ).negOnePow : ℤ) : k) • (M.obj x).d v
                simp
              deg_le := fun h q v hv => by
                change v ∈ (M.obj x).deg h q at hv
                change v ∈ (M.obj x).deg (h + 0) (q + 0)
                simpa only [add_zero] using hv }
          natural := fun _ _ _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl })
    (fun _ => rfl)

/-- The even internal shift `evenShift j` of `EvenShift.lean` agrees with
`bidegShift (2 * j) (-2 * j)`. -/
def bidegShiftEvenIso (C : DGCat k) (j : ℤ) (M : C.RightModule) :
    M.bidegShift (2 * j) (-2 * j) ≅ M.evenShift j where
  hom :=
    { app := fun x =>
        { f := LinearMap.id
          comm := by
            ext v
            change (((2 * j).negOnePow : ℤ) : k) • (M.obj x).d v = (M.obj x).d v
            simp [Int.negOnePow_two_mul]
          deg_le := fun h q v hv => by
            change v ∈ (M.obj x).deg (h + 2 * j) (q + -2 * j) at hv
            change v ∈ (M.obj x).deg (h + 2 * j) (q - 2 * j)
            simpa only [sub_eq_add_neg, neg_mul] using hv }
      natural := fun _ _ _ _ => rfl }
  inv :=
    { app := fun x =>
        { f := LinearMap.id
          comm := by
            ext v
            change (M.obj x).d v = (((2 * j).negOnePow : ℤ) : k) • (M.obj x).d v
            simp [Int.negOnePow_two_mul]
          deg_le := fun h q v hv => by
            change v ∈ (M.obj x).deg (h + 2 * j) (q - 2 * j) at hv
            change v ∈ (M.obj x).deg (h + 2 * j) (q + -2 * j)
            simpa only [sub_eq_add_neg, neg_mul] using hv }
      natural := fun _ _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The bigraded shift endofunctor descended to `C.DerivedRightModules`. -/
def derivedBidegShift (C : DGCat k) (a b : ℤ) :
    C.DerivedRightModules ⥤ C.DerivedRightModules :=
  Localization.lift (C.bidegShiftFunctor a b ⋙ C.rightModuleQuasiIso.Q)
    (C.bidegShiftFunctor_preserves_quasiIso a b) C.rightModuleQuasiIso.Q

/-- Commutation of `derivedBidegShift` with localization. -/
def derivedBidegShiftFac (C : DGCat k) (a b : ℤ) :
    C.rightModuleQuasiIso.Q ⋙ C.derivedBidegShift a b ≅
      C.bidegShiftFunctor a b ⋙ C.rightModuleQuasiIso.Q :=
  Localization.fac (C.bidegShiftFunctor a b ⋙ C.rightModuleQuasiIso.Q)
    (C.bidegShiftFunctor_preserves_quasiIso a b) C.rightModuleQuasiIso.Q

/-- Composition of two derived bigraded shifts. -/
def derivedBidegShiftCompIso (C : DGCat k) (a b c d : ℤ) :
    C.derivedBidegShift a b ⋙ C.derivedBidegShift c d ≅ C.derivedBidegShift (a + c) (b + d) :=
  let Q := C.rightModuleQuasiIso.Q
  letI : Localization.Lifting Q C.rightModuleQuasiIso
      (C.bidegShiftFunctor a b ⋙ C.bidegShiftFunctor c d ⋙ Q)
      (C.derivedBidegShift a b ⋙ C.derivedBidegShift c d) :=
    ⟨(Functor.associator Q (C.derivedBidegShift a b) (C.derivedBidegShift c d)).symm ≪≫
      Functor.isoWhiskerRight (C.derivedBidegShiftFac a b) (C.derivedBidegShift c d) ≪≫
      Functor.associator (C.bidegShiftFunctor a b) Q (C.derivedBidegShift c d) ≪≫
      Functor.isoWhiskerLeft (C.bidegShiftFunctor a b) (C.derivedBidegShiftFac c d)⟩
  letI : Localization.Lifting Q C.rightModuleQuasiIso
      (C.bidegShiftFunctor (a + c) (b + d) ⋙ Q) (C.derivedBidegShift (a + c) (b + d)) :=
    ⟨C.derivedBidegShiftFac (a + c) (b + d)⟩
  Localization.liftNatIso Q C.rightModuleQuasiIso
    (C.bidegShiftFunctor a b ⋙ C.bidegShiftFunctor c d ⋙ Q)
    (C.bidegShiftFunctor (a + c) (b + d) ⋙ Q)
    (C.derivedBidegShift a b ⋙ C.derivedBidegShift c d)
    (C.derivedBidegShift (a + c) (b + d))
    ((Functor.associator (C.bidegShiftFunctor a b) (C.bidegShiftFunctor c d) Q).symm ≪≫
      Functor.isoWhiskerRight (C.bidegShiftCompIso a b c d) Q)

/-- The zero derived bigraded shift is naturally isomorphic to the identity. -/
def derivedBidegShiftZeroIso (C : DGCat k) :
    C.derivedBidegShift 0 0 ≅ 𝟭 C.DerivedRightModules :=
  let Q := C.rightModuleQuasiIso.Q
  letI : Localization.Lifting Q C.rightModuleQuasiIso
      (C.bidegShiftFunctor 0 0 ⋙ Q) (C.derivedBidegShift 0 0) :=
    ⟨C.derivedBidegShiftFac 0 0⟩
  letI : Localization.Lifting Q C.rightModuleQuasiIso Q (𝟭 C.DerivedRightModules) :=
    ⟨Functor.rightUnitor Q⟩
  Localization.liftNatIso Q C.rightModuleQuasiIso
    (C.bidegShiftFunctor 0 0 ⋙ Q) Q (C.derivedBidegShift 0 0) (𝟭 C.DerivedRightModules)
    (Functor.isoWhiskerRight (C.bidegShiftZeroIso) Q ≪≫ Functor.leftUnitor Q)

/-- Bigraded shift by `(a, b)` is a self-equivalence of `C.DerivedRightModules`
with inverse shift `(-a, -b)`. -/
def derivedBidegShiftEquiv (C : DGCat k) (a b : ℤ) :
    C.DerivedRightModules ≌ C.DerivedRightModules :=
  let unit : 𝟭 C.DerivedRightModules ≅
      C.derivedBidegShift a b ⋙ C.derivedBidegShift (-a) (-b) :=
    (C.derivedBidegShiftZeroIso).symm ≪≫
      eqToIso (by rw [add_neg_cancel a, add_neg_cancel b]) ≪≫
      (C.derivedBidegShiftCompIso a b (-a) (-b)).symm
  let counit : C.derivedBidegShift (-a) (-b) ⋙ C.derivedBidegShift a b ≅
      𝟭 C.DerivedRightModules :=
    C.derivedBidegShiftCompIso (-a) (-b) a b ≪≫
      eqToIso (by rw [neg_add_cancel a, neg_add_cancel b]) ≪≫
      C.derivedBidegShiftZeroIso
  CategoryTheory.Equivalence.mk (C.derivedBidegShift a b) (C.derivedBidegShift (-a) (-b))
    unit counit

/-- The bigraded `(a, b)`-shifted representable of `c` in `C.DerivedRightModules`. -/
def bidegShiftedRepresentable (C : DGCat k) (c : C.Obj) (a b : ℤ) : C.DerivedRightModules :=
  C.rightModuleQuasiIso.Q.obj ((C.coyoneda c).bidegShift a b)

/-- Even internal shift `C.shiftedRepresentable c j` agrees with
`C.bidegShiftedRepresentable c (2 * j) (-2 * j)`. -/
def bidegShiftedRepresentableEvenIso (C : DGCat k) (c : C.Obj) (j : ℤ) :
    C.bidegShiftedRepresentable c (2 * j) (-2 * j) ≅ C.shiftedRepresentable c j :=
  C.rightModuleQuasiIso.Q.mapIso (C.bidegShiftEvenIso j (C.coyoneda c))

end DGCat

end ExoticS4
