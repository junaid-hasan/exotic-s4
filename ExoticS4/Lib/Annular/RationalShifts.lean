module

public import ExoticS4.Lib.Annular.GradedArcCoordinates
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Cohomological shifts and rotation twists of rational representations

The two grading operations on bounded finite rational complexes used by
winding-zero realization (X 3868–3871, 4325–4329, 4342–4353).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Annular

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti
open scoped TensorProduct

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

section ShiftsAndTwists

variable {k : Type} [Field k] (B : GradedArcCoordinates k)

/-- Cohomological shift preserves the bounded finite-cohomology subcategory
`B.Compact` (X 4325–4353). -/
theorem GradedArcCoordinates.boundedFinite_shift (X : DerivedCategory B.Rep)
    (hX : B.boundedFinite X) (n : ℤ) : B.boundedFinite (X⟦n⟧) := by
  obtain ⟨⟨lo, hi, hlo, hhi⟩, hfin⟩ := hX
  refine ⟨⟨lo - n, hi - n,
    DerivedCategory.TStructure.t.isGE_shift X lo n (lo - n) (by omega),
    DerivedCategory.TStructure.t.isLE_shift X hi n (hi - n) (by omega)⟩, fun m => ?_⟩
  let e : (DerivedCategory.homologyFunctor B.Rep m).obj (X⟦n⟧) ≅
      (DerivedCategory.homologyFunctor B.Rep (m + n)).obj X :=
    ((DerivedCategory.homologyFunctor B.Rep 0).shiftIso n m (m + n) (add_comm n m)).app X
  have : Module.Finite k ((forget₂ B.Rep (ModuleCat k)).obj
      ((DerivedCategory.homologyFunctor B.Rep (m + n)).obj X)) := hfin (m + n)
  exact Module.Finite.equiv ((forget₂ B.Rep (ModuleCat k)).mapIso e).symm.toLinearEquiv

/-- Cohomological shift by `n` restricted to `B.Compact`. -/
def GradedArcCoordinates.shiftCompact (n : ℤ) : B.Compact ⥤ B.Compact :=
  ObjectProperty.lift B.boundedFinite
    (ObjectProperty.ι B.boundedFinite ⋙ shiftFunctor (DerivedCategory B.Rep) n)
    (fun X => B.boundedFinite_shift X.obj X.property n)

/-- Zero shift on `B.Compact` is naturally isomorphic to the identity. -/
def GradedArcCoordinates.shiftCompactZeroIso : B.shiftCompact 0 ≅ 𝟭 B.Compact :=
  NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ ((shiftFunctorZero (DerivedCategory B.Rep) ℤ).app X.obj))
    (fun f => by
      ext
      exact (shiftFunctorZero (DerivedCategory B.Rep) ℤ).hom.naturality f.hom)

/-- Composition of cohomological shifts on `B.Compact`. -/
def GradedArcCoordinates.shiftCompactAddIso (m n : ℤ) :
    B.shiftCompact m ⋙ B.shiftCompact n ≅ B.shiftCompact (m + n) :=
  NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _
      ((shiftFunctorAdd' (DerivedCategory B.Rep) m n (m + n) rfl).app X.obj).symm)
    (fun f => by
      ext
      exact (shiftFunctorAdd' (DerivedCategory B.Rep) m n (m + n) rfl).inv.naturality f.hom)

/-- Twist a right comodule over a bialgebra by a group-like element `g`,
keeping the underlying vector space unchanged and multiplying the coaction on
the right by `g` (X 3868–3888). -/
@[instance_reducible]
def twistComoduleStruct {H M : Type} [Ring H] [Bialgebra k H]
    [AddCommGroup M] [Module k M] (inst : Comodule k H M) (g : GroupLike k H) :
    Comodule k H M where
  coact := (LinearMap.mulRight k g.val).lTensor M ∘ₗ inst.coact
  coassoc := by
    have hcomul : Coalgebra.comul ∘ₗ LinearMap.mulRight k g.val =
        TensorProduct.map (LinearMap.mulRight k g.val) (LinearMap.mulRight k g.val) ∘ₗ
          Coalgebra.comul (R := k) (A := H) := by
      ext h
      change Coalgebra.comul (R := k) (h * g.val) =
        TensorProduct.map (LinearMap.mulRight k g.val) (LinearMap.mulRight k g.val)
          (Coalgebra.comul (R := k) h)
      rw [Bialgebra.comul_mul, g.isGroupLikeElem_val.comul_eq_tmul_self]
      refine TensorProduct.inductionOn (Coalgebra.comul (R := k) h)
        (fun a b => by simp [Algebra.TensorProduct.tmul_mul_tmul])
        (fun x y hx hy => by simp [add_mul, map_add, hx, hy])
    have hlhs : (TensorProduct.assoc k M H H).toLinearMap ∘ₗ
        (((LinearMap.mulRight k g.val).lTensor M ∘ₗ inst.coact).rTensor H) ∘ₗ
          ((LinearMap.mulRight k g.val).lTensor M ∘ₗ inst.coact) =
        (TensorProduct.map (LinearMap.mulRight k g.val) (LinearMap.mulRight k g.val)).lTensor M ∘ₗ
          (TensorProduct.assoc k M H H).toLinearMap ∘ₗ (inst.coact.rTensor H ∘ₗ inst.coact) := by
      ext m
      change (TensorProduct.assoc k M H H)
        ((((LinearMap.mulRight k g.val).lTensor M ∘ₗ inst.coact).rTensor H)
          ((LinearMap.mulRight k g.val).lTensor M (inst.coact m))) =
        ((TensorProduct.map (LinearMap.mulRight k g.val) (LinearMap.mulRight k g.val)).lTensor M)
          ((TensorProduct.assoc k M H H)
            ((inst.coact.rTensor H) (inst.coact m)))
      refine TensorProduct.inductionOn (inst.coact m)
        (fun m' h => by
          simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
          refine TensorProduct.inductionOn (inst.coact m')
            (fun m'' h' => by simp)
            (fun x y hx hy => by
              rw [map_add, TensorProduct.add_tmul, map_add,
                TensorProduct.add_tmul, map_add, map_add, hx, hy]))
        (fun x y hx hy => by simp [map_add, hx, hy])
    rw [hlhs, inst.coassoc, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, hcomul]
  lTensor_counit_comp_coact := by
    have hcounit : Coalgebra.counit (R := k) ∘ₗ LinearMap.mulRight k g.val =
        Coalgebra.counit (R := k) := by
      ext h
      change Coalgebra.counit (R := k) (h * g.val) = Coalgebra.counit (R := k) h
      rw [Bialgebra.counit_mul, g.isGroupLikeElem_val.counit_eq_one, mul_one]
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, hcounit,
      inst.lTensor_counit_comp_coact]

/-- Helper constructing the twisted `ComoduleCat` object without shadowing
`M.instComodule`. -/
abbrev twistComoduleObj {H : Type} [Ring H] [Bialgebra k H] (g : GroupLike k H)
    {M : Type} [AddCommGroup M] [Module k M] (inst : Comodule k H M) :
    ComoduleCat.{0, 0, 0} k H :=
  letI : Comodule k H M := twistComoduleStruct inst g
  ComoduleCat.of k H M

/-- Twisting a `B.Rep` comodule by the weight-`q` rotation character
`B.vacuumCharacter q` (X 3868–3888, 4345–4353). -/
def GradedArcCoordinates.characterTwistRep (q : ℤ) : B.Rep ⥤ B.Rep where
  obj M := twistComoduleObj (B.vacuumCharacter q) M.instComodule
  map {M N} f :=
    { toLinearMap := f.toLinearMap
      map_coact := by
        change TensorProduct.map f.toLinearMap LinearMap.id ∘ₗ
            ((LinearMap.mulRight k (B.vacuumCharacter q).val).lTensor M ∘ₗ M.instComodule.coact) =
          ((LinearMap.mulRight k (B.vacuumCharacter q).val).lTensor N ∘ₗ N.instComodule.coact) ∘ₗ
            f.toLinearMap
        rw [LinearMap.comp_assoc, ← f.map_coact, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
        congr 1
        ext m h
        simp }
  map_id _ := ComoduleCat.hom_ext k B.coordinate fun _ => rfl
  map_comp _ _ := ComoduleCat.hom_ext k B.coordinate fun _ => rfl

instance (q : ℤ) : (B.characterTwistRep q).Additive where
  map_add := by
    intro M N f g
    exact ComoduleCat.hom_ext k B.coordinate fun _ => rfl

private theorem characterTwistRep_exact (q : ℤ) :
    PreservesFiniteLimits (B.characterTwistRep q) ∧
      PreservesFiniteColimits (B.characterTwistRep q) :=
  ((Functor.exact_tfae (B.characterTwistRep q)).out 2 4).mp fun (S : ShortComplex B.Rep) h =>
    (S.map (B.characterTwistRep q)).comoduleCat_exact_iff_function_exact.mpr
      (S.comoduleCat_exact_iff_function_exact.mp h)

instance (q : ℤ) : PreservesFiniteLimits (B.characterTwistRep q) :=
  (characterTwistRep_exact B q).1

instance (q : ℤ) : PreservesFiniteColimits (B.characterTwistRep q) :=
  (characterTwistRep_exact B q).2

/-- Twisting by rotation weight `0` is naturally isomorphic to the identity on `B.Rep`. -/
def GradedArcCoordinates.characterTwistRepZeroIso : B.characterTwistRep 0 ≅ 𝟭 B.Rep :=
  NatIso.ofComponents
    (fun M =>
      have h1 : (B.vacuumCharacter 0).val = 1 := by
        rw [vacuumCharacter, BialgHom.val_mapGroupLike, zpow_zero, GroupLike.val_one, map_one]
      { hom :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext m
              simp only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
              change (LinearMap.mulRight k (B.vacuumCharacter 0).val).lTensor M
                  (M.instComodule.coact m) = M.instComodule.coact m
              rw [h1]
              refine TensorProduct.inductionOn (M.instComodule.coact m)
                (fun m' h => by simp) (fun x y hx hy => by rw [map_add, hx, hy]) }
        inv :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext m
              simp only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
              change M.instComodule.coact m =
                (LinearMap.mulRight k (B.vacuumCharacter 0).val).lTensor M (M.instComodule.coact m)
              rw [h1]
              refine TensorProduct.inductionOn (M.instComodule.coact m)
                (fun m' h => by simp) (fun x y hx hy => by rw [map_add, ← hx, ← hy]) }
        hom_inv_id := ComoduleCat.hom_ext k B.coordinate fun _ => rfl
        inv_hom_id := ComoduleCat.hom_ext k B.coordinate fun _ => rfl })
    (fun _ => ComoduleCat.hom_ext k B.coordinate fun _ => rfl)

/-- Successive rotation-character twists add their weights on `B.Rep`. -/
def GradedArcCoordinates.characterTwistRepAddIso (q r : ℤ) :
    B.characterTwistRep q ⋙ B.characterTwistRep r ≅ B.characterTwistRep (q + r) :=
  NatIso.ofComponents
    (fun M =>
      have hmul : (B.vacuumCharacter q).val * (B.vacuumCharacter r).val =
          (B.vacuumCharacter (q + r)).val := by
        rw [vacuumCharacter, vacuumCharacter, vacuumCharacter,
          BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike,
          ← map_mul, ← GroupLike.val_mul, ← zpow_add]
      { hom :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext m
              simp only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
              change (LinearMap.mulRight k (B.vacuumCharacter r).val).lTensor M
                  ((LinearMap.mulRight k (B.vacuumCharacter q).val).lTensor M
                    (M.instComodule.coact m)) =
                (LinearMap.mulRight k (B.vacuumCharacter (q + r)).val).lTensor M
                  (M.instComodule.coact m)
              refine TensorProduct.inductionOn (M.instComodule.coact m)
                (fun m' h => by simp [mul_assoc, hmul])
                (fun x y hx hy => by simp [map_add, hx, hy]) }
        inv :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext m
              simp only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
              change (LinearMap.mulRight k (B.vacuumCharacter (q + r)).val).lTensor M
                  (M.instComodule.coact m) =
                (LinearMap.mulRight k (B.vacuumCharacter r).val).lTensor M
                  ((LinearMap.mulRight k (B.vacuumCharacter q).val).lTensor M
                    (M.instComodule.coact m))
              refine TensorProduct.inductionOn (M.instComodule.coact m)
                (fun m' h => by simp [mul_assoc, hmul])
                (fun x y hx hy => by simp [map_add, hx, hy]) }
        hom_inv_id := ComoduleCat.hom_ext k B.coordinate fun _ => rfl
        inv_hom_id := ComoduleCat.hom_ext k B.coordinate fun _ => rfl })
    (fun _ => ComoduleCat.hom_ext k B.coordinate fun _ => rfl)

/-- The trivial one-dimensional representation in `B.Rep`. -/
abbrev GradedArcCoordinates.trivialRep : B.Rep :=
  letI : Comodule k B.coordinate k := Comodule.trivial
  ComoduleCat.of k B.coordinate k

/-- Twisting the trivial comodule by weight `q` produces `B.characterLine q`. -/
def GradedArcCoordinates.characterTwistRepTrivialIso (q : ℤ) :
    (B.characterTwistRep q).obj B.trivialRep ≅ B.characterLine q :=
  ComoduleCat.isoOfLinearEquiv k _ (LinearEquiv.refl k k) (by
    apply LinearMap.ext_ring
    change TensorProduct.map LinearMap.id LinearMap.id
        ((LinearMap.mulRight k (B.vacuumCharacter q).val).lTensor k
          ((1 : k) ⊗ₜ[k] (1 : B.coordinate))) =
      (1 : k) ⊗ₜ[k] (B.vacuumCharacter q).val
    simp)

/-- Derived rotation-character twist of weight `q` on `DerivedCategory B.Rep`. -/
abbrev GradedArcCoordinates.characterTwist (q : ℤ) :=
  (B.characterTwistRep q).mapDerivedCategory

/-- Rotation-character twist preserves `B.Compact`. -/
theorem GradedArcCoordinates.boundedFinite_characterTwist (q : ℤ)
    (X : DerivedCategory B.Rep) (hX : B.boundedFinite X) :
    B.boundedFinite ((B.characterTwist q).obj X) := by
  obtain ⟨⟨lo, hi, hlo, hhi⟩, hfin⟩ := hX
  have hge : ((B.characterTwist q).obj X).IsGE lo :=
    (isGE_iff _ _).mpr fun n hn =>
      ((B.characterTwistRep q).map_isZero ((isGE_iff _ _).mp hlo n hn)).of_iso
        (((B.characterTwistRep q).mapDerivedCategoryCompHomologyFunctorIso n).app X)
  have hle : ((B.characterTwist q).obj X).IsLE hi :=
    (isLE_iff _ _).mpr fun n hn =>
      ((B.characterTwistRep q).map_isZero ((isLE_iff _ _).mp hhi n hn)).of_iso
        (((B.characterTwistRep q).mapDerivedCategoryCompHomologyFunctorIso n).app X)
  refine ⟨⟨lo, hi, hge, hle⟩, fun n => ?_⟩
  let e := ((B.characterTwistRep q).mapDerivedCategoryCompHomologyFunctorIso n).app X
  have : Module.Finite k ((forget₂ B.Rep (ModuleCat k)).obj
      ((DerivedCategory.homologyFunctor B.Rep n ⋙ B.characterTwistRep q).obj X)) := hfin n
  exact Module.Finite.equiv ((forget₂ B.Rep (ModuleCat k)).mapIso e).symm.toLinearEquiv

/-- Rotation-character twist of weight `q` restricted to `B.Compact`. -/
def GradedArcCoordinates.twistCompact (q : ℤ) : B.Compact ⥤ B.Compact :=
  ObjectProperty.lift B.boundedFinite
    (ObjectProperty.ι B.boundedFinite ⋙ B.characterTwist q)
    (fun X => B.boundedFinite_characterTwist q X.obj X.property)

/-- Weight-zero twist on `B.Compact` is naturally isomorphic to the identity. -/
def GradedArcCoordinates.twistCompactZeroIso : B.twistCompact 0 ≅ 𝟭 B.Compact := by
  let Q := DerivedCategory.Q (C := B.Rep)
  let W := HomologicalComplex.quasiIso B.Rep (.up ℤ)
  let hId : (𝟭 B.Rep).mapHomologicalComplex (.up ℤ) ≅ 𝟭 (CochainComplex B.Rep ℤ) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext; rfl)
  let e : B.characterTwist 0 ≅ 𝟭 (DerivedCategory B.Rep) :=
    Localization.liftNatIso Q W
      ((B.characterTwistRep 0).mapHomologicalComplex (.up ℤ) ⋙ Q)
      (Q ⋙ 𝟭 (DerivedCategory B.Rep))
      (B.characterTwist 0) (𝟭 (DerivedCategory B.Rep))
      (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex B.characterTwistRepZeroIso (.up ℤ)) Q
        ≪≫ Functor.isoWhiskerRight hId Q ≪≫ Functor.leftUnitor Q ≪≫ (Functor.rightUnitor Q).symm)
  exact NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ (e.app X.obj))
    (fun f => by ext; exact e.hom.naturality f.hom)

/-- Composition of rotation-character twists on `B.Compact`. -/
def GradedArcCoordinates.twistCompactAddIso (q r : ℤ) :
    B.twistCompact q ⋙ B.twistCompact r ≅ B.twistCompact (q + r) := by
  let Q := DerivedCategory.Q (C := B.Rep)
  let W := HomologicalComplex.quasiIso B.Rep (.up ℤ)
  let F := B.characterTwistRep q
  let G := B.characterTwistRep r
  let hComp : (F ⋙ G).mapHomologicalComplex (.up ℤ) ≅
      F.mapHomologicalComplex (.up ℤ) ⋙ G.mapHomologicalComplex (.up ℤ) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext; rfl)
  letI : Localization.Lifting Q W
      ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ Q) (B.characterTwist q ⋙ B.characterTwist r) :=
    ⟨(Functor.associator Q F.mapDerivedCategory G.mapDerivedCategory).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors G.mapDerivedCategory ≪≫
      Functor.associator (F.mapHomologicalComplex (.up ℤ)) Q G.mapDerivedCategory ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ Q).symm ≪≫
      Functor.isoWhiskerRight hComp.symm Q⟩
  let e : B.characterTwist q ⋙ B.characterTwist r ≅ B.characterTwist (q + r) :=
    Localization.liftNatIso Q W
      ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ Q)
      ((B.characterTwistRep (q + r)).mapHomologicalComplex (.up ℤ) ⋙ Q)
      (B.characterTwist q ⋙ B.characterTwist r) (B.characterTwist (q + r))
      (Functor.isoWhiskerRight
        (NatIso.mapHomologicalComplex (B.characterTwistRepAddIso q r) (.up ℤ)) Q)
  exact NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ (e.app X.obj))
    (fun f => by ext; exact e.hom.naturality f.hom)

end ShiftsAndTwists

end ExoticS4.Annular
