/-
Scalar base change for coherent disk algebras, closed disk movies, signed ball markings, and
`DerivedGluingTheory`.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.MovieBaseChange
public import ExoticS4.Lib.Gluing.Theory
public import ExoticS4.Lib.Lasagna.BaseChange

/-!
# Base change for `DerivedGluingTheory`

Given a field extension `K → L`, every `DerivedGluingTheory K` induces a
`DerivedGluingTheory L` whose underlying lasagna theory is definitionally
`G.lasagna.baseChange L`. In particular, choosing `K = ℚ` and `L = ℂ` discharges
`RationalFillingComparison` unconditionally via `RationalFillingComparison.ofBaseChange`.
-/

@[expose] public noncomputable section

namespace ExoticS4

open TensorProduct Gl2.Tangle Gl2.Tangle.BaseChange
open scoped TensorProduct

section BaseChange

variable {K : Type} [Field K]

/-- Scalar base change of a `CoherentDiskAlgebra` along a field extension `K → L`. -/
def CoherentDiskAlgebra.baseChange {T : Gl2DiskTheory K} (U : CoherentDiskAlgebra K T)
    (L : Type) [Field L] [Algebra K L] : CoherentDiskAlgebra L (T.baseChange L) where
  turn m := (U.turn m).baseChange L
  turn_ff m := (U.turn_ff m).baseChange (L := L)

namespace ClosedDiskMovies

variable {T : Gl2DiskTheory K} (D : ClosedDiskMovies T) (L : Type) [Field L] [Algebra K L]

/-- Base-changed Künneth equivalence for ordered incoming links. -/
def statesBaseChange {n : ℕ} (links : Fin n → FramedLink) :
    (⨂[L] i, (D.signed.baseChange L).linkHomology (links i)) ≃ₗ[L]
      (D.signed.baseChange L).linkHomology (D.inputs links) :=
  (PiTensorProduct.congr (fun i =>
      (D.signed.linkHomologyBaseChangeEquiv L (links i)).symm)).trans
    ((piTensorBaseChangeEquiv L (fun i => D.signed.linkHomology (links i))).trans
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) (D.states links)).trans
        (D.signed.linkHomologyBaseChangeEquiv L (D.inputs links))))

theorem statesBaseChange_tprod {n : ℕ} (links : Fin n → FramedLink) (c : Fin n → L)
    (u : ∀ i, D.signed.linkHomology (links i)) :
    D.statesBaseChange L links
        (⨂ₜ[L] i, D.signed.linkHomologyBaseChangeEquiv L (links i) (c i ⊗ₜ[K] u i)) =
      D.signed.linkHomologyBaseChangeEquiv L (D.inputs links)
        ((∏ i, c i) ⊗ₜ[K] D.states links (⨂ₜ[K] i, u i)) := by
  dsimp only [statesBaseChange, LinearEquiv.trans_apply]
  rw [PiTensorProduct.congr_tprod]
  have hsymm : (fun i => (D.signed.linkHomologyBaseChangeEquiv L (links i)).symm
      (D.signed.linkHomologyBaseChangeEquiv L (links i) (c i ⊗ₜ[K] u i))) =
      (fun i => c i ⊗ₜ[K] u i) := funext fun i => LinearEquiv.symm_apply_apply _ _
  rw [hsymm, piTensorBaseChangeEquiv_tprod]
  rfl

theorem empty_states_baseChange_aux {ℓ₀ : FramedLink} (hℓ : ℓ₀ = FramedLink.empty)
    (s : D.signed.linkHomology ℓ₀)
    (hs : HEq s ((D.signed.emptyLinkEquivVacuum D.empty_reference).symm D.signed.vacuumClass)) :
    HEq (D.signed.linkHomologyBaseChangeEquiv L ℓ₀ ((1 : L) ⊗ₜ[K] s))
      (((D.signed.baseChange L).emptyLinkEquivVacuum
        (D.signed.empty_reference_baseChange L D.empty_reference)).symm
        (D.signed.baseChange L).vacuumClass) := by
  subst hℓ
  have hs' : s = (D.signed.emptyLinkEquivVacuum D.empty_reference).symm D.signed.vacuumClass :=
    eq_of_heq hs
  rw [hs']
  apply heq_of_eq
  apply ((D.signed.baseChange L).emptyLinkEquivVacuum
    (D.signed.empty_reference_baseChange L D.empty_reference)).injective
  rw [LinearEquiv.apply_symm_apply,
    D.signed.linkHomologyBaseChangeEquiv_emptyLinkEquivVacuum L D.empty_reference]
  rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact D.signed.vacuumComplexBaseChangeEquiv_vacuumClass L

/-- Scalar base change of `ClosedDiskMovies` along a field extension `K → L`. -/
def baseChange : ClosedDiskMovies (T.baseChange L) where
  signed := D.signed.baseChange L
  disks_eq := congrArg (·.baseChange L) D.disks_eq
  inputs := D.inputs
  inner := D.inner
  inner_unitBall := D.inner_unitBall
  order := D.order
  inner_label := D.inner_label
  inner_link := D.inner_link
  states := D.statesBaseChange L
  exterior := D.exterior
  presents := D.presents
  empty_inputs := D.empty_inputs
  empty_reference := D.signed.empty_reference_baseChange L D.empty_reference
  empty_states := by
    have ht : (⨂ₜ[L] i : Fin 0, Fin.elim0 i :
          ⨂[L] i : Fin 0, (D.signed.baseChange L).linkHomology (Fin.elim0 i)) =
        ⨂ₜ[L] i : Fin 0, D.signed.linkHomologyBaseChangeEquiv L (Fin.elim0 i)
          ((1 : L) ⊗ₜ[K] Fin.elim0 i) := by
      congr 1
      funext i
      exact i.elim0
    rw [ht, D.statesBaseChange_tprod L Fin.elim0 (fun _ => (1 : L)) (fun i => Fin.elim0 i),
      Finset.prod_const_one]
    exact D.empty_states_baseChange_aux L D.empty_inputs _ D.empty_states

theorem op_baseChange_tprod {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (c : Fin B.n → L) (u : ∀ i, D.signed.linkHomology (B.link i)) :
    (D.baseChange L).op B
        (⨂ₜ[L] i, D.signed.linkHomologyBaseChangeEquiv L (B.link i) (c i ⊗ₜ[K] u i)) =
      D.signed.linkHomologyBaseChangeEquiv L ℓ ((∏ i, c i) ⊗ₜ[K] D.op B (⨂ₜ[K] i, u i)) := by
  change (D.signed.baseChange L).cobordismMap (D.exterior B)
      (D.statesBaseChange L B.link
        (⨂ₜ[L] i, D.signed.linkHomologyBaseChangeEquiv L (B.link i) (c i ⊗ₜ[K] u i))) = _
  rw [D.statesBaseChange_tprod, ← D.signed.linkHomologyBaseChangeEquiv_cobordismMap]
  rfl

end ClosedDiskMovies

namespace DiskTurnBallReadings

variable {T : Gl2DiskTheory K} {turn : ∀ m, DGCat.DGFunctor (T.disk m) (T.disk m)}
  (R : DiskTurnBallReadings turn) (L : Type) [Field L] [Algebra K L]

/-- Base-changed bending equivalence for matching generators. -/
def bendBaseChange {m : ℕ} (a b : Matching m) :
    (((T.baseChange L).disk m).Hom ((T.baseChange L).web a) ((T.baseChange L).web b)).H ≃ₗ[L]
      (R.signed.baseChange L).linkHomology (R.round a b) :=
  (GComplex.baseChangeCohEquiv L ((T.disk m).Hom (T.web a) (T.web b))).symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) (R.bend a b)).trans
      (R.signed.linkHomologyBaseChangeEquiv L (R.round a b)))

/-- Base-changed turned bending equivalence for matching generators. -/
def turnedBendBaseChange {m : ℕ} (a b : Matching m) :
    (((T.baseChange L).disk m).Hom (((turn m).baseChange L).obj ((T.baseChange L).web a))
        (((turn m).baseChange L).obj ((T.baseChange L).web b))).H ≃ₗ[L]
      (R.signed.baseChange L).linkHomology (R.round a b) :=
  (GComplex.baseChangeCohEquiv L
      ((T.disk m).Hom ((turn m).obj (T.web a)) ((turn m).obj (T.web b)))).symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) (R.turnedBend a b)).trans
      (R.signed.linkHomologyBaseChangeEquiv L (R.round a b)))

theorem map_range_baseChange_subtype {M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) (S : Submodule K M) :
    (LinearMap.range (S.subtype.baseChange L)).map
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) e).toLinearMap =
      LinearMap.range ((S.map e.toLinearMap).subtype.baseChange L) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact add_mem h₁ h₂
    | tmul c u =>
      rw [LinearMap.baseChange_tmul]
      refine ⟨c ⊗ₜ[K] ⟨e u.val, ⟨u.val, u.property, rfl⟩⟩, ?_⟩
      rfl
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add]
      exact add_mem h₁ h₂
    | tmul c u =>
      rcases u.property with ⟨v, hv, hve⟩
      rw [LinearMap.baseChange_tmul]
      refine ⟨c ⊗ₜ[K] v, ⟨c ⊗ₜ[K] ⟨v, hv⟩, rfl⟩, ?_⟩
      change c ⊗ₜ[K] e.toLinearMap v = c ⊗ₜ[K] u.val
      rw [hve]

theorem bendBaseChange_grade {m : ℕ} (a b : Matching m) (h q : ℤ) :
    ((((T.baseChange L).disk m).Hom ((T.baseChange L).web a)
        ((T.baseChange L).web b)).Hdeg h q).map (R.bendBaseChange L a b).toLinearMap =
      ((R.signed.baseChange L).linkComplex (R.round a b)).Hdeg h (q + R.roundShift a b) := by
  let A := (T.disk m).Hom (T.web a) (T.web b)
  have h1 : (A.baseChange L).Hdeg h q =
      (LinearMap.range ((A.Hdeg h q).subtype.baseChange L)).map
        (GComplex.baseChangeCohEquiv L A).toLinearMap :=
    (GComplex.baseChangeCohEquiv_map_Hdeg L A h q).symm
  have h2 : ((A.baseChange L).Hdeg h q).map (GComplex.baseChangeCohEquiv L A).symm.toLinearMap =
      LinearMap.range ((A.Hdeg h q).subtype.baseChange L) := by
    rw [h1, ← Submodule.map_comp]
    have hcomp : (GComplex.baseChangeCohEquiv L A).symm.toLinearMap.comp
        (GComplex.baseChangeCohEquiv L A).toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => (GComplex.baseChangeCohEquiv L A).symm_apply_apply x
    rw [hcomp, Submodule.map_id]
  change Submodule.map
      (((R.signed.linkHomologyBaseChangeEquiv L (R.round a b)).toLinearMap.comp
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L)
          (R.bend a b)).toLinearMap).comp
        (GComplex.baseChangeCohEquiv L A).symm.toLinearMap) ((A.baseChange L).Hdeg h q) = _
  rw [Submodule.map_comp, Submodule.map_comp, h2,
    map_range_baseChange_subtype L (R.bend a b) (A.Hdeg h q), R.bend_grade a b h q,
    R.signed.linkHomologyBaseChangeEquiv_map_Hdeg L (R.round a b) h (q + R.roundShift a b)]

theorem turnBaseChange_eq {m : ℕ} (a b : Matching m)
    (x : (((T.baseChange L).disk m).Hom ((T.baseChange L).web a) ((T.baseChange L).web b)).H) :
    R.turnedBendBaseChange L a b
        ((((turn m).baseChange L).map ((T.baseChange L).web a) ((T.baseChange L).web b)).mapH x) =
      R.bendBaseChange L a b x := by
  let A := (T.disk m).Hom (T.web a) (T.web b)
  let B := (T.disk m).Hom ((turn m).obj (T.web a)) ((turn m).obj (T.web b))
  let φ := (turn m).map (T.web a) (T.web b)
  obtain ⟨z, rfl⟩ := (GComplex.baseChangeCohEquiv L A).surjective x
  have hnat : (φ.baseChange L).mapH (GComplex.baseChangeCohEquiv L A z) =
      GComplex.baseChangeCohEquiv L B (LinearMap.baseChange L φ.mapH z) :=
    GComplex.mapH_baseChange (L := L) φ z
  change R.turnedBendBaseChange L a b ((φ.baseChange L).mapH (GComplex.baseChangeCohEquiv L A z)) =
    R.bendBaseChange L a b (GComplex.baseChangeCohEquiv L A z)
  rw [hnat]
  change R.signed.linkHomologyBaseChangeEquiv L (R.round a b)
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) (R.turnedBend a b))
        ((GComplex.baseChangeCohEquiv L B).symm
          (GComplex.baseChangeCohEquiv L B (LinearMap.baseChange L φ.mapH z)))) =
    R.signed.linkHomologyBaseChangeEquiv L (R.round a b)
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) (R.bend a b))
        ((GComplex.baseChangeCohEquiv L A).symm (GComplex.baseChangeCohEquiv L A z)))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  congr 1
  clear hnat
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ =>
    rw [map_add, LinearEquiv.map_add, LinearEquiv.map_add, h₁, h₂]
  | tmul c u =>
    rw [LinearMap.baseChange_tmul]
    change c ⊗ₜ[K] R.turnedBend a b (φ.mapH u) = c ⊗ₜ[K] R.bend a b u
    rw [R.turn_eq a b u]

/-- Base-changed unit-and-dot decomposition for the bent one-arc Hom. -/
def oneArcPartsBaseChange :
    let C := ((T.baseChange L).disk 1).Hom ((T.baseChange L).web Matching.oneArc)
      ((T.baseChange L).web Matching.oneArc)
    (C.Hdeg 0 0 × C.Hdeg 0 2) ≃ₗ[L] C.H := by
  let C₀ := (T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)
  let e : (L ⊗[K] C₀.H) ≃ₗ[L] (C₀.baseChange L).H := GComplex.baseChangeCohEquiv L C₀
  let e₀ : (L ⊗[K] C₀.Hdeg 0 0) ≃ₗ[L] (C₀.baseChange L).Hdeg 0 0 :=
    GComplex.baseChangeHdegEquiv L C₀ 0 0
  let e₂ : (L ⊗[K] C₀.Hdeg 0 2) ≃ₗ[L] (C₀.baseChange L).Hdeg 0 2 :=
    GComplex.baseChangeHdegEquiv L C₀ 0 2
  let split : (L ⊗[K] C₀.H) ≃ₗ[L] (L ⊗[K] (C₀.Hdeg 0 0 × C₀.Hdeg 0 2)) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) R.oneArcParts.symm
  let p₀ : (C₀.baseChange L).H →ₗ[L] (C₀.baseChange L).Hdeg 0 0 :=
    e₀.toLinearMap.comp ((LinearMap.baseChange L (LinearMap.fst K _ _)).comp
      (split.toLinearMap.comp e.symm.toLinearMap))
  let p₂ : (C₀.baseChange L).H →ₗ[L] (C₀.baseChange L).Hdeg 0 2 :=
    e₂.toLinearMap.comp ((LinearMap.baseChange L (LinearMap.snd K _ _)).comp
      (split.toLinearMap.comp e.symm.toLinearMap))
  have he₀_val : ∀ (c : L) (u : C₀.Hdeg 0 0), (e₀ (c ⊗ₜ[K] u)).val = e (c ⊗ₜ[K] u.val) :=
    fun _ _ => rfl
  have he₂_val : ∀ (c : L) (u : C₀.Hdeg 0 2), (e₂ (c ⊗ₜ[K] u)).val = e (c ⊗ₜ[K] u.val) :=
    fun _ _ => rfl
  refine
    { toFun := fun x => x.1.val + x.2.val
      map_add' := fun x y => by
        change (x.1.val + y.1.val) + (x.2.val + y.2.val) = (x.1.val + x.2.val) + (y.1.val + y.2.val)
        abel
      map_smul' := fun c x => by
        change c • x.1.val + c • x.2.val = c • (x.1.val + x.2.val)
        rw [smul_add]
      invFun := fun y => (p₀ y, p₂ y)
      left_inv := fun ⟨x₀, x₂⟩ => by
        obtain ⟨z₀, rfl⟩ := e₀.surjective x₀
        obtain ⟨z₂, rfl⟩ := e₂.surjective x₂
        have hsum : (e₀ z₀).val + (e₂ z₂).val =
            e (LinearMap.baseChange L (C₀.Hdeg 0 0).subtype z₀ +
              LinearMap.baseChange L (C₀.Hdeg 0 2).subtype z₂) := by
          rw [map_add]; rfl
        apply Prod.ext
        · change p₀ ((e₀ z₀).val + (e₂ z₂).val) = e₀ z₀
          rw [hsum]
          dsimp only [p₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [e.symm_apply_apply, map_add, map_add, map_add]
          have h1 : e₀ (LinearMap.baseChange L (LinearMap.fst K _ _)
              (split (LinearMap.baseChange L (C₀.Hdeg 0 0).subtype z₀))) = e₀ z₀ := by
            congr 1
            clear hsum
            induction z₀ using TensorProduct.inductionOn with
            | add a b ha hb => rw [map_add, LinearEquiv.map_add, map_add, ha, hb]
            | tmul c u =>
              rw [LinearMap.baseChange_tmul]
              have hinv : R.oneArcParts.symm u.val = (u, 0) :=
                R.oneArcParts.symm_apply_eq.mpr (by rw [R.oneArcParts_apply]; simp)
              change LinearMap.baseChange L (LinearMap.fst K _ _)
                (c ⊗ₜ[K] R.oneArcParts.symm u.val) = c ⊗ₜ[K] u
              rw [hinv, LinearMap.baseChange_tmul]
              rfl
          have h2 : e₀ (LinearMap.baseChange L (LinearMap.fst K _ _)
              (split (LinearMap.baseChange L (C₀.Hdeg 0 2).subtype z₂))) = 0 := by
            have h0 : LinearMap.baseChange L (LinearMap.fst K _ _)
                (split (LinearMap.baseChange L (C₀.Hdeg 0 2).subtype z₂)) = 0 := by
              clear hsum h1
              induction z₂ using TensorProduct.inductionOn with
              | add a b ha hb => rw [map_add, LinearEquiv.map_add, map_add, ha, hb, add_zero]
              | tmul c u =>
                rw [LinearMap.baseChange_tmul]
                have hinv : R.oneArcParts.symm u.val = (0, u) :=
                  R.oneArcParts.symm_apply_eq.mpr (by rw [R.oneArcParts_apply]; simp)
                change LinearMap.baseChange L (LinearMap.fst K _ _)
                  (c ⊗ₜ[K] R.oneArcParts.symm u.val) = 0
                rw [hinv, LinearMap.baseChange_tmul]
                exact TensorProduct.tmul_zero _ _
            rw [h0, map_zero]
          rw [h1, h2, add_zero]
        · change p₂ ((e₀ z₀).val + (e₂ z₂).val) = e₂ z₂
          rw [hsum]
          dsimp only [p₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [e.symm_apply_apply, map_add, map_add, map_add]
          have h1 : e₂ (LinearMap.baseChange L (LinearMap.snd K _ _)
              (split (LinearMap.baseChange L (C₀.Hdeg 0 0).subtype z₀))) = 0 := by
            have h0 : LinearMap.baseChange L (LinearMap.snd K _ _)
                (split (LinearMap.baseChange L (C₀.Hdeg 0 0).subtype z₀)) = 0 := by
              clear hsum
              induction z₀ using TensorProduct.inductionOn with
              | add a b ha hb => rw [map_add, LinearEquiv.map_add, map_add, ha, hb, add_zero]
              | tmul c u =>
                rw [LinearMap.baseChange_tmul]
                have hinv : R.oneArcParts.symm u.val = (u, 0) :=
                  R.oneArcParts.symm_apply_eq.mpr (by rw [R.oneArcParts_apply]; simp)
                change LinearMap.baseChange L (LinearMap.snd K _ _)
                  (c ⊗ₜ[K] R.oneArcParts.symm u.val) = 0
                rw [hinv, LinearMap.baseChange_tmul]
                exact TensorProduct.tmul_zero _ _
            rw [h0, map_zero]
          have h2 : e₂ (LinearMap.baseChange L (LinearMap.snd K _ _)
              (split (LinearMap.baseChange L (C₀.Hdeg 0 2).subtype z₂))) = e₂ z₂ := by
            congr 1
            clear hsum h1
            induction z₂ using TensorProduct.inductionOn with
            | add a b ha hb => rw [map_add, LinearEquiv.map_add, map_add, ha, hb]
            | tmul c u =>
              rw [LinearMap.baseChange_tmul]
              have hinv : R.oneArcParts.symm u.val = (0, u) :=
                R.oneArcParts.symm_apply_eq.mpr (by rw [R.oneArcParts_apply]; simp)
              change LinearMap.baseChange L (LinearMap.snd K _ _)
                (c ⊗ₜ[K] R.oneArcParts.symm u.val) = c ⊗ₜ[K] u
              rw [hinv, LinearMap.baseChange_tmul]
              rfl
          rw [h1, h2, zero_add]
      right_inv := fun y => by
        obtain ⟨z, rfl⟩ := e.surjective y
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ =>
          change (p₀ (e (z₁ + z₂))).val + (p₂ (e (z₁ + z₂))).val = e (z₁ + z₂)
          have h₁' : (p₀ (e z₁)).val + (p₂ (e z₁)).val = e z₁ := h₁
          have h₂' : (p₀ (e z₂)).val + (p₂ (e z₂)).val = e z₂ := h₂
          simp only [map_add, Submodule.coe_add]
          calc
            ((p₀ (e z₁)).val + (p₀ (e z₂)).val) + ((p₂ (e z₁)).val + (p₂ (e z₂)).val)
              = ((p₀ (e z₁)).val + (p₂ (e z₁)).val) + ((p₀ (e z₂)).val + (p₂ (e z₂)).val) := by
                abel
            _ = e z₁ + e z₂ := by rw [h₁', h₂']
        | tmul c u =>
          change (p₀ (e (c ⊗ₜ[K] u))).val + (p₂ (e (c ⊗ₜ[K] u))).val = e (c ⊗ₜ[K] u)
          dsimp only [p₀, p₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [e.symm_apply_apply]
          set ab := R.oneArcParts.symm u
          have hab : ab.1.val + ab.2.val = u := by
            rw [← R.oneArcParts_apply ab]
            exact R.oneArcParts.apply_symm_apply u
          change (e₀ (c ⊗ₜ[K] ab.1)).val + (e₂ (c ⊗ₜ[K] ab.2)).val = e (c ⊗ₜ[K] u)
          rw [he₀_val, he₂_val, ← map_add, ← TensorProduct.tmul_add, hab] }

theorem cylinder_baseChange_eq {ℓ ℓ' : FramedLink} (c : Movie.SphericalCobordism ℓ ℓ')
    (x : ∀ i, (R.signed.baseChange L).linkHomology (c.filling.link i)) :
    (R.toClosedDiskMovies.baseChange L).op c.filling (⨂ₜ[L] i, x i) =
      (R.signed.baseChange L).cobordismMap c (c.input ▸ x ⟨0, by have := c.one; omega⟩) := by
  let i₀ : Fin c.filling.n := ⟨0, by have := c.one; omega⟩
  have huniq : ∀ i : Fin c.filling.n, i = i₀ := fun i => Fin.ext (by have := c.one; omega)
  let e := R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i₀)
  obtain ⟨z, hz⟩ := e.surjective (x i₀)
  have hx : ∀ i : Fin c.filling.n, x i =
      R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i)
        ((huniq i).symm ▸ z) := by
    intro i
    cases huniq i
    exact hz.symm
  have hcast : ∀ w : L ⊗[K] R.signed.linkHomology (c.filling.link i₀),
      (R.toClosedDiskMovies.baseChange L).op c.filling
          (⨂ₜ[L] i, R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i)
            ((huniq i).symm ▸ w)) =
        (R.signed.baseChange L).cobordismMap c
          (c.input ▸ R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i₀) w) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a u =>
      have ht : (fun i : Fin c.filling.n =>
            R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i)
              ((huniq i).symm ▸ (a ⊗ₜ[K] u))) =
          (fun i => R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i)
            (a ⊗ₜ[K] ((huniq i).symm ▸ u))) := by
        funext i
        cases huniq i
        rfl
      refine (congrArg (fun f => (R.toClosedDiskMovies.baseChange L).op c.filling
          (PiTensorProduct.tprod L f)) ht).trans ?_
      rw [R.toClosedDiskMovies.op_baseChange_tprod L c.filling (fun _ => a)
        (fun i => (huniq i).symm ▸ u)]
      have hprod : (∏ _i : Fin c.filling.n, a) = a := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, c.one, pow_one]
      rw [hprod, R.cylinder_eq c (fun i => (huniq i).symm ▸ u)]
      have hu₀ : ((huniq i₀).symm ▸ u : R.signed.linkHomology (c.filling.link i₀)) = u := rfl
      rw [hu₀]
      have hsub : ∀ {ℓ₁ : FramedLink} (h : ℓ₁ = ℓ) (v : R.signed.linkHomology ℓ₁),
          R.signed.linkHomologyBaseChangeEquiv L ℓ' (a ⊗ₜ[K] R.signed.cobordismMap c (h ▸ v)) =
            (R.signed.baseChange L).cobordismMap c
              (h ▸ R.signed.linkHomologyBaseChangeEquiv L ℓ₁ (a ⊗ₜ[K] v)) := by
        intro ℓ₁ h v
        subst h
        exact R.signed.linkHomologyBaseChangeEquiv_cobordismMap L c a v
      exact hsub c.input u
    | add w₁ w₂ ih₁ ih₂ =>
      have hupd : (fun i : Fin c.filling.n =>
          R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i)
            ((huniq i).symm ▸ (w₁ + w₂))) =
          Function.update
            (fun i => R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i)
              ((huniq i).symm ▸ w₁))
            i₀
            (R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i₀) w₁ +
              R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i₀) w₂) := by
        funext i
        cases huniq i
        simp [map_add]
      have hsum : (PiTensorProduct.tprod L) (fun i =>
            R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i)
              ((huniq i).symm ▸ (w₁ + w₂))) =
          (PiTensorProduct.tprod L) (fun i =>
            R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i)
              ((huniq i).symm ▸ w₁)) +
          (PiTensorProduct.tprod L) (fun i =>
            R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i)
              ((huniq i).symm ▸ w₂)) := by
        refine (congrArg (PiTensorProduct.tprod L) hupd).trans ?_
        rw [MultilinearMap.map_update_add]
        congr 1
        · congr 1; funext i; cases huniq i; simp
        · congr 1; funext i; cases huniq i; simp
      refine (congrArg ((R.toClosedDiskMovies.baseChange L).op c.filling) hsum).trans ?_
      refine (map_add ((R.toClosedDiskMovies.baseChange L).op c.filling) _ _).trans ?_
      refine (congrArg₂ (· + ·) ih₁ ih₂).trans ?_
      have hadd : ∀ {ℓ₁ : FramedLink} (h : ℓ₁ = ℓ)
          (a b : (R.signed.baseChange L).linkHomology ℓ₁),
          (h ▸ (a + b) : (R.signed.baseChange L).linkHomology ℓ) = (h ▸ a) + (h ▸ b) := by
        rintro _ rfl _ _; rfl
      rw [map_add, hadd c.input, map_add]
      rfl
  have hx' : (fun i => x i) =
      (fun i => R.signed.linkHomologyBaseChangeEquiv L (c.filling.link i) ((huniq i).symm ▸ z)) :=
    funext hx
  refine (congrArg (fun f => (R.toClosedDiskMovies.baseChange L).op c.filling
      (PiTensorProduct.tprod L f)) hx').trans ?_
  rw [hcast z, hz]

private def reindexEmb {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (h q : Fin B.n → ℤ) (i : Fin B.n) :
    (L ⊗[K] ((R.signed.linkComplex (B.link i)).Hdeg (h i) (q i))) →ₗ[L]
      (R.signed.baseChange L).linkHomology (B.link i) :=
  (R.signed.linkHomologyBaseChangeEquiv L (B.link i)).toLinearMap.comp
    (LinearMap.baseChange L ((R.signed.linkComplex (B.link i)).Hdeg (h i) (q i)).subtype)

private def reindexLeftMultilinear {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (e : Equiv.Perm (Fin B.n)) (h q : Fin B.n → ℤ) :
    MultilinearMap (RingHom.id L)
      (fun i : Fin B.n => L ⊗[K] ((R.signed.linkComplex (B.link i)).Hdeg (h i) (q i)))
      ((R.signed.baseChange L).linkHomology ℓ) where
  toFun w := (R.toClosedDiskMovies.baseChange L).op (B.reindex e)
    ((PiTensorProduct.tprod L) fun j : Fin B.n => R.reindexEmb L B h q (e j) (w (e j)))
  map_update_add' w i x y := by
    let emb := R.reindexEmb L B h q
    let i' : Fin B.n := e.symm i
    have hi' : e i' = i := e.apply_symm_apply i
    have hupd_apply : ∀ {a b : Fin B.n} (hab : a = b)
        (u : L ⊗[K] ((R.signed.linkComplex (B.link b)).Hdeg (h b) (q b))),
        emb a (Function.update w b u a) = emb a (hab.symm ▸ u) := by
      rintro a _ rfl u; simp
    have hsum_cast : ∀ {a b : Fin B.n} (hab : a = b)
        (u v : L ⊗[K] ((R.signed.linkComplex (B.link b)).Hdeg (h b) (q b))),
        emb a (hab.symm ▸ (u + v)) = emb a (hab.symm ▸ u) + emb a (hab.symm ▸ v) := by
      rintro a _ rfl u v; exact map_add _ _ _
    have hupd : (fun j : Fin B.n => emb (e j) (Function.update w i (x + y) (e j))) =
        Function.update (fun j : Fin B.n => emb (e j) (w (e j))) i'
          (emb (e i') (hi'.symm ▸ x) + emb (e i') (hi'.symm ▸ y)) := by
      funext j
      by_cases hj : j = i'
      · subst hj
        rw [Function.update_self, hupd_apply hi' (x + y), hsum_cast hi' x y]
      · have hej : e j ≠ i := fun hc => hj (e.injective (hc.trans hi'.symm))
        rw [Function.update_of_ne hj, Function.update_of_ne hej]
    refine (congrArg (fun f => (R.toClosedDiskMovies.baseChange L).op (B.reindex e)
        (PiTensorProduct.tprod L f)) hupd).trans ?_
    have hmul := MultilinearMap.map_update_add (PiTensorProduct.tprod L)
      (fun j : Fin B.n => emb (e j) (w (e j))) i'
      (emb (e i') (hi'.symm ▸ x)) (emb (e i') (hi'.symm ▸ y))
    refine (congrArg ((R.toClosedDiskMovies.baseChange L).op (B.reindex e)) hmul).trans ?_
    refine (map_add ((R.toClosedDiskMovies.baseChange L).op (B.reindex e)) _ _).trans ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · exact congrArg (fun f => (R.toClosedDiskMovies.baseChange L).op (B.reindex e)
        (PiTensorProduct.tprod L f)) (funext fun j => by
          by_cases hj : j = i'
          · subst hj; rw [Function.update_self, hupd_apply hi' x]
          · have hej : e j ≠ i := fun hc => hj (e.injective (hc.trans hi'.symm))
            rw [Function.update_of_ne hj, Function.update_of_ne hej])
    · exact congrArg (fun f => (R.toClosedDiskMovies.baseChange L).op (B.reindex e)
        (PiTensorProduct.tprod L f)) (funext fun j => by
          by_cases hj : j = i'
          · subst hj; rw [Function.update_self, hupd_apply hi' y]
          · have hej : e j ≠ i := fun hc => hj (e.injective (hc.trans hi'.symm))
            rw [Function.update_of_ne hj, Function.update_of_ne hej])
  map_update_smul' w i c x := by
    let emb := R.reindexEmb L B h q
    let i' : Fin B.n := e.symm i
    have hi' : e i' = i := e.apply_symm_apply i
    have hupd_apply : ∀ {a b : Fin B.n} (hab : a = b)
        (u : L ⊗[K] ((R.signed.linkComplex (B.link b)).Hdeg (h b) (q b))),
        emb a (Function.update w b u a) = emb a (hab.symm ▸ u) := by
      rintro a _ rfl u; simp
    have hsmul_cast : ∀ {a b : Fin B.n} (hab : a = b)
        (u : L ⊗[K] ((R.signed.linkComplex (B.link b)).Hdeg (h b) (q b))),
        emb a (hab.symm ▸ (c • u)) = c • emb a (hab.symm ▸ u) := by
      rintro a _ rfl u; exact map_smul _ _ _
    have hupd : (fun j : Fin B.n => emb (e j) (Function.update w i (c • x) (e j))) =
        Function.update (fun j : Fin B.n => emb (e j) (w (e j))) i'
          (c • emb (e i') (hi'.symm ▸ x)) := by
      funext j
      by_cases hj : j = i'
      · subst hj
        rw [Function.update_self, hupd_apply hi' (c • x), hsmul_cast hi' x]
      · have hej : e j ≠ i := fun hc => hj (e.injective (hc.trans hi'.symm))
        rw [Function.update_of_ne hj, Function.update_of_ne hej]
    refine (congrArg (fun f => (R.toClosedDiskMovies.baseChange L).op (B.reindex e)
        (PiTensorProduct.tprod L f)) hupd).trans ?_
    have hmul := MultilinearMap.map_update_smul (PiTensorProduct.tprod L)
      (fun j : Fin B.n => emb (e j) (w (e j))) i' c (emb (e i') (hi'.symm ▸ x))
    refine (congrArg ((R.toClosedDiskMovies.baseChange L).op (B.reindex e)) hmul).trans ?_
    refine (map_smul ((R.toClosedDiskMovies.baseChange L).op (B.reindex e)) c _).trans ?_
    exact congrArg (fun f => c • (R.toClosedDiskMovies.baseChange L).op (B.reindex e)
        (PiTensorProduct.tprod L f)) (funext fun j => by
      by_cases hj : j = i'
      · subst hj; rw [Function.update_self, hupd_apply hi' x]
      · have hej : e j ≠ i := fun hc => hj (e.injective (hc.trans hi'.symm))
        rw [Function.update_of_ne hj, Function.update_of_ne hej])

private def reindexRightMultilinear {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (e : Equiv.Perm (Fin B.n)) (h q : Fin B.n → ℤ) :
    MultilinearMap (RingHom.id L)
      (fun i : Fin B.n => L ⊗[K] ((R.signed.linkComplex (B.link i)).Hdeg (h i) (q i)))
      ((R.signed.baseChange L).linkHomology ℓ) :=
  (((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : L) •
    (R.toClosedDiskMovies.baseChange L).op B).compMultilinearMap
      ((PiTensorProduct.tprod L).compLinearMap (R.reindexEmb L B h q))

theorem reindex_op_baseChange {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (e : Equiv.Perm (Fin B.n)) (h q : Fin B.n → ℤ)
    (v : ∀ i, (R.signed.baseChange L).linkHomology (B.link i))
    (hv : ∀ i, v i ∈ ((R.signed.baseChange L).linkComplex (B.link i)).Hdeg (h i) (q i)) :
    (R.toClosedDiskMovies.baseChange L).op (B.reindex e) (⨂ₜ[L] j, v (e j)) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : L) •
        (R.toClosedDiskMovies.baseChange L).op B (⨂ₜ[L] i, v i) := by
  have hsurj : ∀ i, ∃ z : L ⊗[K] ((R.signed.linkComplex (B.link i)).Hdeg (h i) (q i)),
      R.reindexEmb L B h q i z = v i := by
    intro i
    have hvi := hv i
    rw [← R.signed.linkHomologyBaseChangeEquiv_map_Hdeg L (B.link i) (h i) (q i)] at hvi
    rcases hvi with ⟨_, ⟨z, rfl⟩, hzv⟩
    exact ⟨z, hzv⟩
  choose z hz using hsurj
  have heq : R.reindexLeftMultilinear L B e h q = R.reindexRightMultilinear L B e h q := by
    apply multilinearMap_baseChange_ext
    intro u
    let u' : ∀ j : Fin (B.reindex e).n, R.signed.linkHomology ((B.reindex e).link j) :=
      fun j => (u (e j)).val
    change (R.toClosedDiskMovies.baseChange L).op (B.reindex e)
        (⨂ₜ[L] j : Fin (B.reindex e).n,
          R.signed.linkHomologyBaseChangeEquiv L ((B.reindex e).link j) ((1 : L) ⊗ₜ[K] u' j)) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : L) •
        (R.toClosedDiskMovies.baseChange L).op B
          (⨂ₜ[L] i, R.signed.linkHomologyBaseChangeEquiv L (B.link i)
            ((1 : L) ⊗ₜ[K] (u i).val))
    rw [R.toClosedDiskMovies.op_baseChange_tprod L (B.reindex e) (fun _ => (1 : L)) u',
      R.toClosedDiskMovies.op_baseChange_tprod L B (fun _ => (1 : L)) (fun i => (u i).val),
      Finset.prod_const_one, Finset.prod_const_one]
    change R.signed.linkHomologyBaseChangeEquiv L ℓ
        ((1 : L) ⊗ₜ[K] R.toClosedDiskMovies.op (B.reindex e) (⨂ₜ[K] j, (u (e j)).val)) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : L) •
        R.signed.linkHomologyBaseChangeEquiv L ℓ
          ((1 : L) ⊗ₜ[K] R.toClosedDiskMovies.op B (⨂ₜ[K] i, (u i).val))
    rw [R.reindex_op B e h q (fun i => (u i).val) (fun i => (u i).property),
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      show (algebraMap K L ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : K)) ⊗ₜ[K]
          R.toClosedDiskMovies.op B (⨂ₜ[K] i, (u i).val) =
        ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : L) •
          ((1 : L) ⊗ₜ[K] R.toClosedDiskMovies.op B (⨂ₜ[K] i, (u i).val)) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, map_intCast],
      map_smul]
  have hfz : (R.toClosedDiskMovies.baseChange L).op (B.reindex e)
        (⨂ₜ[L] j, R.reindexEmb L B h q (e j) (z (e j))) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : L) •
        (R.toClosedDiskMovies.baseChange L).op B (⨂ₜ[L] i, R.reindexEmb L B h q i (z i)) :=
    congrArg (fun F => F z) heq
  have hl : (fun j : Fin B.n => v (e j)) =
      (fun j : Fin B.n => R.reindexEmb L B h q (e j) (z (e j))) :=
    funext fun j => (hz (e j)).symm
  have hr : (fun i : Fin B.n => R.reindexEmb L B h q i (z i)) = (fun i : Fin B.n => v i) :=
    funext fun i => hz i
  refine (congrArg (fun f => (R.toClosedDiskMovies.baseChange L).op (B.reindex e)
      (PiTensorProduct.tprod L f)) hl).trans ?_
  refine hfz.trans ?_
  exact congrArg (fun f => ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : L) •
      (R.toClosedDiskMovies.baseChange L).op B (PiTensorProduct.tprod L f)) hr

/-- Scalar base change of `DiskTurnBallReadings` along a field extension `K → L`. -/
def baseChange : DiskTurnBallReadings (T := T.baseChange L) (fun m => (turn m).baseChange L) where
  toClosedDiskMovies := R.toClosedDiskMovies.baseChange L
  round := R.round
  unknot_cone := R.unknot_cone
  unknot_frame := R.unknot_frame
  bend := R.bendBaseChange L
  roundShift := R.roundShift
  bend_grade := R.bendBaseChange_grade L
  turnedBend := R.turnedBendBaseChange L
  turn_eq := R.turnBaseChange_eq L
  oneArcParts := R.oneArcPartsBaseChange L
  oneArcParts_apply _ := rfl
  cylinder_eq := R.cylinder_baseChange_eq L
  reindex_op := R.reindex_op_baseChange L

end DiskTurnBallReadings

/-- Scalar base change of a `DiskBallEvaluator` along a field extension `K → L`. -/
def DiskBallEvaluator.baseChange {T : Gl2DiskTheory K} {U : CoherentDiskAlgebra K T}
    (E : DiskBallEvaluator U) (L : Type) [Field L] [Algebra K L] :
    DiskBallEvaluator (U.baseChange L) where
  toDiskTurnBallReadings := DiskTurnBallReadings.baseChange E.toDiskTurnBallReadings L

namespace SignedBallMarking

variable {T : Gl2DiskTheory K} {U : CoherentDiskAlgebra K T} {L₀ : LasagnaTheory K}
  (M : SignedBallMarking U L₀) (L : Type) [Field L] [Algebra K L]

/-- Base-changed identification between lasagna labels and closed-link homology. -/
def labelBaseChange (ℓ : FramedLink) :
    (L₀.baseChange L).algebra.H ℓ ≃ₗ[L] (M.evaluator.baseChange L).signed.linkHomology ℓ :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) (M.label ℓ)).trans
    (M.evaluator.signed.linkHomologyBaseChangeEquiv L ℓ)

theorem labelBaseChange_grade (ℓ : FramedLink) (h : ℤ) :
    ((L₀.baseChange L).algebra.grade ℓ h).map (M.labelBaseChange L ℓ).toLinearMap =
      (M.evaluator.baseChange L).signed.linkGrade ℓ h := by
  change Submodule.map
      ((M.evaluator.signed.linkHomologyBaseChangeEquiv L ℓ).toLinearMap.comp
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) (M.label ℓ)).toLinearMap)
      (LinearMap.range ((L₀.algebra.grade ℓ h).subtype.baseChange L)) =
    (M.evaluator.signed.baseChange L).linkGrade ℓ h
  rw [Submodule.map_comp,
    DiskTurnBallReadings.map_range_baseChange_subtype L (M.label ℓ) (L₀.algebra.grade ℓ h),
    M.label_grade ℓ h, M.evaluator.signed.linkHomologyBaseChangeEquiv_map_linkGrade L ℓ h]

theorem ball_baseChange_eq {ℓ : FramedLink} (B : BallFilling (L₀.baseChange L).algebra.H ℓ) :
    M.labelBaseChange L ℓ ((L₀.baseChange L).algebra.ev B) =
      (M.evaluator.baseChange L).toClosedDiskMovies.op B.geometry
        (⨂ₜ[L] i, M.labelBaseChange L (B.link i) (B.label i)) := by
  let f₁ : MultilinearMap (RingHom.id L) (fun i : Fin B.n => L ⊗[K] L₀.algebra.H (B.link i))
      ((M.evaluator.baseChange L).signed.linkHomology ℓ) :=
    (M.labelBaseChange L ℓ).toLinearMap.compMultilinearMap
      (multilinearBaseChange L (L₀.algebra.geomEval B.geometry))
  let f₂ : MultilinearMap (RingHom.id L) (fun i : Fin B.n => L ⊗[K] L₀.algebra.H (B.link i))
      ((M.evaluator.baseChange L).signed.linkHomology ℓ) :=
    ((M.evaluator.baseChange L).toClosedDiskMovies.op B.geometry).compMultilinearMap
      ((PiTensorProduct.tprod L).compLinearMap
        (fun i => (M.labelBaseChange L (B.link i)).toLinearMap))
  have heq : f₁ = f₂ := by
    apply multilinearMap_baseChange_ext
    intro u
    have hev : L₀.algebra.baseChangeEv L
          (B.geometry.withLabels fun i => (1 : L) ⊗ₜ[K] u i) =
        (1 : L) ⊗ₜ[K] L₀.algebra.ev (B.geometry.withLabels u) :=
      LasagnaAlgebra.baseChangeEv_one_tmul (L := L) L₀.algebra (B.geometry.withLabels u)
    let u' : ∀ i : Fin B.geometry.n, M.evaluator.signed.linkHomology (B.geometry.link i) :=
      fun i => M.label (B.link i) (u i)
    have hop := M.evaluator.toClosedDiskMovies.op_baseChange_tprod L B.geometry
      (fun _ => (1 : L)) u'
    rw [Finset.prod_const_one] at hop
    refine (congrArg (M.labelBaseChange L ℓ) hev).trans ?_
    refine Eq.trans ?_ hop.symm
    change M.evaluator.signed.linkHomologyBaseChangeEquiv L ℓ
        ((1 : L) ⊗ₜ[K] M.label ℓ (L₀.algebra.ev (B.geometry.withLabels u))) =
      M.evaluator.signed.linkHomologyBaseChangeEquiv L ℓ
        ((1 : L) ⊗ₜ[K] M.evaluator.toClosedDiskMovies.op B.geometry (⨂ₜ[K] i, u' i))
    rw [M.ball_eq (B.geometry.withLabels u)]
    rfl
  exact congrArg (fun F => F B.label) heq

/-- Scalar base change of a `SignedBallMarking` along a field extension `K → L`. -/
def baseChange : SignedBallMarking (U.baseChange L) (L₀.baseChange L) where
  evaluator := M.evaluator.baseChange L
  label := M.labelBaseChange L
  label_grade := M.labelBaseChange_grade L
  ball_eq := M.ball_baseChange_eq L

end SignedBallMarking

/-- Scalar base change of a `DerivedGluingTheory` along a field extension `K → L`. Its
underlying lasagna theory is definitionally `G.lasagna.baseChange L`. -/
def DerivedGluingTheory.baseChange (G : DerivedGluingTheory K) (L : Type)
    [Field L] [Algebra K L] : DerivedGluingTheory L where
  gl2 := G.gl2.baseChange L
  disks := G.disks.baseChange L
  lasagna := G.lasagna.baseChange L
  marking := G.marking.baseChange L

end BaseChange

end ExoticS4
