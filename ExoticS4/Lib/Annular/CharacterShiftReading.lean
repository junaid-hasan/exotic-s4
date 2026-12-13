module

public import ExoticS4.Lib.Annular.RadialVacuumCharts
public import ExoticS4.Lib.Annular.BigradedShift

/-!
# Bigraded shift equivalences and Hom-space identifications

Translating a bigraded dg right module by `(a, b)` in `(h, q)` is a strict
autoequivalence preserving objectwise quasi-isomorphisms. On derived right
modules this identifies morphisms from a bigraded shift of a representable with
the corresponding bidegree of cohomology (`DGCat.derivedBidegShiftHomEquiv`).

For any compact object `X`, an isomorphism between `D.L.obj X` and the
appropriate bigraded shift of the annular unit representable is equivalent to a
pair of mutually inverse homogeneous shift morphisms on `(D.realization X).1`,
and yields an injection from `Hom(D.L.obj X, 1)` into the corresponding
bidegree of `End(1)`, implying `CharacterLiftsVanish` in nonzero perverse
degrees (X 4342–4353, 4923–4929).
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

namespace DGCat

section Field

variable {k : Type} [Field k] (C : DGCat k)

/-- Arrows out of a bigraded shifted representable in `C.DerivedRightModules`
are canonically identified with the opposite bidegree of cohomology
(X 3865–3871, 4342–4353). -/
def derivedBidegShiftHomEquiv (c : C.Obj) (M : C.RightModule) (a b : ℤ) :
    (C.bidegShiftedRepresentable c a b ⟶ C.rightModuleQuasiIso.Q.obj M) ≃
      ↥((M.obj c).Hdeg (-a) (-b)) := by
  let Q := C.rightModuleQuasiIso.Q
  let E := C.derivedBidegShiftEquiv (-a) (-b)
  let srcIso : E.functor.obj (C.bidegShiftedRepresentable c a b) ≅ C.derivedRepresentable c :=
    (C.derivedBidegShiftFac (-a) (-b)).app ((C.coyoneda c).bidegShift a b) ≪≫
      Q.mapIso ((C.bidegShiftCompIso a b (-a) (-b)).app (C.coyoneda c)) ≪≫
      Q.mapIso (eqToIso (by rw [add_neg_cancel a, add_neg_cancel b])) ≪≫
      Q.mapIso (C.bidegShiftZeroIso.app (C.coyoneda c))
  let tgtIso : E.functor.obj (Q.obj M) ≅ Q.obj (M.bidegShift (-a) (-b)) :=
    (C.derivedBidegShiftFac (-a) (-b)).app M
  exact E.fullyFaithfulFunctor.homEquiv.trans
    ((srcIso.homCongr tgtIso).trans
      ((derivedYonedaEquiv c (M.bidegShift (-a) (-b))).symm.trans
        ((GComplex.bidegShiftHdegEquiv (M.obj c) (-a) (-b) 0 0).toEquiv.trans
          (Equiv.cast (by simp)))))

/-- Mutually inverse homogeneous shift arrows `u ∈ H^{h,q}(one, a)` and
`v ∈ H^{-h,-q}(a, one)` induce an isomorphism between `derivedRepresentable a`
and `bidegShiftedRepresentable one (-h) (-q)` (X 4342–4353, 4923–4926). -/
def bidegShiftIsoOfSplitArrows {one a : C.Obj} {h q : ℤ}
    (u : ↥((C.Hom one a).Hdeg h q)) (v : ↥((C.Hom a one).Hdeg (-h) (-q)))
    (uv : C.cohomologyCategory.compL _ _ _ u.val v.val = C.cohomologyCategory.id a)
    (vu : C.cohomologyCategory.compL _ _ _ v.val u.val = C.cohomologyCategory.id one) :
    C.derivedRepresentable a ≅ C.bidegShiftedRepresentable one (-h) (-q) := by
  let hv := (C.Hom a one).exists_cls_of_mem_Hdeg v.property
  let v₀ := hv.choose
  have dv₀ : (C.Hom a one).d v₀ = 0 := hv.choose_spec.choose
  have hv₀ : v₀ ∈ (C.Hom a one).deg (-h) (-q) := hv.choose_spec.choose_spec.1
  have hcv : (C.Hom a one).cls v₀ dv₀ = v.val := hv.choose_spec.choose_spec.2
  let fwd : (C.coyoneda a).Hom ((C.coyoneda one).bidegShift (-h) (-q)) :=
    { app := fun c =>
        { f := C.compL c a one v₀
          comm := LinearMap.ext fun x => by
            change C.compL c a one v₀ ((C.Hom c a).d x) =
              (((-h).negOnePow : ℤ) : k) • (C.Hom c one).d (C.compL c a one v₀ x)
            have hsign : (C.Hom a one).sgn v₀ = (((-h).negOnePow : ℤ) : k) • v₀ := by
              rw [(C.Hom a one).sgn_deg (-h) (-q) v₀ hv₀, ← Int.cast_smul_eq_zsmul k]
            have hd := C.d_compL c a one v₀ x
            rw [dv₀, map_zero, LinearMap.zero_apply, zero_add, hsign, map_smul,
              LinearMap.smul_apply] at hd
            rw [hd, smul_smul, negOnePow_cast_sq, one_smul]
          deg_le := fun r s x hx => by
            change C.compL c a one v₀ x ∈ (C.Hom c one).deg (r + -h) (s + -q)
            exact C.compL_mem c a one hv₀ hx (by omega) (by omega) }
      natural := fun c d f x => (C.compL_assoc c d a one f x v₀).symm }
  refine Localization.isoOfHom C.rightModuleQuasiIso.Q C.rightModuleQuasiIso fwd fun c => ?_
  let A := C.cohomologyCategory
  let postV : (C.Hom c a).H →ₗ[k] (C.Hom c one).H := A.compL c a one v.val
  let postU : (C.Hom c one).H →ₗ[k] (C.Hom c a).H := A.compL c one a u.val
  have hmap : (C.Hom c one).bidegShiftHEquiv (-h) (-q) ∘ (fwd.app c).mapH = postV := by
    funext ξ
    obtain ⟨x, dx, rfl⟩ := GComplex.exists_cls ξ
    change (C.Hom c one).cls (C.compL c a one v₀ x) _ = A.compL c a one v.val ((C.Hom c a).cls x dx)
    rw [← hcv]
    exact ((C.comp c a one).cohomologyTensor_cls dv₀ dx).symm
  have hleft : Function.LeftInverse postU postV := fun ξ =>
    (A.compL_assoc c a one a ξ v.val u.val).symm.trans (uv ▸ A.id_compL c a ξ)
  have hright : Function.RightInverse postU postV := fun ξ =>
    (A.compL_assoc c one a one ξ u.val v.val).symm.trans (vu ▸ A.id_compL c one ξ)
  have hbij : Function.Bijective postV := ⟨hleft.injective, hright.surjective⟩
  change Function.Bijective (fwd.app c).mapH
  have hfac : (fwd.app c).mapH = ((C.Hom c one).bidegShiftHEquiv (-h) (-q)).symm ∘ postV := by
    funext ξ
    exact ((C.Hom c one).bidegShiftHEquiv (-h) (-q)).injective (by
      simpa [Function.comp_apply] using congrFun hmap ξ)
  rw [hfac]
  exact ((C.Hom c one).bidegShiftHEquiv (-h) (-q)).symm.bijective.comp hbij

end Field

end DGCat

namespace Annular

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)

/-- If the realization of a compact object `X` is isomorphic to the `(-h, -q)`
bigraded shift of the annular unit representable, morphisms from `D.L.obj X` to
the annular unit are canonically equivalent to `H^{h, q}(End(one))`
(X 4342–4353, 4923–4929). -/
def DefectRealization.bidegShiftHomEquiv (X : D.coordinates.Compact) (h q : ℤ)
    (e : D.L.obj X ≅ C.bidegShiftedRepresentable one (-h) (-q)) :
    (D.L.obj X ⟶ C.derivedRepresentable one) ≃ ↥((C.Hom one one).Hdeg h q) :=
  (e.homCongr (Iso.refl _)).trans
    ((C.derivedBidegShiftHomEquiv one (C.coyoneda one) (-h) (-q)).trans
      (Equiv.cast (by simp)))

/-- Any bigraded shift isomorphism `D.L.obj X ≅ one[-h]⟨-q⟩` on a compact
object induces an injection from `Hom(D.L.obj X, 1)` into `H^{h, q}(End(one))`. -/
def DefectRealization.embedBidegShift (X : D.coordinates.Compact) (h q : ℤ)
    (e : D.L.obj X ≅ C.bidegShiftedRepresentable one (-h) (-q)) :
    (D.L.obj X ⟶ C.derivedRepresentable one) ↪ ↥((C.Hom one one).Hdeg h q) :=
  (D.bidegShiftHomEquiv X h q e).toEmbedding

private theorem bidegShift_eqToIso_f {k : Type} [CommRing k] {C : DGCat k}
    {a b a' b' : ℤ} (ha : a = a') (hb : b = b') (M : C.RightModule) (c : C.Obj) (y : (M.obj c).V) :
    (((eqToIso (show (C.bidegShiftFunctor a b).obj M = (C.bidegShiftFunctor a' b').obj M by
        rw [ha, hb])).hom.app c).f y) = y := by
  subst ha
  subst hb
  rfl

/-- A bigraded shift isomorphism `D.L.obj X ≅ one[-h]⟨-q⟩` supplies mutually
inverse homogeneous shift morphisms on the realized object `a = (D.realization X).1`,
matching `splitCharacterEmbedding` (X 4342–4353). -/
theorem DefectRealization.splitArrows_of_bidegShift (X : D.coordinates.Compact) (h q : ℤ)
    (e : D.L.obj X ≅ C.bidegShiftedRepresentable one (-h) (-q)) :
    let a := (D.realization X).1
    ∃ (u : ↥((C.Hom one a).Hdeg h q)) (v : ↥((C.Hom a one).Hdeg (-h) (-q))),
      C.cohomologyCategory.compL _ _ _ u.val v.val = C.cohomologyCategory.id a ∧
      C.cohomologyCategory.compL _ _ _ v.val u.val = C.cohomologyCategory.id one := by
  let a := (D.realization X).1
  let Q := C.rightModuleQuasiIso.Q
  let iso : C.derivedRepresentable a ≅ C.bidegShiftedRepresentable one (-h) (-q) :=
    (D.realization X).2.symm ≪≫ e
  let E := C.derivedBidegShiftEquiv h q
  let eq1 : (C.bidegShiftFunctor (-h + h) (-q + q)).obj (C.coyoneda one) =
      (C.bidegShiftFunctor 0 0).obj (C.coyoneda one) := by
    rw [neg_add_cancel h, neg_add_cancel q]
  let shiftCancel : E.functor.obj (C.bidegShiftedRepresentable one (-h) (-q)) ≅
      C.derivedRepresentable one :=
    (C.derivedBidegShiftFac h q).app ((C.coyoneda one).bidegShift (-h) (-q)) ≪≫
      Q.mapIso ((C.bidegShiftCompIso (-h) (-q) h q).app (C.coyoneda one)) ≪≫
      Q.mapIso (eqToIso eq1) ≪≫
      Q.mapIso (C.bidegShiftZeroIso.app (C.coyoneda one))
  let shiftTarget : E.functor.obj (C.derivedRepresentable a) ≅
      Q.obj ((C.coyoneda a).bidegShift h q) :=
    (C.derivedBidegShiftFac h q).app (C.coyoneda a)
  obtain ⟨vCyc, hvCyc⟩ := DGCat.exists_fromCycle iso.hom
  obtain ⟨uCyc, huCyc⟩ := DGCat.exists_fromCycle
    (shiftCancel.inv ≫ E.functor.map iso.inv ≫ shiftTarget.hom)
  have dv₀ : (C.Hom a one).d vCyc.val = 0 :=
    ((C.Hom a one).bidegShift_cocycles (-h) (-q)).le vCyc.property.1
  have du₀ : (C.Hom one a).d uCyc.val = 0 :=
    ((C.Hom one a).bidegShift_cocycles h q).le uCyc.property.1
  have hv₀ : vCyc.val ∈ (C.Hom a one).deg (-h) (-q) := by
    simpa only [zero_add] using vCyc.property.2
  have hu₀ : uCyc.val ∈ (C.Hom one a).deg h q := by
    simpa only [zero_add] using uCyc.property.2
  let u : ↥((C.Hom one a).Hdeg h q) := ⟨(C.Hom one a).cls uCyc.val du₀,
    (C.Hom one a).cls_mem_Hdeg du₀ hu₀⟩
  let v : ↥((C.Hom a one).Hdeg (-h) (-q)) := ⟨(C.Hom a one).cls vCyc.val dv₀,
    (C.Hom a one).cls_mem_Hdeg dv₀ hv₀⟩
  have hcomp_a :
      Q.map (((C.coyoneda a).bidegShift h q).fromCycle one uCyc) ≫
        (shiftTarget.inv ≫ E.functor.map iso.hom ≫ shiftCancel.hom) =
      𝟙 (C.derivedRepresentable one) := by
    rw [huCyc]
    simp [DGCat.derivedRepresentable, Q]
  have hmap_hom :
      shiftTarget.inv ≫ E.functor.map iso.hom ≫ shiftCancel.hom =
      Q.map ((C.bidegShiftFunctor h q).map
          (((C.coyoneda one).bidegShift (-h) (-q)).fromCycle a vCyc) ≫
        (C.bidegShiftCompIso (-h) (-q) h q).hom.app (C.coyoneda one) ≫
        (eqToIso eq1).hom ≫
        C.bidegShiftZeroIso.hom.app (C.coyoneda one)) := by
    rw [← hvCyc]
    simp only [shiftTarget, shiftCancel, Iso.trans_hom, Q.map_comp]
    have hnat := (C.derivedBidegShiftFac h q).hom.naturality
      (((C.coyoneda one).bidegShift (-h) (-q)).fromCycle a vCyc)
    dsimp only [Functor.comp_map] at hnat
    have hstep : ((C.derivedBidegShiftFac h q).app (C.coyoneda a)).inv ≫
        E.functor.map (Q.map (((C.coyoneda one).bidegShift (-h) (-q)).fromCycle a vCyc)) ≫
        ((C.derivedBidegShiftFac h q).app ((C.coyoneda one).bidegShift (-h) (-q))).hom =
        Q.map ((C.bidegShiftFunctor h q).map
          (((C.coyoneda one).bidegShift (-h) (-q)).fromCycle a vCyc)) := by
      rw [Iso.inv_comp_eq]
      exact hnat
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
      Category.assoc ((C.derivedBidegShiftFac h q).app (C.coyoneda a)).inv, hstep]
    simp only [Category.assoc]
    rfl
  rw [hmap_hom, ← Q.map_comp, DGCat.fromCycle_natural] at hcomp_a
  have hvu_cls :
      (C.Hom one one).cls (C.compL one a one vCyc.val uCyc.val)
        (by
          have hd := C.d_compL one a one vCyc.val uCyc.val
          rw [dv₀, du₀, map_zero, LinearMap.zero_apply, map_zero, add_zero] at hd
          exact hd) =
      (C.Hom one one).cls (C.id one) (C.id_closed one) := by
    let idCyc : DGCat.ModuleCycle (C.coyoneda one) one :=
      ⟨C.id one, C.id_closed one, C.id_deg one⟩
    have hid : Q.map ((C.coyoneda one).fromCycle one idCyc) = 𝟙 (C.derivedRepresentable one) :=
      (congrArg Q.map (DGCat.rightModuleHom_ext fun b y => C.id_compL b one y)).trans (Q.map_id _)
    have hfrom := (DGCat.fromCycle_eq_iff _ idCyc).mp (hcomp_a.trans hid.symm)
    have hval :
        (DGCat.imageCycle ((C.bidegShiftFunctor h q).map
            (((C.coyoneda one).bidegShift (-h) (-q)).fromCycle a vCyc) ≫
          (C.bidegShiftCompIso (-h) (-q) h q).hom.app (C.coyoneda one) ≫
          (eqToIso eq1).hom ≫
          C.bidegShiftZeroIso.hom.app (C.coyoneda one)) uCyc).val =
        C.compL one a one vCyc.val uCyc.val := by
      change (C.bidegShiftZeroIso.hom.app (C.coyoneda one) |>.app one).f
        (((eqToIso eq1).hom.app one).f
          (((C.bidegShiftCompIso (-h) (-q) h q).hom.app (C.coyoneda one) |>.app one).f
            (C.compL one a one vCyc.val uCyc.val))) = _
      exact bidegShift_eqToIso_f (neg_add_cancel h) (neg_add_cancel q) (C.coyoneda one) one _
    exact ((C.Hom one one).cls_congr _ _ hval.symm).trans hfrom
  have hvu : C.cohomologyCategory.compL _ _ _ v.val u.val = C.cohomologyCategory.id one :=
    ((C.comp one a one).mapH₂_cls dv₀ du₀).trans hvu_cls
  have hcomp_one :
      Q.map (((C.coyoneda one).bidegShift (-h) (-q)).fromCycle a vCyc) ≫ iso.inv =
      𝟙 (C.derivedRepresentable a) := by
    rw [hvCyc, iso.hom_inv_id]
  have hinv_eq :
      E.functor.map iso.inv =
        shiftCancel.hom ≫ Q.map (((C.coyoneda a).bidegShift h q).fromCycle one uCyc) ≫
          shiftTarget.inv := by
    rw [huCyc]
    simp [Category.assoc]
  let gMap : (C.coyoneda a).bidegShift h q ⟶ (C.coyoneda a).bidegShift h q :=
    (C.bidegShiftFunctor h q).map
        (((C.coyoneda one).bidegShift (-h) (-q)).fromCycle a vCyc) ≫
      (C.bidegShiftCompIso (-h) (-q) h q).hom.app (C.coyoneda one) ≫
      (eqToIso eq1).hom ≫
      C.bidegShiftZeroIso.hom.app (C.coyoneda one) ≫
      ((C.coyoneda a).bidegShift h q).fromCycle one uCyc
  have hcomp_one' : Q.map gMap = 𝟙 (Q.obj ((C.coyoneda a).bidegShift h q)) := by
    have h1 : E.functor.map (Q.map (((C.coyoneda one).bidegShift (-h) (-q)).fromCycle a vCyc)) ≫
        E.functor.map iso.inv = 𝟙 (E.functor.obj (C.derivedRepresentable a)) :=
      (E.functor.map_comp _ _).symm.trans ((congrArg E.functor.map hcomp_one).trans
        (E.functor.map_id _))
    rw [hinv_eq] at h1
    have h2 : shiftTarget.inv ≫ E.functor.map
        (Q.map (((C.coyoneda one).bidegShift (-h) (-q)).fromCycle a vCyc)) ≫
        shiftCancel.hom ≫ Q.map (((C.coyoneda a).bidegShift h q).fromCycle one uCyc) =
      𝟙 (Q.obj ((C.coyoneda a).bidegShift h q)) := by
      have h3 := congrArg (fun f => shiftTarget.inv ≫ f ≫ shiftTarget.hom) h1
      simpa [Category.assoc] using h3
    rw [hvCyc] at h2
    have h4 : (shiftTarget.inv ≫ E.functor.map iso.hom ≫ shiftCancel.hom) ≫
        Q.map (((C.coyoneda a).bidegShift h q).fromCycle one uCyc) =
      𝟙 (Q.obj ((C.coyoneda a).bidegShift h q)) := by
      simpa [Category.assoc] using h2
    rw [hmap_hom, ← Q.map_comp] at h4
    simpa [gMap, Category.assoc] using h4
  let eq2 : (C.bidegShiftFunctor (h + -h) (q + -q)).obj (C.coyoneda a) =
      (C.bidegShiftFunctor 0 0).obj (C.coyoneda a) := by
    rw [add_neg_cancel h, add_neg_cancel q]
  let shiftBack : (C.bidegShiftFunctor (-h) (-q)).obj ((C.coyoneda a).bidegShift h q) ≅
      C.coyoneda a :=
    (C.bidegShiftCompIso h q (-h) (-q)).app (C.coyoneda a) ≪≫
      eqToIso eq2 ≪≫
      C.bidegShiftZeroIso.app (C.coyoneda a)
  have hgMap_eq :
      Q.map (shiftBack.inv ≫ (C.bidegShiftFunctor (-h) (-q)).map gMap ≫ shiftBack.hom) =
      𝟙 (C.derivedRepresentable a) := by
    have hfac := (C.derivedBidegShiftFac (-h) (-q)).hom.naturality gMap
    dsimp only [Functor.comp_map] at hfac
    have hQ : (C.derivedBidegShift (-h) (-q)).map (Q.map gMap) = 𝟙 _ := by
      rw [hcomp_one', CategoryTheory.Functor.map_id]
    have hfac' : (C.derivedBidegShiftFac (-h) (-q)).hom.app ((C.coyoneda a).bidegShift h q) =
        (C.derivedBidegShiftFac (-h) (-q)).hom.app ((C.coyoneda a).bidegShift h q) ≫
          Q.map ((C.bidegShiftFunctor (-h) (-q)).map gMap) := by
      simpa [Q, hQ, Category.id_comp] using hfac
    have hQg : Q.map ((C.bidegShiftFunctor (-h) (-q)).map gMap) = 𝟙 _ :=
      (cancel_epi ((C.derivedBidegShiftFac (-h) (-q)).hom.app _)).mp
        (hfac'.symm.trans (Category.comp_id _).symm)
    rw [Q.map_comp, Q.map_comp, hQg, Category.id_comp, ← Q.map_comp, shiftBack.inv_hom_id,
      Q.map_id]
    rfl
  have hcomp_cyc :
      shiftBack.inv ≫ (C.bidegShiftFunctor (-h) (-q)).map gMap ≫ shiftBack.hom =
      (C.coyoneda a).fromCycle a ⟨C.compL a one a uCyc.val vCyc.val,
        by
          have hd := C.d_compL a one a uCyc.val vCyc.val
          rw [du₀, dv₀, map_zero, LinearMap.zero_apply, map_zero, add_zero] at hd
          exact hd,
        C.compL_mem a one a hu₀ hv₀ (by omega) (by omega)⟩ := by
    apply DGCat.rightModuleHom_ext
    intro b y
    have heq2inv : (((eqToIso eq2).inv.app b).f y) = y :=
      bidegShift_eqToIso_f (add_neg_cancel h).symm (add_neg_cancel q).symm (C.coyoneda a) b y
    have heq1hom (z : (C.Hom b one).V) : (((eqToIso eq1).hom.app b).f z) = z :=
      bidegShift_eqToIso_f (neg_add_cancel h) (neg_add_cancel q) (C.coyoneda one) b z
    have heq2hom (z : (C.Hom b a).V) : (((eqToIso eq2).hom.app b).f z) = z :=
      bidegShift_eqToIso_f (add_neg_cancel h) (add_neg_cancel q) (C.coyoneda a) b z
    change (((eqToIso eq2).hom.app b).f
      (C.compL b one a uCyc.val
        (((eqToIso eq1).hom.app b).f
          (C.compL b a one vCyc.val (((eqToIso eq2).inv.app b).f y))))) =
      C.compL b a a (C.compL a one a uCyc.val vCyc.val) y
    rw [heq2inv, heq1hom, heq2hom]
    exact (C.compL_assoc b a one a y vCyc.val uCyc.val).symm
  rw [hcomp_cyc] at hgMap_eq
  let idCycA : DGCat.ModuleCycle (C.coyoneda a) a := ⟨C.id a, C.id_closed a, C.id_deg a⟩
  have hidA : Q.map ((C.coyoneda a).fromCycle a idCycA) = 𝟙 (C.derivedRepresentable a) :=
    (congrArg Q.map (DGCat.rightModuleHom_ext fun b y => C.id_compL b a y)).trans (Q.map_id _)
  have huv_cls := (DGCat.fromCycle_eq_iff _ idCycA).mp (hgMap_eq.trans hidA.symm)
  have huv : C.cohomologyCategory.compL _ _ _ u.val v.val = C.cohomologyCategory.id a :=
    ((C.comp a one a).mapH₂_cls du₀ dv₀).trans huv_cls
  exact ⟨u, v, huv, hvu⟩

end Annular

end ExoticS4
