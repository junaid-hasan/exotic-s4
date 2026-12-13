import ExoticS4.Paper.Sewing.WidthMiddleLocalization

/-!
# Marked cap comparisons and the C8 support constructor

The exterior comparison retains cap coefficients, crossing words and cuff actions.
The constructor uses canonical inverse comparisons for the auxiliary cap maps and
requires geometric locality on every polygon-cap coefficient (X l.3390–3420,
3447–3472, 3751–3774). No geometric existence is asserted.
-/

noncomputable section

namespace ExoticS4.Sewing

open CategoryTheory TensorProduct DGCat GComplex Strict Handles MarkedInitialSewing Spikes.R19

section CrossingWordAndCuffFractions

variable {k : Type} [Field k]

/-- Changing the left coefficient via `barMap` leaves the right cap vector and the retained
exterior bar letter fixed while applying `φ.app a` to the left coefficient (X l.3464–3472). -/
theorem barMap_crossingWord {C : DGCat k} (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V) (x : (L.obj a).V) :
    (barMap M φ).f (crossingWord M L m f x) =
      crossingWord M L' m f ((φ.app a).f x) :=
  (barMapV_incl false M (fun c => (φ.app c).f) 1 _).trans
    (congrArg (barLayerIncl M L' 1)
      ((mapLayerW_gen false M (mapT false (fun c => (φ.app c).f) 1) b _ _).trans
        (congrArg₂ (fun u v => layerGen M (barStep C L'.obj) b u v)
          rfl
          (mapStep_gen false (fun c => (φ.app c).f) b a f x))))

/-- The paired middle localization map `middleLocalizationMap j M P L` preserves the signed
length-one crossing word, leaving the exterior letter `f` and right coefficient `m` fixed
(X l.3464–3472). -/
theorem middleLocalizationMap_crossingWord {A Aa D : DGCat k} (j : DGFunctor A Aa)
    (M : D.RightModule) (P : Bimodule A D) (L : A.LeftModule)
    {a b : D.Obj} (m : (M.obj b).V) (f : (D.Hom a b).V)
    (x : ((P.tensorLeft ((Bimodule.diagonal A).tensorLeft L)).obj a).V) :
    (middleLocalizationMap j M P L).f
        (crossingWord M (P.tensorLeft ((Bimodule.diagonal A).tensorLeft L)) m f x) =
      crossingWord M (P.tensorLeft (((Bimodule.ofFunctor j).restrictTarget j).tensorLeft L)) m f
        (((P.mapTensorLeft (j.relativeDiagonalMap.tensorLeft L)).app a).f x) :=
  barMap_crossingWord M (P.mapTensorLeft (j.relativeDiagonalMap.tensorLeft L)) m f x

/-- `DGFunctor.pairedRightMap` leaves the signed exterior letter and induced left test coefficient
fixed while transporting the induced right handle coefficient along `δ` (X l.3447–3472). -/
theorem pairedRightMap_crossingWord {C D : DGCat k} (i : DGFunctor C D)
    {M M' : C.RightModule} (δ : M.Hom M') (T : C.LeftModule)
    {a b : D.Obj} (m : ((i.induceRight M).obj b).V) (f : (D.Hom a b).V)
    (x : ((i.induceLeft T).obj a).V) :
    (i.pairedRightMap δ T).f (crossingWord (i.induceRight M) (i.induceLeft T) m f x) =
      crossingWord (i.induceRight M') (i.induceLeft T)
        ((barMapRight δ (((Bimodule.diagonal D).restrictTarget i).left b)).f m) f x :=
  barMapRight_crossingWord (((Bimodule.diagonal D).restrictTarget i).tensorRightMap δ)
    (i.induceLeft T) m f x

/-- Pushing forward a length-zero pairing along `F.pushBarTensor φ ψ` sends `barPair` to `barPair`
on the transported cap vectors. -/
theorem pushBarTensor_barPair {C D : DGCat k} (F : DGFunctor C D)
    {M : C.RightModule} {M' : D.RightModule} (φ : M.Hom (F.restrictRight M'))
    {L : C.LeftModule} {L' : D.LeftModule} (ψ : L.Hom (F.restrictLeft L'))
    (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V) :
    (F.pushBarTensor φ ψ).f ((barPair M L c).f (m ⊗ₜ[k] x)) =
      (barPair M' L' (F.obj c)).f (((φ.app c).f m) ⊗ₜ[k] ((ψ.app c).f x)) :=
  (F.pushBarTensor_incl φ ψ 0 _).trans
    (congrArg (barLayerIncl M' L' 0) (F.pushBarLayer_gen φ ψ 0 c m x))

/-- `barMapRight` sends a length-zero pairing `barPair` to `barPair` on the mapped right vector. -/
theorem barMapRight_barPair {C : DGCat k} {M M' : C.RightModule} (φ : M.Hom M')
    (L : C.LeftModule) (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V) :
    (barMapRight φ L).f ((barPair M L c).f (m ⊗ₜ[k] x)) =
      (barPair M' L c).f (((φ.app c).f m) ⊗ₜ[k] x) :=
  (barMapRV_incl φ L 0 _).trans
    (congrArg (barLayerIncl M' L 0) (mapRLayerW_gen φ L.obj c m x))

/-- Cohomology-level transport of `barPair` under `F.pushBarTensor φ ψ`. -/
theorem pushBarTensor_barPair_mapH {C D : DGCat k} (F : DGFunctor C D)
    {M : C.RightModule} {M' : D.RightModule} (φ : M.Hom (F.restrictRight M'))
    {L : C.LeftModule} {L' : D.LeftModule} (ψ : L.Hom (F.restrictLeft L'))
    (c : C.Obj) (m : (M.obj c).H) (x : (L.obj c).H) :
    (F.pushBarTensor φ ψ).mapH ((barPair M L c).mapH₂ m x) =
      (barPair M' L' (F.obj c)).mapH₂ ((φ.app c).mapH m) ((ψ.app c).mapH x) := by
  obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls m
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls x
  rw [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact (GComplex.cls_congr _ _ _ (pushBarTensor_barPair F φ ψ c m x)).trans
    ((barPair M' L' (F.obj c)).mapH₂_cls ((φ.app c).map_closed hm) ((ψ.app c).map_closed hx)).symm

/-- Cohomology-level transport of `barPair` under `barMapRight φ L`. -/
theorem barMapRight_barPair_mapH {C : DGCat k} {M M' : C.RightModule} (φ : M.Hom M')
    (L : C.LeftModule) (c : C.Obj) (m : (M.obj c).H) (x : (L.obj c).H) :
    (barMapRight φ L).mapH ((barPair M L c).mapH₂ m x) =
      (barPair M' L c).mapH₂ ((φ.app c).mapH m) x := by
  obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls m
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls x
  rw [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact (GComplex.cls_congr _ _ _ (barMapRight_barPair φ L c m x)).trans
    ((barPair M' L c).mapH₂_cls ((φ.app c).map_closed hm) hx).symm

private theorem restrictRight_natural_mapH {C D : DGCat k} (F : DGFunctor C D)
    {M : C.RightModule} {M' : D.RightModule} (φ : M.Hom (F.restrictRight M'))
    {a b : C.Obj} (m : (M.obj b).H) (f : (C.Hom a b).H) :
    (φ.app a).mapH ((M.act a b).mapH₂ m f) =
      (M'.act (F.obj a) (F.obj b)).mapH₂ ((φ.app b).mapH m) ((F.map a b).mapH f) := by
  obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls m
  obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls f
  rw [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact (GComplex.cls_congr _ _ _ (φ.natural a b f m)).trans
    ((M'.act (F.obj a) (F.obj b)).mapH₂_cls
      ((φ.app b).map_closed hm) ((F.map a b).map_closed hf)).symm

private theorem restrictLeft_natural_mapH {C D : DGCat k} (F : DGFunctor C D)
    {L : C.LeftModule} {L' : D.LeftModule} (ψ : L.Hom (F.restrictLeft L'))
    {a b : C.Obj} (f : (C.Hom a b).H) (x : (L.obj a).H) :
    (ψ.app b).mapH ((L.act a b).mapH₂ f x) =
      (L'.act (F.obj a) (F.obj b)).mapH₂ ((F.map a b).mapH f) ((ψ.app a).mapH x) := by
  obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls f
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls x
  rw [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact (GComplex.cls_congr _ _ _ (ψ.natural a b f x)).trans
    ((L'.act (F.obj a) (F.obj b)).mapH₂_cls
      ((F.map a b).map_closed hf) ((ψ.app a).map_closed hx)).symm

/-- On cohomology, `F.pushBarTensor φ ψ` transports the `barPair_balance` identity for a retained
exterior arrow `f` to the target bar complex. -/
theorem pushBarTensor_barPair_balance {C D : DGCat k} (F : DGFunctor C D)
    {M : C.RightModule} {M' : D.RightModule} (φ : M.Hom (F.restrictRight M'))
    {L : C.LeftModule} {L' : D.LeftModule} (ψ : L.Hom (F.restrictLeft L'))
    {a b : C.Obj} (m : (M.obj b).H) (f : (C.Hom a b).H) (x : (L.obj a).H) :
    (F.pushBarTensor φ ψ).mapH ((barPair M L b).mapH₂ m ((L.act a b).mapH₂ f x)) =
      (barPair M' L' (F.obj a)).mapH₂
        ((M'.act (F.obj a) (F.obj b)).mapH₂ ((φ.app b).mapH m) ((F.map a b).mapH f))
        ((ψ.app a).mapH x) := by
  rw [barPair_balance M L m f x, pushBarTensor_barPair_mapH, restrictRight_natural_mapH]

/-- Cohomology-level naturality of finite first-jet denominator words (`placedLeftJetWord_natural`,
X l.6042–6063, 7624–7632; F l.3175–3179). -/
theorem placedLeftJetWord_natural_mapH {C D E : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F : DGFunctor C D) (G : DGFunctor D E)
    {L : D.LeftModule} {L' : E.LeftModule} (φ : L.Hom (G.restrictLeft L'))
    (b : C.Obj) (r : ℕ) (word : List ι)
    (ξ : (jetStage (L.obj (F.obj b)) r).H) :
    (jetStageMap (φ.app (F.obj b)) (r + word.length)).mapH
        ((placedLeftJetWord jets F L b r word).mapH ξ) =
      (placedLeftJetWord jets (F.comp G) L' b r word).mapH
        ((jetStageMap (φ.app (F.obj b)) r).mapH ξ) := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact (GComplex.cls_congr _ _ _ (placedLeftJetWord_natural jets F G φ b r word x)).trans
    ((placedLeftJetWord jets (F.comp G) L' b r word).mapH_cls _
      ((jetStageMap (φ.app (F.obj b)) r).map_closed hx)).symm

/-- Evaluating `placedLeftJetWord` along `F.comp (DGFunctor.id D)` coincides on chains with
evaluating along `F`. -/
theorem placedLeftJetWord_comp_id {C D : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F : DGFunctor C D) (L : D.LeftModule)
    (b : C.Obj) (r : ℕ) (word : List ι) (x : (jetStage (L.obj (F.obj b)) r).V) :
    (placedLeftJetWord jets (F.comp (DGFunctor.id D)) L b r word).f x =
      (placedLeftJetWord jets F L b r word).f x := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    exact congrArg ((jets i).placedLeftNext F L b (r + word.length)).f ih

/-- Same-category left-module maps `φ : L.Hom L'` commute on chains with every finite first-jet
denominator word `placedLeftJetWord`. -/
theorem placedLeftJetWord_natural_sameCat {C D : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F : DGFunctor C D) {L L' : D.LeftModule}
    (φ : L.Hom L') (b : C.Obj) (r : ℕ) (word : List ι)
    (x : (jetStage (L.obj (F.obj b)) r).V) :
    (jetStageMap (φ.app (F.obj b)) (r + word.length)).f
        ((placedLeftJetWord jets F L b r word).f x) =
      (placedLeftJetWord jets F L' b r word).f
        ((jetStageMap (φ.app (F.obj b)) r).f x) := by
  let φId : L.Hom ((DGFunctor.id D).restrictLeft L') :=
    { app := φ.app
      natural := fun a c g y => φ.natural a c g y }
  exact (placedLeftJetWord_natural jets F (DGFunctor.id D) φId b r word x).trans
    (placedLeftJetWord_comp_id jets F L' b r word _)

/-- Same-category left-module maps commute on cohomology with every finite first-jet denominator
word, and if `φ.app (F.obj b)` is a quasi-isomorphism then inverting `jetStageMap` also commutes
with every finite denominator word. -/
theorem placedLeftJetWord_natural_sameCat_mapH {C D : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F : DGFunctor C D) {L L' : D.LeftModule}
    (φ : L.Hom L') (b : C.Obj) (r : ℕ) (word : List ι)
    (ξ : (jetStage (L.obj (F.obj b)) r).H) :
    (jetStageMap (φ.app (F.obj b)) (r + word.length)).mapH
        ((placedLeftJetWord jets F L b r word).mapH ξ) =
      (placedLeftJetWord jets F L' b r word).mapH
        ((jetStageMap (φ.app (F.obj b)) r).mapH ξ) := by
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
  exact GComplex.Hom.mapH_congr
    (fun x => placedLeftJetWord_natural_sameCat jets F φ b r word x) ξ

/-- `jetStageMap f r` is a quasi-isomorphism whenever `f` is a quasi-isomorphism (the stage shift
leaves the underlying vector space and differential unchanged). -/
theorem jetStageMap_quasiIso {V W : GComplex k} {f : GComplex.Hom V W}
    (hf : f.QuasiIso) (r : ℕ) : (jetStageMap f r).QuasiIso :=
  hf

/-- **Middle-diagonal localization span model (`ExteriorSpanModel`)**:
records the chain-level functorial bar model of the Paper X span
`Wvert → WvertA ← Wmid → Wclv` (X l.3447–3472, 3751–3774, 6042–6063):
- `extendD : Wvert → WvertA` is a functorial bar pushforward `Fext.pushBarTensor φext ψext`;
- `locMid : Wmid → WvertA` is a right-coefficient bar map `barMapRight φmid LvertA` (in particular
  `DGFunctor.pairedRightMap i δ T`), keeping the exterior category and left test module fixed;
- `vertFromMid : Wmid → Wclv` is a functorial bar pushforward `Fclv.pushBarTensor φclv ψclv`. -/
structure ExteriorSpanModel where
  /-- Exterior dg category before extension to `D`. -/
  catVert : DGCat k
  /-- Extended exterior dg category `D` shared by `WvertA` and `Wmid`. -/
  catVertA : DGCat k
  /-- Vacuum algebra dg category `R` of `Wclv`. -/
  catClv : DGCat k
  /-- Right cap module for `Wvert`. -/
  rightVert : catVert.RightModule
  /-- Left cap module for `Wvert`. -/
  leftVert : catVert.LeftModule
  /-- Right cap module for `WvertA` (after localized middle diagonal). -/
  rightVertA : catVertA.RightModule
  /-- Left test module shared by `WvertA` and `Wmid`. -/
  leftVertA : catVertA.LeftModule
  /-- Right cap module for `Wmid` (with full middle diagonal). -/
  rightMid : catVertA.RightModule
  /-- Cleaved right module `N` over `R`. -/
  rightClv : catClv.RightModule
  /-- Cleaved left module `K` over `R`. -/
  leftClv : catClv.LeftModule
  /-- Forward change-of-index functor `Wvert → WvertA`. -/
  funExt : DGFunctor catVert catVertA
  /-- Right-coefficient comparison for `extendD`. -/
  mapExtR : rightVert.Hom (funExt.restrictRight rightVertA)
  /-- Left-coefficient comparison for `extendD`. -/
  mapExtL : leftVert.Hom (funExt.restrictLeft leftVertA)
  /-- Middle-diagonal right-module comparison `Wmid → WvertA`. -/
  mapMidR : rightMid.Hom rightVertA
  /-- Forward change-of-index functor `Wmid → Wclv`. -/
  funClv : DGFunctor catVertA catClv
  /-- Right-coefficient comparison for `vertFromMid`. -/
  mapClvR : rightMid.Hom (funClv.restrictRight rightClv)
  /-- Left-coefficient comparison for `vertFromMid`. -/
  mapClvL : leftVertA.Hom (funClv.restrictLeft leftClv)

namespace ExteriorSpanModel

variable (E : ExteriorSpanModel (k := k))

/-- The vertical compression bar complex `Wvert`. -/
abbrev Wvert : GComplex k := barTensor E.rightVert E.leftVert

/-- The extended localized-middle bar complex `WvertA`. -/
abbrev WvertA : GComplex k := barTensor E.rightVertA E.leftVertA

/-- The full-middle bar complex `Wmid`. -/
abbrev Wmid : GComplex k := barTensor E.rightMid E.leftVertA

/-- The cleaved bar complex `Wclv`. -/
abbrev Wclv : GComplex k := barTensor E.rightClv E.leftClv

/-- The forward change-of-index map `extendD : Wvert → WvertA`. -/
def extendD : GComplex.Hom E.Wvert E.WvertA :=
  E.funExt.pushBarTensor E.mapExtR E.mapExtL

/-- The middle-diagonal localization map `locMid : Wmid → WvertA`. -/
def locMid : GComplex.Hom E.Wmid E.WvertA :=
  barMapRight E.mapMidR E.leftVertA

/-- The handle-interchange and index-change map `vertFromMid : Wmid → Wclv`. -/
def vertFromMid : GComplex.Hom E.Wmid E.Wclv :=
  E.funClv.pushBarTensor E.mapClvR E.mapClvL

/-- **Crossing-word transport along `extendD : Wvert → WvertA`** (X l.3451–3455). -/
theorem extendD_crossingWord {a b : E.catVert.Obj}
    (m : (E.rightVert.obj b).V) (f : (E.catVert.Hom a b).V) (x : (E.leftVert.obj a).V) :
    E.extendD.f (crossingWord E.rightVert E.leftVert m f x) =
      crossingWord E.rightVertA E.leftVertA
        ((E.mapExtR.app b).f m) ((E.funExt.map a b).f f) ((E.mapExtL.app a).f x) :=
  E.funExt.pushBarTensor_crossingWord E.mapExtR E.mapExtL m f x

/-- **Crossing-word transport along `locMid : Wmid → WvertA`** (X l.3464–3472):
the retained exterior letter `f` and left test coefficient `x` are strictly preserved. -/
theorem locMid_crossingWord {a b : E.catVertA.Obj}
    (m : (E.rightMid.obj b).V) (f : (E.catVertA.Hom a b).V) (x : (E.leftVertA.obj a).V) :
    E.locMid.f (crossingWord E.rightMid E.leftVertA m f x) =
      crossingWord E.rightVertA E.leftVertA ((E.mapMidR.app b).f m) f x :=
  barMapRight_crossingWord E.mapMidR E.leftVertA m f x

/-- **Crossing-word transport along `vertFromMid : Wmid → Wclv`** (X l.3764–3774). -/
theorem vertFromMid_crossingWord {a b : E.catVertA.Obj}
    (m : (E.rightMid.obj b).V) (f : (E.catVertA.Hom a b).V) (x : (E.leftVertA.obj a).V) :
    E.vertFromMid.f (crossingWord E.rightMid E.leftVertA m f x) =
      crossingWord E.rightClv E.leftClv
        ((E.mapClvR.app b).f m) ((E.funClv.map a b).f f) ((E.mapClvL.app a).f x) :=
  E.funClv.pushBarTensor_crossingWord E.mapClvR E.mapClvL m f x

/-- Crossing-word agreement across the middle span `Wvert → WvertA ← Wmid → Wclv`:
when a full-middle right coefficient `mMid` maps via `mapMidR` to the extended right coefficient
`(mapExtR.app b).f mVert`, the length-one crossing words on `Wvert` and `Wmid` map to the exact
same crossing word in `WvertA`, and `vertFromMid` transports it to the composite exterior arrow
`((funExt.comp funClv).map a b).f f` in `Wclv`. -/
theorem span_crossingWord_transport {a b : E.catVert.Obj}
    (mVert : (E.rightVert.obj b).V) (mMid : (E.rightMid.obj (E.funExt.obj b)).V)
    (f : (E.catVert.Hom a b).V) (x : (E.leftVert.obj a).V)
    (hmatch : (E.mapMidR.app (E.funExt.obj b)).f mMid = (E.mapExtR.app b).f mVert) :
    E.extendD.f (crossingWord E.rightVert E.leftVert mVert f x) =
      E.locMid.f (crossingWord E.rightMid E.leftVertA mMid
        ((E.funExt.map a b).f f) ((E.mapExtL.app a).f x)) ∧
    E.vertFromMid.f (crossingWord E.rightMid E.leftVertA mMid
        ((E.funExt.map a b).f f) ((E.mapExtL.app a).f x)) =
      crossingWord E.rightClv E.leftClv
        ((E.mapClvR.app (E.funExt.obj b)).f mMid)
        (((E.funExt.comp E.funClv).map a b).f f)
        ((E.mapClvL.app (E.funExt.obj a)).f ((E.mapExtL.app a).f x)) := by
  refine ⟨?_, ?_⟩
  · exact (E.extendD_crossingWord mVert f x).trans
      ((congrArg (fun u => crossingWord E.rightVertA E.leftVertA u
        ((E.funExt.map a b).f f) ((E.mapExtL.app a).f x)) hmatch.symm).trans
        (E.locMid_crossingWord mMid ((E.funExt.map a b).f f) ((E.mapExtL.app a).f x)).symm)
  · exact E.vertFromMid_crossingWord mMid ((E.funExt.map a b).f f) ((E.mapExtL.app a).f x)

/-- **Cohomology transport of retained-arrow pairings across the inverted middle span**
(X l.3464–3472, 3751–3774): assuming `hLoc : E.locMid.QuasiIso`, inverting `E.locMid` transports
both `barPair_balance` evaluations of a closed exterior arrow `f` from `Wvert.H` through `WvertA.H`
and `Wmid.H` into `Wclv.H`. -/
theorem span_barPair_transport_mapH (hLoc : E.locMid.QuasiIso) {a b : E.catVert.Obj}
    (mVert : (E.rightVert.obj b).H) (mMid : (E.rightMid.obj (E.funExt.obj b)).H)
    (f : (E.catVert.Hom a b).H) (x : (E.leftVert.obj a).H)
    (hmatch : (E.mapMidR.app (E.funExt.obj b)).mapH mMid = (E.mapExtR.app b).mapH mVert) :
    E.vertFromMid.mapH
        ((LinearEquiv.ofBijective E.locMid.mapH hLoc).symm
          (E.extendD.mapH
            ((barPair E.rightVert E.leftVert b).mapH₂ mVert ((E.leftVert.act a b).mapH₂ f x)))) =
      (barPair E.rightClv E.leftClv (E.funClv.obj (E.funExt.obj a))).mapH₂
        ((E.rightClv.act (E.funClv.obj (E.funExt.obj a)) (E.funClv.obj (E.funExt.obj b))).mapH₂
          ((E.mapClvR.app (E.funExt.obj b)).mapH mMid)
          (((E.funExt.comp E.funClv).map a b).mapH f))
        ((E.mapClvL.app (E.funExt.obj a)).mapH ((E.mapExtL.app a).mapH x)) := by
  have hstep :
      E.locMid.mapH
        ((barPair E.rightMid E.leftVertA (E.funExt.obj b)).mapH₂ mMid
          ((E.leftVertA.act (E.funExt.obj a) (E.funExt.obj b)).mapH₂
            ((E.funExt.map a b).mapH f) ((E.mapExtL.app a).mapH x))) =
      E.extendD.mapH
        ((barPair E.rightVert E.leftVert b).mapH₂ mVert ((E.leftVert.act a b).mapH₂ f x)) := by
    rw [locMid, barMapRight_barPair_mapH, hmatch, extendD, pushBarTensor_barPair_mapH,
      restrictLeft_natural_mapH]
  have hinv :
      (LinearEquiv.ofBijective E.locMid.mapH hLoc).symm
        (E.extendD.mapH
          ((barPair E.rightVert E.leftVert b).mapH₂ mVert ((E.leftVert.act a b).mapH₂ f x))) =
      (barPair E.rightMid E.leftVertA (E.funExt.obj b)).mapH₂ mMid
        ((E.leftVertA.act (E.funExt.obj a) (E.funExt.obj b)).mapH₂
          ((E.funExt.map a b).mapH f) ((E.mapExtL.app a).mapH x)) := by
    rw [LinearEquiv.symm_apply_eq]
    exact hstep.symm
  rw [hinv, vertFromMid]
  have hcomp : ((E.funExt.comp E.funClv).map a b).mapH f =
      (E.funClv.map (E.funExt.obj a) (E.funExt.obj b)).mapH ((E.funExt.map a b).mapH f) := by
    change ((E.funClv.map (E.funExt.obj a) (E.funExt.obj b)).comp (E.funExt.map a b)).mapH f = _
    rw [GComplex.Hom.mapH_comp]
  rw [hcomp]
  exact pushBarTensor_barPair_balance E.funClv E.mapClvR E.mapClvL
    mMid ((E.funExt.map a b).mapH f) ((E.mapExtL.app a).mapH x)

/-- **Finite first-jet denominator word naturality across `Wvert → WvertA ← Wmid → Wclv`**
(X l.6042–6063, 7624–7632; F l.3155–3179): for any retained cuff placement
`F₀ : DGFunctor C E.catVert` and finite family of first jets `jets : ι → FirstJet C`, every
finite denominator word `word : List ι` commutes strictly on chains and cohomology with both
`mapExtL : leftVert → leftVertA` and `mapClvL : leftVertA → leftClv`, and hence with their
composite across the full middle-diagonal span. -/
theorem span_placedLeftJetWord_natural {C : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F₀ : DGFunctor C E.catVert)
    (b : C.Obj) (r : ℕ) (word : List ι)
    (x : (jetStage (E.leftVert.obj (F₀.obj b)) r).V) :
    (jetStageMap (E.mapExtL.app (F₀.obj b)) (r + word.length)).f
        ((placedLeftJetWord jets F₀ E.leftVert b r word).f x) =
      (placedLeftJetWord jets (F₀.comp E.funExt) E.leftVertA b r word).f
        ((jetStageMap (E.mapExtL.app (F₀.obj b)) r).f x) ∧
    (jetStageMap (E.mapClvL.app ((F₀.comp E.funExt).obj b)) (r + word.length)).f
        ((jetStageMap (E.mapExtL.app (F₀.obj b)) (r + word.length)).f
          ((placedLeftJetWord jets F₀ E.leftVert b r word).f x)) =
      (placedLeftJetWord jets ((F₀.comp E.funExt).comp E.funClv) E.leftClv b r word).f
        ((jetStageMap (E.mapClvL.app ((F₀.comp E.funExt).obj b)) r).f
          ((jetStageMap (E.mapExtL.app (F₀.obj b)) r).f x)) := by
  have h1 := placedLeftJetWord_natural jets F₀ E.funExt E.mapExtL b r word x
  have h2 := placedLeftJetWord_natural jets (F₀.comp E.funExt) E.funClv E.mapClvL b r word
    ((jetStageMap (E.mapExtL.app (F₀.obj b)) r).f x)
  exact ⟨h1, (congrArg (jetStageMap (E.mapClvL.app ((F₀.comp E.funExt).obj b))
    (r + word.length)).f h1).trans h2⟩

/-- Combining `span_crossingWord_transport` with `span_placedLeftJetWord_natural`: a length-one
crossing word whose left cap input is multiplied by a finite first-jet denominator word `word`
transports functorially across `extendD`, `locMid`, and `vertFromMid` to the crossing word with
the same denominator word applied in `Wclv`. -/
theorem span_crossingWord_placedLeftJetWord {C : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F₀ : DGFunctor C E.catVert)
    (b₀ : C.Obj) (b : E.catVert.Obj) (r : ℕ) (word : List ι)
    (mVert : (E.rightVert.obj b).V) (mMid : (E.rightMid.obj (E.funExt.obj b)).V)
    (f : (E.catVert.Hom (F₀.obj b₀) b).V)
    (x : (jetStage (E.leftVert.obj (F₀.obj b₀)) r).V)
    (hmatch : (E.mapMidR.app (E.funExt.obj b)).f mMid = (E.mapExtR.app b).f mVert) :
    E.extendD.f (crossingWord E.rightVert E.leftVert mVert f
        ((placedLeftJetWord jets F₀ E.leftVert b₀ r word).f x)) =
      E.locMid.f (crossingWord E.rightMid E.leftVertA mMid ((E.funExt.map (F₀.obj b₀) b).f f)
        ((placedLeftJetWord jets (F₀.comp E.funExt) E.leftVertA b₀ r word).f
          ((jetStageMap (E.mapExtL.app (F₀.obj b₀)) r).f x))) ∧
    E.vertFromMid.f (crossingWord E.rightMid E.leftVertA mMid ((E.funExt.map (F₀.obj b₀) b).f f)
        ((placedLeftJetWord jets (F₀.comp E.funExt) E.leftVertA b₀ r word).f
          ((jetStageMap (E.mapExtL.app (F₀.obj b₀)) r).f x))) =
      crossingWord E.rightClv E.leftClv
        ((E.mapClvR.app (E.funExt.obj b)).f mMid)
        (((E.funExt.comp E.funClv).map (F₀.obj b₀) b).f f)
        ((placedLeftJetWord jets ((F₀.comp E.funExt).comp E.funClv) E.leftClv b₀ r word).f
          ((jetStageMap (E.mapClvL.app ((F₀.comp E.funExt).obj b₀)) r).f
            ((jetStageMap (E.mapExtL.app (F₀.obj b₀)) r).f x))) := by
  have hspan := E.span_crossingWord_transport mVert mMid f
    ((placedLeftJetWord jets F₀ E.leftVert b₀ r word).f x) hmatch
  have hjet := E.span_placedLeftJetWord_natural jets F₀ b₀ r word x
  refine ⟨?_, ?_⟩
  · simpa only [jetStageMap] using hspan.1.trans (congrArg (fun y =>
      E.locMid.f (crossingWord E.rightMid E.leftVertA mMid ((E.funExt.map (F₀.obj b₀) b).f f) y))
      hjet.1)
  · have h2 := hspan.2
    rw [show (E.mapExtL.app (F₀.obj b₀)).f ((placedLeftJetWord jets F₀ E.leftVert b₀ r word).f x) =
        (placedLeftJetWord jets (F₀.comp E.funExt) E.leftVertA b₀ r word).f
          ((jetStageMap (E.mapExtL.app (F₀.obj b₀)) r).f x) from hjet.1] at h2
    exact h2.trans (congrArg (fun y => crossingWord E.rightClv E.leftClv
      ((E.mapClvR.app (E.funExt.obj b)).f mMid)
      (((E.funExt.comp E.funClv).map (F₀.obj b₀) b).f f) y)
      ((congrArg (E.mapClvL.app ((F₀.comp E.funExt).obj b₀)).f hjet.1.symm).trans hjet.2))

end ExteriorSpanModel

end CrossingWordAndCuffFractions

/-! ## Section 4: Combined C8 sewing-support theorem & `VacuumSewing` constructor -/

section CombinedC8Assembly

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ}

/-- **C8 sewing base data (`C8SewingBaseData`)**:
contains the geometric sewing data and comparison maps before the signed width tests,
middle-localization witness and marked cleaved-cap locality are supplied. Auxiliary cap
maps are defined by the inverse comparisons; they are not additional inputs
(X l.3390–3420, 3447–3472, 3751–3774). -/
structure C8SewingBaseData (G : DerivedGluingTheory k) (K : KnotBarSphere p₁ p₂)
    (pin : MatchedPin k K.bars) where
  /-- Marked caps and fixed-decomposition filling map for `K` at `K.cutY`. -/
  eval : ClosedEvaluation k G.lasagna K.X K.o K.cutY
  /-- Marked collared cuts and geometric tangle presentations in `eval.face`. -/
  sweepGeometry : SweepFaceGeometry eval.face
  /-- Sweep operators on `C(Y)`. -/
  sweeps : SweepTheory k eval.face sweepGeometry
  /-- Placed Heegaard pages at `pin` on `eval.thom`. -/
  pageMarking : InitialPageMarking K pin eval.thom
  /-- Localized inputs of the initial and width-zero sewings. -/
  initialSewing : MarkedInitialSewing sweepGeometry pageMarking
  /-- Single-color case on `Y`. -/
  colorY : sweepGeometry.geometry.numColors = 1
  /-- Single-color case on each Heegaard page. -/
  colorPage : ∀ i, (pageMarking.geometry i).geometry.numColors = 1
  /-- Comparison `V(X) → W^ini`. -/
  toIni : GComplex.Hom eval.V initialSewing.Wini
  /-- Balanced rooted sewing model `W` and neutral subcomplex `W^e`. -/
  rootedSewing : NeutralSewing.RootedModel k
  /-- Comparison from width zero to `W`. -/
  zeroToW : GComplex.Hom initialSewing.Wzero rootedSewing.unrooted
  /-- Torus band category at a cutting torus. -/
  torusBand : DGCat k
  /-- Charge lines indexed by `2Λ ≅ ℤ²`. -/
  line : ℤ × ℤ → torusBand.Obj
  /-- Theorem 5.B generation. -/
  thm5BGenerate : torusBand.Generates (Set.range line)
  /-- Theorem 5.B orthogonality. -/
  thm5BOrthogonal : ∀ a b : ℤ × ℤ, a ≠ b → (torusBand.Hom (line a) (line b)).Acyclic
  /-- Vacuum algebra `R` on `Y`. -/
  vacAlg : DGCat k
  /-- Distinguished object `pt` of `vacAlg`. -/
  pt : vacAlg.Obj
  /-- Localization map from vacuum endomorphisms on `Y` to `vacAlg`. -/
  locEnd : GComplex.Hom (eval.face.C.Hom eval.face.vacObj eval.face.vacObj) (vacAlg.Hom pt pt)
  /-- External bar words as sweep words. -/
  extWord : ∀ i, K.bars.H i → sweeps.Word
  /-- Joint action of external pin words on vacuum cohomology. -/
  vacuumAction :
    MvPolynomial (ExternalPinWord K.bars × ℤ) k →ₐ[k] Module.End k (vacAlg.Hom pt pt).H
  /-- Variable action formula for `vacuumAction`. -/
  vacuumActionX : ∀ (w : ExternalPinWord K.bars) (n : ℤ),
    vacuumAction (MvPolynomial.X (w, n)) = (vacAlg.comp pt pt pt).mapH₂
      (locEnd.mapH (sweeps.vacuumCoeff (extWord w.1 w.2.val) n))
  /-- Circuit of polygon `0` as a sweep word. -/
  capWord : sweeps.Word
  /-- Vacuum value of `capWord` adds one parallel torus pair. -/
  torusSweep : ∀ j : ℕ, ∃ z,
    (eval.capPos.act eval.face.vacObj eval.face.vacObj).f
      (eval.torusPos (K.cap 0) (K.cap_pos 0) j ⊗ₜ sweeps.vacValue capWord) =
    eval.torusPos (K.cap 0) (K.cap_pos 0) (j + 1) + (eval.capPos.obj eval.face.vacObj).d z
  /-- Vacuum algebras of the eight seams. -/
  seamAlg : Fin 8 → DGCat k
  /-- Vacuum algebras of the eleven slots. -/
  slotAlg : Fin 11 → DGCat k
  /-- Proposition 5.1 functors from seam algebras to `vacAlg`. -/
  seamToR : ∀ i, DGCat.DGFunctor (seamAlg i) vacAlg
  /-- Proposition 5.1 functors from slot algebras to `vacAlg`. -/
  slotToR : ∀ e, DGCat.DGFunctor (slotAlg e) vacAlg
  /-- Cap of `O` restricted to `vacAlg`. -/
  kmod : vacAlg.LeftModule
  /-- Module `N` of `Z` over `vacAlg`. -/
  nmod : vacAlg.RightModule
  /-- Vertical compression complex `W^vert`. -/
  Wvert : GComplex k
  /-- Common vacuum pairing `W^common`. -/
  Wcommon : GComplex k
  /-- Placement `W^common → W^e`. -/
  commonToNeutral : GComplex.Hom Wcommon rootedSewing.neutral
  /-- Quasi-isomorphism `commonToNeutral`. -/
  commonToNeutralQi : commonToNeutral.QuasiIso
  /-- Placement `W^common → W^vert`. -/
  commonToVert : GComplex.Hom Wcommon Wvert
  /-- Quasi-isomorphism `commonToVert`. -/
  commonToVertQi : commonToVert.QuasiIso
  /-- Extended localized-middle complex `W^vert_A`. -/
  WvertA : GComplex k
  /-- Forward exterior index-change map `W^vert → W^vert_A`. -/
  extendD : GComplex.Hom Wvert WvertA
  /-- Full-middle complex `W^mid`. -/
  Wmid : GComplex k
  /-- Middle-diagonal map `W^mid → W^vert_A`. -/
  locMid : GComplex.Hom Wmid WvertA
  /-- Full-middle to cleaved comparison `W^mid → N ⊗^L_R K`. -/
  vertFromMid : GComplex.Hom Wmid (DGCat.barTensor nmod kmod)
  /-- Empty filling `k_O` of `O`. -/
  kO : (kmod.obj pt).V
  /-- `k_O` is a cycle. -/
  kOClosed : (kmod.obj pt).d kO = 0
  /-- `k_O` has bidegree `(0, 0)`. -/
  kODeg : kO ∈ (kmod.obj pt).deg 0 0
  /-- Marked polygon-0 product cap. -/
  polygonCap : Survival.ProductCap k
  /-- Local pasting into the positive piece. -/
  capToPos : GComplex.Hom polygonCap.C (eval.capPos.obj eval.face.vacObj)
  /-- Ordinary filling marking on the local iterated pair. -/
  capToPosMarked : ∀ j,
    capToPos.mapH (polygonCap.cls j) =
      (eval.capPos.obj eval.face.vacObj).cls
        (eval.torusPos (K.cap 0) (K.cap_pos 0) j)
        (eval.torusPos_closed (K.cap 0) (K.cap_pos 0) j)
  /-- Local pasting into `N`. -/
  capToN : GComplex.Hom polygonCap.C (nmod.obj pt)
  /-- Positive cap placement to the empty tuple. -/
  initialPos : GComplex.Hom (eval.capPos.obj eval.face.vacObj)
    (initialSewing.pos.obj initialSewing.empty)
  /-- Negative cap placement to the empty tuple. -/
  initialNeg : GComplex.Hom (eval.capNeg.obj eval.face.vacObj)
    (initialSewing.neg.obj initialSewing.empty)
  /-- Pasting into the neutral sewing. -/
  capToNeutral : polygonCap.C.H →ₗ[k] rootedSewing.neutral.H
  /-- Marked excision before width-zero inclusion. -/
  capInitial : initialSewing.zeroIncl.mapH ∘ₗ
    initialSewing.pasteEmpty (initialNeg.mapH
      ((eval.capNeg.obj eval.face.vacObj).cls eval.emptyNeg eval.emptyNeg_closed)) ∘ₗ
    initialPos.mapH ∘ₗ capToPos.mapH =
    toIni.mapH ∘ₗ
      (DGCat.barPairWith eval.capPos eval.capNeg eval.face.vacObj
        eval.emptyNeg eval.emptyNeg_closed eval.emptyNeg_deg).mapH ∘ₗ capToPos.mapH
  /-- Neutral factorization on local cap coefficients. -/
  capNeutral : zeroToW.mapH ∘ₗ
    initialSewing.pasteEmpty (initialNeg.mapH
      ((eval.capNeg.obj eval.face.vacObj).cls eval.emptyNeg eval.emptyNeg_closed)) ∘ₗ
    initialPos.mapH ∘ₗ capToPos.mapH = rootedSewing.inclNeutral.mapH ∘ₗ capToNeutral
/-- **Combined C8 sewing-support package (`C8SewingSupportPackage`)**:
combines the base data, signed width tests, middle-localization witness and geometric
cleaved-cap locality to construct `VacuumSewing G K pin` (X l.2223–2245, 3447–3472,
3751–3774). -/
structure C8SewingSupportPackage (G : DerivedGluingTheory k) (K : KnotBarSphere p₁ p₂)
    (pin : MatchedPin k K.bars) where
  /-- Base geometric and homological sewing data. -/
  base : C8SewingBaseData G K pin
  /-- Common-prime positive-width tests discharging Theorem 5.A (`signedWidthTests`). -/
  widthTests : PositiveWidthTestPackage base.initialSewing base.sweeps
  /-- Renamed middle-diagonal localization witness discharging Lemma 6.6 (`lemma_6_6`). -/
  middleLoc : MiddleLocalizationDischarge base.Wmid base.WvertA base.locMid
  /-- Exterior locality on every polygon-cap coefficient, using the inverse of the
  middle comparison supplied by `middleLoc` and the common comparison already in `base`
  (X l.3390–3420, 3447–3472, 3751–3774). This remains geometric input. -/
  capCleave : base.vertFromMid.mapH ∘ₗ
    (LinearEquiv.ofBijective base.locMid.mapH middleLoc.locMid_quasiIso).symm.toLinearMap ∘ₗ
    base.extendD.mapH ∘ₗ base.commonToVert.mapH ∘ₗ
    (LinearEquiv.ofBijective base.commonToNeutral.mapH
      base.commonToNeutralQi).symm.toLinearMap ∘ₗ base.capToNeutral =
    (DGCat.barPairWith base.nmod base.kmod base.pt base.kO base.kOClosed base.kODeg).mapH ∘ₗ
      base.capToN.mapH

/-- Construct a complete `VacuumSewing G K pin` from a `C8SewingSupportPackage`, feeding
`signedWidthTests` from `widthTests.toHasSignedWidthTests` and `lemma_6_6` from
`middleLoc.locMid_quasiIso`. The marked cap-locality equation is stated directly on the
canonical inverse maps (X l.3390–3420, 3447–3472, 3751–3774). -/
def C8SewingSupportPackage.toVacuumSewing {G : DerivedGluingTheory k}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    (P : C8SewingSupportPackage G K pin) : VacuumSewing G K pin where
  eval := P.base.eval
  sweepGeometry := P.base.sweepGeometry
  sweeps := P.base.sweeps
  pageMarking := P.base.pageMarking
  initialSewing := P.base.initialSewing
  colorY := P.base.colorY
  colorPage := P.base.colorPage
  toIni := P.base.toIni
  signedWidthTests := P.widthTests.toHasSignedWidthTests
  rootedSewing := P.base.rootedSewing
  zeroToW := P.base.zeroToW
  torusBand := P.base.torusBand
  line := P.base.line
  thm_5B_generate := P.base.thm5BGenerate
  thm_5B_orthogonal := P.base.thm5BOrthogonal
  R := P.base.vacAlg
  pt := P.base.pt
  locEnd := P.base.locEnd
  extWord := P.base.extWord
  vacuumAction := P.base.vacuumAction
  vacuumAction_X := P.base.vacuumActionX
  capWord := P.base.capWord
  torus_sweep := P.base.torusSweep
  seamAlg := P.base.seamAlg
  slotAlg := P.base.slotAlg
  seamToR := P.base.seamToR
  slotToR := P.base.slotToR
  Kmod := P.base.kmod
  N := P.base.nmod
  Wvert := P.base.Wvert
  Wcommon := P.base.Wcommon
  commonToNeutral := P.base.commonToNeutral
  commonToNeutral_qi := P.base.commonToNeutralQi
  commonToVert := P.base.commonToVert
  commonToVert_qi := P.base.commonToVertQi
  WvertA := P.base.WvertA
  extendD := P.base.extendD
  Wmid := P.base.Wmid
  locMid := P.base.locMid
  lemma_6_6 := P.middleLoc.locMid_quasiIso
  vertFromMid := P.base.vertFromMid
  kO := P.base.kO
  kO_closed := P.base.kOClosed
  kO_deg := P.base.kODeg
  polygonCap := P.base.polygonCap
  capToPos := P.base.capToPos
  capToPos_marked := P.base.capToPosMarked
  capToN := P.base.capToN
  initialPos := P.base.initialPos
  initialNeg := P.base.initialNeg
  capToNeutral := P.base.capToNeutral
  cap_initial := P.base.capInitial
  cap_neutral := P.base.capNeutral
  cap_cleave := P.capCleave

/-- **Combined C8 sewing-support theorem**:
for any `P : C8SewingSupportPackage G K pin`, the constructed `S := P.toVacuumSewing`
simultaneously satisfies:
1. Theorem 5.A (`S.initialSewing.zeroIncl.QuasiIso`), discharged from `P.widthTests`;
2. Lemma 6.6 (`S.locMid.QuasiIso`), discharged from `P.middleLoc`;
3. `toClv` torus-class compatibility (`S.toClv (S.eval.torusClass (K.cap 0) j) = barClass ...`);
4. Universal vertical-reduction cap compatibility (`S.vert ∘ capToNeutral = barPairWith ∘ capToN`);
5. Width-zero and neutral-vacuum factorization of every torus class. -/
theorem c8_sewing_support_assembly {G : DerivedGluingTheory k}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    (P : C8SewingSupportPackage G K pin) :
    let S := P.toVacuumSewing
    S.initialSewing.zeroIncl.QuasiIso ∧
    S.locMid.QuasiIso ∧
    (∀ j : ℕ, S.toClv (S.eval.torusClass (K.cap 0) j) =
      DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
        S.kO_closed S.kO_deg) ∧
    (∀ z : S.polygonCap.C.H, S.vert (S.capToNeutral z) =
      (DGCat.barPairWith S.N S.Kmod S.pt S.kO S.kO_closed S.kO_deg).mapH (S.capToN.mapH z)) ∧
    (∀ j : ℕ, S.zeroIncl.mapH (S.torusZero j) = S.toIni.mapH (S.eval.torusClass (K.cap 0) j)) := by
  let S := P.toVacuumSewing
  exact ⟨S.thm_5A, S.lemma_6_6, S.toClv_torusClass,
    fun z => LinearMap.congr_fun S.cap_vertical z, S.torus_width_zero⟩

/-- Extract `C8SewingBaseData` from an existing `VacuumSewing`, allowing its `signedWidthTests`
and `lemma_6_6` fields to be replaced independently by a `PositiveWidthTestPackage` and
`MiddleLocalizationDischarge` while preserving `toClv` identically on every cohomology class. -/
def baseDataOfVacuumSewing {G : DerivedGluingTheory k}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    (S : VacuumSewing G K pin) : C8SewingBaseData G K pin where
  eval := S.eval
  sweepGeometry := S.sweepGeometry
  sweeps := S.sweeps
  pageMarking := S.pageMarking
  initialSewing := S.initialSewing
  colorY := S.colorY
  colorPage := S.colorPage
  toIni := S.toIni
  rootedSewing := S.rootedSewing
  zeroToW := S.zeroToW
  torusBand := S.torusBand
  line := S.line
  thm5BGenerate := S.thm_5B_generate
  thm5BOrthogonal := S.thm_5B_orthogonal
  vacAlg := S.R
  pt := S.pt
  locEnd := S.locEnd
  extWord := S.extWord
  vacuumAction := S.vacuumAction
  vacuumActionX := S.vacuumAction_X
  capWord := S.capWord
  torusSweep := S.torus_sweep
  seamAlg := S.seamAlg
  slotAlg := S.slotAlg
  seamToR := S.seamToR
  slotToR := S.slotToR
  kmod := S.Kmod
  nmod := S.N
  Wvert := S.Wvert
  Wcommon := S.Wcommon
  commonToNeutral := S.commonToNeutral
  commonToNeutralQi := S.commonToNeutral_qi
  commonToVert := S.commonToVert
  commonToVertQi := S.commonToVert_qi
  WvertA := S.WvertA
  extendD := S.extendD
  Wmid := S.Wmid
  locMid := S.locMid
  vertFromMid := S.vertFromMid
  kO := S.kO
  kOClosed := S.kO_closed
  kODeg := S.kO_deg
  polygonCap := S.polygonCap
  capToPos := S.capToPos
  capToPosMarked := S.capToPos_marked
  capToN := S.capToN
  initialPos := S.initialPos
  initialNeg := S.initialNeg
  capToNeutral := S.capToNeutral
  capInitial := S.cap_initial
  capNeutral := S.cap_neutral

/-- Replacing `signedWidthTests` and `lemma_6_6` of a `VacuumSewing` with witnesses built from
`PositiveWidthTestPackage` and `MiddleLocalizationDischarge` produces the exact same linear map
`toClv : H V(X) →ₗ[k] H W^clv` (proof irrelevance of `QuasiIso` witnesses in `LinearEquiv`). -/
theorem toClv_eq_of_replaced_c8_witnesses {G : DerivedGluingTheory k}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    (S : VacuumSewing G K pin)
    (widthTests : PositiveWidthTestPackage S.initialSewing S.sweeps)
    (middleLoc : MiddleLocalizationDischarge S.Wmid S.WvertA S.locMid) :
    let P : C8SewingSupportPackage G K pin :=
      ⟨baseDataOfVacuumSewing S, widthTests, middleLoc, S.cap_cleave⟩
    P.toVacuumSewing.toClv = S.toClv := rfl

end CombinedC8Assembly

end ExoticS4.Sewing
