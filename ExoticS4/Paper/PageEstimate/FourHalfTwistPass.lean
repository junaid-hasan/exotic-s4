/-
Paper X, Section 11.5 (lines 7153–7468): four-half-twist braid cone filtration by last switch,
orbit-base and framing-shift calculations in `W_B` and `W_C`, module-level `(3, 1)` slope and
double-point closure reductions, and assembly of the two-intersection `GeometricPassTable` input
for `GeometricSupportInputs`.
-/
module

public import ExoticS4.Lib.Homological.DGCat.ConeOctahedron
public import ExoticS4.Paper.PageEstimate.Braid
public import ExoticS4.Paper.PageEstimate.Framing
public import ExoticS4.Paper.PageEstimate.ExceptionalTube
public import ExoticS4.Paper.PageEstimate.GeometricSupportInputs

/-!
# Four-half-twist braid cones and closure placements in `W_B` and `W_C` (Section X:11.5)

This module formalizes the geometric and homological reductions of Paper X Section 11.5
(X 7153–7468), feeding the `pass` field of `GeometricSupportInputs`
(`PageEstimate/GeometricSupportInputs.lean`):

1. **Octahedral cone decomposition and four-half-twist last-switch filtration (X 7236–7280)**:
   * `Series.cone_comp`, `Series.cone_comp_four`: using `LeftModule.coneOctahedron` and
     `LeftModule.coneOctahedron_quasiIso`, `LeftModule.cone (fI ∘ fH ∘ fB0 ∘ fA)` is filtered by
     the four single-crossing last-switch cones `cone fA`, `cone fB0`, `cone fH`, `cone fI`
     (corresponding to the four positive half twists `h_A h_{B₀} h_H h_I = 1` of
     `Braid.four_meridians`).

2. **Framing-shift verification and orbit-base arithmetic in `W_B` and `W_C` (X 7201–7216,
   7311–7446)**:
   * `framingDelta_matches_closures`: verifies that the signed normal-rotation shifts in
     `Framing.lean` match `Closures.lower`, `Closures.hoop`, and `Closures.outside`.
   * `halfTurn_perturbed_H_displacement`: for `0 < ε < 1`, the perturbed chord `H` in `W_B`
     with displacement `(1, -1/2 + ε/2)` has orbit-base angular displacement `2 - ε = 1 + (1 - ε)`
     with `1 - ε ∈ (0, 1)` (X 7430–7445).
   * `fullTurn_H_singleLoop_slope`: for `0 < Δ < 1`, the single-loop smoothing of `H` in `W_C`
     has vertical winding `1` and projected class `-q`, yielding exceptional-tube slope
     `x' - q = 3u + μ` (`fillingSlope 1 (-1) = (3, 1)`, X 7409–7421).

3. **Shift closure of `FreeRetract`, module-level `(3, 1)` slope reduction, and closure
   builders in `W_C` and `W_B` (X 7135–7146, 7371–7446)**:
   * `FreeRetract.bishift`, `Series.bishift_freeRetract`: `FreeRetract pt` and
     `Series (FreeRetract pt)` are closed under bigraded shifts `⟨a, b⟩`.
   * `moduleSlope31_series`: test-module-independent `(3, 1)` exterior-slope reduction into
     `Series (FreeRetract pt) 0`, combining `GeometricTubeReduction` with the `(3, 1)` crossing
     triangle and `AuxSlopeInputs` lower bound `-1` (X 7135–7146).
   * `FullTurnUHData` (`W_C`) and `HalfTurnUHData` (`W_B`): reduce the `U_H` closure via its
     arch-isotopy double-point crossing triangle (split smoothing + single-loop smoothing).

4. **Single-pass and two-pass assembly (`FourHalfTwistPassData`, `TwoIntersectionPassInputs`)**:
   * `GeometricPassTable.ofFreeRetract`: at width `(0, 0)`, `FreeRetract pt 0 (G.test a.val)`
     directly yields `GeometricPassTable` via the zero map `0 : M⟨2, -2⟩ → M` (X 7184–7189).
   * `FourHalfTwistPassData.toGeometricPassTable`: builds `GeometricPassTable` from the four
     crossing inclusions, width-zero `A`/`B₀` switches, cored `(L_I, U_I)` closure, and the
     switch-`H` inverse-`I` crossing triangle separating `(L_H, U_H)` and
     `(L_I, middle hoop, U_H)` (X 7289–7456).
   * `GeometricPassFamily.ofCoredSecondPass`: when the first-pass elementary output retains an
     exceptional core, acyclicity of the second-pass cone discharges `GeometricPassFamily` at
     every shift `n` (X 7457–7464).
   * `TwoIntersectionPassInputs.pass`: supplies the full `pass` field of
     `GeometricSupportInputs G` for every pair with `(nodeInt l).1 ≤ 2` and `(nodeInt l).2 ≤ 2`.
-/

@[expose] public noncomputable section

namespace ExoticS4

open GComplex DGCat Strict

/-! ### 1. Octahedral cone decomposition for compositions (X 7236–7280) -/

namespace DGCat

section OctahedralCone

variable {k : Type} [Field k] {R : DGCat k}

/-- **Octahedral `Series` composition**: if `cone f` and `cone g` lie in `Series base n`, then
`cone (g.comp f)` lies in `Series base n`. -/
theorem Series.cone_comp {base : ℤ → R.LeftModule → Prop} {n : ℤ} {L M N : R.LeftModule}
    (f : L.Hom M) (g : M.Hom N)
    (hf : Series base n (LeftModule.cone f)) (hg : Series base n (LeftModule.cone g)) :
    Series base n (LeftModule.cone (g.comp f)) :=
  .ext (LeftModule.conePush f g) hf
    (.quasiIso' (LeftModule.coneOctahedron f g) (LeftModule.coneOctahedron_quasiIso f g) hg)

/-- **Four-half-twist last-switch filtration** (Section X:11.5, X 7236–7280): for any four
composable maps `fA : X₀ → X₁`, `fB0 : X₁ → X₂`, `fH : X₂ → X₃`, `fI : X₃ → X₄` (the four
positive-crossing through inclusions of `h_A h_{B₀} h_H h_I = 1`), if each of the four
single-crossing cones lies in `Series base n`, then the cone of the 4-fold composite lies in
`Series base n`. -/
theorem Series.cone_comp_four {base : ℤ → R.LeftModule → Prop} {n : ℤ}
    {X₀ X₁ X₂ X₃ X₄ : R.LeftModule}
    (fA : X₀.Hom X₁) (fB0 : X₁.Hom X₂) (fH : X₂.Hom X₃) (fI : X₃.Hom X₄)
    (hA : Series base n (LeftModule.cone fA))
    (hB0 : Series base n (LeftModule.cone fB0))
    (hH : Series base n (LeftModule.cone fH))
    (hI : Series base n (LeftModule.cone fI)) :
    Series base n (LeftModule.cone (fI.comp (fH.comp (fB0.comp fA)))) :=
  Series.cone_comp (fH.comp (fB0.comp fA)) fI
    (Series.cone_comp (fB0.comp fA) fH (Series.cone_comp fA fB0 hA hB0) hH) hI

end OctahedralCone

end DGCat

namespace PageCalculation

/-! ### 2. Framing-shift matching and orbit-base arithmetic in `W_B` and `W_C` -/

section OrbitAndFraming

/-- The signed normal-rotation shifts in `Framing.lean` (X 7311–7370) match the `Closures` table
in `SupportDerivation.lean` (X 7449–7453). -/
theorem framingDelta_matches_closures :
    framingDelta (closureTrace .lowerI) = Closures.lowerI_upperI.lower ∧
    framingDelta (closureTrace .lowerH) = Closures.lowerH_upperH.lower ∧
    framingDelta (closureTrace .lowerI) = Closures.lowerI_hoop_upperH.lower ∧
    framingDelta (closureTrace .middleHoop) = Closures.lowerI_hoop_upperH.hoop ∧
    Closures.lowerI_upperI.outside = -2 ∧
    Closures.lowerH_upperH.outside = -1 ∧
    Closures.lowerI_hoop_upperH.outside = -1 := by
  decide

/-- **Endpoint perturbation of chord `H` in the half-turn piece `W_B`** (X 7430–7445):
perturbing the second endpoint to `y = 1/2 + ε/2` gives chord displacement
`(a, b) = (1, -1/2 + ε/2)` and orbit-base angular displacement `a - 2b = 2 - ε = 1 + (1 - ε)`.
For `0 < ε < 1`, the excess `β = 1 - ε` lies in `(0, 1)`, so the arch isotopy creates a unique
transverse double point with short closure length `1 - ε`. -/
theorem halfTurn_perturbed_H_displacement {ε : ℝ} (hpos : 0 < ε) (hlt : ε < 1) :
    let a : ℝ := 1
    let b : ℝ := -(1 / 2 : ℝ) + ε / 2
    let β : ℝ := 1 - ε
    a - 2 * b = 2 - ε ∧ a - 2 * b = 1 + β ∧ 0 < β ∧ β < 1 := by
  refine ⟨by ring, by ring, by linarith, by linarith⟩

/-- **Vertical winding and `(3, 1)` slope of the single-loop smoothing of `H` in `W_C`**
(X 7409–7421): with vertical displacement `Δ ∈ (0, 1)` along the extra angular turn (`Δ = 2/3`
for the linear chord) and reconnection vertical displacement `1 - Δ`, the split loops have
vertical windings `1` and `0`, so the single-loop smoothing has vertical winding `1 - 0 = 1`
and projected class `n - (-d) = -q`, giving tube slope `x' - q = 3u + μ`. -/
theorem fullTurn_H_singleLoop_slope (Δ : ℝ) :
    (Δ + (1 - Δ) = 1) ∧ ((Δ + (1 - Δ)) - 0 = 1) ∧ fillingSlope 1 (-1) = (3, 1) := by
  refine ⟨by ring, by ring, ?_⟩
  decide

end OrbitAndFraming

/-! ### 3. Shift closure of `FreeRetract`, `(3, 1)` slope, and `U_H` closures (X 7135–7446) -/

section ShiftFreeRetractAndClosures

variable {k : Type} [Field k] {R : DGCat k}

/-- Shifting a `ShiftedFree` module `(R.yoneda pt)⟨a₀, b₀⟩` by `⟨a, b⟩` yields a module strictly
isomorphic (by the identity on underlying graded modules) to `(R.yoneda pt)⟨a₀ + a, b₀ + b⟩`. -/
private def shiftedFreeBishiftHom (pt : R.Obj) (a₀ b₀ a b : ℤ) :
    (((R.yoneda pt).bishift a₀ b₀).bishift a b).Hom ((R.yoneda pt).bishift (a₀ + a) (b₀ + b)) where
  app c :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        have hx' : x ∈ (R.Hom pt c).deg (h - a - a₀) (q - b - b₀) := hx
        change x ∈ (R.Hom pt c).deg (h - (a₀ + a)) (q - (b₀ + b))
        have e1 : h - a - a₀ = h - (a₀ + a) := by omega
        have e2 : q - b - b₀ = q - (b₀ + b) := by omega
        rwa [e1, e2] at hx' }
  natural _ _ _ _ := rfl

private theorem shiftedFreeBishiftHom_quasiIso (pt : R.Obj) (a₀ b₀ a b : ℤ) (c : R.Obj) :
    ((shiftedFreeBishiftHom pt a₀ b₀ a b).app c).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id

/-- `Series (ShiftedFree pt)` is closed under bigraded shifts `⟨a, b⟩`. -/
theorem Series.bishift_shiftedFree {pt : R.Obj} {n : ℤ} {M : R.LeftModule} (a b : ℤ)
    (h : Series (ShiftedFree pt) n M) :
    Series (ShiftedFree pt) (n + (a + b)) (M.bishift a b) := by
  induction h with
  | @base m M h =>
    obtain ⟨a₀, b₀, hm, rfl⟩ := h
    exact .quasiIso' (shiftedFreeBishiftHom pt a₀ b₀ a b)
      (shiftedFreeBishiftHom_quasiIso pt a₀ b₀ a b)
      (.base ⟨a₀ + a, b₀ + b, by omega, rfl⟩)
  | zero h => exact .zero h
  | mono hm _ ih => exact .mono (by omega) ih
  | @cone m L L' φ _ _ ihL ihL' =>
    refine .quasiIso (LeftModule.coneBishift φ a b) (LeftModule.coneBishift_quasiIso φ a b)
      (.cone (φ.bishift a b) ?_ ihL')
    rwa [add_right_comm] at ihL
  | ext φ _ _ ihL ihc =>
    exact .ext (φ.bishift a b) ihL (.quasiIso (LeftModule.coneBishiftInv φ a b)
      (LeftModule.coneBishiftInv_quasiIso φ a b) ihc)
  | @suspend m N _ ih =>
    refine .quasiIso' (N.suspendBishift a b) (N.suspendBishift_quasiIso a b) ?_
    rw [sub_add_eq_add_sub]
    exact .suspend ih
  | @fiber m L L' φ _ _ ihL' ihc =>
    refine .fiber (φ.bishift a b) ihL' (.quasiIso (LeftModule.coneBishiftInv φ a b)
      (LeftModule.coneBishiftInv_quasiIso φ a b) ?_)
    rwa [sub_add_eq_add_sub] at ihc
  | quasiIso φ hφ _ ih =>
    exact .quasiIso (φ.bishift a b) (fun c => φ.bishift_quasiIso a b (hφ c)) ih
  | quasiIso' φ hφ _ ih =>
    exact .quasiIso' (φ.bishift a b) (fun c => φ.bishift_quasiIso a b (hφ c)) ih

/-- `FreeRetract pt` is closed under bigraded shifts `⟨a, b⟩`. -/
theorem FreeRetract.bishift {pt : R.Obj} {n : ℤ} {M : R.LeftModule} (a b : ℤ)
    (h : FreeRetract pt n M) : FreeRetract pt (n + (a + b)) (M.bishift a b) := by
  obtain ⟨F, ι, r, hri, hF⟩ := h
  exact ⟨F.bishift a b, ι.bishift a b, r.bishift a b,
    fun c => LeftModule.Hom.bishift_quasiIso (r.comp ι) a b (hri c),
    Series.bishift_shiftedFree a b hF⟩

/-- `Series base` is closed under bigraded shifts `⟨a, b⟩` whenever `base` is closed under
bigraded shifts. -/
theorem Series.bishift_of_closed {base : ℤ → R.LeftModule → Prop}
    (hclosed : ∀ m M a b, base m M → base (m + (a + b)) (M.bishift a b))
    {n : ℤ} {M : R.LeftModule} (a b : ℤ) (h : Series base n M) :
    Series base (n + (a + b)) (M.bishift a b) := by
  induction h with
  | base h => exact .base (hclosed _ _ a b h)
  | zero h => exact .zero h
  | mono hm _ ih => exact .mono (by omega) ih
  | @cone m L L' φ _ _ ihL ihL' =>
    refine .quasiIso (LeftModule.coneBishift φ a b) (LeftModule.coneBishift_quasiIso φ a b)
      (.cone (φ.bishift a b) ?_ ihL')
    rwa [add_right_comm] at ihL
  | ext φ _ _ ihL ihc =>
    exact .ext (φ.bishift a b) ihL (.quasiIso (LeftModule.coneBishiftInv φ a b)
      (LeftModule.coneBishiftInv_quasiIso φ a b) ihc)
  | @suspend m N _ ih =>
    refine .quasiIso' (N.suspendBishift a b) (N.suspendBishift_quasiIso a b) ?_
    rw [sub_add_eq_add_sub]
    exact .suspend ih
  | @fiber m L L' φ _ _ ihL' ihc =>
    refine .fiber (φ.bishift a b) ihL' (.quasiIso (LeftModule.coneBishiftInv φ a b)
      (LeftModule.coneBishiftInv_quasiIso φ a b) ?_)
    rwa [sub_add_eq_add_sub] at ihc
  | quasiIso φ hφ _ ih =>
    exact .quasiIso (φ.bishift a b) (fun c => φ.bishift_quasiIso a b (hφ c)) ih
  | quasiIso' φ hφ _ ih =>
    exact .quasiIso' (φ.bishift a b) (fun c => φ.bishift_quasiIso a b (hφ c)) ih

/-- Transferring a shifted representable into `Series base` when `base` is shift-closed. -/
theorem Series.transfer_bishift_yoneda_of_closed {C P : DGCat k} (vacuum : R.DGFunctor C)
    (place : P.DGFunctor C) {base : ℤ → R.LeftModule → Prop}
    (hclosed : ∀ m M a b, base m M → base (m + (a + b)) (M.bishift a b))
    (X : P.Obj) (a b : ℤ) (h : Series base 0 (vacuumHom vacuum (place.obj X))) :
    Series base (a + b) (vacuum.transfer place ((P.yoneda X).bishift a b)) := by
  have h' := Series.bishift_of_closed hclosed a b h
  rw [zero_add] at h'
  exact .quasiIso (vacuum.transferBishift place (P.yoneda X) a b)
    (vacuum.transferBishift_quasiIso place (P.yoneda X) a b)
    (.quasiIso' ((vacuum.restrictLeftMap (place.induceRepresentable X)).bishift a b)
      (fun c => LeftModule.Hom.bishift_quasiIso _ a b
        (Bimodule.leftUnitHom_quasiIso (Bimodule.ofFunctor place) X (vacuum.obj c))) h')

/-- **Test-module-independent `(3, 1)` exterior-slope reduction** (Lemma X:11.5, X 7135–7146):
in a tube category `A` placed into `G.C`, if every longitude-parallel simple `L (simple m)`
lies in `Series base s₀` for a shift-closed predicate `base` (in particular `FreeRetract pt`),
the stack `X_long` lies in `Series base s₀`, and the single positive crossing triangle
`X_long → slope31 → Z` has cone `Z` filtered by `L (simple m)` with perverse lower bound `-1`
(supplied by `AuxSlopeInputs.bound`), then `vacuumHom G.vacuum (place.obj slope31)` lies in
`Series base s₀`. -/
theorem moduleSlope31_series {pt : R.Obj} (G : PageTestGeometry R pt) {A : DGCat k}
    {place : A.DGFunctor G.C} {ι : Type} {L : ι → A.Obj}
    {base : ℤ → R.LeftModule → Prop}
    (hclosed : ∀ m M a b, base m M → base (m + (a + b)) (M.bishift a b))
    (S : A.SimpleLabels L) (simple : ℕ → ι) (s₀ : ℤ)
    (hgen : ∀ m, Series base s₀ (vacuumHom G.vacuum (place.obj (L (simple m)))))
    {X_long slope31 : A.Obj}
    (hX_long : Series base s₀ (vacuumHom G.vacuum (place.obj X_long)))
    (u : (A.Hom X_long slope31).V) (hu : (A.Hom X_long slope31).d u = 0)
    (hdeg : u ∈ (A.Hom X_long slope31).deg 0 0)
    {lZ : Multiset (ShiftLabel ι)} {eZ : ℤ}
    (FZ : SimpleFiltration L false lZ eZ
      (LeftModule.cone ((A.yoneda X_long).ofElement slope31 u hu hdeg)))
    (hlZ : ∀ x ∈ lZ, ∃ m, x.1 = simple m)
    (hZ_bound : ∀ μ, ((LeftModule.cone ((A.yoneda X_long).ofElement slope31 u hu hdeg)).obj
      (L μ)).CohGE (-1)) :
    Series base s₀ (vacuumHom G.vacuum (place.obj slope31)) := by
  let baseShift : ℤ → R.LeftModule → Prop := fun n M => base (n + s₀) M
  have hclosed' : ∀ m M a b, baseShift m M → baseShift (m + (a + b)) (M.bishift a b) := by
    intro m M a b h
    have h1 := hclosed (m + s₀) M a b h
    have heq : m + s₀ + (a + b) = m + (a + b) + s₀ := by omega
    simpa only [baseShift, heq] using h1
  have hPF : PlacedFiltration G place L baseShift u hu hdeg := by
    refine PlacedFiltration.of_simpleFiltration S FZ fun x hx => ?_
    obtain ⟨m, hxm⟩ := hlZ x hx
    have h0 : Series baseShift 0 (vacuumHom G.vacuum (place.obj (L (simple m)))) := by
      have hm := hgen m
      have htr := hm.translate (b' := baseShift) (-s₀) fun n N hN => by
        have heq : n + -s₀ + s₀ = n := by omega
        exact .base (by simpa only [baseShift, heq] using hN)
      simpa only [add_neg_cancel] using htr
    rw [← hxm] at h0
    exact Series.transfer_bishift_yoneda_of_closed G.vacuum place hclosed' (L x.1) x.2.1 x.2.2 h0
  have hconeShift : Series baseShift (-1) (LeftModule.cone (placedMap G place u hu hdeg)) :=
    hPF.series S hZ_bound
  have hcone : Series base (s₀ - 1) (LeftModule.cone (placedMap G place u hu hdeg)) := by
    have htr := hconeShift.translate (b' := base) s₀ fun n N hN => .base hN
    have heq : -1 + s₀ = s₀ - 1 := by omega
    rwa [heq] at htr
  exact Series.fiber (placedMap G place u hu hdeg) hX_long hcone

/-- **Module-level `(3, 1)` slope reduction over `ModuleShiftedBase base`** (for any base
predicate `base`, including `geometricTwoPassBase`, X 7135–7146). -/
theorem moduleSlope31_shifted_series {pt : R.Obj} (G : PageTestGeometry R pt) {A : DGCat k}
    {place : A.DGFunctor G.C} {ι : Type} {L : ι → A.Obj}
    {base : ℤ → R.LeftModule → Prop} (S : A.SimpleLabels L) (simple : ℕ → ι)
    (hgen : ∀ m, Series (ModuleShiftedBase base) 0
      (vacuumHom G.vacuum (place.obj (L (simple m)))))
    {X_long slope31 : A.Obj}
    (hX_long : Series (ModuleShiftedBase base) 0 (vacuumHom G.vacuum (place.obj X_long)))
    (u : (A.Hom X_long slope31).V) (hu : (A.Hom X_long slope31).d u = 0)
    (hdeg : u ∈ (A.Hom X_long slope31).deg 0 0)
    {lZ : Multiset (ShiftLabel ι)} {eZ : ℤ}
    (FZ : SimpleFiltration L false lZ eZ
      (LeftModule.cone ((A.yoneda X_long).ofElement slope31 u hu hdeg)))
    (hlZ : ∀ x ∈ lZ, ∃ m, x.1 = simple m)
    (hZ_bound : ∀ μ, ((LeftModule.cone ((A.yoneda X_long).ofElement slope31 u hu hdeg)).obj
      (L μ)).CohGE (-1)) :
    Series (ModuleShiftedBase base) 0 (vacuumHom G.vacuum (place.obj slope31)) := by
  have hPF : PlacedFiltration G place L (ModuleShiftedBase base) u hu hdeg := by
    refine PlacedFiltration.of_simpleFiltration S FZ fun x hx => ?_
    obtain ⟨m, hxm⟩ := hlZ x hx
    have h := hgen m
    rw [← hxm] at h
    exact Series.module_transfer_bishift_yoneda place (L x.1) x.2.1 x.2.2 h
  have hcone : Series (ModuleShiftedBase base) (-1)
      (LeftModule.cone (placedMap G place u hu hdeg)) :=
    hPF.series S hZ_bound
  exact Series.fiber (placedMap G place u hu hdeg) hX_long
    (Series.mono (show (0 : ℤ) - 1 ≤ -1 by omega) hcone)

/-- **Arch-isotopy double-point reduction for `U_H` in the half-turn piece `W_B`** (X 7430–7446):
perturbing the second endpoint gives angular displacement `2 - ε` and a unique projected double
point whose crossing triangle decomposes `U_H` into:
* a width-zero split smoothing (`base (s - 1)`, straight node and ordinary peripherals), and
* a single-loop smoothing around the branch cone with odd exceptional class (`cored = true`
  `GeometricTubeClosure`). -/
structure HalfTurnUHData {pt : R.Obj} (G : PageTestGeometry R pt)
    (base : ℤ → R.LeftModule → Prop) (s : ℤ) (UH : R.LeftModule) where
  /-- The split smoothing (straight node and ordinary peripherals, bound `0` before cone/curl). -/
  splitTerm : R.LeftModule
  /-- The split smoothing belongs to `base (s - 1)`. -/
  split_mem : Series (geometricTableBase G base s) (s - 1) splitTerm
  /-- The crossing triangle map `splitTerm → UH` (zero `δ`-shift). -/
  crossingMap : splitTerm.Hom UH
  /-- The single-loop smoothing (odd exceptional class around the branch cone). -/
  singleLoop : GeometricTubeClosure G base (s + Closures.lowerI_upperI.outside) true
  /-- Quasi-isomorphism identifying `LeftModule.cone crossingMap` with `singleLoop.term`. -/
  coneIso : (LeftModule.cone crossingMap).Hom singleLoop.term
  coneIso_quasiIso : ∀ c, (coneIso.app c).QuasiIso

/-- Every `HalfTurnUHData` places `UH` in `Series (geometricTableBase G base s) (s - 1)`. -/
theorem HalfTurnUHData.series {pt : R.Obj} {G : PageTestGeometry R pt}
    {base : ℤ → R.LeftModule → Prop} {s : ℤ} {UH : R.LeftModule}
    (D : HalfTurnUHData G base s UH) :
    Series (geometricTableBase G base s) (s - 1) UH :=
  .ext D.crossingMap D.split_mem
    (.quasiIso' D.coneIso D.coneIso_quasiIso
      (.base (Or.inr ⟨Closures.lowerI_upperI, D.singleLoop, rfl, Or.inl rfl⟩)))

/-- **Arch-isotopy double-point reduction for `U_H` in the full-turn piece `W_C`** (X 7406–7421):
chord `H` has angular displacement `3/2`, and its arch-isotopy double-point crossing triangle
decomposes `U_H` into:
* a split smoothing of odd exceptional class (`cored = true` `GeometricTubeClosure`), and
* a single-loop smoothing which either surrounds the ordinary peripheral (longitude-parallel
  `GeometricTubeClosure` at level `s - 1` on the remaining `q`-parallels) or surrounds `q` with
  vertical winding `1` and slope `x' - q = 3u + μ` (reduced by `moduleSlope31_series`). -/
structure FullTurnUHData {pt : R.Obj} (G : PageTestGeometry R pt)
    (base : ℤ → R.LeftModule → Prop) (s : ℤ) (UH : R.LeftModule) where
  /-- The split smoothing of the double point (odd exceptional class in `W_C`). -/
  splitClosure : GeometricTubeClosure G base (s + Closures.lowerI_upperI.outside) true
  /-- The crossing triangle map `splitClosure.term → UH` (zero `δ`-shift). -/
  crossingMap : splitClosure.term.Hom UH
  /-- The single-loop smoothing (either ordinary complementary peripheral or `(3, 1)` slope). -/
  singleLoop : R.LeftModule
  /-- Quasi-isomorphism identifying `LeftModule.cone crossingMap` with `singleLoop`. -/
  coneIso : (LeftModule.cone crossingMap).Hom singleLoop
  coneIso_quasiIso : ∀ c, (coneIso.app c).QuasiIso
  /-- Reduction of `singleLoop` into `Series (geometricTableBase G base s) (s - 1)` (from a
  longitude-parallel `GeometricTubeClosure` or `moduleSlope31_series`). -/
  singleLoop_series : Series (geometricTableBase G base s) (s - 1) singleLoop

/-- Every `FullTurnUHData` places `UH` in `Series (geometricTableBase G base s) (s - 1)`. -/
theorem FullTurnUHData.series {pt : R.Obj} {G : PageTestGeometry R pt}
    {base : ℤ → R.LeftModule → Prop} {s : ℤ} {UH : R.LeftModule}
    (D : FullTurnUHData G base s UH) :
    Series (geometricTableBase G base s) (s - 1) UH :=
  .ext D.crossingMap
    (.base (Or.inr ⟨Closures.lowerI_upperI, D.splitClosure, rfl, Or.inl rfl⟩))
    (.quasiIso' D.coneIso D.coneIso_quasiIso D.singleLoop_series)

/-- Concrete builder for `FullTurnUHData.singleLoop_series` in the `(3, 1)` exterior-slope case
when `base = FreeRetract pt` (X 7415–7421): directly invokes `moduleSlope31_series` using
`FreeRetract.bishift`. -/
theorem fullTurnUH_singleLoop_of_slope31 {pt : R.Obj} {G : PageTestGeometry R pt}
    {A : DGCat k} {place : A.DGFunctor G.C} {ι : Type} {L : ι → A.Obj}
    (S : A.SimpleLabels L) (simple : ℕ → ι) (s : ℤ)
    (hgen : ∀ m, Series (FreeRetract pt) (s - 1)
      (vacuumHom G.vacuum (place.obj (L (simple m)))))
    {X_long slope31 : A.Obj}
    (hX_long : Series (FreeRetract pt) (s - 1) (vacuumHom G.vacuum (place.obj X_long)))
    (u : (A.Hom X_long slope31).V) (hu : (A.Hom X_long slope31).d u = 0)
    (hdeg : u ∈ (A.Hom X_long slope31).deg 0 0)
    {lZ : Multiset (ShiftLabel ι)} {eZ : ℤ}
    (FZ : SimpleFiltration L false lZ eZ
      (LeftModule.cone ((A.yoneda X_long).ofElement slope31 u hu hdeg)))
    (hlZ : ∀ x ∈ lZ, ∃ m, x.1 = simple m)
    (hZ_bound : ∀ μ, ((LeftModule.cone ((A.yoneda X_long).ofElement slope31 u hu hdeg)).obj
      (L μ)).CohGE (-1)) :
    Series (geometricTableBase G (FreeRetract pt) s) (s - 1)
      (vacuumHom G.vacuum (place.obj slope31)) :=
  (moduleSlope31_series G (fun _ _ a b h => h.bishift a b) S simple (s - 1) hgen hX_long u hu
    hdeg FZ hlZ hZ_bound).bind fun _ _ h => .base (Or.inl h)

/-- Concrete builder for `FullTurnUHData.singleLoop_series` in the ordinary complementary
peripheral case (X 7408–7409), for any `base` and row `r` (`lowerH_upperH` or
`lowerI_hoop_upperH` with `r.outside = -1`). -/
theorem fullTurnUH_singleLoop_of_tubeClosure {pt : R.Obj} {G : PageTestGeometry R pt}
    {base : ℤ → R.LeftModule → Prop} {s : ℤ} {r : Closures} (hrout : r.outside = -1)
    (c : GeometricTubeClosure G base (s + r.outside) r.cored) :
    Series (geometricTableBase G base s) (s - 1) c.term :=
  .base (Or.inr ⟨r, c, rfl, Or.inr (by omega)⟩)

end ShiftFreeRetractAndClosures

/-! ### 4. Four-half-twist pass cones and two-pass assembly (X 7236–7468) -/

section PassAssembly

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}

/-- **Width-zero case `(0, 0)` of `GeometricPassTable`** (X 7184–7189): a module `M` already
satisfying `FreeRetract pt s M` satisfies `GeometricPassTable G base s M M` via the zero map
`0 : M⟨2, -2⟩ → M` whenever `FreeRetract pt` implies `base`. -/
theorem GeometricPassTable.ofFreeRetract {G : PageTestGeometry R pt}
    {base : ℤ → R.LeftModule → Prop} (hbase : ∀ n N, FreeRetract pt n N → base n N)
    {s : ℤ} {M : R.LeftModule} (hM : FreeRetract pt s M) :
    GeometricPassTable G base s M M := by
  let f : (M.bishift 2 (-2)).Hom M :=
    { app := fun _ => { f := 0, comm := by ext; simp, deg_le := fun _ _ _ _ => zero_mem _ }
      natural := fun _ _ _ _ => by
        simp only [LinearMap.zero_apply, TensorProduct.tmul_zero]
        exact (LinearMap.map_zero _).symm }
  refine ⟨f, .cone f ?_ ?_⟩
  · have hsh : FreeRetract pt s (M.bishift 2 (-2)) := by
      simpa only [show s + (2 + -2) = s by omega] using hM.bishift 2 (-2)
    rw [sub_add_cancel]
    exact .base (Or.inl (hbase s _ hsh))
  · exact .mono (show s - 1 ≤ s by omega) (.base (Or.inl (hbase s M hM)))

/-- Monotonicity of `geometricTableBase` in the base predicate `base`. -/
theorem geometricTableBase_mono {G : PageTestGeometry R pt}
    {base₁ base₂ : ℤ → R.LeftModule → Prop} (himp : ∀ n N, base₁ n N → base₂ n N)
    {s n : ℤ} {M : R.LeftModule} (h : geometricTableBase G base₁ s n M) :
    geometricTableBase G base₂ s n M := by
  rcases h with h1 | ⟨r, c, rfl, hn⟩
  · exact Or.inl (himp n M h1)
  · refine Or.inr ⟨r,
      { A := c.A
        ι := c.ι
        L := c.L
        simples := c.simples
        place := c.place
        width := c.width
        reduction :=
          { simple := c.reduction.simple
            power := c.reduction.power
            power_bound := c.reduction.power_bound
            proj := c.reduction.proj
            proj_closed := c.reduction.proj_closed
            proj_deg := c.reduction.proj_deg
            proj_ne := c.reduction.proj_ne
            start_zero := c.reduction.start_zero.bind fun j N hN => by
              obtain ⟨M₀, m, a, b, hm, hj, hsh⟩ := hN
              exact .base ⟨M₀, m, a, b, ⟨fun hc k => himp k M₀ (hm.1 hc k),
                fun hc => himp _ M₀ (hm.2 hc)⟩, hj, hsh⟩
            start_one := c.reduction.start_one.bind fun j N hN => by
              obtain ⟨M₀, m, a, b, hm, hj, hsh⟩ := hN
              exact .base ⟨M₀, m, a, b, ⟨fun hc k => himp k M₀ (hm.1 hc k),
                fun hc => himp _ M₀ (hm.2 hc)⟩, hj, hsh⟩
            power_series := fun m _ =>
              (c.reduction.power_series m (fun j _ => c.reduction.series c.simples j)).bind
                fun j N hN => by
                  obtain ⟨M₀, m', a, b, hm', hj, hsh⟩ := hN
                  exact .base ⟨M₀, m', a, b, ⟨fun hc l => himp l M₀ (hm'.1 hc l),
                    fun hc => himp _ M₀ (hm'.2 hc)⟩, hj, hsh⟩
            powerFactors := c.reduction.powerFactors
            power_filtration := c.reduction.power_filtration
            factor_small := c.reduction.factor_small } },
      rfl, hn⟩

/-- Upgrading a `GeometricPassTable` along an implication of base predicates (in particular from
`FreeRetract pt` to `geometricTwoPassBase G (FreeRetract pt)`). -/
theorem GeometricPassTable.mono_base {G : PageTestGeometry R pt}
    {base₁ base₂ : ℤ → R.LeftModule → Prop} (himp : ∀ n N, base₁ n N → base₂ n N)
    {s : ℤ} {M M' : R.LeftModule} (P : GeometricPassTable G base₁ s M M') :
    GeometricPassTable G base₂ s M M' := by
  obtain ⟨f, hser⟩ := P
  exact ⟨f, hser.bind fun _ _ h => .base (geometricTableBase_mono himp h)⟩

/-- **Four-half-twist pass cone data** (Section X:11.5, X 7218–7456):
packages the four positive-crossing through inclusions `fA, fB0, fH, fI` of the pillowcase
relation `h_A h_{B₀} h_H h_I = 1` (`Braid.four_meridians`), the width-zero reductions at
switches `A` and `B₀`, the cored closure `(L_I, U_I)` at switch `I`, and the inverse-`I`
crossing triangle at switch `H` separating the closures `(L_H, U_H)` and
`(L_I, middle hoop, U_H)`. -/
structure FourHalfTwistPassData (G : PageTestGeometry R pt) (base : ℤ → R.LeftModule → Prop)
    (s : ℤ) (M M' : R.LeftModule) where
  /-- Intermediate stage after resolving crossing `A`. -/
  stageA : R.LeftModule
  /-- Intermediate stage after resolving crossings `A, B₀`. -/
  stageB0 : R.LeftModule
  /-- Intermediate stage after resolving crossings `A, B₀, H`. -/
  stageH : R.LeftModule
  /-- Through inclusion at crossing `A`. -/
  fA : (M.bishift 2 (-2)).Hom stageA
  /-- Through inclusion at crossing `B₀`. -/
  fB0 : stageA.Hom stageB0
  /-- Through inclusion at crossing `H`. -/
  fH : stageB0.Hom stageH
  /-- Through inclusion at crossing `I`. -/
  fI : stageH.Hom M'
  /-- Last switch at `A` reduces to width-zero peripherals (X 7289–7292). -/
  switchA : Series (geometricTableBase G base s) (s - 1) (LeftModule.cone fA)
  /-- Last switch at `B₀` reduces to width-zero peripherals and an untwisted hoop (X 7289–7292). -/
  switchB0 : Series (geometricTableBase G base s) (s - 1) (LeftModule.cone fB0)
  /-- Last switch at `I`: prefix `h_A h_{B₀} h_H = h_I⁻¹` gives a positive curl (`δ = -1`) and
  the closure `(L_I, U_I)` with odd exceptional class (`cored = true`, X 7299–7304, 7395–7405,
  7422–7429). -/
  closureI : GeometricTubeClosure G base (s + Closures.lowerI_upperI.outside) true
  /-- Identification of `LeftModule.cone fI` with the `(L_I, U_I)` closure. -/
  switchIIso : (LeftModule.cone fI).Hom closureI.term
  switchI_quasiIso : ∀ c, (switchIIso.app c).QuasiIso
  /-- Last switch at `H`: the remaining inverse `I`-twist separates the closures `(L_H, U_H)`
  and `(L_I, middle hoop, U_H)` into a crossing triangle (X 7300–7309). -/
  closureLHUH : R.LeftModule
  /-- The closure `(L_I, middle hoop, U_H)`. -/
  closureLIHoopUH : R.LeftModule
  /-- Crossing-triangle map `closureLHUH → LeftModule.cone fH` (zero `δ`-shift). -/
  switchHMap : closureLHUH.Hom (LeftModule.cone fH)
  /-- Quasi-isomorphism identifying the cone of `switchHMap` with `(L_I, middle hoop, U_H)`. -/
  switchHConeIso : (LeftModule.cone switchHMap).Hom closureLIHoopUH
  switchH_coneQuasiIso : ∀ c, (switchHConeIso.app c).QuasiIso
  /-- Reduction of `(L_H, U_H)` at level `s - 1` (framing shifts `1 - 1 + 0 + 0 + 0 = 0`,
  supplied by `FullTurnUHData.series` in `W_C` or `HalfTurnUHData.series` in `W_B`). -/
  closureLH_UH_series : Series (geometricTableBase G base s) (s - 1) closureLHUH
  /-- Reduction of `(L_I, middle hoop, U_H)` at level `s - 1` (framing shifts
  `1 - 1 - 1 + 1 + 0 = 0`, supplied by `FullTurnUHData.series` or `HalfTurnUHData.series`). -/
  closureLI_hoop_UH_series : Series (geometricTableBase G base s) (s - 1) closureLIHoopUH

/-- **Assemble `GeometricPassTable` from `FourHalfTwistPassData`** (X 7236–7456):
composes `fI ∘ fH ∘ fB0 ∘ fA : M⟨2, -2⟩ → M'` and filters its cone by last switch via
`Series.cone_comp_four`. -/
theorem FourHalfTwistPassData.toGeometricPassTable {G : PageTestGeometry R pt}
    {base : ℤ → R.LeftModule → Prop} {s : ℤ} {M M' : R.LeftModule}
    (D : FourHalfTwistPassData G base s M M') :
    GeometricPassTable G base s M M' := by
  have hI : Series (geometricTableBase G base s) (s - 1) (LeftModule.cone D.fI) :=
    .quasiIso' D.switchIIso D.switchI_quasiIso
      (.base (Or.inr ⟨Closures.lowerI_upperI, D.closureI, rfl, Or.inl rfl⟩))
  have hH : Series (geometricTableBase G base s) (s - 1) (LeftModule.cone D.fH) :=
    .ext D.switchHMap D.closureLH_UH_series
      (.quasiIso' D.switchHConeIso D.switchH_coneQuasiIso D.closureLI_hoop_UH_series)
  exact ⟨D.fI.comp (D.fH.comp (D.fB0.comp D.fA)),
    Series.cone_comp_four D.fA D.fB0 D.fH D.fI D.switchA D.switchB0 hH hI⟩

/-- **Second pass with an exceptional core from the first pass** (X 7457–7464):
if an elementary output `E` of the first shifted cone contains an exceptional core in its cable
region, that core persists throughout the second shifted cone, making `LeftModule.cone f`
objectwise acyclic (Lemma X:11.3(1)) and discharging `GeometricPassFamily G base n M` at every
shift `n : ℤ`. -/
theorem GeometricPassFamily.ofCoredSecondPass {G : PageTestGeometry R pt}
    {base : ℤ → R.LeftModule → Prop} (n : ℤ) {M : R.LeftModule}
    (X : Type) (test : X → R.LeftModule) (x₀ : X) (hx₀ : test x₀ = M)
    (hbound : UniformSweepBound G test)
    (step : ∀ x, ∃ (x' : X) (f : ((test x).bishift 2 (-2)).Hom (test x')),
      ∀ c, ((LeftModule.cone f).obj c).Acyclic) :
    GeometricPassFamily G base n M := by
  refine ⟨X, test, x₀, hx₀, hbound, fun x => ?_⟩
  obtain ⟨x', f, hacyc⟩ := step x
  exact ⟨x', f, .zero hacyc⟩

/-- **Second pass with an uncored elementary output from the first pass** (X 7464–7468):
a family of second-pass `FourHalfTwistPassData` over `FreeRetract pt` at level `n` together
with a uniform sweep upper bound (`UniformSweepBound`) yields `GeometricPassFamily`. -/
theorem GeometricPassFamily.ofFourHalfTwist {G : PageTestGeometry R pt}
    {base : ℤ → R.LeftModule → Prop} {n : ℤ} {M : R.LeftModule}
    (X : Type) (test : X → R.LeftModule) (x₀ : X) (hx₀ : test x₀ = M)
    (hbound : UniformSweepBound G test)
    (step : ∀ x, ∃ x', Nonempty (FourHalfTwistPassData G base n (test x) (test x'))) :
    GeometricPassFamily G base n M := by
  refine ⟨X, test, x₀, hx₀, hbound, fun x => ?_⟩
  obtain ⟨x', ⟨D⟩⟩ := step x
  exact ⟨x', D.toGeometricPassTable⟩

/-- **Complete Section X:11.5 two-intersection pass inputs** (X 7153–7468):
splits the base case `(nodeInt l).1 ≤ 2 ∧ (nodeInt l).2 ≤ 2` into its three geometric regimes:
* `zeroZero`: width `(0, 0)`, discharged directly from `FreeRetract pt 0` (Lemma X:11.3(1));
* `singlePass`: one page disjoint from its node and the other carrying a pass, discharged from
  `FourHalfTwistPassData` over `FreeRetract pt`;
* `doublePass`: both pages carrying a pass, discharged from `FourHalfTwistPassData` over
  `geometricTwoPassBase G (FreeRetract pt)`. -/
structure TwoIntersectionPassInputs (G : PageTestGeometry R pt) where
  /-- Width `(0, 0)`: both page generators are disjoint from their nodes (X 7184–7189). -/
  zeroZero : ∀ (l : G.Label), (G.nodeInt l).1 = 0 → (G.nodeInt l).2 = 0 →
    ∀ a : l.Relift, FreeRetract pt 0 (G.test a.val)
  /-- Single pass: one page disjoint from its node, the other meeting its node positively
  (at most twice, X 7190–7456). -/
  singlePass : ∀ (l : G.Label), (G.nodeInt l).1 ≤ 2 → (G.nodeInt l).2 ≤ 2 →
    ((G.nodeInt l).1 = 0 ∧ 0 < (G.nodeInt l).2) ∨ (0 < (G.nodeInt l).1 ∧ (G.nodeInt l).2 = 0) →
    ∀ a : l.Relift, ∃ a' : l.Relift,
      Nonempty (FourHalfTwistPassData G (FreeRetract pt) 0 (G.test a.val) (G.test a'.val))
  /-- Double pass: both pages meet their nodes positively (at most twice each, X 7457–7468). -/
  doublePass : ∀ (l : G.Label), (G.nodeInt l).1 ≤ 2 → (G.nodeInt l).2 ≤ 2 →
    0 < (G.nodeInt l).1 → 0 < (G.nodeInt l).2 →
    ∀ a : l.Relift, ∃ a' : l.Relift,
      Nonempty (FourHalfTwistPassData G (geometricTwoPassBase G (FreeRetract pt)) 0
        (G.test a.val) (G.test a'.val))

/-- **Discharge the `pass` field of `GeometricSupportInputs G`** from
`TwoIntersectionPassInputs G` (Section X:11.5, X 7153–7468). -/
theorem TwoIntersectionPassInputs.pass {G : PageTestGeometry R pt}
    (I : TwoIntersectionPassInputs G) (l : G.Label)
    (h1 : (G.nodeInt l).1 ≤ 2) (h2 : (G.nodeInt l).2 ≤ 2) (a : l.Relift) :
    ∃ a' : l.Relift,
      GeometricPassTable G (geometricTwoPassBase G (FreeRetract pt)) 0
        (G.test a.val) (G.test a'.val) := by
  by_cases hz1 : (G.nodeInt l).1 = 0
  · by_cases hz2 : (G.nodeInt l).2 = 0
    · exact ⟨a, GeometricPassTable.ofFreeRetract (fun _ _ h => Or.inl h) (I.zeroZero l hz1 hz2 a)⟩
    · obtain ⟨a', ⟨D⟩⟩ := I.singlePass l h1 h2 (Or.inl ⟨hz1, Nat.pos_of_ne_zero hz2⟩) a
      exact ⟨a', D.toGeometricPassTable.mono_base fun _ _ h => Or.inl h⟩
  · by_cases hz2 : (G.nodeInt l).2 = 0
    · obtain ⟨a', ⟨D⟩⟩ := I.singlePass l h1 h2 (Or.inr ⟨Nat.pos_of_ne_zero hz1, hz2⟩) a
      exact ⟨a', D.toGeometricPassTable.mono_base fun _ _ h => Or.inl h⟩
    · obtain ⟨a', ⟨D⟩⟩ := I.doublePass l h1 h2 (Nat.pos_of_ne_zero hz1) (Nat.pos_of_ne_zero hz2) a
      exact ⟨a', D.toGeometricPassTable⟩

end PassAssembly

end PageCalculation

end ExoticS4
