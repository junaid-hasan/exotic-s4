/-
Paper X, Lemmas 11.4 and 11.5 (X 7022–7152):
1. Auxiliary slope `Z = (1, 1)` perverse bound in `[-1, 1]` (X 7089–7112).
2. Two-order crossing triangle lower bound for `X(V^{⊗n})` (X 7113–7121), discharging
   `TubeReduction.power_bound`.
3. Exterior `(3, 1)` slope reduction (X 7135–7146).
4. Characteristic-zero bottom-layer socle extraction from top-weight multiplicity one and
   vanishing of `Ext^1` in quantum degree zero (X 7022–7060).
-/
module

public import ExoticS4.Paper.PageEstimate.SupportDerivation

/-!
# Exceptional-tube bounds (Lemma X:11.5) and bottom-layer socle extraction (Lemma X:11.4)

`PageEstimate/SupportDerivation.lean` (`TubeReduction`) and `Heart/PageSupportAssembly.lean`
(`CubeTubeReduction`) assume the perverse lower bound `power_bound` for `X(V^{⊗n})⟨-b⟩` and the
bottom-layer socle inclusion `socle`/`hsocle` as hypotheses, and only treat longitude-parallel
closures. This file proves the remaining algebraic arguments of Lemmas X:11.4 and X:11.5:

1. **Opposite crossing triangles (`GComplex.cohGE_of_opposite_triangles`, X 7113–7121)**:
   * Given two complexes `X, Y` bounded below in `δ`, two complexes `S₁, S₂` with `CohGE d`,
     and opposite triangles `X → S₁ → Y` and `Y → S₂ → X`, both `X` and `Y` satisfy `CohGE d`.
   * Applied to placing a longitude and `Z = (1, 1)` outside `V^{⊗n}` in both radial orders,
     this discharges `TubeReduction.power_bound` once `S₁` and `S₂` have lower bound `-1`.
2. **Auxiliary slope `Z = (1, 1)` (`AuxSlopeInputs`, `AuxSlopeInputs.bound`, X 7089–7112)**:
   * By strong induction on width `w : ι → ℕ`, using finite perverse truncations
     (`SimpleFiltration.exists_sorted`) and annular adjunction (`Z` with reversed orientation is
     self-adjoint with zero shift), `Z(L μ)` lies in perverse degrees `[-1, 1]`: both
     `Hom(Z(L μ), L ν)` and `Hom(L ν, Z(L μ))` satisfy `CohGE (-1)`.
3. **Exterior `(3, 1)` slope (`Slope31Inputs`, `Slope31Inputs.series`, X 7135–7146)**:
   * Rotating the single positive crossing triangle between `X(long(A))`, `(3, 1)(A)`, and `Z(A)`
     raises the lower bound of `Z(A)` from `-1` to `0`, generating `(3, 1)(A)` with shifts `δ ≥ 0`
     from elementary systems.
4. **Characteristic-zero bottom-layer socle extraction (`bottomLayer_Hdeg_ne_bot`,
   `bottomLayer_simpleSocle`, `bottomLayer_unitSocle`, X 7022–7060)**:
   * From a sorted filtration of the bottom quantum layer `B` in which `(μ₀, -b₀, b₀)` occurs
     with multiplicity `1` (as proved by `StagedFiltration.bottomLayer_top_multiplicity_one`)
     together with vanishing of `Ext^1` in quantum degree zero (`H^{1,0}(Hom(L ν, L μ₀)) = 0` for
     `ν ≠ μ₀`, Weyl complete reducibility in characteristic zero), `(B.obj (L μ₀)).Hdeg (-b₀) b₀`
     is nonzero. Yoneda (`B.ofShiftedElement` / `B.ofElement`) then produces the required
     `δ = 0`-injective socle map into `B`.
-/

@[expose] public noncomputable section

namespace ExoticS4

open GComplex DGCat

/-! ### 1. Opposite crossing triangles (X 7113–7121) -/

section OppositeTriangles

variable {k : Type} [Field k]

/-- **Two-order crossing-triangle lower bound** (X 7113–7121): "If `a < -1` were the lowest
perverse degree reached by either smoothing, take the order where a smoothing attaining `a` is
later. Its cohomology at `a` injects into that of the stack since the earlier smoothing vanishes
at `a - 1`. This is impossible."

If `X` and `Y` are bounded below in `δ` and fit into opposite triangles `X → S₁ → Y` and
`Y → S₂ → X` with `S₁.CohGE d` and `S₂.CohGE d`, then both `X` and `Y` satisfy `CohGE d`. -/
theorem GComplex.cohGE_of_opposite_triangles {X Y S₁ S₂ : GComplex k} {d m₀ : ℤ}
    (f₁ : GComplex.Hom X S₁) (hY₁ : QuasiIsomorphic Y (GComplex.cone f₁))
    (f₂ : GComplex.Hom Y S₂) (hX₂ : QuasiIsomorphic X (GComplex.cone f₂))
    (hS₁ : S₁.CohGE d) (hS₂ : S₂.CohGE d) (hX₀ : X.CohGE m₀) (hY₀ : Y.CohGE m₀) :
    X.CohGE d ∧ Y.CohGE d := by
  have step : ∀ m : ℤ, m < d → X.CohGE m → Y.CohGE m → X.CohGE (m + 1) ∧ Y.CohGE (m + 1) := by
    intro m hm hXm hYm
    have hC₁ : (GComplex.cone f₁).CohGE m := GComplex.CohGE.of_quasiIsomorphic hY₁ hYm
    have hC₂ : (GComplex.cone f₂).CohGE m := GComplex.CohGE.of_quasiIsomorphic hX₂ hXm
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rcases lt_or_eq_of_le (show j ≤ m by omega) with hlt | rfl
      · exact hXm j hlt
      · rw [eq_bot_iff]
        intro ξ hξ
        have hf0 : f₁.mapH ξ = 0 := by
          have hm' := f₁.mapH_mem_Hδ hξ
          rw [hS₁ j hm, Submodule.mem_bot] at hm'
          exact hm'
        exact (Submodule.mem_bot k).2 (GComplex.injective_of_cone_cohGE f₁ hC₁ ξ hξ hf0)
    · rcases lt_or_eq_of_le (show j ≤ m by omega) with hlt | rfl
      · exact hYm j hlt
      · rw [eq_bot_iff]
        intro ξ hξ
        have hf0 : f₂.mapH ξ = 0 := by
          have hm' := f₂.mapH_mem_Hδ hξ
          rw [hS₂ j hm, Submodule.mem_bot] at hm'
          exact hm'
        exact (Submodule.mem_bot k).2 (GComplex.injective_of_cone_cohGE f₂ hC₂ ξ hξ hf0)
  have iter : ∀ n : ℕ, m₀ + n ≤ d → X.CohGE (m₀ + n) ∧ Y.CohGE (m₀ + n) := by
    intro n
    induction n with
    | zero => intro _; simpa using And.intro hX₀ hY₀
    | succ n ih =>
      intro hle
      obtain ⟨hXn, hYn⟩ := ih (by omega)
      have ⟨hX', hY'⟩ := step (m₀ + n) (by omega) hXn hYn
      exact ⟨by rwa [Nat.cast_succ, ← add_assoc], by rwa [Nat.cast_succ, ← add_assoc]⟩
  rcases le_or_gt d m₀ with hle | hlt
  · exact ⟨hX₀.mono hle, hY₀.mono hle⟩
  · have hn : m₀ + ((d - m₀).toNat : ℤ) = d := by omega
    simpa only [hn] using iter (d - m₀).toNat hn.le

/-- Any object whose Yoneda module admits a finite `SimpleFiltration` is bounded below in `δ`
on maps to every simple `L μ`. -/
theorem DGCat.SimpleFiltration.exists_cohGE {P : DGCat k} {ι : Type} {L : ι → P.Obj}
    (S : P.SimpleLabels L) {l : Multiset (ShiftLabel ι)} {e : ℤ} {M : P.LeftModule}
    (F : SimpleFiltration L false l e M) :
    ∃ m₀ : ℤ, ∀ μ, (M.obj (L μ)).CohGE m₀ := by
  obtain ⟨_, e', F', _⟩ := F.exists_sorted S
  exact ⟨e', F'.cohGE S⟩

/-- **Categorical two-order crossing-triangle bound** (X 7113–7121): given two smoothings
`A_smooth` (`X(V^{⊗n})`) and `B_smooth` (`meridian(V^{⊗n})`) with finite `SimpleFiltration`s
fitting into opposite triangles with two stacks `S₁, S₂` of perverse lower bound `d` (in
particular `d = -1`), both smoothings satisfy `CohGE d` on maps to all simples. -/
theorem cohGE_of_opposite_triangles_obj {A : DGCat k} {ι : Type} {L : ι → A.Obj}
    (S : A.SimpleLabels L) {A_smooth B_smooth S₁ S₂ : A.Obj} {d : ℤ}
    (hS₁ : ∀ μ, (A.Hom S₁ (L μ)).CohGE d) (hS₂ : ∀ μ, (A.Hom S₂ (L μ)).CohGE d)
    {lA lB : Multiset (ShiftLabel ι)} {eA eB : ℤ}
    (FA : SimpleFiltration L false lA eA (A.yoneda A_smooth))
    (FB : SimpleFiltration L false lB eB (A.yoneda B_smooth))
    (u₁ : (A.Hom S₁ A_smooth).V) (hu₁ : (A.Hom S₁ A_smooth).d u₁ = 0)
    (hdeg₁ : u₁ ∈ (A.Hom S₁ A_smooth).deg 0 0)
    (hcone₁ : ∀ μ, QuasiIsomorphic (A.Hom B_smooth (L μ))
      ((LeftModule.cone ((A.yoneda S₁).ofElement A_smooth u₁ hu₁ hdeg₁)).obj (L μ)))
    (u₂ : (A.Hom S₂ B_smooth).V) (hu₂ : (A.Hom S₂ B_smooth).d u₂ = 0)
    (hdeg₂ : u₂ ∈ (A.Hom S₂ B_smooth).deg 0 0)
    (hcone₂ : ∀ μ, QuasiIsomorphic (A.Hom A_smooth (L μ))
      ((LeftModule.cone ((A.yoneda S₂).ofElement B_smooth u₂ hu₂ hdeg₂)).obj (L μ))) :
    (∀ μ, (A.Hom A_smooth (L μ)).CohGE d) ∧ (∀ μ, (A.Hom B_smooth (L μ)).CohGE d) := by
  obtain ⟨mA, hmA⟩ := FA.exists_cohGE S
  obtain ⟨mB, hmB⟩ := FB.exists_cohGE S
  have hboth : ∀ μ, (A.Hom A_smooth (L μ)).CohGE d ∧ (A.Hom B_smooth (L μ)).CohGE d := fun μ =>
    GComplex.cohGE_of_opposite_triangles
      (((A.yoneda S₁).ofElement A_smooth u₁ hu₁ hdeg₁).app (L μ)) (hcone₁ μ)
      (((A.yoneda S₂).ofElement B_smooth u₂ hu₂ hdeg₂).app (L μ)) (hcone₂ μ)
      (hS₁ μ) (hS₂ μ) ((hmA μ).mono (min_le_left mA mB)) ((hmB μ).mono (min_le_right mA mB))
  exact ⟨fun μ => (hboth μ).1, fun μ => (hboth μ).2⟩

/-- Shifting a complex of `CohGE d` by `⟨a, b⟩` yields `CohGE (d + a + b)`: in particular,
undoing the through shift `b` with `δ(b) = -1` raises `CohGE (-1)` on `X(V^{⊗n})` to
`CohGE 0` on `power n = X(V^{⊗n})⟨-b⟩` (X 7120–7131). -/
theorem cohGE_of_bishift_quasiIso {A : DGCat k} {X Y : A.Obj} {a b d : ℤ}
    (shift : ((A.yoneda X).bishift a b).Hom (A.yoneda Y))
    (hshift : ∀ c, (shift.app c).QuasiIso) {c : A.Obj} (hX : (A.Hom X c).CohGE d) :
    (A.Hom Y c).CohGE (d + a + b) := by
  intro m hm
  refine iSup_eq_bot.mpr fun h => ?_
  rw [(hshift c).bishift_Hdeg_eq_bot_iff h (m - h)]
  exact hX.Hdeg_eq_bot (by omega)

end OppositeTriangles

/-! ### 2. Auxiliary slope `Z = (1, 1)` perverse bound in `[-1, 1]` (X 7089–7112) -/

section AuxSlope

variable {k : Type} [Field k]

/-- If an unsorted `SimpleFiltration` of `M` has vanishing cohomology `(M.obj (L t.1)).Hdeg t.2.1
t.2.2 = ⊥` at every factor `t` of degree `< n`, then `(M.obj (L μ)).CohGE n` holds for every
simple `L μ` (used for the auxiliary slope `Z = (1, 1)`, X 7105–7112). -/
theorem DGCat.SimpleFiltration.cohGE_of_low_factor_Hdeg {P : DGCat k} {ι : Type} {L : ι → P.Obj}
    (S : P.SimpleLabels L) {l : Multiset (ShiftLabel ι)} {e : ℤ} {M : P.LeftModule}
    (F : SimpleFiltration L false l e M) {n : ℤ}
    (hlow : ∀ t ∈ l, t.deg < n → (M.obj (L t.1)).Hdeg t.2.1 t.2.2 = ⊥) :
    ∀ μ, (M.obj (L μ)).CohGE n := by
  obtain ⟨l', e', F', hmem⟩ := F.exists_sorted S
  have hge : ∀ (l₁ : Multiset (ShiftLabel ι)) (e₁ : ℤ) (N : P.LeftModule)
      (F₁ : SimpleFiltration L true l₁ e₁ N),
      (∀ t ∈ l₁, t.deg < n → (N.obj (L t.1)).Hdeg t.2.1 t.2.2 = ⊥) →
      ∀ μ, (N.obj (L μ)).CohGE n := by
    intro l₁ e₁ N F₁
    induction F₁ with
    | zero h => intro _ μ; exact (h (L μ)).cohGE n
    | @step e₁ N l₁ t ψ ht hQ _ =>
      intro hlow₁ μ
      rcases le_or_gt n e₁ with hle | hlt
      · exact ((SimpleFiltration.step t ψ ht hQ).cohGE S μ).mono hle
      · exfalso
        have hid : (P.Hom (L t.1) (L t.1)).cls (P.id (L t.1)) (P.id_closed (L t.1)) ∈
            ((shiftedSimple L t).obj (L t.1)).Hdeg t.2.1 t.2.2 :=
          GComplex.cls_mem_Hdeg _ _ (P.id_mem_bishift (L t.1) t.2.1 t.2.2)
        have hz := (ψ.app (L t.1)).mapH_mem_Hdeg hid
        have hte : t.deg = e₁ := ht rfl
        have hlt' : t.deg < n := hte.symm ▸ hlt
        rw [hlow₁ t (Multiset.mem_cons_self t l₁) hlt', Submodule.mem_bot] at hz
        have hd : t.deg = t.2.1 + t.2.2 := rfl
        exact S.id_ne_zero t.1 ((ψ.app (L t.1)).eq_zero_of_cone_Hdeg
          ((hQ.cohGE S t.1).Hdeg_eq_bot (by omega)) hid hz)
    | mono _ _ ih => exact ih
  exact hge l' e' M F' (fun t ht hlt => hlow t (hmem t ht) hlt)

/-- **Inputs for the auxiliary slope `Z = (1, 1)` estimate of Lemma X:11.5** (X 7089–7112).
`A` is the tube dg category, `A_op` is its opposite dg category (with `hom_op` identifying
`A_op.Hom (opObj a) (opObj b)` with `A.Hom b a`), `L` are the simples indexed by `ι` with
longitudinal width `width : ι → ℕ`, and `auxObj ε ν` is `L ν` surrounded by `Z = (1, 1)` in
orientation `ε : o`. Annular reflection reverses orientation (`rev`) with zero shift and gives
the self-adjunction `adj`. -/
structure AuxSlopeInputs (A A_op : DGCat k) {ι o : Type} (L : ι → A.Obj) where
  /-- Object map `A → A_op`. -/
  opObj : A.Obj → A_op.Obj
  /-- Opposite Hom identification `A_op.Hom (opObj a) (opObj b) ≃_qi A.Hom b a`. -/
  hom_op : ∀ a b, QuasiIsomorphic (A_op.Hom (opObj a) (opObj b)) (A.Hom b a)
  /-- Proposition X:7.2(2) in `A`. -/
  simples : A.SimpleLabels L
  /-- Proposition X:7.2(2) in `A_op`. -/
  simples_op : A_op.SimpleLabels (fun μ => opObj (L μ))
  /-- Longitudinal width of each simple `L μ`. -/
  width : ι → ℕ
  /-- `auxObj ε ν` is `L ν` surrounded by `Z = (1, 1)` in orientation `ε`. -/
  auxObj : o → ι → A.Obj
  /-- Orientation reversal of `Z = (1, 1)` under annular reflection (X 7109–7110). -/
  rev : o → o
  rev_rev : ∀ ε, rev (rev ε) = ε
  /-- Annular adjunction for `Z` with zero endpoint shift (X 7109–7110). -/
  adj : ∀ ε μ ν, QuasiIsomorphic (A.Hom (auxObj ε ν) (L μ)) (A.Hom (L ν) (auxObj (rev ε) μ))
  /-- Tilting/crossing-resolution filtration of `A.yoneda (auxObj ε ν)`: every factor of
  perverse degree `< -1` has strictly smaller width than `L ν` (X 7091–7106). -/
  to_filt : ∀ ε ν, ∃ (l : Multiset (ShiftLabel ι)) (e : ℤ),
    SimpleFiltration L false l e (A.yoneda (auxObj ε ν)) ∧
      ∀ t ∈ l, t.deg < -1 → width t.1 < width ν
  /-- Tilting/crossing-resolution filtration of `A_op.yoneda (opObj (auxObj ε ν))`: every factor
  of dual perverse degree `< -1` (i.e. perverse degree `> 1`) has strictly smaller width than
  `L ν` (X 7091–7108). -/
  from_filt : ∀ ε ν, ∃ (l : Multiset (ShiftLabel ι)) (e : ℤ),
    SimpleFiltration (fun μ => opObj (L μ)) false l e (A_op.yoneda (opObj (auxObj ε ν))) ∧
      ∀ t ∈ l, t.deg < -1 → width t.1 < width ν

/-- **Lemma X:11.5, auxiliary slope estimate** (X 7089–7112): for every orientation `ε` and
simple `L ν`, `Z(L ν)` lies in perverse degrees `[-1, 1]`, i.e., both `Hom(Z(L ν), L μ)` and
`Hom(L μ, Z(L ν))` have cohomology supported in `δ ≥ -1`. -/
theorem AuxSlopeInputs.bound {A A_op : DGCat k} {ι o : Type} {L : ι → A.Obj}
    (I : AuxSlopeInputs A A_op L) (ε : o) (ν μ : ι) :
    (A.Hom (I.auxObj ε ν) (L μ)).CohGE (-1) ∧ (A.Hom (L μ) (I.auxObj ε ν)).CohGE (-1) := by
  have main : ∀ n : ℕ, ∀ (ε : o) (ν : ι), I.width ν = n →
      (∀ μ, (A.Hom (I.auxObj ε ν) (L μ)).CohGE (-1)) ∧
      (∀ μ, (A.Hom (L μ) (I.auxObj ε ν)).CohGE (-1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ε ν hν
      constructor
      · obtain ⟨l, e, F, hsmall⟩ := I.to_filt ε ν
        refine F.cohGE_of_low_factor_Hdeg I.simples fun t ht hlt => ?_
        have hltw : I.width t.1 < n := hν ▸ hsmall t ht hlt
        have hIH : (A.Hom (L ν) (I.auxObj (I.rev ε) t.1)).CohGE (-1) :=
          (ih (I.width t.1) hltw (I.rev ε) t.1 rfl).2 ν
        have hcoh : (A.Hom (I.auxObj ε ν) (L t.1)).CohGE (-1) := by
          obtain ⟨Z, f, g, hf, hg⟩ := I.adj ε t.1 ν
          exact GComplex.CohGE.of_quasiIsomorphic ⟨Z, g, f, hg, hf⟩ hIH
        exact hcoh.Hdeg_eq_bot hlt
      · intro μ
        have hop : ∀ μ', (A_op.Hom (I.opObj (I.auxObj ε ν)) (I.opObj (L μ'))).CohGE (-1) := by
          obtain ⟨l, e, F, hsmall⟩ := I.from_filt ε ν
          refine F.cohGE_of_low_factor_Hdeg I.simples_op fun t ht hlt => ?_
          have hltw : I.width t.1 < n := hν ▸ hsmall t ht hlt
          have hIH : (A.Hom (I.auxObj (I.rev ε) t.1) (L ν)).CohGE (-1) :=
            (ih (I.width t.1) hltw (I.rev ε) t.1 rfl).1 ν
          have hadj : QuasiIsomorphic (A.Hom (I.auxObj (I.rev ε) t.1) (L ν))
              (A.Hom (L t.1) (I.auxObj ε ν)) := by
            simpa only [I.rev_rev ε] using I.adj (I.rev ε) ν t.1
          have hA : (A.Hom (L t.1) (I.auxObj ε ν)).CohGE (-1) :=
            GComplex.CohGE.of_quasiIsomorphic hadj hIH
          have hAop : (A_op.Hom (I.opObj (I.auxObj ε ν)) (I.opObj (L t.1))).CohGE (-1) := by
            obtain ⟨Z, f, g, hf, hg⟩ := I.hom_op (I.auxObj ε ν) (L t.1)
            exact GComplex.CohGE.of_quasiIsomorphic ⟨Z, g, f, hg, hf⟩ hA
          exact hAop.Hdeg_eq_bot hlt
        exact GComplex.CohGE.of_quasiIsomorphic (I.hom_op (I.auxObj ε ν) (L μ)) (hop μ)
  have h := main (I.width ν) ε ν rfl
  exact ⟨h.1 μ, h.2 μ⟩

end AuxSlope

/-! ### 3. Exterior `(3, 1)` slope reduction (X 7135–7146) -/

section Slope31

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}
  {G : PageCalculation.PageTestGeometry R pt} {Tmod : R.RightModule}

open PageCalculation

/-- **Lemma X:11.5, the `(3, 1)` slope** (X 7135–7146): "Place a longitude around the pure input
and `X` outside the longitude... The sum slope `(3, 1)` is therefore the later smoothing and `Z`
the earlier one, both with `δ`-shift zero... Applying generation inside the outer regular fiber
treats the stack. Rotating the triangle raises the earlier smoothing's lower bound to
`-1 + 1 = 0`. Apply generation to its simple factors. This proves the assertion with the exterior
slope." -/
theorem slope31_series {A : DGCat k} {place : A.DGFunctor G.C} {ι : Type} {L : ι → A.Obj}
    {base : ℤ → R.LeftModule → Prop} (S : A.SimpleLabels L)
    (simple : ℕ → ι)
    (hgen : ∀ m, Series (ShiftedBase Tmod base) 0
      (vacuumHom G.vacuum (place.obj (L (simple m)))))
    {X_long slope31 : A.Obj}
    (hX_long : Series (ShiftedBase Tmod base) 0 (vacuumHom G.vacuum (place.obj X_long)))
    (u : (A.Hom X_long slope31).V) (hu : (A.Hom X_long slope31).d u = 0)
    (hdeg : u ∈ (A.Hom X_long slope31).deg 0 0)
    {lZ : Multiset (ShiftLabel ι)} {eZ : ℤ}
    (FZ : SimpleFiltration L false lZ eZ
      (LeftModule.cone ((A.yoneda X_long).ofElement slope31 u hu hdeg)))
    (hlZ : ∀ x ∈ lZ, ∃ m, x.1 = simple m)
    (hZ_bound : ∀ μ, ((LeftModule.cone ((A.yoneda X_long).ofElement slope31 u hu hdeg)).obj
      (L μ)).CohGE (-1)) :
    Series (ShiftedBase Tmod base) 0 (vacuumHom G.vacuum (place.obj slope31)) := by
  have hPF : PlacedFiltration G place L (ShiftedBase Tmod base) u hu hdeg := by
    refine PlacedFiltration.of_simpleFiltration S FZ fun x hx => ?_
    obtain ⟨m, hxm⟩ := hlZ x hx
    have h := hgen m
    rw [← hxm] at h
    exact Series.transfer_bishift_yoneda G.vacuum place (L x.1) x.2.1 x.2.2 h
  have hcone : Series (ShiftedBase Tmod base) (-1)
      (LeftModule.cone (placedMap G place u hu hdeg)) :=
    hPF.series S hZ_bound
  exact Series.fiber (placedMap G place u hu hdeg) hX_long
    (Series.mono (show (0 : ℤ) - 1 ≤ -1 by omega) hcone)

end Slope31

/-! ### 4. Characteristic-zero bottom-layer socle extraction (Lemma X:11.4, X 7022–7060) -/

section SocleExtraction

variable {k : Type} [Field k] {P : DGCat k} {ι : Type} {L : ι → P.Obj}

/-- Exactness on cohomology at the middle term of `A → B → cone f` in a single bidegree `(h, q)`:
if `H^{h,q}(A) = 0` and `H^{h+1,q}(A) = 0`, then `H^{h,q}(B) = 0 ↔ H^{h,q}(cone f) = 0`. -/
private theorem cone_Hdeg_eq_bot_iff {A B : GComplex k} (f : GComplex.Hom A B) {h q : ℤ}
    (hA0 : A.Hdeg h q = ⊥) (hA1 : A.Hdeg (h + 1) q = ⊥) :
    B.Hdeg h q = ⊥ ↔ (GComplex.cone f).Hdeg h q = ⊥ := by
  constructor
  · intro hB
    rw [eq_bot_iff]
    intro ξ hξ
    obtain ⟨⟨a, b⟩, hcl, hdeg, rfl⟩ := (GComplex.cone f).exists_cls_of_mem_Hdeg hξ
    obtain ⟨ha, hb⟩ := (GComplex.mem_cone_deg f).1 hdeg
    have hcl' := hcl
    rw [GComplex.cone_d_apply] at hcl'
    have hda : A.d a = 0 := neg_eq_zero.mp (congrArg Prod.fst hcl')
    have hfa : A.cls a hda = 0 := by
      have hm : A.cls a hda ∈ A.Hdeg (h + 1) q := GComplex.cls_mem_Hdeg A hda ha
      rw [hA1, Submodule.mem_bot] at hm
      exact hm
    obtain ⟨a₀, ha₀⟩ := (A.cls_eq_zero_iff_exists a hda).1 hfa
    obtain ⟨a', ha'deg, ha'⟩ := A.exists_primitive_of_mem_deg ha a₀ ha₀
    have hdb : B.d (b + f.f a') = 0 := by
      rw [map_add, ← f.comm_apply, ha', add_comm]
      exact congrArg Prod.snd hcl'
    have hbdeg : b + f.f a' ∈ B.deg h q :=
      add_mem hb (f.deg_le h q (by simpa only [add_sub_cancel_right] using ha'deg))
    have hcb : B.cls (b + f.f a') hdb = 0 := by
      have hm : B.cls (b + f.f a') hdb ∈ B.Hdeg h q := GComplex.cls_mem_Hdeg B hdb hbdeg
      rw [hB, Submodule.mem_bot] at hm
      exact hm
    obtain ⟨b', hb'⟩ := (B.cls_eq_zero_iff_exists _ hdb).1 hcb
    rw [Submodule.mem_bot]
    refine ((GComplex.cone f).cls_eq_zero_iff_exists _ hcl).2 ⟨(-a', b'), ?_⟩
    rw [GComplex.cone_d_apply, map_neg, neg_neg, ha', map_neg, hb']
    exact Prod.ext rfl (by abel_nf)
  · intro hC
    exact f.Hdeg_eq_bot_of_cone hA0 hC

/-- **Characteristic-zero bottom-layer nonvanishing** (Lemma X:11.4, X 7022–7060):
let `B` have a sorted `SimpleFiltration` whose factors all have `0 ≤ t.deg` and `t.2.2 = b₀`,
in which `(μ₀, -b₀, b₀)` occurs once and is the only factor with simple index `μ₀`. If
`Ext^1` in quantum degree zero from every other `δ = 0` factor to `L μ₀` vanishes (Weyl
complete reducibility in characteristic zero), then `(B.obj (L μ₀)).Hdeg (-b₀) b₀ ≠ ⊥`. -/
theorem DGCat.SimpleFiltration.bottomLayer_Hdeg_ne_bot [DecidableEq ι] (S : P.SimpleLabels L)
    {lB : Multiset (ShiftLabel ι)} {eB b₀ : ℤ} {B : P.LeftModule}
    (FB : SimpleFiltration L true lB eB B) (μ₀ : ι)
    (hdegq : ∀ t ∈ lB, 0 ≤ t.deg ∧ t.2.2 = b₀)
    (huniq : ∀ t ∈ lB, t.1 = μ₀ → t = (μ₀, -b₀, b₀))
    (hcount : lB.count (μ₀, -b₀, b₀) = 1)
    (hext : ∀ t ∈ lB, t.1 ≠ μ₀ → t.deg = 0 → (P.Hom (L t.1) (L μ₀)).Hdeg 1 0 = ⊥) :
    (B.obj (L μ₀)).Hdeg (-b₀) b₀ ≠ ⊥ := by
  induction FB with
  | zero _ => simp at hcount
  | mono _ _ ih => exact ih hdegq huniq hcount hext
  | @step e M l t ψ ht hQ ih =>
    by_cases hteq : t = (μ₀, -b₀, b₀)
    · subst hteq
      have hnotmem : ∀ x ∈ l, x.1 ≠ μ₀ := by
        intro x hx hxμ
        have hxeq : x = (μ₀, -b₀, b₀) := huniq x (Multiset.mem_cons_of_mem hx) hxμ
        rw [Multiset.count_cons_self] at hcount
        have hzero : l.count (μ₀, -b₀, b₀) = 0 := by omega
        exact Multiset.count_eq_zero.1 hzero (hxeq ▸ hx)
      have hQbot : ((LeftModule.cone ψ).obj (L μ₀)).Hdeg (-b₀ - 1) b₀ = ⊥ := by
        refine hQ.Hdeg_eq_bot (L μ₀) fun x hx => ?_
        have hx' := hdegq x (Multiset.mem_cons_of_mem hx)
        have hxd : x.deg = x.2.1 + x.2.2 := rfl
        change (P.Hom (L x.1) (L μ₀)).Hdeg (-b₀ - 1 - x.2.1) (b₀ - x.2.2) = ⊥
        exact (S.lower x.1 μ₀).Hdeg_eq_bot (by omega)
      intro hbot
      have hid : (P.Hom (L μ₀) (L μ₀)).cls (P.id (L μ₀)) (P.id_closed (L μ₀)) ∈
          ((shiftedSimple L (μ₀, -b₀, b₀)).obj (L μ₀)).Hdeg (-b₀) b₀ :=
        GComplex.cls_mem_Hdeg _ _ (P.id_mem_bishift (L μ₀) (-b₀) b₀)
      have hz := (ψ.app (L μ₀)).mapH_mem_Hdeg hid
      rw [hbot, Submodule.mem_bot] at hz
      exact S.id_ne_zero μ₀ ((ψ.app (L μ₀)).eq_zero_of_cone_Hdeg hQbot hid hz)
    · have htne : t.1 ≠ μ₀ := fun hμ => hteq (huniq t (Multiset.mem_cons_self t l) hμ)
      have htd : 0 ≤ t.deg ∧ t.2.2 = b₀ := hdegq t (Multiset.mem_cons_self t l)
      have htd_def : t.deg = t.2.1 + t.2.2 := rfl
      have hS0 : ((shiftedSimple L t).obj (L μ₀)).Hdeg (-b₀) b₀ = ⊥ := by
        change (P.Hom (L t.1) (L μ₀)).Hdeg (-b₀ - t.2.1) (b₀ - t.2.2) = ⊥
        rcases eq_or_lt_of_le htd.1 with h0 | hpos
        · have he1 : -b₀ - t.2.1 = 0 := by omega
          have he2 : b₀ - t.2.2 = 0 := by omega
          rw [he1, he2]
          exact S.orthogonal t.1 μ₀ htne
        · exact (S.lower t.1 μ₀).Hdeg_eq_bot (by omega)
      have hS1 : ((shiftedSimple L t).obj (L μ₀)).Hdeg (-b₀ + 1) b₀ = ⊥ := by
        change (P.Hom (L t.1) (L μ₀)).Hdeg (-b₀ + 1 - t.2.1) (b₀ - t.2.2) = ⊥
        have he2 : b₀ - t.2.2 = 0 := by omega
        rw [he2]
        by_cases h0 : t.deg = 0
        · have he1 : -b₀ + 1 - t.2.1 = 1 := by omega
          rw [he1]
          exact hext t (Multiset.mem_cons_self t l) htne h0
        · by_cases h1 : t.deg = 1
          · have he1 : -b₀ + 1 - t.2.1 = 0 := by omega
            rw [he1]
            exact S.orthogonal t.1 μ₀ htne
          · exact (S.lower t.1 μ₀).Hdeg_eq_bot (by omega)
      have hcount' : l.count (μ₀, -b₀, b₀) = 1 := by
        rwa [Multiset.count_cons_of_ne (Ne.symm hteq)] at hcount
      have hQne : ((LeftModule.cone ψ).obj (L μ₀)).Hdeg (-b₀) b₀ ≠ ⊥ :=
        ih (fun x hx => hdegq x (Multiset.mem_cons_of_mem hx))
          (fun x hx => huniq x (Multiset.mem_cons_of_mem hx)) hcount'
          (fun x hx => hext x (Multiset.mem_cons_of_mem hx))
      exact mt (cone_Hdeg_eq_bot_iff (ψ.app (L μ₀)) hS0 hS1).1 hQne

/-- **Characteristic-zero simple socle map into the bottom quantum layer** (Lemma X:11.4,
X 7022–7060): from `(B.obj (L μ₀)).Hdeg (-b₀) b₀ ≠ ⊥`, Yoneda constructs a morphism
`socle : (shiftedSimple L (μ₀, -b₀, b₀)).Hom B` whose image of the identity class of `L μ₀` is
nonzero, and which is therefore injective on `δ = 0` cohomology at every simple `L μ`. -/
theorem exists_simpleSocle_of_Hdeg_ne_bot (S : P.SimpleLabels L) {B : P.LeftModule}
    {μ₀ : ι} {b₀ : ℤ} (hne : (B.obj (L μ₀)).Hdeg (-b₀) b₀ ≠ ⊥) :
    ∃ socle : (shiftedSimple L (μ₀, -b₀, b₀)).Hom B,
      (socle.app (L μ₀)).mapH
        (((shiftedSimple L (μ₀, -b₀, b₀)).obj (L μ₀)).cls (P.id (L μ₀)) (P.id_closed (L μ₀))) ≠ 0 ∧
      ∀ μ, ∀ ξ ∈ ((shiftedSimple L (μ₀, -b₀, b₀)).obj (L μ)).Hδ 0,
        (socle.app (L μ)).mapH ξ = 0 → ξ = 0 := by
  have ⟨ξ₀, hξ₀mem, hξ₀ne⟩ : ∃ ξ₀ ∈ (B.obj (L μ₀)).Hdeg (-b₀) b₀, ξ₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (eq_bot_iff.2 fun ξ hξ => (Submodule.mem_bot k).2 (hall ξ hξ))
  obtain ⟨z, hz, hzdeg, hcls⟩ := (B.obj (L μ₀)).exists_cls_of_mem_Hdeg hξ₀mem
  let socle : (shiftedSimple L (μ₀, -b₀, b₀)).Hom B :=
    B.ofShiftedElement (L μ₀) (-b₀) b₀ z hz hzdeg
  have hunit : (socle.app (L μ₀)).mapH
      (((shiftedSimple L (μ₀, -b₀, b₀)).obj (L μ₀)).cls (P.id (L μ₀)) (P.id_closed (L μ₀))) =
      ξ₀ := by
    rw [GComplex.Hom.mapH_cls]
    exact (GComplex.cls_congr _ _ _ (B.id_act (L μ₀) z)).trans hcls
  refine ⟨socle, hunit.symm ▸ hξ₀ne, fun μ ξ hξ h0 => ?_⟩
  let ξ' : (P.Hom (L μ₀) (L μ)).H := ξ
  have hsub : ((shiftedSimple L (μ₀, -b₀, b₀)).obj (L μ)).Hδ 0 ≤
      (P.Hom (L μ₀) (L μ)).Hδ 0 := by
    refine iSup_le fun h => ?_
    change (P.Hom (L μ₀) (L μ)).Hdeg (h - -b₀) (0 - h - b₀) ≤ (P.Hom (L μ₀) (L μ)).Hδ 0
    exact (P.Hom (L μ₀) (L μ)).Hdeg_le_Hδ (by omega)
  have hξ' : ξ' ∈ (P.Hom (L μ₀) (L μ)).Hδ 0 := hsub hξ
  by_cases hμ : μ₀ = μ
  · subst hμ
    obtain ⟨c, hc⟩ := S.exists_smul_id μ₀ hξ'
    have hξeq : ξ = c • (((shiftedSimple L (μ₀, -b₀, b₀)).obj (L μ₀)).cls
        (P.id (L μ₀)) (P.id_closed (L μ₀))) := hc.symm
    rw [hξeq, map_smul, hunit] at h0
    rcases smul_eq_zero.1 h0 with rfl | h0'
    · rw [hξeq, zero_smul]
    · exact absurd h0' hξ₀ne
  · rw [S.Hδ_zero_eq_bot hμ, Submodule.mem_bot] at hξ'
    exact hξ'

/-- Specialization to `b₀ = 0`: produces `socle : (P.yoneda (L μ₀)).Hom B` directly with
`(socle.app (L μ₀)).mapH (cls (id (L μ₀))) ≠ 0`, matching the hypothesis of
`TubeReduction.ofSurgeryCube` (`PageSupportAssembly.lean`). -/
theorem exists_unitSocle_of_Hdeg_ne_bot {B : P.LeftModule} {μ₀ : ι}
    (hne : (B.obj (L μ₀)).Hdeg 0 0 ≠ ⊥) :
    ∃ socle : (P.yoneda (L μ₀)).Hom B,
      (socle.app (L μ₀)).mapH
        ((P.Hom (L μ₀) (L μ₀)).cls (P.id (L μ₀)) (P.id_closed (L μ₀))) ≠ 0 := by
  have ⟨ξ₀, hξ₀mem, hξ₀ne⟩ : ∃ ξ₀ ∈ (B.obj (L μ₀)).Hdeg 0 0, ξ₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (eq_bot_iff.2 fun ξ hξ => (Submodule.mem_bot k).2 (hall ξ hξ))
  obtain ⟨z, hz, hzdeg, hcls⟩ := (B.obj (L μ₀)).exists_cls_of_mem_Hdeg hξ₀mem
  refine ⟨B.ofElement (L μ₀) z hz hzdeg, ?_⟩
  rw [GComplex.Hom.mapH_cls]
  have hact : B.actL (L μ₀) (L μ₀) (P.id (L μ₀)) z = z := B.id_act (L μ₀) z
  exact ((GComplex.cls_congr _ _ _ hact).trans hcls).symm ▸ hξ₀ne

end SocleExtraction

end ExoticS4
