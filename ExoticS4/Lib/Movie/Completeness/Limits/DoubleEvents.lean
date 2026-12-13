module

public import ExoticS4.Lib.Movie.Completeness.Limits.DoublePoints

/-! # Limits of singular pairs and coincident critical levels (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets FlagFamily ProjectionRank BranchJet

variable {B : FlagFamily M} {s : ℝ} {p : M} {r : ℝ}
local notation "north" => ((0, 1) : V)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## Changing the order of the sheets in a stratum chart -/

section

namespace Chart

local notation "Tuple" => (ℝ × (Fin k → V))
variable {L : Set (ℝ × (Fin k → M))}

/-- Reordering stays inside the incidence set (F l.587–601). -/
def reorder (B : FlagFamily M) (σ : Equiv.Perm (Fin k)) :
    B.multiple k ≃ₜ B.multiple k where
  toFun x := ⟨(x.val.1, x.val.2 ∘ σ), x.property.1.comp σ.injective,
    fun _ _ => x.property.2 _ _⟩
  invFun x := ⟨(x.val.1, x.val.2 ∘ σ.symm), x.property.1.comp σ.symm.injective,
    fun _ _ => x.property.2 _ _⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (funext fun i => by simp))
  right_inv _ := Subtype.ext (Prod.ext rfl (funext fun i => by simp))
  continuous_toFun := by unfold Function.comp; fun_prop
  continuous_invFun := by unfold Function.comp; fun_prop

/-- Linear part of a reordering in the actual source charts (F l.587–601). -/
def reorderL (σ : Equiv.Perm (Fin k)) : Tuple →L[ℝ] Tuple :=
  (fst ℝ ℝ _).prod (ContinuousLinearMap.pi fun i => (proj (σ i)).comp (snd ℝ ℝ _))

theorem reorderL_injective (σ : Equiv.Perm (Fin k)) : Injective (reorderL σ) := by
  intro x y he
  have h := congrArg (reorderL σ.symm) he
  simpa [reorderL, Function.comp_def] using h

variable {q₀ : B.multiple k}

/-- The original coordinates on the reordered incidence (F l.587–601). -/
def permute (σ : Equiv.Perm (Fin k)) (d : FlagStratumChart (B.multiple k) q₀ X) :
    FlagStratumChart (B.multiple k) (reorder B σ q₀) X where
  chart := d.chart.transHomeomorph (reorder B σ)
  zero_mem := d.zero_mem
  centered := congrArg (reorder B σ) d.centered
  smooth := (reorderL σ).contDiff.contDiffAt.comp _ d.smooth
  immersion := by
    let F (u : X) := coords q₀.val.2 (d.chart u).val
    have hs : ContDiffAt ℝ ∞ F 0 := d.smooth
    change Injective (fderiv ℝ (reorderL σ ∘ F) 0)
    rw [(reorderL σ).fderiv_comp_left (hs.differentiableAt (by simp))]
    exact (reorderL_injective σ).comp d.immersion

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem permute_height (σ : Equiv.Perm (Fin k)) (d : FlagStratumChart (B.multiple k) q₀ X)
    (i : Fin k) : (permute σ d).height B i = d.height B i := by
  funext u
  exact congrArg ht ((d.chart u).property.2 (σ i) i)

variable {q₂ : B.multiple 2}

/-- Reversal of the ordered pair (F l.587–601). -/
def reverse (B : FlagFamily M) : B.multiple 2 ≃ₜ B.multiple 2 :=
  reorder B (Equiv.swap 0 1)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem reverse_val {p' : M} (h : q₂.val = (s, ![p, p'])) :
    (reverse B q₂).val = (s, ![p', p]) := by
  change (q₂.val.1, q₂.val.2 ∘ Equiv.swap 0 1) = _
  rw [h]
  exact Prod.ext rfl (funext fun i => by fin_cases i <;> simp)

end Chart

end

/-! ## Stability at mixed height and branch passages -/

section

namespace Chart

variable {L : Set (ℝ × (Fin k → M))} {q : L}

open BranchJet.Change

variable {F : V → V} {q₂ : B.multiple 2} {D : FlagDoubleTimeChart B q₂}

open FrozenSheets

/-- A stable chart on the actual incidence at the indicated ordered pair (F l.587–601). -/
def StablePair (q : B.multiple 2) : Prop :=
  ∃ d : FlagStratumChart (B.multiple 2) q V, Stable (flag B d)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem reverse_flag (d : FlagStratumChart (B.multiple 2) q₂ V) :
    flag B (permute (Equiv.swap 0 1) d) = flag B d := by
  unfold flag
  rw [permute_height]
  rfl

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem StablePair.swap (h : StablePair q₂) : StablePair (reverse B q₂) := by
  obtain ⟨d, h⟩ := h
  exact ⟨permute (Equiv.swap 0 1) d, (reverse_flag d).symm ▸ h⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem reverse_twice (q : B.multiple 2) : reverse B (reverse B q) = q := by
  apply Subtype.ext
  change (q.val.1, (q.val.2 ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1) = q.val
  exact Prod.ext rfl (funext fun i => by simp)

theorem stable_fixed (h : GoodHeight D ∨ IsDoubleHeightCusp (D.chart.height B 0)) :
    StablePair q₂ :=
  ⟨D.chart, fixed_isolated h, fixed_unique h⟩

theorem critical_pair (h : B.IsHeightCritical q₂.val.1 (q₂.val.2 0))
    (hm : B.MorseSheetRegular q₂.val.1 q₂.val.2) : StablePair q₂ := by
  obtain ⟨D⟩ := double_chart (p := q₂) hm.fixed_time
  refine stable_fixed (D := D) (.inl (.inr ?_))
  have hx : ∀ i, (heightNormals 0 i).comp (B.projectedTangent q₂.val.1 (q₂.val.2 i)) = 0 := by
    intro i
    fin_cases i
    · simpa [heightNormals] using (critical_iff _ _ _).mp h
    · simp [heightNormals]
  rw [double_second D hx]
  have hn := hm.tangent_hessian _ (vertical_velocity D) (vertical_kernel D)
  rw [flagHessian, iteratedFDeriv_two_apply] at hn
  let v := velocity D.chart north 0
  have he := hess ht B (q₂.val.2 0) q₂.val.1 (mem_chart_target _ _) v v
  simp only [normalHessian, Fin.sum_univ_two, heightNormals, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, zero_apply, add_zero]
  exact fun hz => hn (he.trans hz)

theorem mixed_pair (h : ordinaryMixedPassage (A := B) q₂.val.1
    (q₂.val.2 0) (q₂.val.2 1)) : StablePair q₂ := by
  obtain ⟨q, hq, _, D, _, hm⟩ := h.2.2.2
  have he : q = q₂ := Subtype.ext (hq.trans (Prod.ext rfl
    (funext fun i => by fin_cases i <;> rfl)))
  subst q
  exact stable_fixed (D := D) (.inl (.inr hm))

end Chart

end

/-! ## Stable charts at every distinct limiting pair -/

section

open Chart

theorem all_active {q : B.multiple (k + 1)} (ha : G.active q.val.1 (q.val.2 0)) :
    ∀ i, G.active q.val.1 (q.val.2 i) := by
  intro i
  have he : B.height q.val.1 (q.val.2 0) = B.height q.val.1 (q.val.2 i) :=
    congrArg ht (q.property.2 _ _)
  exact (congrArg (G.moving q.val.1) he).mp ha

theorem Control.stable (h : Control G) (q : B.multiple 2) (hs : q.val.1 ∈ Icc (0 : ℝ) 1)
    (hc : ∀ i, q.val.2 i ∈ B.core) : StablePair q := by
  have mixed (r : B.multiple 2) (ht : r.val.1 ∈ Icc (0 : ℝ) 1)
      (hm : ∀ i, r.val.2 i ∈ B.core)
      (he : B.IsBranch r.val.1 (r.val.2 0) ∨ B.IsHeightCritical r.val.1 (r.val.2 0)) :
      StablePair r := by
    rcases he with hb | hp
    · exact mixed_pair (G.tests.passage _ ht _ (hm 0) _ (hm 1)
        (r.property.1.ne Fin.zero_ne_one) hb (r.property.2 0 1)).2.2
    · exact critical_pair hp (G.tests.critical.2.2 r ht hm hp)
  by_cases ho : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i) ∧ ¬B.IsHeightCritical q.val.1 (q.val.2 i)
  · by_cases ha : G.active q.val.1 (q.val.2 0)
    · obtain ⟨ht, he, hf, _⟩ := h.double q (all_active ha)
      by_cases hr : B.IsRegularMultipleAtTime q.val.1 q.val.2
      · obtain ⟨D⟩ := double_chart (p := q) hr
        apply stable_fixed (D := D)
        by_cases hg : FrozenSheets.GoodHeight D
        · exact .inl hg
        unfold FrozenSheets.GoodHeight at hg
        push Not at hg
        exact .inr (HeightCusp.cusp D hr (fun i => (ho i).1) (fun i => (ho i).2) he hf
          hg.1 hg.2)
      · obtain ⟨d⟩ := G.tests.multiples.1 q hs hc
        have hm := G.tests.multiples.2.2.1 1 le_rfl (by decide) q hs hc
        have hz : fderiv ℝ d.time 0 = 0 := by_contra fun h => hr (fixed_of_regular_time d hm h)
        exact ⟨d, fold_stable d.smooth.fst (d.contDiffAt_height 0)
          (double_time_morse d hm ht hz) (double_height_ne d ho hz)
          (G.tests.confluence_height_tangent q hs hc d hz)⟩
    · have hf := G.frozen _ hs _ ha
      have hr := (Setup.tangents hf hc).fixed_rank le_rfl
      obtain ⟨D⟩ := double_chart (p := q) hr
      exact stable_fixed (D := D) (.inl (hf.double D hc hr))
  · rw [not_forall] at ho
    obtain ⟨i, hi⟩ := ho
    have he := not_and_or.mp hi
    simp only [not_not] at he
    fin_cases i
    · exact mixed q hs hc he
    · have hh : (reverse B q).val.2 0 = q.val.2 1 := by
        change q.val.2 (Equiv.swap 0 1 0) = _
        rw [Equiv.swap_apply_left]
      have hz := (mixed (reverse B q) hs (fun i => hc (Equiv.swap 0 1 i))
        (by rw [hh]; exact he)).swap
      rwa [reverse_twice] at hz

namespace Approach

variable {A : Approach G} {a : A.Sheet}

theorem classified (hb : B.IsBranch A.t a.center) : Classified B A.t a.center := by
  by_cases ha : G.active A.t a.center
  · exact G.tests.branches _ A.interval _ a.core hb ha
  obtain ⟨_, ho⟩ := A.protected_charts _ A.interval _ a.core hb ha
  exact frozen_classified ho

end Approach

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets FlagFamily BranchJet

variable {B : FlagFamily M}
local notation "east" => ((1, 0) : V)
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration Confluence EventEquations

variable {G : Setup B}

/-! ## Excluding accumulation on the double locus and its diagonal -/

section

namespace Approach

variable {A : Approach G} {a b e : A.Sheet}

open Chart

local notation "Orbit" => (ℝ × (Fin 2 → M))
variable {R R' : Set (ℝ × (Fin 2 → M))} {x : R}

/-- A distinguished point of a two-dimensional flag in approaching
charts on the incidence set or its closure (F l.587–601). -/
def Seen (a b : A.Sheet) (R : Set Orbit) (Pred : (V → V) → V → Prop) : Prop :=
  ∀ᶠ n in A.along, ∃ y : R, y.val = (A.time n, ![a.point n, b.point n]) ∧
    ∃ δ : FlagStratumChart R y V, Pred (flag B δ) 0

variable {Pred : (V → V) → V → Prop}

theorem Seen.parametrize (h : Seen a b R' Pred) (δ : FlagStratumChart R x V)
    (hx : x.val = (A.t, ![a.center, b.center])) (hs : R' ⊆ R) :
    ∃ z : ℕ → V, Tendsto z A.along (𝓝 0) ∧
      ∀ᶠ n in A.along, (δ.chart (z n)).val = (A.time n, ![a.point n, b.point n]) ∧
        ∃ y : R', y.val = (δ.chart (z n)).val ∧ ∃ ε : FlagStratumChart R' y V,
          Pred (flag B ε) 0 := by
  have ht := pair_tends a b
  rw [← hx] at ht
  have hm : ∀ᶠ n in A.along, (A.time n, ![a.point n, b.point n]) ∈ R := by
    filter_upwards [h] with n hn
    obtain ⟨y, e, _⟩ := hn
    exact hs (e ▸ y.property)
  obtain ⟨z, hz, he⟩ := Chart.parametrize δ ht hm
  refine ⟨z, hz, ?_⟩
  filter_upwards [h, he] with n hn he
  obtain ⟨y, e, h⟩ := hn
  exact ⟨he.2, y, e.trans he.2.symm, h⟩

theorem no_singular (h : Seen a b R' Singular) (δ : FlagStratumChart R x V)
    (hx : x.val = (A.t, ![a.center, b.center])) (hs : R' ⊆ R)
    (hi : ∀ᶠ z in 𝓝 0, Singular (flag B δ) z → z = 0) : False := by
  obtain ⟨z, hz, he⟩ := h.parametrize δ hx hs
  obtain ⟨n, hn, h₁, h₂, y, hy, ε, hε⟩ :=
    (A.avoids.and ((hz.eventually (isolated_flag B δ hi)).and he)).exists
  have h := h₁ R' y ε hs hy hε
  rw [h, δ.centered, hx] at h₂
  exact hn (congrArg Prod.fst h₂).symm

theorem diagonal_val {β : FlagBranchChart B A.t a.center} (he : b.center = a.center) :
    (⟨(A.t, fun _ => a.center), β.on_diagonal⟩ : closure (B.multiple 2)).val =
      (A.t, ![a.center, b.center]) := by
  rw [he]
  exact Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)

theorem no_branch_singularity (ha : Branch a)
    (h : Seen a a (closure (B.multiple 2)) Singular) : False := by
  have hc := classified ha.limit
  obtain ⟨β⟩ := hc.charts
  exact no_singular h β.signed (diagonal_val (β := β) rfl) Subset.rfl
    (signed_isolated (hc.typical β))

theorem no_double_singularity (ha : Cross a b) (h : Seen a b (B.multiple 2) Singular) :
    False := by
  by_cases he : b.center = a.center
  · have hc := classified (ha.branch he)
    obtain ⟨β⟩ := hc.charts
    exact no_singular h β.signed (diagonal_val (β := β) he) subset_closure
      (signed_isolated (hc.typical β))
  · let q : B.multiple 2 := ⟨_, pair_mem (Ne.symm he) ha.same.limit⟩
    obtain ⟨δ, hi⟩ := A.controls.stable q A.interval (Cross.core (a := a) (b := b) rfl)
    exact no_singular h δ rfl Subset.rfl hi.isolated

end Approach

end

/-! ## Following the critical pairs of a moving flag -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet}

open Chart

local notation "Orbit" => (ℝ × (Fin 2 → M))
variable {R R' : Set (ℝ × (Fin 2 → M))} {x : R}

/-- An approaching ordered pair critical for time and height.
A repeated source records a branch on the signed boundary (F l.587–601). -/
def CriticalPair (a b : A.Sheet) (R : Set Orbit) : Prop :=
  Seen a b R (fun F z => jac F z = 0)

theorem CriticalPair.coordinates (h : CriticalPair a b R') (δ : FlagStratumChart R x V)
    (hx : x.val = (A.t, ![a.center, b.center])) (hs : R' ⊆ R) :
    ∃ z : ℕ → V, Tendsto z A.along (𝓝 0) ∧
      ∀ᶠ n in A.along, (δ.chart (z n)).val = (A.time n, ![a.point n, b.point n]) ∧
        jac (flag B δ) (z n) = 0 := by
  obtain ⟨z, hz, he⟩ := Seen.parametrize h δ hx hs
  have hf := ((smooth_flag B δ).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  refine ⟨z, hz, ?_⟩
  filter_upwards [he, hz.eventually hf, hz.eventually (transitions (Y := V) δ)]
    with n hn hf ht
  obtain ⟨hp, y, hy, ε, hε⟩ := hn
  obtain ⟨u⟩ := ht R' y ε hs hy
  exact ⟨hp, u.critical hf hε⟩

theorem CriticalPair.limit (h : CriticalPair a b R') (δ : FlagStratumChart R x V)
    (hx : x.val = (A.t, ![a.center, b.center])) (hs : R' ⊆ R) :
    jac (flag B δ) 0 = 0 := by
  obtain ⟨z, hz, he⟩ := h.coordinates δ hx hs
  exact tendsto_nhds_unique_of_eventuallyEq
    ((jac_smooth (smooth_flag B δ)).continuousAt.tendsto.comp hz) tendsto_const_nhds
    (he.mono fun _ h => h.2)

theorem CriticalPair.horizontal (h : CriticalPair a b (B.multiple 2)) (hd : Cross a b)
    (he : b.center = a.center) (β : FlagBranchChart B A.t a.center) :
    β.reduced.IsHorizontal := by
  obtain ⟨z, hz, hu⟩ := h.coordinates β.signed (diagonal_val (β := β) he) subset_closure
  have hj : ∀ᶠ n in A.along, β.reduced.jacobian (squareSep (z n)) = 0 := by
    filter_upwards [hu, hz.eventually (signed_jac β), hz.eventually β.boundary, hd.different]
      with n hn hj hb hd
    have hne : (z n).2 ≠ 0 := by rw [hn.1] at hb; exact mt hb.mpr hd
    exact (mul_eq_zero.mp (hj.symm.trans hn.2)).resolve_left (mul_ne_zero two_ne_zero hne)
  have hj₀ : β.reduced.jacobian 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
    (β.reduced.smooth_jacobian.continuousAt.tendsto.comp (square_tends.comp hz))
    tendsto_const_nhds hj
  have hb := hd.branch he
  exact (((classified hb).typical β).resolve_left (fun ho => ho.2 hj₀)).resolve_left
    fun hf => hf.2.2 hj₀

end Approach

end

/-! ## Two equal critical levels converging to the same pair -/

section

namespace Approach

variable {A : Approach G} {a b d e : A.Sheet} {U : Set M}

open Chart

local notation "Orbit" => (ℝ × (Fin 2 → M))
variable {R : Set (ℝ × (Fin 2 → M))} {x : R}

theorem flag_eq {δ : FlagStratumChart R x V} {u v : V} {n : ℕ}
    (hu : (δ.chart u).val = (A.time n, ![a.point n, b.point n]))
    (hv : (δ.chart v).val = (A.time n, ![d.point n, e.point n]))
    (h : B.height (A.time n) (a.point n) = B.height (A.time n) (d.point n)) :
    flag B δ u = flag B δ v := by
  unfold flag FlagStratumChart.height FlagStratumChart.time
  rw [hu, hv]
  exact Prod.ext rfl h

theorem no_signed_tie {R₁ R₂ : Set Orbit} (ha : CriticalPair a b R₁)
    (hd : CriticalPair d e R₂) (hs : R₁ ⊆ closure (B.multiple 2))
    (hr : R₂ ⊆ closure (B.multiple 2))
    (hb : B.IsBranch A.t a.center) (h₁ : b.center = a.center)
    (h₂ : d.center = a.center) (h₃ : e.center = a.center)
    (ht : Tie a d) (hn : Different a d) (hm : Different a e) : False := by
  have hc := classified hb
  obtain ⟨β⟩ := hc.charts
  obtain ⟨U, hU, hi⟩ := signed_unique (hc.typical β)
  have he := diagonal_val (β := β) h₁
  obtain ⟨z, hz, hu⟩ := ha.coordinates β.signed he hs
  obtain ⟨w, hw, hv⟩ := hd.coordinates β.signed (by rw [he, h₁, h₂, h₃]) hr
  obtain ⟨n, hu, hv, hz, hw, ht, hn, hm⟩ := (hu.and (hv.and ((hz.eventually_mem hU).and
    ((hw.eventually_mem hU).and (ht.and (hn.and hm)))))).exists
  have h := hi _ hz _ hw hu.2 hv.2 (flag_eq hu.1 hv.1 ht)
  rw [hu.1, hv.1] at h
  exact h.elim hn hm

theorem no_pair_tie (h : Cross a b) (ha : CriticalPair a b (B.multiple 2))
    (hd : CriticalPair d e (B.multiple 2)) (h₂ : d.center = a.center)
    (h₃ : e.center = b.center) (ht : Tie a d) (hn : Different a d) (hm : Different a e) :
    False := by
  by_cases hc : b.center = a.center
  · exact no_signed_tie ha hd subset_closure subset_closure (h.branch hc) hc h₂
      (h₃.trans hc) ht hn hm
  let q : B.multiple 2 := ⟨_, pair_mem (Ne.symm hc) h.same.limit⟩
  obtain ⟨δ, hδ⟩ := A.controls.stable q A.interval (Cross.core (a := a) (b := b) rfl)
  obtain ⟨U, hU, hi⟩ := hδ.unique
  obtain ⟨z, hz, hu⟩ := ha.coordinates δ rfl Subset.rfl
  obtain ⟨w, hw, hv⟩ := hd.coordinates δ (by rw [h₂, h₃]) Subset.rfl
  obtain ⟨n, hu, hv, hz, hw, ht, hn⟩ := (hu.and (hv.and ((hz.eventually_mem hU).and
    ((hw.eventually_mem hU).and (ht.and hn))))).exists
  have he := hi ⟨hz, hu.2⟩ ⟨hw, hv.2⟩ (flag_eq hu.1 hv.1 ht)
  have hh := hu.1
  rw [he, hv.1] at hh
  exact hn (congrArg (fun x : Orbit => x.2 0) hh.symm)

end Approach

end

/-! ## The two-sheet bound at a branch limit -/

section

namespace Approach

variable {A : Approach G} {a b d e : A.Sheet} {U : Set M}

open Chart

local notation "Orbit" => (ℝ × (Fin 2 → M))
variable {R : Set (ℝ × (Fin 2 → M))} {x : R}

theorem Cross.only (h : Cross a b) (he : b.center = a.center) (hd : d.center = a.center)
    (hh : ∀ᶠ n in A.along,
      (A.time n, ![a.point n, d.point n]) ∈ closure (B.multiple 2)) (hn : Different b d) :
    False := by
  have hc := classified (h.branch he)
  obtain ⟨β⟩ := hc.charts
  by_cases hr : β.reduced.jacobian 0 ≠ 0
  · obtain ⟨N, hN, hi⟩ := β.exists_pair_neighborhood hr
    have h₁ := pair_tends a b
    have h₂ := pair_tends a d
    rw [← diagonal_val (β := β) he] at h₁
    rw [← diagonal_val (β := β) hd] at h₂
    obtain ⟨n, ha, hb, hu, hv, hne, hbd⟩ := ((h₁.eventually_mem hN).and ((h₂.eventually_mem hN).and
      (h.member.and (hh.and (h.different.and hn))))).exists
    have e := hi ⟨_, subset_closure hu⟩ ⟨_, hv⟩ ha hb rfl rfl
    exact e.elim (fun h => hbd (congrFun h 1)) (fun h => hne h.2.symm)
  have ht : fderiv ℝ β.reduced.time 0 east ≠ 0 :=
    ((hc.typical β).resolve_left (fun h => hr h.2) |>.resolve_left (fun h => hr h.2.2)).1
  obtain ⟨U, hU, hi⟩ := first_source ht
  have parametrize_pair (x : A.Sheet) (hx : x.center = a.center)
      (hm : ∀ᶠ n in A.along, (A.time n, ![a.point n, x.point n]) ∈ closure (B.multiple 2)) :
      ∃ z : ℕ → V, Tendsto z A.along (𝓝 0) ∧ ∀ᶠ n in A.along,
        (β.signed.chart (z n)).val = (A.time n, ![a.point n, x.point n]) := by
    have hu := pair_tends a x
    rw [← diagonal_val (β := β) hx] at hu
    obtain ⟨z, hz, he⟩ := Chart.parametrize β.signed hu hm
    exact ⟨z, hz, he.mono fun _ h => h.2⟩
  obtain ⟨z, hz, hu⟩ := parametrize_pair b he (h.member.mono fun _ h => subset_closure h)
  obtain ⟨w, hw, hv⟩ := parametrize_pair d hd hh
  obtain ⟨n, hu, hv, hz, hw, hn⟩ := (hu.and (hv.and ((hz.eventually_mem hU).and
    ((hw.eventually_mem hU).and hn)))).exists
  have eq := hi _ hz _ hw (by unfold FlagStratumChart.time; rw [hu, hv]) (by rw [hu, hv]; rfl)
  rw [eq, hv] at hu
  exact hn (congrArg (fun u : Orbit => u.2 1) hu.symm)

theorem no_branch_cross (ha : Branch a) (hp : CriticalPair a a (closure (B.multiple 2)))
    (h : Cross a b) : False := by
  refine h.only (branch_cross_center ha h) (d := a) rfl ?_ h.different.symm
  unfold CriticalPair Seen at hp
  filter_upwards [hp] with n hn
  obtain ⟨q, hq, _⟩ := hn
  exact hq ▸ q.property

end Approach

end

end ExoticS4.Movie.EventLimits
