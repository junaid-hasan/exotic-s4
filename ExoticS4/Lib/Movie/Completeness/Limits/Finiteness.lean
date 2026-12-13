module

public import ExoticS4.Lib.Movie.Completeness.Limits.TripleExchanges

/-! # Finiteness of all exceptional parameters (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets FlagFamily BranchJet

variable {B : FlagFamily M} {j p : M} {l : ℕ}

open FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## Selecting the sheets of an approaching multiple point -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet} {C : ℕ → FlagConfiguration B}

/-- A source tracked inside the chosen configuration (F l.587–601). -/
def Participates (C : ℕ → FlagConfiguration B) (a : A.Sheet) : Prop :=
  ∀ᶠ n in A.along, a.point n ∈ (C n).sources

theorem Participates.tie (ha : Participates C a) (hb : Participates C b)
    (hs : ∀ᶠ n in A.along, (C n).parameter = A.time n) : Tie a b := by
  unfold Tie
  filter_upwards [ha, hb, hs] with n ha hb hs
  rw [← hs, (C n).height_eq _ ha, (C n).height_eq _ hb]

theorem select_single (A : Approach G) {Pred : ℕ → M → Prop}
    (h : ∀ᶠ n in A.along, ∃ p ∈ (C n).sources, Pred n p) :
    ∃ a : A.Sheet, Participates C a ∧ ∀ᶠ n in A.along, Pred n (a.point n) := by
  obtain ⟨x, hx⟩ := choose_near h
  obtain ⟨a, rfl⟩ := A.lift (x := x) (hx.mono fun n hn => (C n).in_core hn.1)
  exact ⟨a, hx.mono fun _ hn => hn.1, hx.mono fun _ hn => hn.2⟩

/-- A multiple point with a specified property in the approaching slices.
All the marked sheets belong to the configuration (F l.587–601). -/
def Multiple (C : ℕ → FlagConfiguration B) (x : Fin k → A.Sheet)
    (Pred : B.multiple k → Prop) : Prop :=
  ∀ᶠ n in A.along, ∃ q : B.multiple k,
    q.val = (A.time n, fun i => (x i).point n) ∧
    (∀ i, q.val.2 i ∈ (C n).sources) ∧ Pred q

theorem select_multiple (A : Approach G) {Pred : B.multiple k → Prop}
    (h : ∀ᶠ n in A.along, ∃ q : B.multiple k, q.val.1 = A.time n ∧
      (C n).lists q.val.2 ∧ Pred q) :
    ∃ x : Fin k → A.Sheet, Multiple C x Pred := by
  obtain ⟨q, hq⟩ := choose_near h
  have hm (i) : ∀ᶠ n in A.along, (q n).val.2 i ∈ (C n).sources := by
    filter_upwards [hq] with n hn
    change (q n).val.2 i ∈ ((C n).sources : Set M)
    rw [hn.2.1.1]
    exact mem_range_self i
  choose x hx using fun i => A.lift (x := fun n => (q n).val.2 i)
    ((hm i).mono fun n hn => (C n).in_core hn)
  refine ⟨x, ?_⟩
  unfold Multiple
  filter_upwards [hq, eventually_all.mpr hm] with n hn ht
  exact ⟨q n, Prod.ext hn.1 (funext fun i => (congrFun (hx i) n).symm), ht, hn.2.2⟩

variable {x : Fin k → A.Sheet} {Pred : B.multiple k → Prop}

theorem Multiple.participates (h : Multiple C x Pred) (i : Fin k) :
    Participates C (x i) := by
  unfold Participates
  filter_upwards [h] with n hn
  obtain ⟨q, hq, hm, _⟩ := hn
  rw [hq] at hm
  exact hm i

theorem Multiple.cross (h : Multiple C x Pred) {i j : Fin k} (hi : i ≠ j) :
    Cross (x i) (x j) := by
  have he : ∀ᶠ n in A.along, (A.time n, fun l => (x l).point n) ∈ B.multiple k := by
    filter_upwards [h] with n hn
    obtain ⟨q, hq, _⟩ := hn
    exact hq ▸ q.property
  exact ⟨he.mono fun _ hn => hn.1.ne hi, he.mono fun _ hn => hn.2 i j⟩

end Approach

end

/-! ## Extracting the four ordinary patterns from a configuration -/

section

namespace Approach

variable {A : Approach G} {a : A.Sheet} {C : ℕ → FlagConfiguration B}

theorem Multiple.double {x : Fin 2 → A.Sheet}
    (h : Multiple C x regularDouble) (hi : ∀ᶠ n in A.along, A.time n ∈ Icc (0 : ℝ) 1) :
    Double (x 0) (x 1) := by
  unfold Double
  filter_upwards [h, hi] with n hn ht
  obtain ⟨q, hq, hm, hr⟩ := hn
  refine ⟨q, ?_, ?_, fun i => (C n).in_core (hm i), hr⟩
  · rw [hq]
    exact Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
  · rw [hq]
    exact ht

theorem Multiple.triple {x : Fin 3 → A.Sheet} {Pred : B.multiple 3 → Prop}
    (h : Multiple C x Pred) : Triple (x 0) (x 1) (x 2) :=
  ⟨h.cross (by decide), h.cross (by decide), h.cross (by decide)⟩

/-- An ordinary event identified inside a possibly larger configuration (F l.587–601). -/
def Identified (A : Approach G) (C : ℕ → FlagConfiguration B) : Prop :=
  ∃ (x : A.Sheet) (I : Set A.Sheet), Pattern x I ∧ ∀ y ∈ I, Participates C y

theorem identify_single (A : Approach G) (h : ∀ᶠ n in A.along,
    ∃ p ∈ (C n).sources, regularSingle (A := B) (A.time n) p) : Identified A C := by
  obtain ⟨a, ha, h⟩ := A.select_single h
  refine ⟨a, {a}, ?_, by rintro _ rfl; exact ha⟩
  unfold regularSingle at h
  rcases Ultrafilter.eventually_or.mp h with h | h
  · exact .critical (h.mono fun _ h => h.1)
  · refine .branch (h.mono fun _ h => h.1) (Branch.critical ?_)
    filter_upwards [h] with n hn
    obtain ⟨_, _, β, _⟩ := hn
    exact ⟨β⟩

theorem identify (A : Approach G) (hi : ∀ᶠ n in A.along, A.time n ∈ Icc (0 : ℝ) 1)
    (hs : ∀ᶠ n in A.along, (C n).parameter = A.time n)
    (h : ∀ᶠ n in A.along, (C n).IsOrdinary) : Identified A C := by
  unfold IsOrdinary at h
  rcases Ultrafilter.eventually_or.mp h with h | h
  · apply A.identify_single
    filter_upwards [h, hs] with n hn ht
    obtain ⟨p, hp, hr⟩ := hn
    exact ⟨p, show p ∈ ((C n).sources : Set M) by rw [hp]; rfl, ht ▸ hr⟩
  rcases Ultrafilter.eventually_or.mp h with h | h
  · obtain ⟨x, hx⟩ := A.select_multiple (C := C) (Pred := regularDouble) (by
      filter_upwards [h, hs] with n hn ht
      rwa [← ht])
    refine ⟨_, _, .double (hx.double hi), ?_⟩
    rintro _ (rfl | rfl)
    · exact hx.participates 0
    · exact hx.participates 1
  · obtain ⟨x, hx⟩ := A.select_multiple (C := C) (k := 3) (Pred := fun _ => True) (by
      filter_upwards [h, hs] with n hn ht
      obtain ⟨q, hq, hm, _⟩ := hn
      exact ⟨q, hq.trans ht, hm, trivial⟩)
    refine ⟨_, _, .triple hx.triple, ?_⟩
    rintro _ (rfl | rfl | rfl)
    · exact hx.participates 0
    · exact hx.participates 1
    · exact hx.participates 2

end Approach

end

/-! ## Isolation of distant exchanges among all exceptional times -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet} {C : ℕ → FlagConfiguration B}

theorem no_distant (A : Approach G)
    (hi : ∀ᶠ n in A.along, A.time n ∈ Icc (0 : ℝ) 1)
    (hs : ∀ᶠ n in A.along, (C n).parameter = A.time n)
    (h : ∀ᶠ n in A.along, (C n).IsExceptional .distantExchange) : False := by
  have hd : ∀ᶠ n in A.along, ∃ z : FlagConfiguration B × FlagConfiguration B,
      z.1.parameter = A.time n ∧ z.2.parameter = A.time n ∧ z.1.IsOrdinary ∧ z.2.IsOrdinary ∧
      Disjoint (z.1.sources : Set M) (z.2.sources : Set M) ∧
      ((C n).sources : Set M) = (z.1.sources : Set M) ∪ (z.2.sources : Set M) := by
    filter_upwards [hs, h] with n hs hn
    obtain ⟨f, g, he, hD, hu, _⟩ := hn
    obtain ⟨hf, hg, ho, ho'⟩ := he.self_of_nhds
    exact ⟨(f (C n).parameter, g (C n).parameter), hf.trans hs, hg.trans hs, ho, ho', hD, hu⟩
  obtain ⟨z, hz⟩ := choose_near hd
  obtain ⟨a, I, ha, ma⟩ := A.identify (C := fun n => (z n).1) hi
    (hz.mono fun _ h => h.1) (hz.mono fun _ h => h.2.2.1)
  obtain ⟨b, I', hb, mb⟩ := A.identify (C := fun n => (z n).2) hi
    (hz.mono fun _ h => h.2.1) (hz.mono fun _ h => h.2.2.2.1)
  apply ha.no_exchange hb
  · have hx : Participates C a := ((ma _ ha.member).and hz).mono fun _ h =>
      h.2.2.2.2.2.2.symm.subset (Or.inl h.1)
    have hy : Participates C b := ((mb _ hb.member).and hz).mono fun _ h =>
      h.2.2.2.2.2.2.symm.subset (Or.inr h.1)
    exact hx.tie hy hs
  · intro x hx y hy
    unfold Different
    filter_upwards [ma _ hx, mb _ hy, hz] with n hp hq h
    intro he
    exact disjoint_left.mp h.2.2.2.2.1 hp (he.symm ▸ hq)

end Approach

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets FlagFamily BranchJet

variable {B : FlagFamily M} {j p : M}

open FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## Following the distinguished double extremum through an MM6 -/

section

namespace Approach

variable {A : Approach G} {e : A.Sheet} {C : ℕ → FlagConfiguration B}

theorem Multiple.no_six {x : Fin 3 → A.Sheet}
    (h : Multiple C x mm6Passage) (hi : ∀ᶠ n in A.along, A.time n ∈ Icc (0 : ℝ) 1) :
    False := by
  have hh : ∀ᶠ n in A.along, ∃ f : Fin 2 ↪ Fin 3, ∃ q : B.multiple 2,
      q.val = (A.time n, fun i => (x (f i)).point n) ∧
      (∀ i, q.val.2 i ∈ (C n).sources) ∧ regularDouble q := by
    filter_upwards [h] with n hn
    obtain ⟨q, hq, hm, he⟩ := hn
    obtain ⟨f, hf⟩ := extremum_selection he.containsDoubleExtremum
    refine ⟨f, selected f q, ?_, fun i => hm (f i), hf⟩
    change (q.val.1, q.val.2 ∘ f) = _
    rw [hq]
    rfl
  obtain ⟨f, hf⟩ := Ultrafilter.eventually_exists_iff.mp hh
  have hd : Multiple C (x ∘ f) regularDouble := hf
  obtain ⟨i, hi'⟩ : ∃ i, ∀ j, f j ≠ i := by
    by_contra! hs
    have hc := Fintype.card_le_of_surjective f hs
    simp at hc
  exact (hd.double hi).no_triple
    ⟨h.cross (f.injective.ne Fin.zero_ne_one), h.cross (hi' 0), h.cross (hi' 1)⟩

theorem Multiple.no_quad {x : Fin 4 → A.Sheet} {Pred : B.multiple 4 → Prop}
    (h : Multiple C x Pred) : False := by
  have ht : Triple (x 0) (x 1) (x 2) :=
    ⟨h.cross (by decide), h.cross (by decide), h.cross (by decide)⟩
  exact ht.no_fourth (e := x 3) (h.cross (by decide))
    (h.cross (i := 1) (j := 3) (by decide)).different
    (h.cross (i := 2) (j := 3) (by decide)).different

theorem Multiple.no_fold {x : Fin 3 → A.Sheet}
    (h : Multiple C x fun q => ∃ δ : FlagStratumChart (B.multiple 3) q ℝ, deriv δ.time 0 = 0) :
    False := by
  refine TripleFold.no_limit ?_ h.triple
  unfold TripleFold
  filter_upwards [h] with n hn
  obtain ⟨q, hq, _, hd⟩ := hn
  exact ⟨q, hq.trans (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)), hd⟩

end Approach

end

/-! ## Approaching singular charts and source incidences -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet} {C : ℕ → FlagConfiguration B}

theorem select_cross (A : Approach G) {Pred : ℕ → M → Prop}
    (h : ∀ᶠ n in A.along, ∃ p ∈ (C n).sources, ∃ q ∈ (C n).sources, p ≠ q ∧
      B.projection (A.time n) p = B.projection (A.time n) q ∧ Pred n p) :
    ∃ a b : A.Sheet, Cross a b ∧ ∀ᶠ n in A.along, Pred n (a.point n) := by
  obtain ⟨a, _, ha⟩ := A.select_single h
  obtain ⟨b, _, hb⟩ := A.select_single ha
  exact ⟨a, b, ⟨hb.mono fun _ h => h.1, hb.mono fun _ h => h.2.1⟩, hb.mono fun _ h => h.2.2⟩

theorem no_singular_branch (A : Approach G)
    (h : ∀ᶠ n in A.along, ∃ p ∈ (C n).sources, B.IsBranch (A.time n) p ∧
      ∃ β : FlagBranchChart B (A.time n) p, β.reduced.IsBranchFold ∨ β.reduced.IsHorizontal) :
    False := by
  obtain ⟨a, _, ha⟩ := A.select_single h
  refine no_branch_singularity (a := a) (ha.mono fun _ h => h.1) ?_
  unfold Seen
  filter_upwards [ha] with n hn
  obtain ⟨_, β, hβ⟩ := hn
  exact ⟨⟨_, β.on_diagonal⟩, Prod.ext rfl (funext fun i => by fin_cases i <;> rfl),
    β.signed, Chart.boundary_singular β hβ⟩

theorem no_singular_pair (A : Approach G)
    (h : ∀ᶠ n in A.along, ∃ q : B.multiple 2, q.val.1 = A.time n ∧ (C n).lists q.val.2 ∧
      ∃ δ : FlagStratumChart (B.multiple 2) q V, Chart.Singular (Chart.flag B δ) 0) :
    False := by
  obtain ⟨x, hx⟩ := A.select_multiple h
  refine no_double_singularity (hx.cross Fin.zero_ne_one) ?_
  unfold Seen
  filter_upwards [hx] with n hn
  obtain ⟨q, hq, _, hd⟩ := hn
  exact ⟨q, hq.trans (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)), hd⟩

end Approach

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets FlagFamily BranchJet

variable {B : FlagFamily M} {p : M} {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## Branch, double and mixed event limits -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet} {C : ℕ → FlagConfiguration B}
variable (A : Approach G) (hs : ∀ n, (C n).parameter = A.time n)

include hs

theorem no_branch_fold {sign : ℝ → Prop}
    (h : ∀ᶠ n in A.along, (C n).branchConfluence sign) : False := by
  apply A.no_singular_branch (C := C)
  filter_upwards [h] with n hn
  obtain ⟨p, hp, hb, _, _, β, hf, _⟩ := hn
  rw [← hs n]
  exact ⟨p, show p ∈ ((C n).sources : Set M) by rw [hp]; rfl, hb, β, .inl hf⟩

theorem no_double_fold {cond : (V → ℝ) → Prop}
    (h : ∀ᶠ n in A.along, (C n).doubleConfluence cond) : False := by
  apply A.no_singular_pair (C := C)
  filter_upwards [h] with n hn
  obtain ⟨q, hq, hl, _, _, δ, hd, _⟩ := hn
  exact ⟨q, hq.trans (hs n), hl, δ, Chart.critical_time B δ hd⟩

theorem no_branch_morse {cond : (V → ℝ) → V → Prop}
    (h : ∀ᶠ n in A.along, (C n).mixedMorse true cond) : False := by
  obtain ⟨a, _, ha⟩ := A.select_single (C := C)
    (Pred := fun n p => B.IsHeightCritical (A.time n) p ∧ B.IsBranch (A.time n) p) (by
      filter_upwards [h] with n hn
      obtain ⟨p, hc, _, hp, hb, _⟩ := hn
      rw [← hs n]
      exact ⟨p, show p ∈ ((C n).sources : Set M) by rw [hp]; rfl, hc, hb⟩)
  exact no_critical_branch (a := a) (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2)

theorem no_sheet_morse {cond : (V → ℝ) → V → Prop}
    (h : ∀ᶠ n in A.along, (C n).mixedMorse false cond) : False := by
  obtain ⟨a, b, hab, ha⟩ := A.select_cross (C := C)
    (Pred := fun n p => B.IsHeightCritical (A.time n) p) (by
      filter_upwards [h] with n hn
      obtain ⟨p, hc, _, q, hp, hn, he, _⟩ := hn
      rw [← hs n]
      exact ⟨p, (hp.symm.subset (.inl rfl)), q, hp.symm.subset (.inr rfl), hn, he, hc⟩)
  exact no_critical_cross ha hab

theorem no_mixed (h : ∀ᶠ n in A.along, (C n).IsExceptional .branchThroughSheet) :
    False := by
  obtain ⟨a, b, hab, ha⟩ := A.select_cross (C := C)
    (Pred := fun n p => B.IsBranch (A.time n) p ∧ Nonempty (FlagBranchChart B (A.time n) p)) (by
      filter_upwards [h] with n hn
      obtain ⟨p, q, hp, hn, he, hb, _, hm⟩ := hn
      obtain ⟨β, _⟩ := hm.2.2.1
      rw [← hs n]
      exact ⟨p, hp.symm.subset (.inl rfl), q, hp.symm.subset (.inr rfl), hn, he, hb, ⟨β⟩⟩)
  exact no_branch_cross (ha.mono fun _ h => h.1) (Branch.critical (ha.mono fun _ h => h.2)) hab

end Approach

end

/-! ## No analytic exceptional kind accumulates in outer time -/

section

namespace Approach

variable {A : Approach G} {D : Test} {a : A.Sheet} {C : ℕ → FlagConfiguration B}
variable (A : Approach G) (hs : ∀ n, (C n).parameter = A.time n)

include hs

theorem no_kind (hi : ∀ᶠ n in A.along, A.time n ∈ Icc (0 : ℝ) 1)
    (i : ExceptionalKind) (h : ∀ᶠ n in A.along, (C n).IsExceptional i) : False := by
  cases i with
  | branchConfluenceElliptic => exact A.no_branch_fold hs (sign := (0 < ·)) h
  | branchConfluenceHyperbolic => exact A.no_branch_fold hs (sign := (· < 0)) h
  | doubleConfluenceElliptic => exact A.no_double_fold hs (cond := fun t => FlagDefinite t 0) h
  | doubleConfluenceHyperbolic =>
    exact A.no_double_fold hs (cond := fun t => FlagIndefinite t 0) h
  | tripleConfluence =>
    obtain ⟨x, hx⟩ := A.select_multiple (C := C) (k := 3)
      (Pred := fun q => ∃ δ : FlagStratumChart (B.multiple 3) q ℝ, deriv δ.time 0 = 0) (by
        filter_upwards [h] with n hn
        obtain ⟨q, hq, hl, _, _, δ, hd, _⟩ := hn
        exact ⟨q, hq.trans (hs n), hl, δ, hd⟩)
    exact hx.no_fold
  | tripleAtDoubleExtremum =>
    obtain ⟨x, hx⟩ := A.select_multiple (C := C) (Pred := mm6Passage) (by
      filter_upwards [h] with n hn
      rw [← hs n]
      exact hn)
    exact hx.no_six hi
  | horizontalBranch =>
    apply A.no_singular_branch (C := C)
    filter_upwards [h] with n hn
    obtain ⟨⟨p, hp, hb, _, β, hβ⟩, _⟩ := hn
    rw [← hs n]
    exact ⟨p, hp.symm.subset rfl, hb, β, .inr hβ⟩
  | branchThroughSheet => exact A.no_mixed hs h
  | doubleHeightCusp =>
    apply A.no_singular_pair (C := C)
    filter_upwards [h] with n hn
    obtain ⟨q, hq, hl, _, D, hc⟩ := hn
    exact ⟨q, hq.trans (hs n), hl, D.chart, Chart.cusp_singular (D := D) hc⟩
  | quadruple =>
    obtain ⟨x, hx⟩ := A.select_multiple (C := C) (k := 4) (Pred := B.IsRegularMultiple) (by
      filter_upwards [h] with n hn
      rw [← hs n]
      exact hn)
    exact hx.no_quad
  | heightBirthDeath =>
    obtain ⟨a, _, ha⟩ := A.select_single (C := C)
      (Pred := fun n p => B.IsHeightBirthDeath (A.time n) p) (by
        filter_upwards [h] with n hn
        obtain ⟨p, hp, hb, _⟩ := hn
        rw [← hs n]
        exact ⟨p, hp.symm.subset rfl, hb⟩)
    exact no_birth (a := a) ha
  | branchAtHeightExtremum => exact A.no_branch_morse hs (cond := FlagDefinite) h
  | branchAtHeightSaddle => exact A.no_branch_morse hs (cond := FlagIndefinite) h
  | sheetAtHeightExtremum => exact A.no_sheet_morse hs (cond := FlagDefinite) h
  | sheetAtHeightSaddle => exact A.no_sheet_morse hs (cond := FlagIndefinite) h
  | distantExchange => exact A.no_distant hi (Eventually.of_forall hs) h

end Approach

end

/-! ## Finiteness of the full analytic exceptional set on the closed time interval -/

section

/-- Every sequence of distinct exceptional times would give a limiting
configuration, allowing arbitrary collisions among its sources. The
case analysis in `Approach.no_kind` excludes all such limits (F l.587–601). -/
theorem finite_exceptional (hr : G.Transverse) (hf : Control G)
    (hp : ProtectedBranches B G.moving) : (univ : Set (ExceptionalPoint B)).Finite := by
  classical
  by_contra hn
  have : Infinite (ExceptionalPoint B) := ⟨fun h => hn (finite_univ_iff.mpr h)⟩
  let x := Infinite.natEmbedding (ExceptionalPoint B)
  let σ (n : ℕ) := (x n).parameter
  have hi : Injective σ := (G.parameter_injective hr.separated hp).comp x.injective
  let l : Ultrafilter ℕ := Ultrafilter.of cofinite
  have he : ∀ᶠ n in l, σ n ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun n => Ioo_subset_Icc_self (x n).active
  obtain ⟨t, ht, hs⟩ := compact_limit isCompact_Icc he
  have ha : ∀ᶠ n in l, σ n ≠ t :=
    (hi.tendsto_cofinite.mono_left (Ultrafilter.of_le _)).eventually (eventually_cofinite_ne t)
  let A : Approach G := ⟨hr, hf, hp, l, σ, t, ht, hs, ha⟩
  let : Fintype ExceptionalKind := Fintype.ofList
    [.branchConfluenceElliptic, .branchConfluenceHyperbolic, .doubleConfluenceElliptic,
      .doubleConfluenceHyperbolic, .tripleConfluence, .tripleAtDoubleExtremum, .horizontalBranch,
      .branchThroughSheet, .doubleHeightCusp, .quadruple, .heightBirthDeath,
      .branchAtHeightExtremum,
      .branchAtHeightSaddle, .sheetAtHeightExtremum, .sheetAtHeightSaddle, .distantExchange]
    (by intro i; cases i <;> decide)
  have hk : ∀ᶠ n in l, ∃ i, (x n).toFlagConfiguration.IsExceptional i :=
    Eventually.of_forall fun n => ⟨(x n).kind, (x n).incidence⟩
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp hk
  exact A.no_kind (C := fun n => (x n).toFlagConfiguration) (fun _ => rfl) he i hi

theorem generic (hr : G.Transverse) (hf : Control G) (hp : ProtectedBranches B G.moving) :
    FlagGeneric B :=
  G.transverse_generic hr hp (finite_exceptional hr hf hp)

end

end ExoticS4.Movie.EventLimits

/-! ## Relative general position off protected branch germs -/

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M}

open MeasureTheory SpatialJets

local notation "V" => FlagAmbientSpace
variable {Φ : Diffeotopy 𝓘(ℝ, V) ∞ V} {h : m.surface.RealizesIsotopyRelEnds n.surface Φ}
  (w : (ofIsotopy Φ h).Window)

open EventEquations EventLimits

/-- All general-position conditions, including finiteness and separation,
hold for one perturbation as soon as its frozen branches have ordinary
signed charts (F l.587–601). -/
theorem Window.exists_off_branches :
    ∃ (u : ℝ × V → V) (hu : RelativeDisplacement u), w.FlatOff u ∧
      (ProtectedBranches ((ofIsotopy Φ h).perturb hu).family w.Moving →
        FlagGeneric ((ofIsotopy Φ h).perturb hu).family) := by
  let test (u : ℝ × V → V) := ∀ hu : RelativeDisplacement u, w.FlatOff u →
    ∃ G : Setup ((ofIsotopy Φ h).perturb hu).family,
      G.moving = w.Moving ∧ G.Transverse ∧ Control G
  have he (b : _) (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ Window.euclidean) = w.region) :
      ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients _ 71 ∂Measure.addHaar,
        test (projectedPolynomialMotion Window.euclidean b a) :=
    w.ae_control le_rfl _ hb hs
  obtain ⟨u, hu, hf, ht⟩ := w.exists_displacement (d := 71) Window.euclidean test he
  obtain ⟨G, hm, hr, hc⟩ := ht hu hf
  exact ⟨u, hu, hf, fun hp => EventLimits.generic hr hc (hm.symm ▸ hp)⟩

end ExoticS4.Movie.SmoothDiagramMovie.Motion
