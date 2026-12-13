module

public import ExoticS4.Lib.Movie.Completeness.Limits.BranchOnSheet

/-! # Collisions of three sheets (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily ProjectionRank BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {l : ℕ}

open SmoothDiagramMovie.Motion FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## Time is a coordinate on the resolved mixed incidence -/

section

namespace Mixed

open Chart

variable {q : M} {β : FlagBranchChart B s p} {γ : V → Q}
local notation "Local" => (S × ℝ)

/-- The reduced sheet equation augmented by family time (F l.587–601). -/
def augmented (β : FlagBranchChart B s p) (q : M) (γ : V → Q) (z : Local) : Q × ℝ :=
  (β.sheetIncidence q γ z, β.reduced.time (z.1.1, z.2))

theorem smooth_augmented (h : ProjectionExtension β γ) (q : M) :
    ContDiffAt ℝ ∞ (augmented β q γ) 0 :=
  (β.contDiffAt_sheetIncidence h.smooth).prodMk
    (β.reduced.smooth_time.comp (f := fun z : Local => (z.1.1, z.2)) _
      (contDiffAt_fst.fst.prodMk contDiffAt_snd))

theorem mixed_injective {F : Local →L[ℝ] Q} {L : S ≃L[ℝ] Q} {H : V →L[ℝ] ℝ}
    (he : ∀ u, F (u, 0) = L u) (hn : H ((L.symm (-(F (0, 1)))).1, 1) ≠ 0) :
    Injective (fun z : Local => (F z, H (z.1.1, z.2))) := by
  let G := F.prod (H.comp (((fst ℝ ℝ V).comp (fst ℝ S ℝ)).prod (snd ℝ S ℝ)))
  change Injective G
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h₁ : F z = 0 := congrArg Prod.fst hz
  have h₂ : H (z.1.1, z.2) = 0 := congrArg Prod.snd hz
  have e : z.1 = z.2 • L.symm (-(F (0, 1))) := by
    apply L.injective
    rw [← he, map_smul, L.apply_symm_apply]
    have hz : z = (z.1, 0) + z.2 • ((0, 1) : Local) := by simp
    have h := (congrArg F hz.symm).trans h₁
    rw [map_add, map_smul] at h
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_left h
  have he' : (z.1.1, z.2) = z.2 • ((L.symm (-(F (0, 1)))).1, (1 : ℝ)) := by
    rw [e]
    simp
  rw [he', map_smul, smul_eq_mul] at h₂
  have ht := (mul_eq_zero.mp h₂).resolve_right hn
  exact Prod.ext (e.trans (by rw [ht, zero_smul]; rfl)) ht

theorem mixed_rank (h : β.IsTransverseSheet q) :
    ∃ γ, ProjectionExtension β γ ∧ Injective (fderiv ℝ (augmented β q γ) 0) := by
  obtain ⟨γ, hs, he, L, hL, hn⟩ := h
  let I := β.sheetIncidence q γ
  have hi : ContDiffAt ℝ ∞ I 0 := β.contDiffAt_sheetIncidence hs
  let f : Local →L[ℝ] V := ((fst ℝ ℝ V).comp (fst ℝ S ℝ)).prod (snd ℝ S ℝ)
  have ht : ContDiffAt ℝ ∞ β.reduced.time (f 0) := β.reduced.smooth_time
  have hd := (hi.differentiableAt (by simp)).hasFDerivAt.prodMk
    ((ht.differentiableAt (by simp)).hasFDerivAt.comp (0 : Local) f.hasFDerivAt)
  have h₁ : ∀ u, fderiv ℝ I 0 (u, 0) = L u := fun u =>
    DFunLike.congr_fun ((fderiv_slice_left (hi.differentiableAt (by simp))).symm.trans hL) u
  refine ⟨γ, ⟨hs, he⟩, ?_⟩
  unfold augmented
  erw [hd.fderiv]
  exact mixed_injective (H := fderiv ℝ β.reduced.time 0) h₁ hn

end Mixed

end

/-! ## Source coordinates for the partial diagonal of the triple locus -/

section

namespace Mixed

open Chart

variable {q : M} {β : FlagBranchChart B s p}
local notation "Actual" => (ℝ × (Fin 3 → V))
local notation "Local" => (S × ℝ)
local notation "Pair" => (ℝ × (Fin 2 → V))

/-- The signed pair coordinates, followed by the offset of the
separate source in its own chart (F l.587–601). -/
def decode (β : FlagBranchChart B s p) (q : M) (z : Local) : Actual :=
  let d := (β.signed.chart (z.1.1, z.2)).val
  (d.1, ![c p (d.2 0), c p (d.2 1), c q q + z.1.2])

/-- The signed source chart and the separate source, in an
ambient neighborhood of the partial diagonal (F l.587–601). -/
def encode (q : M) (ρ : Pair → V) (x : Actual) : Local :=
  let z := ρ (x.1, ![x.2 0, x.2 1])
  ((z.1, x.2 2 - c q q), z.2)

/-- Pass to squared separation without changing the separate sheet (F l.587–601). -/
def reduce (z : Local) : Local := (z.1, z.2 ^ 2)

theorem reduce_tends : Tendsto reduce (𝓝 0) (𝓝 0) := by
  have h : Continuous reduce := continuous_fst.prodMk (continuous_snd.pow 2)
  simpa [reduce, Prod.mk_zero_zero] using h.tendsto 0

theorem reduce_rank {z : Local} (h : z.2 ≠ 0) :
    DifferentiableAt ℝ reduce z ∧ Injective (fderiv ℝ reduce z) := by
  have hd : HasFDerivAt Prod.snd (snd ℝ S ℝ) z := hasFDerivAt_snd
  have he := hasFDerivAt_fst.prodMk (hd.pow 2)
  refine ⟨he.differentiableAt, ?_⟩
  unfold reduce
  rw [he.fderiv, injective_iff_map_eq_zero]
  intro v hv
  have h₁ := congrArg Prod.fst hv
  have h₂ := congrArg Prod.snd hv
  have hz : 2 * z.2 * v.2 = 0 := by simpa using h₂
  exact Prod.ext h₁ ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero h))

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem smooth_decode (β : FlagBranchChart B s p) (q : M) : ContDiffAt ℝ ∞ (decode β q) 0 := by
  let z (w : Local) := (w.1.1, w.2)
  have hs : ContDiffAt ℝ ∞ z 0 := contDiffAt_fst.fst.prodMk contDiffAt_snd
  have h := β.signed.smooth.comp (f := z) 0 hs
  refine h.fst.prodMk (contDiffAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiffAt_pi.mp h.snd 0
  · exact contDiffAt_pi.mp h.snd 1
  · exact contDiffAt_const.add contDiffAt_fst.snd

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem smooth_encode {ρ : Pair → V} {x : Actual}
    (h : ContDiffAt ℝ ∞ ρ (x.1, ![x.2 0, x.2 1])) (q : M) :
    ContDiffAt ℝ ∞ (encode q ρ) x := by
  let f (y : Actual) := (y.1, ![y.2 0, y.2 1])
  have hs : ContDiffAt ℝ ∞ f x := by
    refine contDiffAt_fst.prodMk (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiffAt_pi.mp contDiffAt_snd 0
    · exact contDiffAt_pi.mp contDiffAt_snd 1
  have hg := h.comp (f := f) x hs
  exact (hg.fst.prodMk ((contDiffAt_pi.mp contDiffAt_snd 2).sub contDiffAt_const)).prodMk hg.snd

end Mixed

end

/-! ## Actual triples in resolved coordinates near a branch -/

section

namespace Mixed

open Chart

variable {q : M} {β : FlagBranchChart B s p} {γ : V → Q}
local notation "Triple" => (ℝ × (Fin 3 → M))
local notation "Local" => (S × ℝ)

/-- The resolved variables recover the actual triple and satisfy the
sheet and time equations. Signed separation is nonzero (F l.587–601). -/
structure Lifted (β : FlagBranchChart B s p) (q : M) (γ : V → Q)
    (x : Triple) (z : Local) : Prop where
  source : ∀ i, x.2 i ∈ (c (![p, p, q] i)).source
  decode_eq : decode β q z = coords ![p, p, q] x
  offset : c q (x.2 2) = c q q + z.1.2
  distinct : z.2 ≠ 0
  solves : augmented β q γ (reduce z) = (0, x.1)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem lifted_of_pair (h : ProjectionExtension β γ) (q : M) :
    ∀ᶠ z in 𝓝 (0 : V), ∀ x ∈ B.multiple 3,
      (β.signed.chart z).val = (x.1, ![x.2 0, x.2 1]) →
      (∀ i, x.2 i ∈ (c (![p, p, q] i)).source) →
      Lifted β q γ x ((z.1, c q (x.2 2) - c q q), z.2) := by
  filter_upwards [h.agrees, β.realizes, β.boundary] with z hγ he hb x hx hy hm
  rw [hy] at hb
  have hd : z.2 ≠ 0 := mt hb.mpr (hx.1.ne Fin.zero_ne_one)
  have hv' : c q q + (c q (x.2 2) - c q q) = c q (x.2 2) := by abel
  refine ⟨hm, ?_, hv'.symm, hd, ?_⟩
  · unfold decode
    simp only [hy, hv']
    exact Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
  · have ht : β.reduced.time (z.1, z.2 ^ 2) = x.1 :=
      he.1.symm.trans (congrArg Prod.fst hy)
    refine Prod.ext (sub_eq_zero.mpr ?_) ht
    change γ (z.1, z.2 ^ 2) = B.projection (β.reduced.time (z.1, z.2 ^ 2))
      ((c q).symm (c q q + (c q (x.2 2) - c q q)))
    rw [hγ, ht, hv', (c q).left_inv (hm 2), FlagStratumChart.time, hy]
    exact hx.2 0 2

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem center_near (s : ℝ) (p q : M) :
    (∀ᶠ x in 𝓝 (s, ![p, p, q]), ∀ i, x.2 i ∈ (c (![p, p, q] i)).source) ∧
    ContinuousAt (coords ![p, p, q]) (s, ![p, p, q]) := by
  let j := ![p, p, q]
  have ht (i : Fin 3) : Tendsto (fun x : Triple => x.2 i) (𝓝 (s, j)) (𝓝 (j i)) :=
    ((continuous_apply i).comp continuous_snd).tendsto _
  exact ⟨eventually_all.mpr fun i => (ht i).eventually_mem ((c (j i)).open_source.mem_nhds
    (mem_chart_source _ _)), continuousAt_fst.prodMk (continuousAt_pi.mpr fun i =>
      ((c (j i)).continuousAt (mem_chart_source _ _)).tendsto.comp (ht i))⟩

end Mixed

end

/-! ## A smooth parametrization of nearby actual triples -/

section

namespace Mixed

open Chart

variable {q : M} {β : FlagBranchChart B s p} {γ : V → Q}
local notation "Triple" => (ℝ × (Fin 3 → M))
local notation "Actual" => (ℝ × (Fin 3 → V))
local notation "Local" => (S × ℝ)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem available (h : ProjectionExtension β γ) (q : M) :
    ∃ f : Actual → Local, ContDiffAt ℝ ∞ f (coords ![p, p, q] (s, ![p, p, q])) ∧
      f (coords ![p, p, q] (s, ![p, p, q])) = 0 ∧
      ∀ᶠ x in 𝓝 (s, ![p, p, q]), x ∈ B.multiple 3 →
        Lifted β q γ x (f (coords ![p, p, q] x)) := by
  let g (z : V) := coords (fun _ : Fin 2 => p) (β.signed.chart z).val
  have hs : ContDiffAt ℝ ∞ g 0 := β.signed.smooth
  have hi : Injective (fderiv ℝ g 0) := β.signed.immersion
  obtain ⟨ρ, hρ, he⟩ := exists_smooth_local_leftInverse hs hi
  have he₀ : ρ (g 0) = 0 := he.self_of_nhds
  have hg : g 0 = (s, ![c p p, c p p]) := by
    unfold g
    rw [β.signed.centered]
    exact Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
  rw [hg] at hρ he₀
  refine ⟨encode q ρ, smooth_encode hρ q, ?_, ?_⟩
  · change (((ρ (s, ![c p p, c p p])).1, c q q - c q q), (ρ (s, ![c p p, c p p])).2) = _
    rw [he₀, sub_self]
    rfl
  · let a : Triple := (s, ![p, p, q])
    let l := 𝓝[B.multiple 3] a
    let f (x : Triple) := (x.1, ![x.2 0, x.2 1])
    have hm : ∀ᶠ x in l, x ∈ B.multiple 3 := self_mem_nhdsWithin
    have hf : Tendsto f l (𝓝 (s, fun _ : Fin 2 => p)) := by
      have hc : Continuous f := continuous_fst.prodMk (continuous_pi fun i => by
        fin_cases i
        · change Continuous fun x : Triple => x.2 0
          exact (continuous_apply 0).comp continuous_snd
        · change Continuous fun x : Triple => x.2 1
          exact (continuous_apply 1).comp continuous_snd)
      have hf : f a = (s, fun _ : Fin 2 => p) :=
        Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
      rw [← hf]
      exact (hc.tendsto a).mono_left nhdsWithin_le_nhds
    obtain ⟨z, hz, hy⟩ := Chart.parametrize β.signed hf (hm.mono fun x hx =>
      subset_closure (Approach.pair_mem (hx.1.ne Fin.zero_ne_one) (hx.2 0 1)))
    rw [← eventually_nhdsWithin_iff]
    have hc : ∀ᶠ x in l, ∀ i, x.2 i ∈ (c (![p, p, q] i)).source :=
      (center_near s p q).1.filter_mono nhdsWithin_le_nhds
    filter_upwards [hm, hy, hc, hz.eventually he, hz.eventually (lifted_of_pair h q)]
      with x hx hy hc he hl
    have eq : ρ (x.1, ![c p (x.2 0), c p (x.2 1)]) = z x := by
      refine Eq.trans ?_ he
      change _ = ρ (coords (fun _ : Fin 2 => p) (β.signed.chart (z x)).val)
      rw [hy.2]
      exact congrArg ρ (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl))
    change Lifted β q γ x (((ρ (x.1, ![c p (x.2 0), c p (x.2 1)])).1,
      c q (x.2 2) - c q q), (ρ (x.1, ![c p (x.2 0), c p (x.2 1)])).2)
    rw [eq]
    exact hl x hx hy.2 hc

end Mixed

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "c" => chartAt V (M := M)

open FlagFamily ProjectionRank BranchJet

variable {B : FlagFamily M} {s : ℝ} {p : M}
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

open EventEquations

/-! ## Uniqueness of the separate sheet and regularity of mixed triples -/

section

namespace Mixed

open Chart

variable {q : M} {β : FlagBranchChart B s p} {γ : V → Q}
local notation "Local" => (S × ℝ)

theorem same_third (h : β.IsTransverseSheet q) :
    ∃ U ∈ 𝓝 (s, ![p, p, q]), ∀ x ∈ U, ∀ y ∈ U, x ∈ B.multiple 3 → y ∈ B.multiple 3 →
      x.1 = y.1 → x.2 2 = y.2 2 := by
  obtain ⟨γ, hg, hi⟩ := mixed_rank h
  obtain ⟨W', hw, hW⟩ := near_inj (smooth_augmented hg q) hi
  obtain ⟨f, hf, h₀, he⟩ := available hg q
  have ht := hf.continuousAt.tendsto.comp (center_near s p q).2.tendsto
  rw [h₀] at ht
  refine ⟨_, he.and (ht.eventually (reduce_tends.eventually_mem hw)), ?_⟩
  rintro x ⟨hx, hu⟩ y ⟨hy, hv⟩ h₁ h₂ ht
  have a := hx h₁
  have b := hy h₂
  have e := hW hu hv (a.solves.trans ((congrArg (fun u => (0, u)) ht).trans b.solves.symm))
  apply (c q).injOn (a.source 2) (b.source 2)
  have hh := congrArg (fun z : Local => z.1.2) e
  exact a.offset.trans ((congrArg (c q q + ·) hh).trans b.offset.symm)

theorem regular_aux {x : B.multiple 3} (δ : FlagStratumChart (B.multiple 3) x ℝ)
    {y : ℝ → Local} (h : ∀ᶠ u in 𝓝 0, Lifted β q γ (δ.chart u).val (y u))
    (hy : DifferentiableAt ℝ y 0) (hd : DifferentiableAt ℝ (decode β q) (y 0))
    (hs : DifferentiableAt ℝ (augmented β q γ) (reduce (y 0)))
    (hi : Injective (fderiv ℝ (augmented β q γ) (reduce (y 0)))) : deriv δ.time 0 ≠ 0 := by
  have h₀ := h.self_of_nhds
  have h₁ : augmented β q γ ∘ reduce ∘ y =ᶠ[𝓝 0] fun u => (0, δ.time u) :=
    h.mono fun _ h => h.solves
  have h₂ : decode β q ∘ y =ᶠ[𝓝 0] fun u => coords ![p, p, q] (δ.chart u).val :=
    h.mono fun _ h => h.decode_eq
  obtain ⟨hr, hri⟩ := reduce_rank h₀.distinct
  have hc : ∀ i, x.val.2 i ∈ (c (![p, p, q] i)).source := by
    have hu := h₀.source
    rwa [δ.centered] at hu
  have hk := (arbitrary_coordinates δ hc).2
  rw [← h₂.fderiv_eq, fderiv_comp _ hd hy] at hk
  have hh := h₁.fderiv_eq (𝕜 := ℝ)
  have ht : ContDiffAt ℝ ∞ δ.time 0 := δ.smooth.fst
  rw [fderiv_comp (f := reduce ∘ y) _ hs (hr.comp 0 hy), fderiv_comp _ hr hy,
    ((hasFDerivAt_const (0 : Q) (0 : ℝ)).prodMk
      (ht.differentiableAt (by simp)).hasFDerivAt).fderiv] at hh
  intro he
  have hn := DFunLike.congr_fun hh 1
  have hu : fderiv ℝ y 0 1 = 0 := by
    apply hri
    rw [map_zero]
    apply hi
    rw [map_zero]
    exact hn.trans (Prod.ext rfl he)
  exact one_ne_zero (hk (by rw [ContinuousLinearMap.comp_apply, hu, map_zero, map_zero]))

end Mixed

end

/-! ## No confluence can approach an MM8 partial diagonal -/

section

namespace Mixed

open Chart

variable {q : M} {β : FlagBranchChart B s p} {γ : V → Q}

theorem differentiable_near {f : X → Y} {x : X} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((h.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono fun _ h =>
    h.differentiableAt (by simp)

theorem mixed_regular (h : β.IsTransverseSheet q) :
    ∀ᶠ x in 𝓝 (s, ![p, p, q]), ∀ h : x ∈ B.multiple 3,
      ∀ δ : FlagStratumChart (B.multiple 3) ⟨x, h⟩ ℝ, deriv δ.time 0 ≠ 0 := by
  obtain ⟨γ, hg, hi⟩ := mixed_rank h
  obtain ⟨f, hf, h₀, he⟩ := available hg q
  have hs := smooth_augmented hg q
  have hc := (center_near s p q).2.tendsto
  have ht := hf.continuousAt.tendsto.comp hc
  rw [h₀] at ht
  have hr := reduce_tends.comp ht
  filter_upwards [hc.eventually (differentiable_near hf),
    ht.eventually (differentiable_near (smooth_decode β q)),
    hr.eventually (differentiable_near hs), hr.eventually (immersion_near hs hi),
    eventually_eventually_nhds.mpr he] with x hf hd hs hi he hx δ
  let g (u : ℝ) := coords ![p, p, q] (δ.chart u).val
  have he' : ∀ᶠ u in 𝓝 0, Lifted β q γ (δ.chart u).val ((f ∘ g) u) :=
    ((tends δ).eventually he).mono fun u hu => hu (δ.chart u).property
  have hc := he'.self_of_nhds.source
  rw [δ.centered] at hc
  have hg' := (arbitrary_coordinates δ hc).1.differentiableAt (by simp)
  have eg : g 0 = coords ![p, p, q] x := by unfold g; rw [δ.centered]
  refine regular_aux δ he' (DifferentiableAt.comp _ ?_ hg') ?_ ?_ ?_
  · change DifferentiableAt ℝ f (g 0)
    rw [eg]
    exact hf
  · rw [Function.comp_apply, eg]
    exact hd
  · rw [Function.comp_apply, eg]
    exact hs
  · rw [Function.comp_apply, eg]
    exact hi

end Mixed

end

end ExoticS4.Movie.EventLimits

/-! ## No distinct nearby point attains a Morse extremum on the same fibre -/

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets FlagFamily BranchJet

variable {B : FlagFamily M} {r : ℝ}

open FlagConfiguration FlagNormals EventEquations

variable {G : Setup B}

namespace Approach

variable {A : Approach G} {D : Test} {a b d e : A.Sheet} {U : Set M}

open Chart

local notation "Orbit" => (ℝ × (Fin 2 → M))
variable {R : Set (ℝ × (Fin 2 → M))} {x : R}

theorem morse_tie {H : V → ℝ} (hs : ContDiffAt ℝ ∞ H 0)
    (hm : IsMorseDoubleHeight H) {x y : ℕ → V} (hx : Tendsto x A.along (𝓝 0))
    (hy : Tendsto y A.along (𝓝 0)) (ht : ∀ᶠ n in A.along, (x n).1 = (y n).1)
    (he : ∀ᶠ n in A.along, H (x n) = H (y n))
    (hz : ∀ᶠ n in A.along, fibre H (x n) = 0) :
    ∀ᶠ n in A.along, x n = y n := by
  obtain ⟨r, hr, hd⟩ := rolle_segment hs hx hy he
  let w n := x n + r n • (y n - x n)
  have hw : Tendsto w A.along (𝓝 0) :=
    between hx hy (hr.mono fun _ h => Ioo_subset_Icc_self h)
  have hn := hm.2
  rw [← second_fibre, (fibre_eq (smooth_fibre hs)).eq_of_nhds] at hn
  obtain ⟨U, hU, hi⟩ := pair_inj (contDiffAt_fst (𝕜 := ℝ)) (smooth_fibre hs) fun v hv hw => by
    rw [hasFDerivAt_fst.fderiv] at hv
    change v.1 = 0 at hv
    rw [BranchJet.Change.compose_row _ v, hv, zero_mul, zero_add] at hw
    exact Prod.ext hv ((mul_eq_zero.mp hw).resolve_right hn)
  filter_upwards [hx.eventually_mem hU, hw.eventually_mem hU, hw.eventually (fibre_eq hs),
    hr, hd, ht, hz] with n hx hw hv hr hd ht hz
  by_contra hne
  have h₁ : (y n - x n).1 = 0 := sub_eq_zero.mpr ht.symm
  have h₂ : (y n - x n).2 ≠ 0 := fun h => hne (sub_eq_zero.mp (Prod.ext h₁ h)).symm
  rw [BranchJet.Change.compose_row _ (y n - x n), h₁, zero_mul, zero_add] at hd
  have he : w n = x n := hi hw hx (Prod.ext (by simp [w, ht])
    ((hv.trans ((mul_eq_zero.mp hd).resolve_left h₂)).trans hz.symm))
  exact hne (sub_eq_zero.mp ((smul_eq_zero.mp (add_eq_left.mp he)).resolve_left hr.1.ne')).symm

theorem same_pair {q : B.multiple 2} {D : FlagDoubleTimeChart B q}
    (hc : q.val = (A.t, ![a.center, b.center]))
    (hm : IsMorseDoubleHeight (D.chart.height B 0))
    (ha : CriticalPair a b (B.multiple 2)) (hd : Cross d e)
    (h₁ : d.center = a.center) (h₂ : e.center = b.center)
    (he : Tie a d) : ∀ᶠ n in A.along, a.point n = d.point n ∧ b.point n = e.point n := by
  obtain ⟨z, hz, hu⟩ := ha.coordinates D.chart hc Subset.rfl
  have ht := pair_tends d e
  rw [h₁, h₂, ← hc] at ht
  obtain ⟨w, hw, hv⟩ := Chart.parametrize D.chart ht hd.member
  have hf : ∀ᶠ n in A.along, (z n).1 = (w n).1 ∧
      D.chart.height B 0 (z n) = D.chart.height B 0 (w n) ∧
      fibre (D.chart.height B 0) (z n) = 0 := by
    filter_upwards [hu, hv, he, hz.eventually D.time_eq, hw.eventually D.time_eq,
      hz.eventually (jac_fibre D)] with n hu hv he ht hs hj
    have hh := flag_eq hu.1 hv.2 he
    have ht' : D.chart.time (z n) = D.chart.time (w n) := by
      have h := congrArg Prod.fst hh
      exact h
    rw [ht, hs] at ht'
    have hh' := congrArg Prod.snd hh
    exact ⟨add_left_cancel ht', hh', hj.symm.trans hu.2⟩
  have eq := morse_tie D.contDiffAt_height hm hz hw (hf.mono fun _ h => h.1)
    (hf.mono fun _ h => h.2.1) (hf.mono fun _ h => h.2.2)
  filter_upwards [hu, hv, eq] with n hu hv e
  have h := hv.2
  rw [← e, hu.1] at h
  exact ⟨congrArg (fun u : Orbit => u.2 0) h, congrArg (fun u : Orbit => u.2 1) h⟩

end Approach
end ExoticS4.Movie.EventLimits
