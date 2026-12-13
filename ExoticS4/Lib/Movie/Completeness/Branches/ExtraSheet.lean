module

public import ExoticS4.Lib.Movie.Completeness.Branches.Events

/-! # A branch meeting a separate sheet (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchJet

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "Ambient" => FlagAmbientSpace
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets MixedFlagSites

local notation "DMap" => (V →L[ℝ] Q)
local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily

local notation "T" => (S × ℝ)
local notation "W" => (V × ℝ)
variable {f : S → Q} {b : Bool} {x : T} {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {m l : ℕ}
local notation "Data" => (ℝ × W × W)
local notation "Values" => (Fin 6 → Q)
local notation "Info" => (Jet × Values)

/-! ## Adding a separate sheet to a signed-jet test -/

section

namespace Contact

local notation "Base" => (T × V)
local notation "Two" => (Fin 2 → Info)

/-- Independent variations of the contact equations by realizable derivatives (F l.587–601). -/
def Full (b : Bool) (u : X → Data) (G : Set X) (R : X → Info → DMap → Y) : Prop :=
  ∀ x ∈ G, ∀ (v : Info) (D : DMap) (y : Y) (z : V),
    ∃ w : Info, Available b (u x) z w ∧ ∃ L : DMap, ∀ t : ℝ,
      R x (v + t • w) (D + t • L) = R x v D + t • y

/-- The coincidence equation together with the additional contact equations (F l.587–601). -/
def rows (R : X → Info → DMap → Y) (x : X) (v : Two) :=
  ((v 0).1.1 - (v 1).1.1, R x (v 0) (v 1).1.2.1)

theorem available_tangent (b : Bool) (x : Data) (z : V) (y : Q) (L : DMap) :
    ∃ w : Info, Available b x z w ∧ w.1.1 = y ∧ w.1.2.1 = L := by
  obtain ⟨w, hw, he, _⟩ := available_third b x z (y, L, 0) (fun _ _ => rfl) 0
  exact ⟨w, hw, congrArg Prod.fst he, congrArg (fun j => j.2.1) he⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem sufficient {u : X → Data} {G : Set X} {R : X → Info → DMap → Y}
    (h : Full b u G R) :
    Sufficient (k := 1) (fun _ => b) (fun x _ => u x) G (rows R) := by
  intro x hx v hz y z
  obtain ⟨w, hw, L, hL⟩ := h x hx (v 0) (v 1).1.2.1 y.2 (z 0)
  obtain ⟨a, ha, h₁, h₂⟩ := available_tangent b (u x) (z 1) (w.1.1 - y.1) L
  refine ⟨![w, a], ?_, fun t => Prod.ext ?_ ?_⟩
  · intro i
    fin_cases i
    · exact hw
    · exact ha
  · have h₀ : (v 0).1.1 - (v 1).1.1 = 0 := congrArg Prod.fst hz
    change ((v 0).1.1 + t • w.1.1) - ((v 1).1.1 + t • a.1.1) = t • y.1
    rw [h₁, smul_sub, sub_eq_zero.mp h₀]
    abel
  · have h₀ : R x (v 0) (v 1).1.2.1 = 0 := congrArg Prod.snd hz
    change R x (v 0 + t • w) ((v 1).1.2.1 + t • a.1.2.1) = t • y.2
    rw [h₂, hL, h₀, zero_add]

/-- Contact equations evaluated on the actual sheets (F l.587–601). -/
def equation (b : Bool) (q : X → Base) (u : X → Data) (R : X → Info → DMap → Y)
    (B : FlagFamily M) (j l : M) (x : X) : Q × Y :=
  let p := (q x).1.1
  let v := (q x).2
  let f := B.projection p.1 ∘ (c j).symm
  let g := B.projection p.1 ∘ (c l).symm
  (f p.2 - g v, R x (observe b (u x) p.2 f) (fderiv ℝ g v))

end Contact

end

/-! ## The rank theorem for branch and separate-sheet contacts -/

section

namespace Contact

local notation "Base" => (T × V)
local notation "Two" => (Fin 2 → Info)

/-- A condition in every pair of charts at an active double point (F l.587–601). -/
def AtPair (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E) (cut : E → ℝ) (a : P)
    (test : FlagFamily M → M → M → S → V → Prop) : Prop :=
  AtActive F e cut a 1 fun B q => ∀ j ∈ SpatialJets.cover F, ∀ l ∈ SpatialJets.cover F,
    q.val.2 0 ∈ (c j).source → q.val.2 1 ∈ (c l).source →
      test B j l (q.val.1, c j (q.val.2 0)) (c l (q.val.2 1))

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem ae_rank (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 11 ≤ d)
    {q : X → Base} {u : X → Data} {G : Set X} {R : X → Info → DMap → Y}
    (hq : ContDiff ℝ ∞ q) (hu : ContDiff ℝ ∞ u)
    (hr : ContDiff ℝ ∞ (fun p : X × Info × DMap => R p.1 p.2.1 p.2.2))
    (h : Full b u G R) :
    ∀ᵐ a : P ∂Measure.addHaar, AtPair F e cut a fun B j l z v =>
      ∀ x ∈ G, (q x).1.1 = z → (q x).2 = v → equation b q u R B j l x = 0 →
        Surjective (fderiv ℝ (equation b q u R B j l) x) := by
  let s (x : X) := (q x).1.1.1
  let w (x : X) : Fin 2 → V := ![(q x).1.1.2, (q x).2]
  have hw (i : Fin 2) : ContDiff ℝ ∞ (w · i) := by
    fin_cases i
    · exact hq.fst.fst.snd
    · exact hq.snd
  have hh : ContDiff ℝ ∞ (uncurry (rows R)) := by
    have h₀ : ContDiff ℝ ∞ (fun p : X × Two => p.2 0) := by fun_prop
    have h₁ : ContDiff ℝ ∞ (fun p : X × Two => p.2 1) := by fun_prop
    exact (h₀.fst.fst.sub h₁.fst.fst).prodMk
      (hr.comp (contDiff_fst.prodMk (h₀.prodMk h₁.fst.snd.fst)))
  filter_upwards [ae_observed F e hb (k := 1) hd s w hq.fst.fst.fst hw _ _
    (fun _ => hu) G (rows R) hh (sufficient h)] with a ha
  intro hv B p _ act j hj l hl mj ml x hx he₁ he₂ hz
  let js := ![j, l]
  have mem (i : Fin 2) : p.val.2 i ∈ (c (js i)).source := by
    fin_cases i
    · exact mj
    · exact ml
  have hjs (i : Fin 2) : js i ∈ SpatialJets.cover F := by
    fin_cases i
    · exact hj
    · exact hl
  have h₀ (i : Fin 2) : w x i = c (js i) (p.val.2 i) := by
    fin_cases i
    · exact congrArg Prod.snd he₁
    · exact he₂
  have h₁ (i : Fin 2) : (c (js i)).symm (w x i) = p.val.2 i := by
    rw [h₀, (c (js i)).left_inv (mem i)]
  have h₂ : s x = p.val.1 := congrArg Prod.fst he₁
  exact ha hv js hjs x hx (fun i => h₀ i ▸ (c (js i)).map_source (mem i))
    (fun i m he => p.property.1 ((h₁ i).symm.trans (he.trans (h₁ m))))
    (fun i => by change cut (e (s x, F.embed (s x) ((c (js i)).symm (w x i)))) ≠ 0
                 rw [h₁, h₂]; exact act i) hz

end Contact

end

/-! ## Dimension exclusions for collisions with a separate sheet -/

section

namespace Contact

local notation "Base" => (T × V)

/-- Absence of a solution of the auxiliary contact equations (F l.587–601). -/
def Excluded (b : Bool) (u : Base × X → Data) (G : Set (Base × X))
    (R : Base × X → Info → DMap → Y) (B : FlagFamily M) (j l : M) (z : S) (v : V) : Prop :=
  ∀ r x, let a := (((z, r), v), x)
    a ∈ G → R a (observe b (u a) z.2 (B.projection z.1 ∘ (c j).symm))
      (slope B l (z.1, v)) ≠ 0

theorem ae_excluded [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 11 ≤ d)
    {u : Base × X → Data} {G : Set (Base × X)} {R : Base × X → Info → DMap → Y}
    (hu : ContDiff ℝ ∞ u)
    (hr : ContDiff ℝ ∞ (fun p : (Base × X) × Info × DMap => R p.1 p.2.1 p.2.2))
    (h : Full b u G R) (dim : 3 + Module.finrank ℝ X < Module.finrank ℝ Y) :
    ∀ᵐ a : P ∂Measure.addHaar, AtPair F e cut a (Excluded b u G R) := by
  filter_upwards [ae_rank F e hb hd contDiff_fst hu (R := R) hr h] with a ha
  intro hv B p hp act j hj l hl mj ml r x q hq hz
  have he : equation b Prod.fst u R B j l q = 0 := by
    refine Prod.ext (sub_eq_zero.mpr ?_) hz
    change B.projection p.val.1 ((c j).symm (c j (p.val.2 0))) =
      B.projection p.val.1 ((c l).symm (c l (p.val.2 1)))
    rw [(c j).left_inv mj, (c l).left_inv ml]
    exact p.property.2 _ _
  have h₀ := ha hv p hp act j hj l hl mj ml q hq rfl rfl he
  have bound := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ (equation b Prod.fst u R B j l) q).toLinearMap) h₀
  simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod] at bound
  omega

/-- A signed arc with fixed midpoint and direction (F l.587–601). -/
def basic (x : Base) : Data := (x.1.2, 0, 0)

/-- The coincidence and kernel equations at a branch on another sheet (F l.587–601). -/
def contactMap (B : FlagFamily M) (j l : M) (b : Bool) (x : Base) : Q × Q :=
  (Confluence.position B j x.1.1 - Confluence.position B l (x.1.1.1, x.2), boundary B j b x.1)

theorem basic_full (b : Bool) : Full b basic univ (fun x v _ => raw b x.1.2 v.1) := by
  intro x _ v D y z
  obtain ⟨w, hw, _, he⟩ := available_tangent b (basic x) z 0 ((axis b).smulRight y)
  refine ⟨w, hw, 0, fun t => ?_⟩
  change (v.1.2.1 + t • w.1.2.1) (dir b x.1.2) = v.1.2.1 (dir b x.1.2) + t • y
  rw [add_apply, smul_apply, he, smulRight_apply, axis_dir, one_smul]

theorem ae_contact (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 11 ≤ d) (b : Bool) :
    ∀ᵐ a : P ∂Measure.addHaar, AtPair F e cut a fun B j l z v =>
      ∀ r, contactMap B j l b ((z, r), v) = 0 →
        Injective (fderiv ℝ (contactMap B j l b) ((z, r), v)) := by
  filter_upwards [ae_rank F e hb hd contDiff_id (u := basic) (by unfold basic; fun_prop)
    (R := fun x v _ => raw b x.1.2 v.1) (by unfold raw dir; fun_prop) (basic_full b)] with a ha
  intro hv B p hp act j hj l hl mj ml r hz
  exact ((isInvertible_iff_surjective_of_finrank_eq
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod])).mpr
    (ha hv p hp act j hj l hl mj ml ((_, r), _) trivial rfl rfl hz)).injective

end Contact

end

end ExoticS4.Movie.BranchJet

namespace ExoticS4.Movie.BranchJet

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "Ambient" => FlagAmbientSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)
local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "T" => (S × ℝ)
local notation "W" => (V × ℝ)
variable {f : S → Q} {b : Bool} {x : T} {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
local notation "north" => ((0, 1) : V)
variable {m l : ℕ}
local notation "Data" => (ℝ × W × W)
local notation "Values" => (Fin 6 → Q)
local notation "Info" => (Jet × Values)

/-! ## Two branches and nonregular boundary time at a contact -/

section

namespace Contact

local notation "Base" => (T × V)

/-- The two kernel equations at a coincident pair of branches (F l.587–601). -/
def twin (b l : Bool) (x : Base × ℝ) (v : Info) (D : DMap) :=
  (raw b x.1.1.2 v.1, D (dir l x.2))

/-- The branch equation and a tangent with zero time component (F l.587–601). -/
def stationary (b l : Bool) (x : Base × V) (v : Info) (_ : DMap) :=
  (raw b x.1.1.2 v.1, rate b x.1.1.2 (tangentDir l x.2) v.1)

theorem twin_full (b l : Bool) : Full b (basic ∘ Prod.fst) univ (twin b l) := by
  intro x _ v D y z
  obtain ⟨w, hw, _, he⟩ := available_tangent b (basic x.1) z 0 ((axis b).smulRight y.1)
  refine ⟨w, hw, (axis l).smulRight y.2, fun t => Prod.ext ?_ ?_⟩
  · change (v.1.2.1 + t • w.1.2.1) (dir b x.1.1.2) = v.1.2.1 (dir b x.1.1.2) + t • y.1
    rw [add_apply, smul_apply, he, smulRight_apply, axis_dir, one_smul]
  · change (D + t • (axis l).smulRight y.2) (dir l x.2) = D (dir l x.2) + t • y.2
    rw [add_apply, smul_apply, smulRight_apply, axis_dir, one_smul]

theorem raw_affine (b : Bool) (r : ℝ) (v w : Jet) (t : ℝ) :
    raw b r (v + t • w) = raw b r v + t • raw b r w := rfl

theorem rate_affine (b : Bool) (r : ℝ) (u : W) (v w : Jet) (t : ℝ) :
    rate b r u (v + t • w) = rate b r u v + t • rate b r u w := by
  change (v.2.2 + t • w.2.2) u.1 (dir b r) + u.2 • (v.2.1 + t • w.2.1) (basis (!b)) = _
  unfold rate
  rw [add_apply, add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_add,
    smul_comm u.2 t, add_add_add_comm, smul_add]

theorem stationary_full (b l : Bool) : Full b (basic ∘ Prod.fst) univ (stationary b l) := by
  intro x _ v D y z
  obtain ⟨j, hj, h₁, h₂⟩ := lift_rate b x.1.1.2 (tangentDir l x.2) (dir_ne _ _) y
  obtain ⟨w, hw, e, _⟩ := available_third b (basic x.1) z j hj 0
  refine ⟨w, hw, 0, fun t => Prod.ext ?_ ?_⟩
  · exact (raw_affine b x.1.1.2 v.1 w.1 t).trans (by rw [e, h₁]; rfl)
  · exact (rate_affine b x.1.1.2 (tangentDir l x.2) v.1 w.1 t).trans (by rw [e, h₂]; rfl)

theorem ae_twin (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 11 ≤ d) (b l : Bool) :
    ∀ᵐ a : P ∂Measure.addHaar, AtPair F e cut a (Excluded b (basic ∘ Prod.fst) univ (twin b l)) :=
  ae_excluded F e hb hd (by unfold basic; fun_prop) (by unfold twin raw dir; fun_prop)
    (twin_full b l) (by simp [FlagProjectionSpace, Module.finrank_prod])

theorem ae_stationary (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 11 ≤ d) (b l : Bool) :
    ∀ᵐ a : P ∂Measure.addHaar, AtPair F e cut a
      (Excluded b (basic ∘ Prod.fst) univ (stationary b l)) :=
  ae_excluded F e hb hd (by unfold basic; fun_prop)
    (by unfold stationary raw rate tangentDir dir; fun_prop) (stationary_full b l)
      (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod])

end Contact

end

/-! ## Normal curvature at a branch and separate-sheet contact -/

section

namespace Contact

local notation "Base" => (T × V)

/-- Conormals for which both terms of the height decomposition are nonzero (F l.587–601). -/
def regularNormals : Set (Base × Cov) := {x | ht - x.2 ≠ 0 ∧ x.2 ≠ 0}

/-- The kernel equation and tangency to the separate sheet through second order (F l.587–601). -/
def nullRows (b : Bool) (x : Base × Cov) (v : Info) (D : DMap) : Q × ℝ × Dual × ℝ :=
  let w := dir b x.1.1.2
  (v.1.2.1 w, (ht - x.2) (v.1.2.1 (basis (!b))), x.2.comp D,
    (ht - x.2) (v.1.2.2 w w))

theorem null_affine (b : Bool) (x : Base × Cov) (v w : Info) (D L : DMap) (t : ℝ) :
    nullRows b x (v + t • w) (D + t • L) = nullRows b x v D + t • nullRows b x w L := by
  simp only [nullRows, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_apply,
    smul_apply, map_add, map_smul, comp_add, comp_smul, Prod.smul_mk, Prod.mk_add_mk]

theorem null_full (b : Bool) : Full b (basic ∘ Prod.fst) regularNormals (nullRows b) := by
  intro x hx v D y z
  obtain ⟨e, he⟩ := (ContinuousLinearMap.surjective_iff_ne_zero.mpr hx.1) 1
  obtain ⟨f, hf⟩ := (ContinuousLinearMap.surjective_iff_ne_zero.mpr hx.2) 1
  let σ := x.1.1.2
  let m := axis (!b) - σ • axis b
  let L := (axis b).smulRight y.1 + m.smulRight (y.2.1 • e)
  let K := y.2.2.1.smulRight f
  have hL : L (dir b σ) = y.1 := by simp [L, m]
  have hE : (ht - x.2) (L (basis (!b))) = y.2.1 := by
    have h : L (basis (!b)) = y.2.1 • e := by simp [L, m]
    rw [h, map_smul, he, smul_eq_mul, mul_one]
  have hK : x.2.comp K = y.2.2.1 := by
    exact ContinuousLinearMap.ext fun u => by simp [K, hf]
  obtain ⟨A, hA, h⟩ := lift_hessian (dir_ne b σ) ((axis b).smulRight (y.2.2.2 • e))
  have hN : (ht - x.2) (A (dir b σ) (dir b σ)) = y.2.2.2 := by
    rw [h, smulRight_apply, axis_dir, one_smul, map_smul, he, smul_eq_mul, mul_one]
  obtain ⟨w, hw, eq, _⟩ := available_third b (basic x.1) z (0, L, A) hA 0
  have hy : nullRows b x w K = y := by
    unfold nullRows
    rw [eq]
    exact Prod.ext hL (Prod.ext hE (Prod.ext hK hN))
  exact ⟨w, hw, K, fun t => (null_affine b x v w D K t).trans (by rw [hy])⟩

theorem ae_null (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 11 ≤ d) (b : Bool) :
    ∀ᵐ a : P ∂Measure.addHaar, AtPair F e cut a
      (Excluded b (basic ∘ Prod.fst) regularNormals (nullRows b)) :=
  ae_excluded F e hb hd (by unfold basic; fun_prop)
    (by unfold nullRows dir; fun_prop) (null_full b)
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod,
      dual_finrank_eq])

end Contact

end

/-! ## Horizontal and inward-velocity exclusions at MM8 -/

section

namespace Contact

local notation "Base" => (T × V)

/-- Arc data for the contact equations (F l.587–601). -/
def contactData (x : Base × W) : Data := (x.1.1.2, x.2, 0)

/-- Arc data for differentiation in the inward direction (F l.587–601). -/
def inwardData (x : Base × W × V) : Data := (x.1.1.2, x.2.1, 0)

/-- Odd derivatives of the projected pair and the inward tangency equation (F l.587–601). -/
def inward (x : Base × W × V) (v : Info) (D : DMap) :=
  (v.2 1, v.2 3, v.2 2 - D x.2.2)

theorem horizontal_full (b : Bool) :
    Full b contactData univ (fun _ v _ => low v) := by
  intro x _ v D y z
  obtain ⟨w, hw, h⟩ := high_available b (contactData x) z (y, 0)
  have e : low w = y := congrArg Prod.fst h
  exact ⟨w, hw, 0, fun t => (low_affine v w t).trans (by rw [e])⟩

theorem inward_full (b : Bool) : Full b inwardData univ inward := by
  intro x _ v D y z
  obtain ⟨w, hw, h⟩ := available_values b (inwardData x) z ![0, y.1, y.2.2, y.2.1, 0, 0]
  refine ⟨w, hw, 0, fun t => Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change v.2 1 + t • w.2 1 = _
    rw [h]
    rfl
  · change v.2 3 + t • w.2 3 = _
    rw [h]
    rfl
  · change v.2 2 + t • w.2 2 - (D + t • 0) x.2.2 = (v.2 2 - D x.2.2) + t • y.2.2
    rw [h, smul_zero, add_zero, add_sub_right_comm]
    rfl

theorem ae_horizontal (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 11 ≤ d) (b : Bool) :
    ∀ᵐ a : P ∂Measure.addHaar, AtPair F e cut a
      (Excluded b contactData univ (fun _ v _ => low v)) :=
  ae_excluded F e hb hd (by unfold contactData; fun_prop)
    (smooth_low.comp contDiff_snd.fst) (horizontal_full b)
      (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod])

theorem ae_inward (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 11 ≤ d) (b : Bool) :
    ∀ᵐ a : P ∂Measure.addHaar, AtPair F e cut a (Excluded b inwardData univ inward) :=
  ae_excluded F e hb hd (by unfold inwardData; fun_prop) (by unfold inward; fun_prop)
    (inward_full b) (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod])

end Contact

end

/-! ## The simultaneous MM8 tests in a fixed pair of charts -/

section

namespace Contact

/-- Rank and exclusion tests for a branch meeting a separate sheet (F l.587–601). -/
structure Tests (B : FlagFamily M) (j l : M) (z : S) (v : V) : Prop where
  contact : ∀ b r, contactMap B j l b ((z, r), v) = 0 →
    Injective (fderiv ℝ (contactMap B j l b) ((z, r), v))
  other : ∀ b i, Excluded b (basic ∘ Prod.fst) univ (twin b i) B j l z v
  regular : ∀ b i, Excluded b (basic ∘ Prod.fst) univ (stationary b i) B j l z v
  horizontal : ∀ b, Excluded b contactData univ (fun _ w _ => low w) B j l z v
  ray : ∀ b, Excluded b inwardData univ inward B j l z v
  curvature : ∀ b, Excluded b (basic ∘ Prod.fst) regularNormals (nullRows b) B j l z v

theorem ae_tests (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 11 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, AtPair F e cut a Tests := by
  filter_upwards [ae_all_iff.mpr (ae_contact F e hb hd), ae_all_iff.mpr fun b =>
    ae_all_iff.mpr (ae_twin F e hb hd b), ae_all_iff.mpr fun b =>
    ae_all_iff.mpr (ae_stationary F e hb hd b), ae_all_iff.mpr (ae_horizontal F e hb hd),
    ae_all_iff.mpr (ae_inward F e hb hd), ae_all_iff.mpr (ae_null F e hb hd)] with a
    hc ht hr hh hi hn
  intro hu B q hp act j hj l hl mj ml
  exact ⟨fun b => hc b hu q hp act j hj l hl mj ml,
    fun b i => ht b i hu q hp act j hj l hl mj ml,
    fun b i => hr b i hu q hp act j hj l hl mj ml,
    fun b => hh b hu q hp act j hj l hl mj ml,
    fun b => hi b hu q hp act j hj l hl mj ml,
    fun b => hn b hu q hp act j hj l hl mj ml⟩

variable {l y : M}

theorem separate (R : Resolved B s p j b r) (hm : y ∈ (c l).source)
    (h : Tests B j l (s, c j p) (c l y)) : ¬ B.IsBranch s y := by
  intro hy
  obtain ⟨i, u, hu⟩ := kernel_dir (slope_singular hm hy)
  exact h.other b i r u trivial (Prod.ext R.zero hu)

theorem timed (R : Resolved B s p j b r)
    (h : Tests B j l (s, c j p) (c l y)) :
    ∃ D : Resolved B s p j b r, D.Timed := by
  apply R.timed
  intro hz
  obtain ⟨i, u, hu⟩ := R.speed_rate hz
  exact h.regular b i r u trivial (Prod.ext R.zero hu)

theorem ordinary {R : Resolved B s p j b r} (hr : R.Timed)
    (h : Tests B j l (s, c j p) (c l y)) : Change.Ordinary R.chart.reduced := by
  refine ⟨?_, ?_⟩
  · rw [hr.time_derivative]; exact one_ne_zero
  intro hz
  obtain ⟨h₁, h₃, _, he⟩ := hr.boundary_vector.self_of_nhds
  rw [show ((0 : ℝ), (0 : ℝ)) = (0 : V) from rfl, hz, mul_zero] at he
  apply h.horizontal b r (R.coefficient 2 0) trivial
  simp only [show ((0 : ℝ), (0 : ℝ)) = (0 : V) from rfl, Resolved.vector,
    Resolved.parameter_zero, Resolved.midpoint_zero] at h₁ h₃ he
  exact Prod.ext h₁ (Prod.ext h₃ he)

theorem transverse_ray {R : Resolved B s p j b r} (hr : R.Timed)
    (h : Tests B j l (s, c j p) (c l y)) (v : V) :
    fderiv ℝ R.γ 0 north ≠ slope B l (s, c l y) v := by
  intro hv
  obtain ⟨h₁, h₃, h₂, _⟩ := hr.boundary_vector.self_of_nhds
  rw [show ((0 : ℝ), (0 : ℝ)) = (0 : V) from rfl, hv, ← map_smul] at h₂
  apply h.ray b r (R.coefficient 2 0, (2 : ℝ) • v) trivial
  simp only [show ((0 : ℝ), (0 : ℝ)) = (0 : V) from rfl, Resolved.vector,
    Resolved.parameter_zero, Resolved.midpoint_zero] at h₁ h₃ h₂
  exact Prod.ext h₁ (Prod.ext h₃ (sub_eq_zero.mpr h₂))

end Contact

end

end ExoticS4.Movie.BranchJet
