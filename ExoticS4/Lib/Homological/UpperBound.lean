/-
Homological upper bounds on internal bar terms.
X l.5857–5864.
-/
module

public import ExoticS4.Lib.Homological.FieldFormality
public import ExoticS4.Lib.Homological.Quotient
public import ExoticS4.Lib.Homological.RelativeBound

/-!
# Homological upper bounds on bigraded complexes

Over a field each bigraded complex retracts onto its bigraded cohomology
with zero differential. Tensor products add the upper bounds. Direct sums
and the graded reductions used for the cyclic bar preserve the bounds
needed in X l.5862–5864.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.GComplex

open DirectSum TensorProduct

section CommRingBounds

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- Upper bound `CohHLE n` passes along any chain map injective on cohomology
(X 5862–5864). -/
theorem CohHLE.of_injective (φ : Hom A B) (hφ : Function.Injective φ.mapH) {n : ℤ}
    (hB : B.CohHLE n) : A.CohHLE n := by
  intro h q hh
  rw [eq_bot_iff]
  intro ξ hξ
  have hm := φ.mapH_mem_Hdeg hξ
  rw [hB h q hh, Submodule.mem_bot] at hm
  rw [Submodule.mem_bot]
  exact hφ (hm.trans (map_zero φ.mapH).symm)

/-- Upper bound `CohHLE n` passes along any chain map surjective on cohomology
(X 5862–5864). -/
theorem CohHLE.of_surjective (φ : Hom A B) (hφ : Function.Surjective φ.mapH) {n : ℤ}
    (hA : A.CohHLE n) : B.CohHLE n := by
  intro h q hh
  rw [eq_bot_iff]
  intro η hη
  obtain ⟨ξ, rfl⟩ := hφ η
  have hproj : A.HProj (h, q) ξ = 0 := by
    have hm := A.HProj_mem (h, q) ξ
    rw [hA h q hh, Submodule.mem_bot] at hm
    exact hm
  obtain ⟨y, hy, hydeg, hyeq⟩ := B.exists_cls_of_mem_Hdeg hη
  have hBproj : B.HProj (h, q) (φ.mapH ξ) = φ.mapH ξ := by
    rw [← hyeq, B.HProj_cls]
    exact B.cls_congr _ hy (B.proj_of_mem (h, q) hydeg)
  rw [Submodule.mem_bot, ← hBproj, ← φ.mapH_HProj (h, q) ξ, hproj, map_zero]

end CommRingBounds

variable {k : Type} [Field k]

/-- The induced bigraded subcomplex of cocycles. -/
@[expose] def cycleSubcomplex (A : GComplex k) : A.Subcomplex where
  carrier := A.cocycles
  sgn_mem x hx := (A.d_sgn x).trans (by simp only [LinearMap.mem_ker.mp hx, map_zero, neg_zero])
  d_mem x _ := A.d_d x
  proj_mem p x hx := (A.d_proj_shift p x).trans (by rw [LinearMap.mem_ker.mp hx, map_zero])

private theorem cycleSubcomplex_d (A : GComplex k) : (cycleSubcomplex A).complex.d = 0 :=
  LinearMap.ext fun x => Subtype.ext x.property

/-- Coboundaries as a graded subcomplex of the cocycles. -/
@[expose] def boundarySubcomplex (A : GComplex k) : (cycleSubcomplex A).complex.Subcomplex where
  carrier := A.coboundaries.comap A.cocycles.subtype
  sgn_mem x hx := by
    obtain ⟨y, hy⟩ := hx
    exact ⟨-A.sgn y, by simp only [map_neg, A.d_sgn, neg_neg, hy]; rfl⟩
  d_mem x _ := by rw [cycleSubcomplex_d, LinearMap.zero_apply]; exact zero_mem _
  proj_mem p x hx := by
    obtain ⟨y, hy⟩ := hx
    refine ⟨A.proj (p.1 - 1, p.2) y, ?_⟩
    change A.d _ = (cycleSubcomplex A).incl.f ((cycleSubcomplex A).complex.proj p x)
    rw [(cycleSubcomplex A).incl.proj_apply, A.d_proj_shift, sub_add_cancel]
    exact congrArg (A.proj p) hy

/-- The cohomology of a bigraded complex as a chain complex with zero
differential (X l.5862–5864). -/
@[expose] def quotientCohomologyComplex (A : GComplex k) : GComplex k := (boundarySubcomplex A).quotient

theorem quotientCohomologyComplex_d (A : GComplex k) : A.quotientCohomologyComplex.d = 0 :=
  LinearMap.ext ((boundarySubcomplex A).carrier.mkQ_surjective.forall.2 fun x =>
    congrArg (boundarySubcomplex A).carrier.mkQ
      (LinearMap.congr_fun (cycleSubcomplex_d A) x) |>.trans (map_zero _))

theorem quotientCohomologyComplex_deg (A : GComplex k) (h q : ℤ) :
    A.quotientCohomologyComplex.deg h q = A.Hdeg h q := rfl

private def cycleSection (A : GComplex k) :
    A.quotientCohomologyComplex.V →ₗ[k] (cycleSubcomplex A).complex.V :=
  ((boundarySubcomplex A).carrier.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (boundarySubcomplex A).carrier.mkQ_surjective)).choose

private theorem cycleSection_apply (A : GComplex k) (x : A.quotientCohomologyComplex.V) :
    (boundarySubcomplex A).quotientMap.f (cycleSection A x) = x :=
  LinearMap.congr_fun ((boundarySubcomplex A).carrier.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (boundarySubcomplex A).carrier.mkQ_surjective)).choose_spec x

private def cohomologyToCycles (A : GComplex k) :
    Hom A.quotientCohomologyComplex (cycleSubcomplex A).complex where
  f := homogeneousPart (cycleSection A) 0 0
  comm := by rw [cycleSubcomplex_d, quotientCohomologyComplex_d, LinearMap.comp_zero, LinearMap.zero_comp]
  deg_le := fun h q x hx => by
    change homogeneousPart (cycleSection A) 0 0 x ∈ (cycleSubcomplex A).complex.deg h q
    simpa only [add_zero] using homogeneousPart_mem (cycleSection A) 0 0 hx

private theorem cohomologyToCycles_apply (A : GComplex k) (x : A.quotientCohomologyComplex.V) :
    (boundarySubcomplex A).quotientMap.f ((cohomologyToCycles A).f x) = x := by
  let Q := (boundarySubcomplex A).quotientMap
  suffices h : Q.f ∘ₗ (cohomologyToCycles A).f = LinearMap.id from LinearMap.congr_fun h x
  refine A.quotientCohomologyComplex.hom_ext fun h q y hy => ?_
  change Q.f (homogeneousPart (cycleSection A) 0 0 y) = y
  rw [homogeneousPart_apply (cycleSection A) 0 0 hy, add_zero, add_zero, Q.proj_apply]
  exact (congrArg (A.quotientCohomologyComplex.proj (h, q)) (cycleSection_apply A y)).trans
    (A.quotientCohomologyComplex.proj_of_mem (h, q) hy)

private def embedCohomology (A : GComplex k) : Hom A.quotientCohomologyComplex A :=
  (cycleSubcomplex A).incl.comp (cohomologyToCycles A)

private theorem embedCohomology_cls (A : GComplex k) (x : A.quotientCohomologyComplex.V)
    (hx : A.quotientCohomologyComplex.d x = 0) :
    (embedCohomology A).mapH (A.quotientCohomologyComplex.cls x hx) = x :=
  ((embedCohomology A).mapH_cls x hx).trans (cohomologyToCycles_apply A x)

private theorem embedCohomology_quasiIso (A : GComplex k) : (embedCohomology A).QuasiIso := by
  constructor
  · intro ξ η he
    obtain ⟨x, hx, rfl⟩ := A.quotientCohomologyComplex.exists_cls ξ
    obtain ⟨y, hy, rfl⟩ := A.quotientCohomologyComplex.exists_cls η
    rw [embedCohomology_cls, embedCohomology_cls] at he
    subst y
    rfl
  · intro ξ
    have hξ : A.quotientCohomologyComplex.d ξ = 0 := LinearMap.congr_fun (quotientCohomologyComplex_d A) ξ
    exact ⟨A.quotientCohomologyComplex.cls ξ hξ, embedCohomology_cls A ξ hξ⟩

/-- A complex over a field has a bigraded deformation retract onto its cohomology. -/
def cohomologyRetract (A : GComplex k) : DeformationRetract A A.quotientCohomologyComplex :=
  .ofQuasiIsoFromZero (embedCohomology A) (embedCohomology_quasiIso A) (quotientCohomologyComplex_d A)


variable {A A' B B' : GComplex k}

private theorem retraction_sgn (r : DeformationRetract A A') (x : A.V) :
    A.sgn (r.homotopy x) = -r.homotopy (A.sgn x) := by
  suffices h : A.sgn ∘ₗ r.homotopy = -(r.homotopy ∘ₗ A.sgn) from LinearMap.congr_fun h x
  refine A.hom_ext fun h q y hy => ?_
  change A.sgn (r.homotopy y) = -r.homotopy (A.sgn y)
  rw [A.sgn_deg _ _ _ (r.homotopy_deg hy), A.sgn_deg _ _ _ hy, map_zsmul,
    negOnePow_pred_val, neg_smul]

private def tensorHomotopy (r : DeformationRetract A A') (s : DeformationRetract B B') :
    (A.tensor B).V →ₗ[k] (A.tensor B).V :=
  TensorProduct.map r.homotopy LinearMap.id +
    TensorProduct.map (A.sgn ∘ₗ (r.embed.comp r.project).f) s.homotopy

private theorem tensorHomotopy_tmul (r : DeformationRetract A A')
    (s : DeformationRetract B B') (x : A.V) (y : B.V) :
    tensorHomotopy r s (x ⊗ₜ[k] y) =
      r.homotopy x ⊗ₜ[k] y + A.sgn ((r.embed.comp r.project).f x) ⊗ₜ[k] s.homotopy y :=
  rfl

private theorem tensorHomotopy_contract (r : DeformationRetract A A')
    (s : DeformationRetract B B') (z : (A.tensor B).V) :
    (A.tensor B).d (tensorHomotopy r s z) + tensorHomotopy r s ((A.tensor B).d z) =
      z - ((r.embed.comp r.project).tensorMap (s.embed.comp s.project)).f z := by
  suffices h : (A.tensor B).d ∘ₗ tensorHomotopy r s + tensorHomotopy r s ∘ₗ (A.tensor B).d =
      LinearMap.id - ((r.embed.comp r.project).tensorMap (s.embed.comp s.project)).f from
    LinearMap.congr_fun h z
  let i := r.embed.comp r.project
  let j := s.embed.comp s.project
  apply TensorProduct.ext'
  intro x y
  have hsgn (u : A.V) : A.sgn (A.sgn u) = u := LinearMap.congr_fun A.sgn_comp_sgn u
  calc
    _ = (A.d (r.homotopy x) + r.homotopy (A.d x)) ⊗ₜ[k] y +
        i.f x ⊗ₜ[k] (B.d (s.homotopy y) + s.homotopy (B.d y)) := by
      change (A.tensor B).d (tensorHomotopy r s (x ⊗ₜ[k] y)) +
        tensorHomotopy r s ((A.tensor B).d (x ⊗ₜ[k] y)) = _
      simp only [tensorHomotopy_tmul, map_add, tensor_d_tmul, retraction_sgn, A.d_sgn,
        ← (r.embed.comp r.project).comm_apply, (r.embed.comp r.project).sgn_apply,
        hsgn, neg_tmul, add_tmul, tmul_add]
      abel
    _ = x ⊗ₜ[k] y - i.f x ⊗ₜ[k] j.f y := by
      rw [r.contract, s.contract, sub_tmul, tmul_sub]
      simp only [i, j, Hom.comp, LinearMap.comp_apply]
      abel
    _ = _ := rfl

private theorem tensorHomotopy_primitive (r : DeformationRetract A A')
    (s : DeformationRetract B B') {x : (A.tensor B).V} (hx : (A.tensor B).d x = 0)
    (hp : (r.project.tensorMap s.project).f x = 0) :
    (A.tensor B).d (tensorHomotopy r s x) = x := by
  have h : ((r.embed.comp r.project).tensorMap (s.embed.comp s.project)).f =
      ((r.embed.tensorMap s.embed).comp (r.project.tensorMap s.project)).f :=
    TensorProduct.ext' fun _ _ => rfl
  have hcontract := tensorHomotopy_contract r s x
  rw [hx, map_zero, add_zero, h] at hcontract
  simpa only [Hom.comp, LinearMap.comp_apply, hp, map_zero, sub_zero] using hcontract


/-- Vanishing of a bidegree can be tested on its homogeneous cycles (X 4342–4343). -/
theorem hdeg_eq_bot_iff_primitives {h q : ℤ} :
    A.Hdeg h q = ⊥ ↔ ∀ x ∈ A.deg h q, A.d x = 0 → ∃ y, A.d y = x := by
  constructor
  · intro e x hx hd
    have hcls := A.cls_mem_Hdeg hd hx
    rw [e, Submodule.mem_bot] at hcls
    exact (A.cls_eq_zero_iff_exists x hd).mp hcls
  · intro hp
    rw [eq_bot_iff]
    intro ξ hξ
    obtain ⟨x, hd, hx, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
    exact (A.cls_eq_zero_iff_exists x hd).mpr (hp x hx hd)

/-- Cycles above a cohomological homological bound admit primitives (X 5862–5864). -/
theorem CohHLE.primitive {bound h q : ℤ} (hA : A.CohHLE bound) (hh : bound < h)
    {x : A.V} (hx : x ∈ A.deg h q) (hd : A.d x = 0) : ∃ y, A.d y = x :=
  hdeg_eq_bot_iff_primitives.mp (hA h q hh) x hx hd

/-- Filling homogeneous cycles above the proposed bound gives the upper bound (X 5862–5864). -/
theorem cohHLE_of_primitives {bound : ℤ}
    (hp : ∀ h q : ℤ, bound < h → ∀ x ∈ A.deg h q, A.d x = 0 → ∃ y, A.d y = x) :
    A.CohHLE bound := fun h q hh => hdeg_eq_bot_iff_primitives.mpr (hp h q hh)

/-- Transfer vanishing of one bidegree through a cohomologically injective map (X 4342–4343). -/
theorem hdeg_eq_bot_of_injective (φ : Hom A B) (hφ : Function.Injective φ.mapH)
    {h q : ℤ} (hB : B.Hdeg h q = ⊥) : A.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  have hg := φ.mapH_mem_Hdeg hξ
  rw [hB, Submodule.mem_bot] at hg
  exact (Submodule.mem_bot k).mpr (hφ (hg.trans (map_zero _).symm))

/-- A tensor bidegree vanishes if every splitting has a vanishing factor (X 4342–4343). -/
theorem tensor_hdeg_eq_bot {h q : ℤ}
    (split : ∀ i j, A.Hdeg i j = ⊥ ∨ B.Hdeg (h - i) (q - j) = ⊥) :
    (A.tensor B).Hdeg h q = ⊥ := by
  apply hdeg_eq_bot_iff_primitives.mpr
  intro x hx hd
  let r := cohomologyRetract A
  let s := cohomologyRetract B
  have hdeg : (A.quotientCohomologyComplex.tensor B.quotientCohomologyComplex).deg h q = ⊥ := by
    rw [eq_bot_iff]
    refine tensorDeg_le _ _ fun i j u v hu hv => ?_
    rcases split i j with hi | hj
    · rw [quotientCohomologyComplex_deg, hi, Submodule.mem_bot] at hu
      simp [hu]
    · rw [quotientCohomologyComplex_deg, hj, Submodule.mem_bot] at hv
      simp [hv]
  have hp := (r.project.tensorMap s.project).map_mem_deg hx
  rw [hdeg, Submodule.mem_bot] at hp
  exact ⟨tensorHomotopy r s x, tensorHomotopy_primitive r s hd hp⟩

/-- Homological upper bounds add in tensor products over a field (X 5862–5864). -/
theorem CohHLE.tensor {a b : ℤ} (hA : A.CohHLE a) (hB : B.CohHLE b) :
    (A.tensor B).CohHLE (a + b) := fun h q hh => tensor_hdeg_eq_bot fun i j =>
  if hi : a < i then Or.inl (hA i j hi) else Or.inr (hB _ _ (by omega))

/-- Suspension preserves quantum degree (X 4342–4343). -/
theorem shift_hdeg_eq_bot {h q : ℤ} (previous : A.Hdeg (h + 1) q = ⊥) :
    A.shift.Hdeg h q = ⊥ := by
  apply hdeg_eq_bot_iff_primitives.mpr
  intro x hx hd
  obtain ⟨y, hy⟩ := hdeg_eq_bot_iff_primitives.mp previous x hx (neg_eq_zero.mp hd)
  exact ⟨-y, by simpa only [GComplex.shift, LinearMap.neg_apply, map_neg, neg_neg] using hy⟩

/-- Suspending one bar letter lowers its homological bound by one
(X l.5862–5864). -/
theorem CohHLE.shift {bound : ℤ} (hA : A.CohHLE bound) :
    A.shift.CohHLE (bound - 1) := fun h q hh => shift_hdeg_eq_bot (hA _ _ (by omega))

/-- Lifting a quotient cycle works when its potential differential in the subcomplex
vanishes (X 4342–4343). -/
theorem quotient_hdeg_eq_bot (S : A.Subcomplex) {h q : ℤ}
    (hA : A.Hdeg h q = ⊥) (hS : S.complex.deg (h + 1) q = ⊥) :
    S.quotient.Hdeg h q = ⊥ := by
  apply hdeg_eq_bot_iff_primitives.mpr
  intro x hx hd
  obtain ⟨y, hy, rfl⟩ := hx
  have hdy : S.carrier.mkQ (A.d y) = 0 := (S.quotientMap.comm_apply y).trans hd
  have hz : A.d y ∈ S.carrier := (Submodule.Quotient.mk_eq_zero S.carrier).mp hdy
  have hzdeg : (⟨A.d y, hz⟩ : S.complex.V) ∈ S.complex.deg (h + 1) q :=
    A.d_deg h q y hy
  rw [hS, Submodule.mem_bot] at hzdeg
  obtain ⟨z, hz'⟩ := hdeg_eq_bot_iff_primitives.mp hA y hy (congrArg Subtype.val hzdeg)
  exact ⟨S.carrier.mkQ z, (S.quotientMap.comm_apply z).symm.trans (congrArg S.carrier.mkQ hz')⟩

/-- A bound transfers to the quotient if the subcomplex vanishes above the
next homological degree (X 5862–5864). -/
theorem CohHLE.quotient {bound : ℤ} (hA : A.CohHLE bound) (S : A.Subcomplex)
    (hS : ∀ h q : ℤ, bound + 1 < h → S.complex.deg h q = ⊥) :
    S.quotient.CohHLE bound := fun h q hh => quotient_hdeg_eq_bot S (hA h q hh) (hS _ _ (by omega))

/-- A direct sum preserves vanishing in a fixed bidegree (X 4342–4343). -/
theorem sum_hdeg_eq_bot {ι : Type} (X : ι → GComplex k) {h q : ℤ}
    (hX : ∀ i, (X i).Hdeg h q = ⊥) : (GComplex.sum ι X).Hdeg h q = ⊥ := by
  classical
  apply hdeg_eq_bot_iff_primitives.mpr
  intro x hx hd
  let z : ⨁ i, (X i).V := x
  have hx' (i : ι) : z i ∈ (X i).deg h q := by
    refine (sum_deg_le (A := X) (S := ((X i).deg h q).comap (component k ι _ i)) ?_) hx
    intro j y hy
    change component k ι (fun a => (X a).V) i (lof k ι (fun a => (X a).V) j y) ∈ (X i).deg h q
    rw [component.of]
    split
    · rename_i he
      subst j
      exact hy
    · exact zero_mem _
  have hd' (i : ι) : (X i).d (z i) = 0 :=
    congrArg (fun w : ⨁ i, (X i).V => w i) hd
  choose y hy using fun i => hdeg_eq_bot_iff_primitives.mp (hX i) (z i) (hx' i) (hd' i)
  refine ⟨DFinsupp.mk z.support (fun i => y i), DFinsupp.ext fun i => ?_⟩
  change (X i).d ((DFinsupp.mk (β := fun j => (X j).V) z.support (fun j => y j)) i) = z i
  by_cases hi : i ∈ z.support
  · rw [DFinsupp.mk_of_mem hi, hy]
  · rw [DFinsupp.mk_of_notMem hi, map_zero, DFinsupp.notMem_support_iff.mp hi]

/-- A direct sum of complexes with one upper bound has that same bound (X 5862–5864). -/
theorem CohHLE.sum {ι : Type} (X : ι → GComplex k) {bound : ℤ}
    (hX : ∀ i, (X i).CohHLE bound) : (GComplex.sum ι X).CohHLE bound :=
  fun h q hh => sum_hdeg_eq_bot X fun i => hX i h q hh

end ExoticS4.GComplex
