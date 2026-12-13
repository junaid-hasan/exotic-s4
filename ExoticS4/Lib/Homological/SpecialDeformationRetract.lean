/-
Special deformation retracts, side-condition enforcement (Lambe–Stasheff / Crainic 2004),
and pointwise locally nilpotent Neumann series for bigraded complexes over a commutative ring `k`.
-/
module

public import ExoticS4.Lib.Homological.DeformationRetract
public import ExoticS4.Lib.Homological.Acyclic

/-!
# Special Deformation Retracts and Neumann Series

Foundational definitions for the Basic Homological Perturbation Lemma on `GComplex k`:

* `Perturbation A`: a bidegree-`(1, 0)` endomorphism `δ` with `(A.d + δ)² = 0`.
* `IsLocallyNilpotent` and `neumannInv`: pointwise local nilpotence and the finite-sum
  Neumann inverse `(1 - f)⁻¹ = ∑_{n ≥ 0} f^n`.
* `SpecialDeformationRetract A B`: a `DeformationRetract` satisfying the three side conditions
  `h² = 0`, `h i = 0`, `p h = 0`, with closure under identity, composition, quantum shift,
  and Koszul-signed tensor product.
* `DeformationRetract.toSpecial`: Lambe–Stasheff / Crainic side-condition enforcement,
  upgrading any `DeformationRetract A B` to a `SpecialDeformationRetract A B`.
-/

@[expose] public noncomputable section

namespace ExoticS4.GComplex

open TensorProduct

variable {k : Type} [CommRing k]

/-- A perturbation of the differential of a bigraded complex `A`: a linear endomorphism `δ`
of bidegree `(1, 0)` such that `(A.d + δ)² = 0`. -/
structure Perturbation (A : GComplex k) where
  /-- The underlying linear endomorphism. -/
  toLinearMap : A.V →ₗ[k] A.V
  /-- Bidegree `(1, 0)`, matching `A.d`. -/
  deg : ∀ {h q : ℤ} {x : A.V}, x ∈ A.deg h q → toLinearMap x ∈ A.deg (h + 1) q
  /-- The perturbed differential squares to zero. -/
  d_add_sq : (A.d + toLinearMap) ∘ₗ (A.d + toLinearMap) = 0

namespace Perturbation

/-! ### Pointwise local nilpotence and Neumann series -/

section Neumann

variable {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- A linear endomorphism is pointwise locally nilpotent if every vector is annihilated by
some finite iterate. -/
def IsLocallyNilpotent (f : M →ₗ[k] M) : Prop :=
  ∀ x : M, ∃ n : ℕ, (f ^ n) x = 0

theorem pow_apply_eq_zero_of_le {f : M →ₗ[k] M} {x : M} {m n : ℕ}
    (hm : (f ^ m) x = 0) (hmn : m ≤ n) : (f ^ n) x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, pow_add, mul_apply_eq_comp, hm, map_zero]

theorem IsLocallyNilpotent.zero : IsLocallyNilpotent (0 : M →ₗ[k] M) :=
  fun _ => ⟨1, by simp⟩

theorem IsLocallyNilpotent.of_pow_eq_zero {f : M →ₗ[k] M} {n : ℕ} (hn : f ^ n = 0) :
    IsLocallyNilpotent f :=
  fun x => ⟨n, by simp [hn]⟩

theorem IsLocallyNilpotent.neg {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f) :
    IsLocallyNilpotent (-f) := fun x => by
  obtain ⟨n, hn⟩ := hf x
  refine ⟨n, ?_⟩
  rw [neg_pow, mul_apply_eq_comp, hn, map_zero]

theorem comp_pow_comp (a : N →ₗ[k] M) (b : M →ₗ[k] N) (n : ℕ) :
    (b ∘ₗ a) ^ (n + 1) = b ∘ₗ ((a ∘ₗ b) ^ n) ∘ₗ a := by
  induction n with
  | zero =>
    rw [pow_one, pow_zero]
    change b ∘ₗ a = b ∘ₗ LinearMap.id ∘ₗ a
    rw [LinearMap.id_comp]
  | succ n ih =>
    calc (b ∘ₗ a) ^ (n + 2)
        = (b ∘ₗ a) ^ (n + 1) * (b ∘ₗ a) := by rw [pow_succ]
      _ = (b ∘ₗ ((a ∘ₗ b) ^ n) ∘ₗ a) ∘ₗ (b ∘ₗ a) := by rw [ih]; rfl
      _ = b ∘ₗ (((a ∘ₗ b) ^ n) ∘ₗ (a ∘ₗ b)) ∘ₗ a := by simp only [LinearMap.comp_assoc]
      _ = b ∘ₗ ((a ∘ₗ b) ^ (n + 1)) ∘ₗ a := by rw [pow_succ]; rfl

theorem IsLocallyNilpotent.comp_comm {a : N →ₗ[k] M} {b : M →ₗ[k] N}
    (h : IsLocallyNilpotent (a ∘ₗ b)) : IsLocallyNilpotent (b ∘ₗ a) := fun y => by
  obtain ⟨n, hn⟩ := h (a y)
  refine ⟨n + 1, ?_⟩
  rw [comp_pow_comp, LinearMap.comp_apply, LinearMap.comp_apply, hn, map_zero]

theorem IsLocallyNilpotent.comp_comm_iff (a : N →ₗ[k] M) (b : M →ₗ[k] N) :
    IsLocallyNilpotent (a ∘ₗ b) ↔ IsLocallyNilpotent (b ∘ₗ a) :=
  ⟨IsLocallyNilpotent.comp_comm, IsLocallyNilpotent.comp_comm⟩

private theorem sum_pow_eq_of_pow_eq_zero {f : M →ₗ[k] M} {x : M} {m n : ℕ}
    (hm : (f ^ m) x = 0) (hmn : m ≤ n) :
    ∑ i ∈ Finset.range n, (f ^ i) x = ∑ i ∈ Finset.range m, (f ^ i) x := by
  symm
  refine Finset.sum_subset (Finset.range_mono hmn) fun i _ hi => ?_
  have hmi : m ≤ i := by simpa [Finset.mem_range] using hi
  exact pow_apply_eq_zero_of_le hm hmi

private theorem sum_pow_eq_of_both_zero {f : M →ₗ[k] M} {x : M} {m n : ℕ}
    (hm : (f ^ m) x = 0) (hn : (f ^ n) x = 0) :
    ∑ i ∈ Finset.range m, (f ^ i) x = ∑ i ∈ Finset.range n, (f ^ i) x := by
  rcases le_total m n with h | h
  · exact (sum_pow_eq_of_pow_eq_zero hm h).symm
  · exact sum_pow_eq_of_pow_eq_zero hn h

/-- The Neumann inverse `(1 - f)⁻¹ = ∑_{n ≥ 0} f^n` of a pointwise locally nilpotent
endomorphism `f`. -/
def neumannInv (f : M →ₗ[k] M) (hf : IsLocallyNilpotent f) : M →ₗ[k] M where
  toFun x := ∑ i ∈ Finset.range (Classical.choose (hf x)), (f ^ i) x
  map_add' x y := by
    set mx := Classical.choose (hf x)
    set my := Classical.choose (hf y)
    set mxy := Classical.choose (hf (x + y))
    have hx : (f ^ mx) x = 0 := Classical.choose_spec (hf x)
    have hy : (f ^ my) y = 0 := Classical.choose_spec (hf y)
    have hxy : (f ^ mxy) (x + y) = 0 := Classical.choose_spec (hf (x + y))
    set N := max mx my
    have hxN : (f ^ N) x = 0 := pow_apply_eq_zero_of_le hx (le_max_left _ _)
    have hyN : (f ^ N) y = 0 := pow_apply_eq_zero_of_le hy (le_max_right _ _)
    have hxyN : (f ^ N) (x + y) = 0 := by rw [map_add, hxN, hyN, add_zero]
    rw [sum_pow_eq_of_both_zero hxy hxyN, sum_pow_eq_of_both_zero hx hxN,
      sum_pow_eq_of_both_zero hy hyN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => map_add (f ^ i) x y
  map_smul' c x := by
    set mx := Classical.choose (hf x)
    set mcx := Classical.choose (hf (c • x))
    have hx : (f ^ mx) x = 0 := Classical.choose_spec (hf x)
    have hcx : (f ^ mcx) (c • x) = 0 := Classical.choose_spec (hf (c • x))
    have hcx' : (f ^ mx) (c • x) = 0 := by rw [map_smul, hx, smul_zero]
    simp only [RingHom.id_apply]
    rw [sum_pow_eq_of_both_zero hcx hcx', Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (f ^ i) c x

theorem neumannInv_apply_eq_sum {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f)
    {x : M} {n : ℕ} (hn : (f ^ n) x = 0) :
    neumannInv f hf x = ∑ i ∈ Finset.range n, (f ^ i) x :=
  sum_pow_eq_of_both_zero (Classical.choose_spec (hf x)) hn

theorem one_sub_comp_neumannInv {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f) :
    (LinearMap.id - f) ∘ₗ neumannInv f hf = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨n, hn⟩ := hf x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    neumannInv_apply_eq_sum hf hn, map_sum]
  have hterm : ∀ i, (f ^ i) x - f ((f ^ i) x) = (f ^ i) x - (f ^ (i + 1)) x := fun i => by
    rw [pow_succ', mul_apply_eq_comp]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun i => (f ^ i) x) n, pow_zero, one_apply_eq_self, hn, sub_zero]

theorem neumannInv_comp_one_sub {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f) :
    neumannInv f hf ∘ₗ (LinearMap.id - f) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨n, hn⟩ := hf x
  have hfx : (f ^ n) (f x) = 0 := by
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hn, map_zero]
  have hsub : (f ^ n) (x - f x) = 0 := by rw [map_sub, hn, hfx, sub_zero]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    neumannInv_apply_eq_sum hf hsub]
  have hterm : ∀ i, (f ^ i) (x - f x) = (f ^ i) x - (f ^ (i + 1)) x := fun i => by
    rw [map_sub, ← mul_apply_eq_comp, ← pow_succ]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun i => (f ^ i) x) n, pow_zero, one_apply_eq_self, hn, sub_zero]

theorem neumannInv_eq_id_add_comp {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f) :
    neumannInv f hf = LinearMap.id + f ∘ₗ neumannInv f hf := by
  have h := one_sub_comp_neumannInv hf
  rw [LinearMap.sub_comp, LinearMap.id_comp] at h
  exact eq_add_of_sub_eq h

theorem neumannInv_eq_id_add_comp_right {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f) :
    neumannInv f hf = LinearMap.id + neumannInv f hf ∘ₗ f := by
  have h := neumannInv_comp_one_sub hf
  rw [LinearMap.comp_sub, LinearMap.comp_id] at h
  exact eq_add_of_sub_eq h

theorem neumannInv_mem_of_map_mem {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f)
    {S : Submodule k M} (hS : ∀ x ∈ S, f x ∈ S) {x : M} (hx : x ∈ S) :
    neumannInv f hf x ∈ S := by
  have hpow : ∀ i : ℕ, (f ^ i) x ∈ S := by
    intro i
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hS _ ih
  obtain ⟨n, hn⟩ := hf x
  rw [neumannInv_apply_eq_sum hf hn]
  exact Submodule.sum_mem S fun i _ => hpow i

theorem neumannInv_zero : neumannInv (0 : M →ₗ[k] M) IsLocallyNilpotent.zero = LinearMap.id := by
  have h := one_sub_comp_neumannInv (f := (0 : M →ₗ[k] M)) IsLocallyNilpotent.zero
  simpa using h

theorem comp_neumannInv_eq {f₁ : M →ₗ[k] M} (hf₁ : IsLocallyNilpotent f₁)
    {f₂ : N →ₗ[k] N} (hf₂ : IsLocallyNilpotent f₂) (g : M →ₗ[k] N)
    (hcomm : g ∘ₗ f₁ = f₂ ∘ₗ g) :
    g ∘ₗ neumannInv f₁ hf₁ = neumannInv f₂ hf₂ ∘ₗ g := by
  have h1 : (LinearMap.id - f₂) ∘ₗ g = g ∘ₗ (LinearMap.id - f₁) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp, LinearMap.comp_id, hcomm]
  calc g ∘ₗ neumannInv f₁ hf₁
      = (neumannInv f₂ hf₂ ∘ₗ (LinearMap.id - f₂)) ∘ₗ (g ∘ₗ neumannInv f₁ hf₁) := by
        rw [neumannInv_comp_one_sub, LinearMap.id_comp]
    _ = neumannInv f₂ hf₂ ∘ₗ (((LinearMap.id - f₂) ∘ₗ g) ∘ₗ neumannInv f₁ hf₁) := by
        simp only [LinearMap.comp_assoc]
    _ = neumannInv f₂ hf₂ ∘ₗ (g ∘ₗ ((LinearMap.id - f₁) ∘ₗ neumannInv f₁ hf₁)) := by
        rw [h1]; simp only [LinearMap.comp_assoc]
    _ = neumannInv f₂ hf₂ ∘ₗ g := by
        rw [one_sub_comp_neumannInv, LinearMap.comp_id]

end Neumann

/-! ### Special deformation retracts and side-condition enforcement -/

section SpecialRetract

variable {A B C A₁ B₁ A₂ B₂ : GComplex k}

/-- A special (strong) deformation retract: a `DeformationRetract` satisfying the three
side conditions `h ∘ h = 0`, `h ∘ i = 0`, and `p ∘ h = 0`. -/
structure SpecialDeformationRetract (A B : GComplex k) extends DeformationRetract A B where
  /-- The contracting homotopy squares to zero. -/
  side_hh : ∀ x, homotopy (homotopy x) = 0
  /-- The homotopy annihilates the image of the inclusion. -/
  side_hi : ∀ x, homotopy (embed.f x) = 0
  /-- The projection annihilates the image of the homotopy. -/
  side_ph : ∀ x, project.f (homotopy x) = 0

namespace SpecialDeformationRetract

variable (sdr : SpecialDeformationRetract A B)

theorem homotopy_comp_homotopy : sdr.homotopy ∘ₗ sdr.homotopy = 0 :=
  LinearMap.ext sdr.side_hh

theorem homotopy_comp_embed : sdr.homotopy ∘ₗ sdr.embed.f = 0 :=
  LinearMap.ext sdr.side_hi

theorem project_comp_homotopy : sdr.project.f ∘ₗ sdr.homotopy = 0 :=
  LinearMap.ext sdr.side_ph

theorem project_comp_embed : sdr.project.f ∘ₗ sdr.embed.f = LinearMap.id :=
  LinearMap.ext sdr.project_include

theorem contract_comp :
    A.d ∘ₗ sdr.homotopy + sdr.homotopy ∘ₗ A.d =
      LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f :=
  LinearMap.ext sdr.contract

/-- The homotopy of bidegree `(-1, 0)` anticommutes with the parity operator. -/
theorem homotopy_sgn : A.sgn ∘ₗ sdr.homotopy = -(sdr.homotopy ∘ₗ A.sgn) := by
  refine A.hom_ext fun h q x hx => ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply]
  rw [A.sgn_deg _ _ _ (sdr.homotopy_deg hx), A.sgn_deg _ _ _ hx, map_zsmul,
    negOnePow_pred_val, neg_smul]

/-- The inclusion of a special deformation retract is a quasi-isomorphism. -/
theorem embed_quasiIso : sdr.embed.QuasiIso := by
  have hpi : ∀ ξ : B.H, sdr.project.mapH (sdr.embed.mapH ξ) = ξ := fun ξ => by
    rw [← Hom.mapH_comp]
    exact (Hom.mapH_congr (ψ := Hom.id B) sdr.project_include ξ).trans (Hom.mapH_id B ξ)
  have hip : ∀ ξ : A.H, sdr.embed.mapH (sdr.project.mapH ξ) = ξ := fun ξ => by
    obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
    rw [sdr.project.mapH_cls, sdr.embed.mapH_cls]
    symm
    refine A.cls_eq_of_sub_eq_d hx _ (sdr.homotopy x) ?_
    simpa only [hx, map_zero, add_zero] using sdr.contract x
  exact ⟨Function.LeftInverse.injective hpi, Function.RightInverse.surjective hip⟩

/-- The canonical cohomology isomorphism induced by a special deformation retract. -/
def cohomologyEquiv : A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofBijective sdr.project.mapH sdr.toDeformationRetract.project_quasiIso

/-- Identity special deformation retract. -/
def id (A : GComplex k) : SpecialDeformationRetract A A where
  project := Hom.id A
  embed := Hom.id A
  homotopy := 0
  homotopy_deg _ := zero_mem _
  project_include _ := rfl
  contract x := by simp [Hom.id]
  side_hh _ := rfl
  side_hi _ := rfl
  side_ph _ := rfl

/-- Composition of special deformation retracts. -/
def comp (r₁ : SpecialDeformationRetract A B) (r₂ : SpecialDeformationRetract B C) :
    SpecialDeformationRetract A C where
  project := r₂.project.comp r₁.project
  embed := r₁.embed.comp r₂.embed
  homotopy := r₁.homotopy + r₁.embed.f ∘ₗ r₂.homotopy ∘ₗ r₁.project.f
  homotopy_deg hx := add_mem (r₁.homotopy_deg hx)
    (r₁.embed.map_mem_deg (r₂.homotopy_deg (r₁.project.map_mem_deg hx)))
  project_include x := by
    change r₂.project.f (r₁.project.f (r₁.embed.f (r₂.embed.f x))) = x
    rw [r₁.project_include, r₂.project_include]
  contract x := by
    change A.d (r₁.homotopy x + r₁.embed.f (r₂.homotopy (r₁.project.f x))) +
        (r₁.homotopy (A.d x) + r₁.embed.f (r₂.homotopy (r₁.project.f (A.d x)))) =
      x - r₁.embed.f (r₂.embed.f (r₂.project.f (r₁.project.f x)))
    rw [map_add, ← r₁.embed.comm_apply, r₁.project.comm_apply]
    have h1 := r₁.contract x
    have h2 := congrArg r₁.embed.f (r₂.contract (r₁.project.f x))
    rw [map_add, map_sub] at h2
    calc
      A.d (r₁.homotopy x) + r₁.embed.f (B.d (r₂.homotopy (r₁.project.f x))) +
          (r₁.homotopy (A.d x) + r₁.embed.f (r₂.homotopy (B.d (r₁.project.f x))))
        = (A.d (r₁.homotopy x) + r₁.homotopy (A.d x)) +
          (r₁.embed.f (B.d (r₂.homotopy (r₁.project.f x))) +
            r₁.embed.f (r₂.homotopy (B.d (r₁.project.f x)))) := by abel
      _ = (x - r₁.embed.f (r₁.project.f x)) +
          (r₁.embed.f (r₁.project.f x) -
            r₁.embed.f (r₂.embed.f (r₂.project.f (r₁.project.f x)))) := by
          rw [h1, h2]
      _ = x - r₁.embed.f (r₂.embed.f (r₂.project.f (r₁.project.f x))) := by abel
  side_hh x := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add,
      r₁.side_hh, r₁.side_hi, r₁.side_ph, r₁.project_include, r₂.side_hh, map_zero, add_zero]
  side_hi x := by
    change r₁.homotopy (r₁.embed.f (r₂.embed.f x)) +
      r₁.embed.f (r₂.homotopy (r₁.project.f (r₁.embed.f (r₂.embed.f x)))) = 0
    rw [r₁.side_hi, r₁.project_include, r₂.side_hi, map_zero, add_zero]
  side_ph x := by
    change r₂.project.f (r₁.project.f
      (r₁.homotopy x + r₁.embed.f (r₂.homotopy (r₁.project.f x)))) = 0
    rw [map_add, r₁.side_ph, r₁.project_include, zero_add, r₂.side_ph]

/-- Quantum shifts preserve special deformation retracts. -/
def qshift (j : ℤ) : SpecialDeformationRetract (A.qshift j) (B.qshift j) where
  toDeformationRetract := sdr.toDeformationRetract.qshift j
  side_hh := sdr.side_hh
  side_hi := sdr.side_hi
  side_ph := sdr.side_ph

/-- Tensor product of two chain maps of bigraded complexes. -/
def tensorHom (f : Hom A₁ B₁) (g : Hom A₂ B₂) : Hom (A₁.tensor A₂) (B₁.tensor B₂) where
  f := TensorProduct.map f.f g.f
  comm := by
    refine TensorProduct.ext' fun x y => ?_
    change TensorProduct.map f.f g.f (A₁.d x ⊗ₜ[k] y + A₁.sgn x ⊗ₜ[k] A₂.d y) =
      B₁.d (f.f x) ⊗ₜ[k] g.f y + B₁.sgn (f.f x) ⊗ₜ[k] B₂.d (g.f y)
    rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      f.comm_apply, g.comm_apply, f.sgn_apply]
  deg_le h q := by
    refine tensorDeg_le A₁ A₂ fun a b x y hx hy => ?_
    change f.f x ⊗ₜ[k] g.f y ∈ (B₁.tensor B₂).deg h q
    exact tmul_mem_tensorDeg B₁ B₂ (f.deg_le a b hx) (g.deg_le (h - a) (q - b) hy)
      (by ring) (by ring)

set_option backward.isDefEq.respectTransparency false in
/-- Tensor product of two special deformation retracts over any commutative ring `k`. -/
def tensor (r₁ : SpecialDeformationRetract A₁ B₁) (r₂ : SpecialDeformationRetract A₂ B₂) :
    SpecialDeformationRetract (A₁.tensor A₂) (B₁.tensor B₂) where
  project := tensorHom r₁.project r₂.project
  embed := tensorHom r₁.embed r₂.embed
  homotopy := TensorProduct.map r₁.homotopy LinearMap.id +
    TensorProduct.map (A₁.sgn ∘ₗ r₁.embed.f ∘ₗ r₁.project.f) r₂.homotopy
  homotopy_deg {h q z} hz := by
    refine (tensorDeg_le A₁ A₂
      (S := ((A₁.tensor A₂).deg (h - 1) q).comap
        (TensorProduct.map r₁.homotopy LinearMap.id +
          TensorProduct.map (A₁.sgn ∘ₗ r₁.embed.f ∘ₗ r₁.project.f) r₂.homotopy)) ?_) hz
    intro a b x y hx hy
    change r₁.homotopy x ⊗ₜ[k] y +
        A₁.sgn (r₁.embed.f (r₁.project.f x)) ⊗ₜ[k] r₂.homotopy y ∈
      (A₁.tensor A₂).deg (h - 1) q
    exact add_mem
      (tmul_mem_tensorDeg A₁ A₂ (r₁.homotopy_deg hx) hy (by ring) (by ring))
      (tmul_mem_tensorDeg A₁ A₂
        (A₁.sgn_mem (r₁.embed.map_mem_deg (r₁.project.map_mem_deg hx)))
        (r₂.homotopy_deg hy) (by ring) (by ring))
  project_include z := by
    suffices h : (tensorHom r₁.project r₂.project).f ∘ₗ
        (tensorHom r₁.embed r₂.embed).f = LinearMap.id from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    change r₁.project.f (r₁.embed.f x) ⊗ₜ[k] r₂.project.f (r₂.embed.f y) = x ⊗ₜ[k] y
    rw [r₁.project_include, r₂.project_include]
  contract z := by
    set H : (A₁.tensor A₂).V →ₗ[k] (A₁.tensor A₂).V :=
      TensorProduct.map r₁.homotopy LinearMap.id +
        TensorProduct.map (A₁.sgn ∘ₗ r₁.embed.f ∘ₗ r₁.project.f) r₂.homotopy
    suffices h : (A₁.tensor A₂).d ∘ₗ H + H ∘ₗ (A₁.tensor A₂).d =
        LinearMap.id - (tensorHom r₁.embed r₂.embed).f ∘ₗ
          (tensorHom r₁.project r₂.project).f from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    have hsgn_h : A₁.sgn (r₁.homotopy x) = -r₁.homotopy (A₁.sgn x) :=
      LinearMap.congr_fun r₁.homotopy_sgn x
    have hcomm_ip : A₁.d (r₁.embed.f (r₁.project.f x)) =
        r₁.embed.f (r₁.project.f (A₁.d x)) := by
      rw [← r₁.embed.comm_apply, r₁.project.comm_apply]
    have hsgn_ip : A₁.sgn (r₁.embed.f (r₁.project.f x)) =
        r₁.embed.f (r₁.project.f (A₁.sgn x)) := by
      rw [← r₁.embed.sgn_apply, ← r₁.project.sgn_apply]
    have h1 := r₁.contract x
    have h2 := r₂.contract y
    change (A₁.tensor A₂).d (r₁.homotopy x ⊗ₜ[k] y +
        A₁.sgn (r₁.embed.f (r₁.project.f x)) ⊗ₜ[k] r₂.homotopy y) +
      H (A₁.d x ⊗ₜ[k] y + A₁.sgn x ⊗ₜ[k] A₂.d y) =
      x ⊗ₜ[k] y - r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.embed.f (r₂.project.f y)
    rw [map_add, map_add, tensor_d_tmul, tensor_d_tmul]
    change (A₁.d (r₁.homotopy x) ⊗ₜ[k] y + A₁.sgn (r₁.homotopy x) ⊗ₜ[k] A₂.d y) +
      (A₁.d (A₁.sgn (r₁.embed.f (r₁.project.f x))) ⊗ₜ[k] r₂.homotopy y +
        A₁.sgn (A₁.sgn (r₁.embed.f (r₁.project.f x))) ⊗ₜ[k] A₂.d (r₂.homotopy y)) +
      ((r₁.homotopy (A₁.d x) ⊗ₜ[k] y +
          A₁.sgn (r₁.embed.f (r₁.project.f (A₁.d x))) ⊗ₜ[k] r₂.homotopy y) +
        (r₁.homotopy (A₁.sgn x) ⊗ₜ[k] A₂.d y +
          A₁.sgn (r₁.embed.f (r₁.project.f (A₁.sgn x))) ⊗ₜ[k] r₂.homotopy (A₂.d y))) =
      x ⊗ₜ[k] y - r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.embed.f (r₂.project.f y)
    rw [hsgn_h, A₁.d_sgn, hcomm_ip, A₁.sgn_sgn, ← hsgn_ip, A₁.sgn_sgn,
      TensorProduct.neg_tmul, TensorProduct.neg_tmul]
    have hsum1 : A₁.d (r₁.homotopy x) ⊗ₜ[k] y + r₁.homotopy (A₁.d x) ⊗ₜ[k] y =
        x ⊗ₜ[k] y - r₁.embed.f (r₁.project.f x) ⊗ₜ[k] y := by
      rw [← TensorProduct.add_tmul, h1, TensorProduct.sub_tmul]
    have hsum2 : r₁.embed.f (r₁.project.f x) ⊗ₜ[k] A₂.d (r₂.homotopy y) +
        r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.homotopy (A₂.d y) =
        r₁.embed.f (r₁.project.f x) ⊗ₜ[k] y -
          r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.embed.f (r₂.project.f y) := by
      rw [← TensorProduct.tmul_add, h2, TensorProduct.tmul_sub]
    calc
      (A₁.d (r₁.homotopy x) ⊗ₜ[k] y + -(r₁.homotopy (A₁.sgn x) ⊗ₜ[k] A₂.d y)) +
          (-(A₁.sgn (r₁.embed.f (r₁.project.f (A₁.d x))) ⊗ₜ[k] r₂.homotopy y) +
            r₁.embed.f (r₁.project.f x) ⊗ₜ[k] A₂.d (r₂.homotopy y)) +
          ((r₁.homotopy (A₁.d x) ⊗ₜ[k] y +
              A₁.sgn (r₁.embed.f (r₁.project.f (A₁.d x))) ⊗ₜ[k] r₂.homotopy y) +
            (r₁.homotopy (A₁.sgn x) ⊗ₜ[k] A₂.d y +
              r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.homotopy (A₂.d y)))
        = (A₁.d (r₁.homotopy x) ⊗ₜ[k] y + r₁.homotopy (A₁.d x) ⊗ₜ[k] y) +
          (r₁.embed.f (r₁.project.f x) ⊗ₜ[k] A₂.d (r₂.homotopy y) +
            r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.homotopy (A₂.d y)) := by abel
      _ = (x ⊗ₜ[k] y - r₁.embed.f (r₁.project.f x) ⊗ₜ[k] y) +
          (r₁.embed.f (r₁.project.f x) ⊗ₜ[k] y -
            r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.embed.f (r₂.project.f y)) := by
          rw [hsum1, hsum2]
      _ = x ⊗ₜ[k] y -
          r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.embed.f (r₂.project.f y) := by abel
  side_hh z := by
    set H : (A₁.tensor A₂).V →ₗ[k] (A₁.tensor A₂).V :=
      TensorProduct.map r₁.homotopy LinearMap.id +
        TensorProduct.map (A₁.sgn ∘ₗ r₁.embed.f ∘ₗ r₁.project.f) r₂.homotopy
    suffices h : H ∘ₗ H = 0 from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    have hsgn_hi : r₁.homotopy (A₁.sgn (r₁.embed.f (r₁.project.f x))) = 0 := by
      rw [← r₁.embed.sgn_apply, r₁.side_hi]
    change H (r₁.homotopy x ⊗ₜ[k] y +
      A₁.sgn (r₁.embed.f (r₁.project.f x)) ⊗ₜ[k] r₂.homotopy y) = 0
    rw [map_add]
    change (r₁.homotopy (r₁.homotopy x) ⊗ₜ[k] y +
        A₁.sgn (r₁.embed.f (r₁.project.f (r₁.homotopy x))) ⊗ₜ[k] r₂.homotopy y) +
      (r₁.homotopy (A₁.sgn (r₁.embed.f (r₁.project.f x))) ⊗ₜ[k] r₂.homotopy y +
        A₁.sgn (r₁.embed.f (r₁.project.f (A₁.sgn (r₁.embed.f (r₁.project.f x))))) ⊗ₜ[k]
          r₂.homotopy (r₂.homotopy y)) = 0
    rw [r₁.side_hh, r₁.side_ph, hsgn_hi, r₂.side_hh]
    simp
  side_hi z := by
    set H : (A₁.tensor A₂).V →ₗ[k] (A₁.tensor A₂).V :=
      TensorProduct.map r₁.homotopy LinearMap.id +
        TensorProduct.map (A₁.sgn ∘ₗ r₁.embed.f ∘ₗ r₁.project.f) r₂.homotopy
    suffices h : H ∘ₗ (tensorHom r₁.embed r₂.embed).f = 0 from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    change r₁.homotopy (r₁.embed.f x) ⊗ₜ[k] r₂.embed.f y +
      A₁.sgn (r₁.embed.f (r₁.project.f (r₁.embed.f x))) ⊗ₜ[k]
        r₂.homotopy (r₂.embed.f y) = 0
    rw [r₁.side_hi, r₂.side_hi]
    simp
  side_ph z := by
    set H : (A₁.tensor A₂).V →ₗ[k] (A₁.tensor A₂).V :=
      TensorProduct.map r₁.homotopy LinearMap.id +
        TensorProduct.map (A₁.sgn ∘ₗ r₁.embed.f ∘ₗ r₁.project.f) r₂.homotopy
    suffices h : (tensorHom r₁.project r₂.project).f ∘ₗ H = 0 from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    change r₁.project.f (r₁.homotopy x) ⊗ₜ[k] r₂.project.f y +
      r₁.project.f (A₁.sgn (r₁.embed.f (r₁.project.f x))) ⊗ₜ[k]
        r₂.project.f (r₂.homotopy y) = 0
    rw [r₁.side_ph, r₂.side_ph]
    simp

end SpecialDeformationRetract

/-- **Lambe–Stasheff / Crainic side-condition enforcement**: any `DeformationRetract A B`
can be upgraded to a `SpecialDeformationRetract A B` keeping `project` and `embed` unchanged
by setting `h₁ := (1 - i ∘ p) ∘ h ∘ (1 - i ∘ p)` and `h₂ := h₁ ∘ d_A ∘ h₁`. -/
def _root_.ExoticS4.GComplex.DeformationRetract.toSpecial (r : DeformationRetract A B) :
    SpecialDeformationRetract A B :=
  let q : A.V →ₗ[k] A.V := LinearMap.id - r.embed.f ∘ₗ r.project.f
  let h₁ : A.V →ₗ[k] A.V := q ∘ₗ r.homotopy ∘ₗ q
  let h₂ : A.V →ₗ[k] A.V := h₁ ∘ₗ A.d ∘ₗ h₁
  have hpi : r.project.f ∘ₗ r.embed.f = LinearMap.id := LinearMap.ext r.project_include
  have hq_sq : q ∘ₗ q = q := by
    change (LinearMap.id - r.embed.f ∘ₗ r.project.f) ∘ₗ
      (LinearMap.id - r.embed.f ∘ₗ r.project.f) = LinearMap.id - r.embed.f ∘ₗ r.project.f
    calc (LinearMap.id - r.embed.f ∘ₗ r.project.f) ∘ₗ
          (LinearMap.id - r.embed.f ∘ₗ r.project.f)
        = LinearMap.id - r.embed.f ∘ₗ r.project.f - r.embed.f ∘ₗ r.project.f +
            r.embed.f ∘ₗ (r.project.f ∘ₗ r.embed.f) ∘ₗ r.project.f := by
          simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp,
            LinearMap.comp_id, LinearMap.comp_assoc]
          abel
      _ = LinearMap.id - r.embed.f ∘ₗ r.project.f := by
          rw [hpi, LinearMap.id_comp]; abel
  have hpq : r.project.f ∘ₗ q = 0 := by
    change r.project.f ∘ₗ (LinearMap.id - r.embed.f ∘ₗ r.project.f) = 0
    rw [LinearMap.comp_sub, LinearMap.comp_id, ← LinearMap.comp_assoc, hpi, LinearMap.id_comp,
      sub_self]
  have hqi : q ∘ₗ r.embed.f = 0 := by
    change (LinearMap.id - r.embed.f ∘ₗ r.project.f) ∘ₗ r.embed.f = 0
    rw [LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc, hpi, LinearMap.comp_id,
      sub_self]
  have hdq : A.d ∘ₗ q = q ∘ₗ A.d := by
    change A.d ∘ₗ (LinearMap.id - r.embed.f ∘ₗ r.project.f) =
      (LinearMap.id - r.embed.f ∘ₗ r.project.f) ∘ₗ A.d
    rw [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_id, LinearMap.id_comp,
      ← LinearMap.comp_assoc, ← r.embed.comm, LinearMap.comp_assoc,
      LinearMap.comp_assoc, r.project.comm]
  have hq_deg : ∀ {h q' : ℤ} {x : A.V}, x ∈ A.deg h q' → q x ∈ A.deg h q' := fun hx =>
    sub_mem hx (r.embed.map_mem_deg (r.project.map_mem_deg hx))
  have hh₁_deg : ∀ {h q' : ℤ} {x : A.V}, x ∈ A.deg h q' → h₁ x ∈ A.deg (h - 1) q' := fun hx =>
    hq_deg (r.homotopy_deg (hq_deg hx))
  have hqh₁ : q ∘ₗ h₁ = h₁ := by
    change q ∘ₗ (q ∘ₗ r.homotopy ∘ₗ q) = q ∘ₗ r.homotopy ∘ₗ q
    rw [← LinearMap.comp_assoc, hq_sq]
  have hh₁q : h₁ ∘ₗ q = h₁ := by
    change (q ∘ₗ r.homotopy ∘ₗ q) ∘ₗ q = q ∘ₗ r.homotopy ∘ₗ q
    simp only [LinearMap.comp_assoc, hq_sq]
  have hh₁_contract : A.d ∘ₗ h₁ + h₁ ∘ₗ A.d = q := by
    have hr : A.d ∘ₗ r.homotopy + r.homotopy ∘ₗ A.d = q := LinearMap.ext r.contract
    have h1 : A.d ∘ₗ h₁ = q ∘ₗ (A.d ∘ₗ r.homotopy) ∘ₗ q := by
      calc A.d ∘ₗ h₁ = (A.d ∘ₗ q) ∘ₗ r.homotopy ∘ₗ q := by simp only [h₁, LinearMap.comp_assoc]
        _ = q ∘ₗ (A.d ∘ₗ r.homotopy) ∘ₗ q := by rw [hdq]; simp only [LinearMap.comp_assoc]
    have h2 : h₁ ∘ₗ A.d = q ∘ₗ (r.homotopy ∘ₗ A.d) ∘ₗ q := by
      calc h₁ ∘ₗ A.d = q ∘ₗ r.homotopy ∘ₗ (q ∘ₗ A.d) := by simp only [h₁, LinearMap.comp_assoc]
        _ = q ∘ₗ (r.homotopy ∘ₗ A.d) ∘ₗ q := by rw [← hdq]; simp only [LinearMap.comp_assoc]
    rw [h1, h2]
    calc q ∘ₗ (A.d ∘ₗ r.homotopy) ∘ₗ q + q ∘ₗ (r.homotopy ∘ₗ A.d) ∘ₗ q
        = q ∘ₗ (A.d ∘ₗ r.homotopy + r.homotopy ∘ₗ A.d) ∘ₗ q := by
          simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]
      _ = q ∘ₗ q ∘ₗ q := by rw [hr]
      _ = q := by rw [hq_sq, hq_sq]
  have hdh₁_eq : A.d ∘ₗ h₁ = q - h₁ ∘ₗ A.d := eq_sub_of_add_eq hh₁_contract
  have hh₁d_eq : h₁ ∘ₗ A.d = q - A.d ∘ₗ h₁ := eq_sub_of_add_eq' hh₁_contract
  have hdh₂ : A.d ∘ₗ h₂ = A.d ∘ₗ h₁ := by
    calc A.d ∘ₗ h₂
        = (A.d ∘ₗ h₁) ∘ₗ (A.d ∘ₗ h₁) := by simp only [h₂, LinearMap.comp_assoc]
      _ = (q - h₁ ∘ₗ A.d) ∘ₗ (A.d ∘ₗ h₁) := by rw [hdh₁_eq]
      _ = q ∘ₗ A.d ∘ₗ h₁ - h₁ ∘ₗ (A.d ∘ₗ A.d) ∘ₗ h₁ := by
          simp only [LinearMap.sub_comp, LinearMap.comp_assoc]
      _ = A.d ∘ₗ (q ∘ₗ h₁) := by
          rw [A.d_sq, LinearMap.zero_comp, LinearMap.comp_zero, sub_zero,
            ← LinearMap.comp_assoc, ← hdq, LinearMap.comp_assoc]
      _ = A.d ∘ₗ h₁ := by rw [hqh₁]
  have hh₂d : h₂ ∘ₗ A.d = h₁ ∘ₗ A.d := by
    calc h₂ ∘ₗ A.d
        = (h₁ ∘ₗ A.d) ∘ₗ (h₁ ∘ₗ A.d) := by simp only [h₂, LinearMap.comp_assoc]
      _ = (h₁ ∘ₗ A.d) ∘ₗ (q - A.d ∘ₗ h₁) := by rw [hh₁d_eq]
      _ = h₁ ∘ₗ (A.d ∘ₗ q) - h₁ ∘ₗ (A.d ∘ₗ A.d) ∘ₗ h₁ := by
          simp only [LinearMap.comp_sub, LinearMap.comp_assoc]
      _ = (h₁ ∘ₗ q) ∘ₗ A.d := by
          rw [A.d_sq, LinearMap.zero_comp, LinearMap.comp_zero, sub_zero, hdq,
            ← LinearMap.comp_assoc]
      _ = h₁ ∘ₗ A.d := by rw [hh₁q]
  have hcon : A.d ∘ₗ h₂ + h₂ ∘ₗ A.d = q := by rw [hdh₂, hh₂d, hh₁_contract]
  have hdh₁_h₁d : (A.d ∘ₗ h₁) ∘ₗ (h₁ ∘ₗ A.d) = 0 := by
    have hL : (A.d ∘ₗ h₁) ∘ₗ (h₁ ∘ₗ A.d) = (q - h₁ ∘ₗ A.d) ∘ₗ (q - A.d ∘ₗ h₁) :=
      congrArg₂ LinearMap.comp hdh₁_eq hh₁d_eq
    have ht1 : (q ∘ₗ A.d) ∘ₗ h₁ = A.d ∘ₗ h₁ := by rw [← hdq, LinearMap.comp_assoc, hqh₁]
    have ht2 : h₁ ∘ₗ (A.d ∘ₗ q) = h₁ ∘ₗ A.d := by rw [hdq, ← LinearMap.comp_assoc, hh₁q]
    calc (A.d ∘ₗ h₁) ∘ₗ (h₁ ∘ₗ A.d)
        = (q - h₁ ∘ₗ A.d) ∘ₗ (q - A.d ∘ₗ h₁) := hL
      _ = q ∘ₗ q - (q ∘ₗ A.d) ∘ₗ h₁ - h₁ ∘ₗ (A.d ∘ₗ q) + h₁ ∘ₗ (A.d ∘ₗ A.d) ∘ₗ h₁ := by
          simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
          abel
      _ = q - (A.d ∘ₗ h₁ + h₁ ∘ₗ A.d) := by
          rw [hq_sq, ht1, ht2, A.d_sq, LinearMap.zero_comp, LinearMap.comp_zero, add_zero]
          abel
      _ = 0 := by rw [hh₁_contract, sub_self]
  { project := r.project
    embed := r.embed
    homotopy := h₂
    homotopy_deg := fun {h q'} {x} hx => by
      have h1 : h₁ x ∈ A.deg (h - 1) q' := hh₁_deg hx
      have h2 : A.d (h₁ x) ∈ A.deg h q' := by
        simpa only [sub_add_cancel] using A.d_deg (h - 1) q' (h₁ x) h1
      exact hh₁_deg h2
    project_include := r.project_include
    contract := fun x => LinearMap.congr_fun hcon x
    side_hh := fun x => LinearMap.congr_fun (show h₂ ∘ₗ h₂ = 0 by
      calc h₂ ∘ₗ h₂
          = h₁ ∘ₗ ((A.d ∘ₗ h₁) ∘ₗ (h₁ ∘ₗ A.d)) ∘ₗ h₁ := by
            simp only [h₂, LinearMap.comp_assoc]
        _ = 0 := by rw [hdh₁_h₁d, LinearMap.zero_comp, LinearMap.comp_zero]) x
    side_hi := fun x => LinearMap.congr_fun (show h₂ ∘ₗ r.embed.f = 0 by
      calc h₂ ∘ₗ r.embed.f
          = h₁ ∘ₗ A.d ∘ₗ q ∘ₗ r.homotopy ∘ₗ (q ∘ₗ r.embed.f) := by
            simp only [h₂, h₁, LinearMap.comp_assoc]
        _ = 0 := by rw [hqi, LinearMap.comp_zero, LinearMap.comp_zero,
            LinearMap.comp_zero, LinearMap.comp_zero]) x
    side_ph := fun x => LinearMap.congr_fun (show r.project.f ∘ₗ h₂ = 0 by
      calc r.project.f ∘ₗ h₂
          = (r.project.f ∘ₗ q) ∘ₗ r.homotopy ∘ₗ q ∘ₗ A.d ∘ₗ h₁ := by
            simp only [h₂, h₁, LinearMap.comp_assoc]
        _ = 0 := by rw [hpq, LinearMap.zero_comp]) x }

theorem toSpecial_project (r : DeformationRetract A B) : r.toSpecial.project = r.project := rfl

theorem toSpecial_embed (r : DeformationRetract A B) : r.toSpecial.embed = r.embed := rfl

end SpecialRetract

end Perturbation

end ExoticS4.GComplex
