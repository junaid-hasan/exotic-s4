module

public import Mathlib.GroupTheory.Goursat
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Group theory in the marking argument (Proposition 3.4 of the paper)

The proof of Proposition 3.4 ("Narrow Heegaard markings", paper lines 1456–1629) chooses words
by prescribing their projective images at finitely many test points over a finite field. The
step at lines 1550–1556 reads:

> In each zone the simultaneous image on the `m` points is the whole product of these simple
> groups. A proper subdirect product of copies of a nonabelian simple group links some pair of
> projections by an automorphism (induct on the number of factors using Goursat's lemma).

This file proves that group-theoretic statement.

* `eq_top_or_graph`: a subdirect product of two simple groups is everything or the graph of an
  isomorphism (Goursat's lemma for simple groups).
* `eq_top_of_pairwise_surjective`: a subgroup of a finite product of perfect groups which
  surjects onto every product of two factors is everything.
* `exists_linked_pair`: a proper subdirect product of finitely many copies of a nonabelian
  simple group links some pair of projections by an automorphism.
* `exists_SL2_trace_pair`: the "diagonal calculation" of lines 1568–1572: for
  `D₀ = diag(z, z⁻¹)` with `z² ≠ 1`, both `tr M` and `tr (D₀ M)` can be prescribed for
  `M ∈ SL₂`, with upper-right entry one.

`MarkingTestFields.lean` rules out graph linkages by distinct field orders.
`PinProjectiveTests.lean` chooses such fields and uses the large-order tests to obtain
the individual surjections.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

/-! ### Two simple factors -/

/-- Goursat's lemma for two simple groups: a subgroup of `G × G'` surjecting onto both factors is
either everything or the graph of an isomorphism `G ≃* G'`. -/
theorem eq_top_or_graph {G G' : Type*} [Group G] [Group G'] [IsSimpleGroup G] [IsSimpleGroup G']
    (H : Subgroup (G × G')) (h1 : ∀ a, ∃ x ∈ H, x.1 = a) (h2 : ∀ b, ∃ x ∈ H, x.2 = b) :
    H = ⊤ ∨ ∃ φ : G ≃* G', ∀ x ∈ H, x.2 = φ x.1 := by
  have hI₁ : Function.Surjective (Prod.fst ∘ H.subtype) := fun a => by
    obtain ⟨x, hx, rfl⟩ := h1 a; exact ⟨⟨x, hx⟩, rfl⟩
  have hI₂ : Function.Surjective (Prod.snd ∘ H.subtype) := fun b => by
    obtain ⟨x, hx, rfl⟩ := h2 b; exact ⟨⟨x, hx⟩, rfl⟩
  have := Subgroup.normal_goursatFst hI₁
  have := Subgroup.normal_goursatSnd hI₂
  rcases Subgroup.Normal.eq_bot_or_eq_top H.goursatFst with hF | hF
  · rcases Subgroup.Normal.eq_bot_or_eq_top H.goursatSnd with hS | hS
    · right
      have inj1 : ∀ x ∈ H, ∀ y ∈ H, x.1 = y.1 → x.2 = y.2 := by
        intro x hx y hy hxy
        have hm : (1, x.2⁻¹ * y.2) ∈ H := by
          have := H.mul_mem (H.inv_mem hx) hy
          rwa [show x⁻¹ * y = (1, x.2⁻¹ * y.2) by ext <;> simp [hxy]] at this
        have : x.2⁻¹ * y.2 ∈ H.goursatSnd := Subgroup.mem_goursatSnd.mpr hm
        rw [hS, Subgroup.mem_bot] at this
        exact inv_mul_eq_one.mp this
      have inj2 : ∀ x ∈ H, ∀ y ∈ H, x.2 = y.2 → x.1 = y.1 := by
        intro x hx y hy hxy
        have hm : (x.1⁻¹ * y.1, 1) ∈ H := by
          have := H.mul_mem (H.inv_mem hx) hy
          rwa [show x⁻¹ * y = (x.1⁻¹ * y.1, 1) by ext <;> simp [hxy]] at this
        have : x.1⁻¹ * y.1 ∈ H.goursatFst := Subgroup.mem_goursatFst.mpr hm
        rw [hF, Subgroup.mem_bot] at this
        exact inv_mul_eq_one.mp this
      choose s hs hs' using h1
      let φ₀ : G →* G' :=
        { toFun := fun a => (s a).2
          map_one' := inj1 _ (hs 1) 1 H.one_mem (hs' 1)
          map_mul' := fun a b =>
            inj1 _ (hs (a * b)) _ (H.mul_mem (hs a) (hs b)) (by simp [hs']) }
      have hφ : ∀ x ∈ H, x.2 = φ₀ x.1 := fun x hx =>
        inj1 x hx _ (hs x.1) (hs' x.1).symm
      have hbij : Function.Bijective φ₀ := by
        constructor
        · intro a b hab
          have := inj2 _ (hs a) _ (hs b) hab
          rwa [hs', hs'] at this
        · intro b
          obtain ⟨x, hx, rfl⟩ := h2 b
          exact ⟨x.1, (hφ x hx).symm⟩
      exact ⟨MulEquiv.ofBijective φ₀ hbij, hφ⟩
    · left
      rw [eq_top_iff]
      rintro ⟨a, b⟩ -
      obtain ⟨x, hx, rfl⟩ := h1 a
      have hm : x.2⁻¹ * b ∈ H.goursatSnd := by rw [hS]; trivial
      have := H.mul_mem hx (Subgroup.mem_goursatSnd.mp hm)
      rwa [show x * (1, x.2⁻¹ * b) = (x.1, b) by ext <;> simp] at this
  · left
    rw [eq_top_iff]
    rintro ⟨a, b⟩ -
    obtain ⟨x, hx, rfl⟩ := h2 b
    have hm : x.1⁻¹ * a ∈ H.goursatFst := by rw [hF]; trivial
    have := H.mul_mem hx (Subgroup.mem_goursatFst.mp hm)
    rwa [show x * (x.1⁻¹ * a, 1) = (a, x.2) by ext <;> simp] at this

/-! ### Many perfect factors -/

section Pairwise

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]

/-- The inductive step of the commutator argument: for a subgroup `H` of a product of perfect
groups which surjects onto each factor and each product of two factors, every element of the
product agrees with an element of `H` on any given finite set of coordinates. -/
theorem exists_mem_agreeing (hperf : ∀ i, commutator (G i) = ⊤) (H : Subgroup (∀ i, G i))
    (h1 : ∀ i (a : G i), ∃ g ∈ H, g i = a)
    (h2 : ∀ i j, i ≠ j → ∀ (a : G i) (b : G j), ∃ g ∈ H, g i = a ∧ g j = b)
    (S : Finset ι) (f : ∀ i, G i) : ∃ g ∈ H, ∀ i ∈ S, g i = f i := by
  induction S using Finset.strongInduction generalizing f with
  | H S ih =>
    by_cases h3 : 2 < S.card
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
      have step : ∀ x : G c, ∃ g ∈ H, g c = x ∧ ∀ i ∈ S.erase c, g i = 1 := by
        let N : Subgroup (G c) :=
          { carrier := {x | ∃ g ∈ H, g c = x ∧ ∀ i ∈ S.erase c, g i = 1}
            one_mem' := ⟨1, H.one_mem, rfl, fun _ _ => rfl⟩
            mul_mem' := by
              rintro x y ⟨g, hg, rfl, hg'⟩ ⟨g', hg2, rfl, hg2'⟩
              exact ⟨g * g', H.mul_mem hg hg2, rfl, fun i hi => by simp [hg' i hi, hg2' i hi]⟩
            inv_mem' := by
              rintro x ⟨g, hg, rfl, hg'⟩
              exact ⟨g⁻¹, H.inv_mem hg, rfl, fun i hi => by simp [hg' i hi]⟩ }
        have hN : (⊤ : Subgroup (G c)) ≤ N := by
          rw [← hperf c, commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨x, y, rfl⟩
          obtain ⟨g₁, hg₁, e₁⟩ := ih (S.erase a) (Finset.erase_ssubset ha) (Pi.mulSingle c x)
          obtain ⟨g₂, hg₂, e₂⟩ := ih (S.erase b) (Finset.erase_ssubset hb) (Pi.mulSingle c y)
          have hc₁ : g₁ c = x := by
            rw [e₁ c (Finset.mem_erase.mpr ⟨fun h => hac h.symm, hc⟩), Pi.mulSingle_eq_same]
          have hc₂ : g₂ c = y := by
            rw [e₂ c (Finset.mem_erase.mpr ⟨fun h => hbc h.symm, hc⟩), Pi.mulSingle_eq_same]
          refine ⟨g₁ * g₂ * g₁⁻¹ * g₂⁻¹,
            H.mul_mem (H.mul_mem (H.mul_mem hg₁ hg₂) (H.inv_mem hg₁)) (H.inv_mem hg₂), ?_, ?_⟩
          · simp [hc₁, hc₂, commutatorElement_def]
          · intro i hi
            obtain ⟨hic, hiS⟩ := Finset.mem_erase.mp hi
            by_cases hia : i = a
            · have : g₂ i = 1 := by
                rw [e₂ i (Finset.mem_erase.mpr ⟨fun h => hab (hia ▸ h), hiS⟩),
                  Pi.mulSingle_eq_of_ne hic]
              simp [this]
            · have : g₁ i = 1 := by
                rw [e₁ i (Finset.mem_erase.mpr ⟨hia, hiS⟩), Pi.mulSingle_eq_of_ne hic]
              simp [this]
        exact fun x => hN (Subgroup.mem_top x)
      obtain ⟨g₀, hg₀, e₀⟩ := ih (S.erase c) (Finset.erase_ssubset hc) f
      obtain ⟨g₁, hg₁, e₁, e₁'⟩ := step ((g₀ c)⁻¹ * f c)
      refine ⟨g₀ * g₁, H.mul_mem hg₀ hg₁, fun i hi => ?_⟩
      by_cases hic : i = c
      · subst hic; simp [e₁]
      · have hi' := Finset.mem_erase.mpr ⟨hic, hi⟩
        simp [e₀ i hi', e₁' i hi']
    · have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      rcases hcard with h | h | h
      · rw [Finset.card_eq_zero] at h
        exact ⟨1, H.one_mem, by simp [h]⟩
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
        obtain ⟨g, hg, e⟩ := h1 a (f a)
        exact ⟨g, hg, by simpa using e⟩
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
        obtain ⟨g, hg, e, e'⟩ := h2 a b hab (f a) (f b)
        exact ⟨g, hg, by simp [e, e']⟩

/-- A subgroup of a finite product of perfect groups which surjects onto each factor and onto
each product of two factors is the whole product. -/
theorem eq_top_of_pairwise_surjective [Fintype ι] (hperf : ∀ i, commutator (G i) = ⊤)
    (H : Subgroup (∀ i, G i)) (h1 : ∀ i (a : G i), ∃ g ∈ H, g i = a)
    (h2 : ∀ i j, i ≠ j → ∀ (a : G i) (b : G j), ∃ g ∈ H, g i = a ∧ g j = b) : H = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨g, hg, e⟩ := exists_mem_agreeing hperf H h1 h2 Finset.univ f
  have : g = f := funext fun i => e i (Finset.mem_univ i)
  exact this ▸ hg

end Pairwise

/-- A nonabelian simple group is perfect. -/
theorem commutator_eq_top_of_simple {S : Type*} [Group S] [IsSimpleGroup S]
    (hna : ¬ IsMulCommutative S) : commutator S = ⊤ :=
  (Subgroup.Normal.eq_bot_or_eq_top (commutator S)).resolve_left fun h => hna ((commutator_eq_bot_iff S).mp h)

/-- A proper subdirect product of finitely many nonabelian simple groups links two projections
by an isomorphism (X l.1552–1557, allowing different test fields). -/
theorem exists_linked_factors {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i, Group (S i)]
    [∀ i, IsSimpleGroup (S i)] (hna : ∀ i, ¬ IsMulCommutative (S i)) (H : Subgroup (∀ i, S i))
    (hsub : ∀ i (a : S i), ∃ g ∈ H, g i = a) (hH : H ≠ ⊤) :
    ∃ i j, i ≠ j ∧ ∃ φ : S i ≃* S j, ∀ g ∈ H, g j = φ (g i) := by
  classical
  let := Fintype.ofFinite ι
  by_contra hno
  apply hH
  refine eq_top_of_pairwise_surjective (fun i => commutator_eq_top_of_simple (hna i)) H hsub ?_
  intro i j hij a b
  let p : (∀ i, S i) →* S i × S j := (Pi.evalMonoidHom _ i).prod (Pi.evalMonoidHom _ j)
  have hp : H.map p = ⊤ ∨ ∃ φ : S i ≃* S j, ∀ x ∈ H.map p, x.2 = φ x.1 := by
    apply eq_top_or_graph
    · intro a
      obtain ⟨g, hg, rfl⟩ := hsub i a
      exact ⟨p g, Subgroup.mem_map_of_mem p hg, rfl⟩
    · intro b
      obtain ⟨g, hg, rfl⟩ := hsub j b
      exact ⟨p g, Subgroup.mem_map_of_mem p hg, rfl⟩
  rcases hp with hp | ⟨φ, hφ⟩
  · have : (a, b) ∈ H.map p := by rw [hp]; trivial
    obtain ⟨g, hg, hgp⟩ := Subgroup.mem_map.mp this
    exact ⟨g, hg, congrArg Prod.fst hgp, congrArg Prod.snd hgp⟩
  · exact (hno ⟨i, j, hij, φ, fun g hg => hφ _ (Subgroup.mem_map_of_mem p hg)⟩).elim

/-- **Paper lines 1551–1553.** A proper subdirect product of finitely many copies of a nonabelian
simple group links some pair of projections by an automorphism. -/
theorem exists_linked_pair {ι : Type*} [Fintype ι] {S : Type*} [Group S]
    [IsSimpleGroup S] (hna : ¬ IsMulCommutative S) (H : Subgroup (ι → S))
    (hsub : ∀ i (a : S), ∃ g ∈ H, g i = a) (hH : H ≠ ⊤) :
    ∃ i j, i ≠ j ∧ ∃ φ : S ≃* S, ∀ g ∈ H, g j = φ (g i) :=
  exists_linked_factors (S := fun _ ↦ S) (fun _ ↦ hna) H hsub hH

/-! ### The diagonal calculation -/

open Matrix in
/-- The "diagonal calculation" of the paper (lines 1568–1572): for `D₀ = diag(z, z⁻¹)` with
`z² ≠ 1`, the traces `tr M` and `tr (D₀ M)` of a matrix `M ∈ SL₂(K)` can be prescribed
arbitrarily. "The two diagonal entries are determined by a nonsingular linear system. Take the
upper-right entry to be 1 and choose the lower-left entry to obtain determinant one." -/
theorem exists_SL2_trace_pair {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
    (τ₁ τ₂ : K) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 2) K,
      (M : Matrix (Fin 2) (Fin 2) K).trace = τ₁ ∧
      (!![z, 0; 0, z⁻¹] * (M : Matrix (Fin 2) (Fin 2) K)).trace = τ₂ ∧
      (M : Matrix (Fin 2) (Fin 2) K) 0 1 = 1 := by
  have h1 : z ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hz1
  obtain ⟨a, ha⟩ : ∃ a : K, a = (z * τ₂ - τ₁) / (z ^ 2 - 1) := ⟨_, rfl⟩
  refine ⟨⟨!![a, 1; a * (τ₁ - a) - 1, τ₁ - a], by simp [det_fin_two]⟩, ?_, ?_, ?_⟩
  · simp [trace_fin_two]
  · simp [trace_fin_two]
    rw [ha]
    field_simp
    ring
  · simp

end ExoticS4.Characters.Marking
