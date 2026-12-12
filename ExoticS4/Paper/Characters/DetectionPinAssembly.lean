module

public import ExoticS4.Paper.Detection
public import ExoticS4.Paper.Characters.MatchedPinTransport

/-!
# Marking/loop transport and `DetectionPin` assembly on `DetectionManifold` (C7)

This module builds on `MatchedPinTransport` to transport `MarkedBarSpace`, `NarrowMarking`,
`MatchedPin`, and `BasedPageLoops` along `BarGroups.MarkedEquiv` and field extensions, prove
conjugacy invariance of `BasedPageLoops.atPin`, and assemble `DetectionPin` on
`DetectionManifold` (Paper X, Sections 2–3 and lines 1998–2024, 2130–2219).
-/

@[expose] public section

namespace ExoticS4

open Matrix

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-! ### 4. Transport and base change of markings, pins, and page loops -/

section MarkingAndLoopsTransport

variable {k : Type} [Field k] [CharZero k]

/-- Transport a `MarkedBarSpace A i` forward along `e : BarGroups.MarkedEquiv A B`, keeping the
underlying 3-manifold `space` identical. -/
noncomputable def MarkedBarSpace.transport {A B : BarGroups} {i : Fin 3}
    (e : BarGroups.MarkedEquiv A B) (m : MarkedBarSpace A i) : MarkedBarSpace B i where
  space := m.space
  groupEquiv := m.groupEquiv.trans (e.group i)
  selfA_eq := by
    change e.group i (m.groupEquiv (m.space.cuffClass 0)) = B.selfA i
    rw [m.selfA_eq, e.selfA_eq]
  selfB_eq := by
    change e.group i (m.groupEquiv (m.space.cuffClass 1)) = B.selfB i
    rw [m.selfB_eq, e.selfB_eq]
  external_eq := by
    change e.group i (m.groupEquiv (m.space.cuffClass 2)) = B.ext i
    rw [m.external_eq, e.external_eq]

/-- Transporting a `MarkedBarSpace` along `e.symm` and then `e` recovers the original marking. -/
theorem MarkedBarSpace.transport_symm_transport {A B : BarGroups} {i : Fin 3}
    (e : BarGroups.MarkedEquiv A B) (m : MarkedBarSpace B i) :
    (m.transport e.symm).transport e = m := by
  cases m with
  | mk space groupEquiv selfA_eq selfB_eq external_eq =>
    simp only [MarkedBarSpace.transport]
    congr 1
    ext x
    change e.group i ((e.group i).symm (groupEquiv x)) = groupEquiv x
    exact MulEquiv.apply_symm_apply (e.group i) (groupEquiv x)

/-- Transport a `NarrowMarking` on bar `i` of `B` back along `e : BarGroups.MarkedEquiv A B`,
keeping the same Heegaard splitting and embedded pants on `M.bar.space`. -/
noncomputable def NarrowMarking.transport {A B : BarGroups} {i : Fin 3}
    {ρ : B.H i →* SL₂ k} (e : BarGroups.MarkedEquiv A B) (M : NarrowMarking B i ρ) :
    NarrowMarking A i (ρ.comp (e.group i).toMonoidHom) where
  genus := M.genus
  two_le_genus := M.two_le_genus
  word v := (e.group i).symm (M.word v)
  word_zero := by rw [M.word_zero, map_one]
  generates := by
    have hrange : Set.range (fun v => (e.group i).symm (M.word v)) =
        ((e.group i).symm.toMonoidHom : B.H i → A.H i) '' Set.range M.word := by
      ext x
      simp
    rw [hrange, ← MonoidHom.map_closure, M.generates,
      Subgroup.map_top_of_surjective _ (e.group i).symm.surjective]
  edge := M.edge
  pants := M.pants
  triangle := M.triangle
  two_faces := M.two_faces
  bar := M.bar.transport e.symm
  splitting := M.splitting
  embeddedPants := M.embeddedPants
  cuffClass_eq c := by
    change (e.group i).symm (M.bar.groupEquiv (M.embeddedPants.cuffClass c)) =
      (e.group i).symm (M.word (M.edge c).1) * ((e.group i).symm (M.word (M.edge c).2))⁻¹
    rw [M.cuffClass_eq, map_mul, map_inv]
  narrow c := by
    obtain ⟨j, g, x, hx⟩ := M.narrow c
    refine ⟨j, (e.group i).symm g, (e.piece i j).symm x, ?_⟩
    apply (e.group i).injective
    rw [e.incl_eq, MulEquiv.apply_symm_apply, map_mul, map_mul, map_mul, map_inv, map_inv,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact hx
  independent P r hr d hd := by
    refine M.independent P r (fun t => ?_) d hd
    have hrt := hr t
    refine ⟨hrt.1, ?_⟩
    have hword :
        (ρ.comp (e.group i).toMonoidHom)
          ((e.group i).symm (M.word (M.edge (M.pants P t)).1) *
            ((e.group i).symm (M.word (M.edge (M.pants P t)).2))⁻¹) =
          ρ (M.word (M.edge (M.pants P t)).1 * (M.word (M.edge (M.pants P t)).2)⁻¹) := by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, map_inv,
        MulEquiv.apply_symm_apply]
    simpa only [hword] using hrt.2

/-- Base change of a `NarrowMarking` along any field homomorphism `f : K →+* L`, preserving the
underlying `MarkedBarSpace`, splitting, and embedded pants definitionally. -/
def NarrowMarking.baseChange {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {B : BarGroups} {i : Fin 3} {ρ : B.H i →* SL₂ K} (f : K →+* L)
    (M : NarrowMarking B i ρ) :
    NarrowMarking B i ((Matrix.SpecialLinearGroup.map f).comp ρ) where
  genus := M.genus
  two_le_genus := M.two_le_genus
  word := M.word
  word_zero := M.word_zero
  generates := M.generates
  edge := M.edge
  pants := M.pants
  triangle := M.triangle
  two_faces := M.two_faces
  bar := M.bar
  splitting := M.splitting
  embeddedPants := M.embeddedPants
  cuffClass_eq := M.cuffClass_eq
  narrow := M.narrow
  independent P r hr d hd := by
    let : Algebra K (AlgebraicClosure L) := ((algebraMap L (AlgebraicClosure L)).comp f).toAlgebra
    let φ : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
    have hlift : ∀ t : Fin 3, ∃ s : AlgebraicClosure K,
        φ s = r t ∧ s ≠ 0 ∧
        s + s⁻¹ = algebraMap K (AlgebraicClosure K)
          ((ρ (M.word (M.edge (M.pants P t)).1 *
            (M.word (M.edge (M.pants P t)).2)⁻¹)).val.trace ^ 2 - 2) := by
      intro t
      set τ : K := (ρ (M.word (M.edge (M.pants P t)).1 *
        (M.word (M.edge (M.pants P t)).2)⁻¹)).val.trace ^ 2 - 2
      set a : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) τ
      obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_root
        (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1) (by
          have hdeg : (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1 :
              Polynomial (AlgebraicClosure K)).degree = 2 := by compute_degree!
          rw [hdeg]
          norm_num)
      have hs₀_eq : s₀ ^ 2 - a * s₀ + 1 = 0 := by simpa using hs₀
      have hs₀_ne : s₀ ≠ 0 := by
        rintro rfl
        simp at hs₀_eq
      have hs₀_sum : s₀ + s₀⁻¹ = a := by
        field_simp [hs₀_ne]
        linear_combination hs₀_eq
      have hr_sum : r t + (r t)⁻¹ = φ a := by
        have h1 := (hr t).2
        have htr : ((Matrix.SpecialLinearGroup.map f)
            (ρ (M.word (M.edge (M.pants P t)).1 *
              (M.word (M.edge (M.pants P t)).2)⁻¹))).val.trace ^ 2 - 2 = f τ := by
          rw [trace_map_sl2]
          simp [τ, map_sub, map_pow, map_ofNat]
        rw [MonoidHom.comp_apply, htr] at h1
        exact h1.trans (φ.commutes τ).symm
      have hquad : (r t - φ s₀) * (r t - (φ s₀)⁻¹) = 0 := by
        have hφs : φ s₀ ≠ 0 := (map_ne_zero φ).mpr hs₀_ne
        have hφsum : φ s₀ + (φ s₀)⁻¹ = φ a := by
          rw [← map_inv₀, ← map_add, hs₀_sum]
        have hrt_ne := (hr t).1
        have hr_quad : r t ^ 2 - φ a * r t + 1 = 0 := by
          have := congrArg (· * r t) hr_sum
          field_simp [hrt_ne] at this
          linear_combination this
        have hmul : (r t - φ s₀) * (r t - (φ s₀)⁻¹) =
            r t ^ 2 - (φ s₀ + (φ s₀)⁻¹) * r t + φ s₀ * (φ s₀)⁻¹ := by ring
        rw [hmul, hφsum, mul_inv_cancel₀ hφs]
        exact hr_quad
      rcases mul_eq_zero.mp hquad with h | h
      · exact ⟨s₀, (sub_eq_zero.mp h).symm, hs₀_ne, hs₀_sum⟩
      · refine ⟨s₀⁻¹, ?_, inv_ne_zero hs₀_ne, by rw [inv_inv, add_comm]; exact hs₀_sum⟩
        rw [map_inv₀]
        exact (sub_eq_zero.mp h).symm
    choose s hsφ hs0 hssum using hlift
    intro halg
    refine M.independent P s (fun t => ⟨hs0 t, hssum t⟩) d hd ?_
    have hprod : φ (∏ t, s t ^ d t) = ∏ t, r t ^ d t := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [map_zpow₀, hsφ t]
    rw [← hprod] at halg
    obtain ⟨p, hp0, hpeval⟩ := halg
    refine ⟨p, hp0, ?_⟩
    have hφq : (φ.toRingHom.comp (algebraMap ℚ (AlgebraicClosure K))) =
        algebraMap ℚ (AlgebraicClosure L) := Subsingleton.elim _ _
    apply φ.injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hφq]
    simpa [Polynomial.aeval_def] using hpeval

/-- Transport a full `MatchedPin k B` along `e : BarGroups.MarkedEquiv A B`. -/
noncomputable def MatchedPin.transport {A B : BarGroups} (e : BarGroups.MarkedEquiv A B)
    (pin : MatchedPin k B) : MatchedPin k A where
  toMatchedPinData := pin.toMatchedPinData.transport e
  affineRigid := pin.affineRigid.transport e
  marking i := (pin.marking i).transport e

/-- Base change of a full `MatchedPin K B` along any field homomorphism `f : K →+* L`. -/
def MatchedPin.baseChange {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {B : BarGroups} (f : K →+* L) (pin : MatchedPin K B) : MatchedPin L B where
  toMatchedPinData := pin.toMatchedPinData.baseChange f
  affineRigid := pin.affineRigid.baseChange f
  marking i := (pin.marking i).baseChange f

/-- Transport `BasedPageLoops` along `BarGroups.MarkedEquiv`. The page basepoints and basing tails
are definitionally unchanged. -/
def BasedPageLoops.transport {A B : BarGroups} {pin : MatchedPin k B}
    (e : BarGroups.MarkedEquiv A B) (D : BasedPageLoops pin) :
    BasedPageLoops (pin.transport e) where
  base := D.base
  tail := D.tail

/-- Transporting `BasedPageLoops` pulls back `read` along `(e.group i).symm`. -/
theorem BasedPageLoops.read_transport {A B : BarGroups} {pin : MatchedPin k B}
    (e : BarGroups.MarkedEquiv A B) (D : BasedPageLoops pin) (i : Fin 3)
    (p : Path (D.base i) (D.base i)) :
    (D.transport e).read i p = (e.group i).symm (D.read i p) :=
  rfl

/-- Bijection between `D.Words` and `(D.transport e).Words`. -/
def BasedPageLoops.mapWords {A B : BarGroups} {pin : MatchedPin k B}
    (e : BarGroups.MarkedEquiv A B) (D : BasedPageLoops pin) :
    D.Words ≃ (D.transport e).Words where
  toFun w := ⟨w.1, ⟨w.2.val, by
    rcases w.2.property with h2 | ⟨g, hg, hconj⟩
    · exact Or.inl h2
    · obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      refine Or.inr ⟨(e.group w.1).symm g,
        (e.symm.externalPinWord_pred_iff w.1 g).mpr hg,
        isConj_iff.mpr ⟨(e.group w.1).symm c, ?_⟩⟩
      change (e.group w.1).symm c * (e.group w.1).symm (D.read w.1 w.2.val) *
          ((e.group w.1).symm c)⁻¹ = (e.group w.1).symm g
      rw [← map_inv, ← map_mul, ← map_mul, hc]⟩⟩
  invFun w := ⟨w.1, ⟨w.2.val, by
    rcases w.2.property with h2 | ⟨g, hg, hconj⟩
    · exact Or.inl h2
    · obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      refine Or.inr ⟨e.group w.1 g, (e.externalPinWord_pred_iff w.1 g).mpr hg,
        isConj_iff.mpr ⟨e.group w.1 c, ?_⟩⟩
      have h1 : e.group w.1 (c * (e.group w.1).symm (D.read w.1 w.2.val) * c⁻¹) =
          e.group w.1 g := congrArg (e.group w.1) hc
      simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using h1⟩⟩
  left_inv w := by
    rcases w with ⟨i, ⟨p, hp⟩⟩
    rfl
  right_inv w := by
    rcases w with ⟨i, ⟨p, hp⟩⟩
    rfl

/-- Transporting `BasedPageLoops` preserves `atPin` on every page word. -/
theorem BasedPageLoops.atPin_transport {A B : BarGroups} {pin : MatchedPin k B}
    (e : BarGroups.MarkedEquiv A B) (D : BasedPageLoops pin) (w : D.Words) :
    (D.transport e).atPin (D.mapWords e w) = D.atPin w := by
  change (pin.ρ w.1 (e.group w.1 ((e.group w.1).symm (D.read w.1 w.2.val)))).val.trace ^ 2 =
    (pin.ρ w.1 (D.read w.1 w.2.val)).val.trace ^ 2
  rw [MulEquiv.apply_symm_apply]

/-- Base change of `BasedPageLoops` along a field homomorphism `f : K →+* L`. -/
def BasedPageLoops.baseChange {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {B : BarGroups} {pin : MatchedPin K B} (f : K →+* L) (D : BasedPageLoops pin) :
    BasedPageLoops (pin.baseChange f) where
  base := D.base
  tail := D.tail

/-- Base change of `BasedPageLoops` leaves `read` definitionally unchanged. -/
theorem BasedPageLoops.read_baseChange {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {B : BarGroups} {pin : MatchedPin K B} (f : K →+* L) (D : BasedPageLoops pin)
    (i : Fin 3) (p : Path (D.base i) (D.base i)) :
    (D.baseChange f).read i p = D.read i p :=
  rfl

/-- Base change of `BasedPageLoops` applies `f` to every pin value `atPin`. -/
theorem BasedPageLoops.atPin_baseChange {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {B : BarGroups} {pin : MatchedPin K B} (f : K →+* L) (D : BasedPageLoops pin) (w : D.Words) :
    (D.baseChange f).atPin w = f (D.atPin w) := by
  change ((Matrix.SpecialLinearGroup.map f) (pin.ρ w.1 (D.read w.1 w.2.val))).val.trace ^ 2 =
    f ((pin.ρ w.1 (D.read w.1 w.2.val)).val.trace ^ 2)
  rw [trace_map_sl2, map_pow]

end MarkingAndLoopsTransport

/-! ### 5. Conjugacy invariance of `BasedPageLoops.atPin` and external-word correspondence -/

section PageLoopsExternal

variable {k : Type} [Field k] [CharZero k]

/-- Conjugate elements in a group have equal trace under any `SL₂` representation. -/
theorem sl2_trace_eq_of_isConj {G : Type*} [Group G] {K : Type} [Field K]
    (ρ : G →* SL₂ K) {g h : G} (hc : IsConj g h) :
    (ρ g).val.trace = (ρ h).val.trace := by
  obtain ⟨u, hu⟩ := hc
  have hsem : (ρ u.val).val * (ρ g).val = (ρ h).val * (ρ u.val).val := by
    have hmul : u.val * g = h * u.val := hu
    simpa only [map_mul, Matrix.SpecialLinearGroup.coe_mul] using
      congrArg (fun x => (ρ x).val) hmul
  have hconj : (ρ h).val = (ρ u.val).val * (ρ g).val * (ρ (u.val)⁻¹).val := by
    calc (ρ h).val = (ρ h).val * ((ρ u.val).val * (ρ (u.val)⁻¹).val) := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
            Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
      _ = ((ρ h).val * (ρ u.val).val) * (ρ (u.val)⁻¹).val := by rw [Matrix.mul_assoc]
      _ = (ρ u.val).val * (ρ g).val * (ρ (u.val)⁻¹).val := by rw [← hsem]
  rw [hconj, Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- The trace of an inverse in `SL₂` equals the trace of the matrix. -/
theorem sl2_trace_inv {K : Type} [Field K] (A : SL₂ K) :
    (A⁻¹).val.trace = A.val.trace := by
  have hinv : (A⁻¹).val = A.val⁻¹ := by
    have h1 : A.val * (A⁻¹).val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    exact Matrix.inv_eq_right_inv h1 |>.symm
  rw [hinv, inv_eq_adjugate_of_det_eq_one A.det_coe]
  simp only [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- `BasedPageLoops.atPin` is invariant under conjugation of the read bar-group element. -/
theorem BasedPageLoops.atPin_eq_of_isConj {B : BarGroups} {pin : MatchedPin k B}
    (D : BasedPageLoops pin) {i : Fin 3} {p₁ p₂ : Path (D.base i) (D.base i)}
    (h₁ : i = 2 ∨ ∃ w : B.H i,
      ((∃ j, w ∈ (B.incl i j).range) ∨ w = B.ext i ∨ w = (B.ext i)⁻¹) ∧ IsConj (D.read i p₁) w)
    (h₂ : i = 2 ∨ ∃ w : B.H i,
      ((∃ j, w ∈ (B.incl i j).range) ∨ w = B.ext i ∨ w = (B.ext i)⁻¹) ∧ IsConj (D.read i p₂) w)
    (hconj : IsConj (D.read i p₁) (D.read i p₂)) :
    D.atPin ⟨i, ⟨p₁, h₁⟩⟩ = D.atPin ⟨i, ⟨p₂, h₂⟩⟩ := by
  simp only [BasedPageLoops.atPin, sl2_trace_eq_of_isConj (pin.ρ i) hconj]

/-- Every page word `w : D.Words` is conjugate to an `ExternalPinWord B` with the same pinned
squared trace. -/
theorem BasedPageLoops.exists_externalPinWord {B : BarGroups} {pin : MatchedPin k B}
    (D : BasedPageLoops pin) (w : D.Words) :
    ∃ (e : ExternalPinWord B) (h : e.1 = w.1),
      IsConj (D.read w.1 w.2.val) (h ▸ e.2.val) ∧
      D.atPin w = (pin.ρ e.1 e.2.val).val.trace ^ 2 := by
  rcases w with ⟨i, ⟨p, hp⟩⟩
  rcases hp with rfl | ⟨g, hg, hconj⟩
  · refine ⟨⟨2, ⟨D.read 2 p, Or.inl ⟨0, B.handle_surjective (D.read 2 p)⟩⟩⟩, rfl,
      IsConj.refl _, rfl⟩
  · exact ⟨⟨i, ⟨g, hg⟩⟩, rfl, hconj,
      congrArg (· ^ 2) (sl2_trace_eq_of_isConj (pin.ρ i) hconj)⟩

/-- Every `ExternalPinWord B` is realized (up to inversion of the external circle) by an
`ExternalWord B`, with identical squared trace under every `SL₂` representation. -/
theorem ExternalPinWord.exists_externalWord (B : BarGroups) (e : ExternalPinWord B) :
    ∃ u : ExternalWord B e.1,
      (e.2.val = u.eval ∨ e.2.val = u.eval⁻¹) ∧
      ∀ (K : Type) [Field K] (ρ : B.H e.1 →* SL₂ K),
        (ρ e.2.val).val.trace ^ 2 = (ρ u.eval).val.trace ^ 2 := by
  rcases e with ⟨i, ⟨g, hg⟩⟩
  rcases hg with ⟨j, x, rfl⟩ | rfl | rfl
  · exact ⟨.piece j x, Or.inl rfl, fun _ _ _ => rfl⟩
  · exact ⟨.circle, Or.inl rfl, fun _ _ _ => rfl⟩
  · refine ⟨.circle, Or.inr rfl, fun K _ ρ => ?_⟩
    simp only [ExternalWord.eval, map_inv, sl2_trace_inv]

/-- Every page word `w : D.Words` is conjugate to an `ExternalWord B w.1` (or its inverse) with the
exact same pinned squared trace `D.atPin w`. -/
theorem BasedPageLoops.exists_externalWord {B : BarGroups} {pin : MatchedPin k B}
    (D : BasedPageLoops pin) (w : D.Words) :
    ∃ u : ExternalWord B w.1,
      (IsConj (D.read w.1 w.2.val) u.eval ∨ IsConj (D.read w.1 w.2.val) u.eval⁻¹) ∧
      D.atPin w = (pin.ρ w.1 u.eval).val.trace ^ 2 := by
  rcases w with ⟨i, ⟨p, hp⟩⟩
  rcases hp with rfl | ⟨g, hg, hconj⟩
  · obtain ⟨a, ha⟩ := B.handle_surjective (D.read 2 p)
    refine ⟨.piece 0 a, Or.inl ?_, ?_⟩
    · change IsConj (D.read 2 p) (B.incl 2 0 a)
      rw [ha]
    · simp only [BasedPageLoops.atPin, ExternalWord.eval, ha]
  · obtain ⟨u, hu_eq, hu_tr⟩ := ExternalPinWord.exists_externalWord B ⟨i, ⟨g, hg⟩⟩
    refine ⟨u, ?_, ?_⟩
    · rcases hu_eq with hu | hu
      · exact Or.inl (by simpa only [← hu] using hconj)
      · exact Or.inr (by simpa only [← hu] using hconj)
    · exact (congrArg (· ^ 2) (sl2_trace_eq_of_isConj (pin.ρ i) hconj)).trans
        (hu_tr k (pin.ρ i))

/-- Choose an `ExternalWord B w.1` representing the conjugacy class of a page word `w : D.Words`. -/
noncomputable def BasedPageLoops.toExternalWord {B : BarGroups} {pin : MatchedPin k B}
    (D : BasedPageLoops pin) (w : D.Words) : ExternalWord B w.1 :=
  Classical.choose (D.exists_externalWord w)

/-- `D.read w.1 w.2.val` is conjugate to `(D.toExternalWord w).eval` or its inverse. -/
theorem BasedPageLoops.isConj_toExternalWord {B : BarGroups} {pin : MatchedPin k B}
    (D : BasedPageLoops pin) (w : D.Words) :
    IsConj (D.read w.1 w.2.val) (D.toExternalWord w).eval ∨
      IsConj (D.read w.1 w.2.val) (D.toExternalWord w).eval⁻¹ :=
  (Classical.choose_spec (D.exists_externalWord w)).1

/-- The pinned squared trace `D.atPin w` equals the squared trace of `D.toExternalWord w`. -/
theorem BasedPageLoops.atPin_eq_toExternalWord {B : BarGroups} {pin : MatchedPin k B}
    (D : BasedPageLoops pin) (w : D.Words) :
    D.atPin w = (pin.ρ w.1 (D.toExternalWord w).eval).val.trace ^ 2 :=
  (Classical.choose_spec (D.exists_externalWord w)).2

end PageLoopsExternal


/-! ### 6. `DetectionPin` assembly and page-loop pole exclusion on `DetectionManifold` -/

section DetectionPinAssembly

variable {k : Type} [Field k] [CharZero k]

/-- Assemble a `DetectionPin` on a `DetectionManifold m` from an affine-rigid satellite
`MatchedPinData`, narrow markings on the placed bars of `m.sphere`, and page basepoints/tails. -/
def DetectionPin.ofSatellitePinData (m : DetectionManifold)
    (pinData : MatchedPinData k
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.AffineRigid)
    (marking : ∀ i, NarrowMarking m.sphere.bars i
      ((pinData.transport m.groups.bars.symm).ρ i))
    (hbar : ∀ i, (marking i).bar = (m.sphere.placedBar i).marked)
    (base : ∀ i, (marking i).splitting.surface.carrier)
    (tail : ∀ i, Path (marking i).bar.space.basepoint
      ((marking i).splitting.surface.incl (base i))) :
    DetectionPin (k := k) m where
  pin :=
    { toMatchedPinData := pinData.transport m.groups.bars.symm
      affineRigid := hrigid.transport m.groups.bars.symm
      marking := marking }
  pin_bar := hbar
  loops := { base := base, tail := tail }

/-- Assemble a `DetectionPin` on `m` with `pin_bar` satisfied definitionally (`rfl`), using
`PlacedBarNarrowMarking` directly on `(m.sphere.placedBar i).marked`. -/
def DetectionPin.ofSatellitePinDataPlaced (m : DetectionManifold)
    (pinData : MatchedPinData k
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.AffineRigid)
    (marking : ∀ i, PlacedBarNarrowMarking m i
      ((pinData.transport m.groups.bars.symm).ρ i))
    (base : ∀ i, (marking i).splitting.surface.carrier)
    (tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
      ((marking i).splitting.surface.incl (base i))) :
    DetectionPin (k := k) m where
  pin :=
    { toMatchedPinData := pinData.transport m.groups.bars.symm
      affineRigid := hrigid.transport m.groups.bars.symm
      marking := fun i => (marking i).toNarrowMarking }
  pin_bar _ := rfl
  loops := { base := base, tail := tail }

/-- Assemble a `DetectionPin (k := k) m` with `pin_bar` satisfied definitionally from a satellite
`MatchedPinData K` over any field `K` equipped with a field embedding `f : K →+* k` (for example,
embedding a two-prime pin field into `ℂ`). -/
def DetectionPin.ofSatellitePinDataBaseChange {K : Type} [Field K] [CharZero K]
    (m : DetectionManifold) (f : K →+* k)
    (pinData : MatchedPinData K
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.AffineRigid)
    (marking : ∀ i, PlacedBarNarrowMarking m i
      (((pinData.baseChange f).transport m.groups.bars.symm).ρ i))
    (base : ∀ i, (marking i).splitting.surface.carrier)
    (tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
      ((marking i).splitting.surface.incl (base i))) :
    DetectionPin (k := k) m :=
  DetectionPin.ofSatellitePinDataPlaced m (pinData.baseChange f) (hrigid.baseChange f)
    marking base tail

/-- Assemble a `DetectionPin` on `m` by transporting a full satellite `MatchedPin` and its
`BasedPageLoops` along `m.groups.bars.symm`. -/
noncomputable def DetectionPin.ofSatelliteMatchedPin (m : DetectionManifold)
    (pinSat : MatchedPin k
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hbar : ∀ i, (pinSat.marking i).bar =
      (m.sphere.placedBar i).marked.transport m.groups.bars.symm)
    (loops : BasedPageLoops pinSat) :
    DetectionPin (k := k) m where
  pin := pinSat.transport m.groups.bars.symm
  pin_bar i := by
    change ((pinSat.marking i).bar).transport m.groups.bars.symm.symm =
      (m.sphere.placedBar i).marked
    rw [hbar i]
    exact MarkedBarSpace.transport_symm_transport m.groups.bars (m.sphere.placedBar i).marked
  loops := loops.transport m.groups.bars.symm

/-- Every constituent group of the two knot bars of a `DetectionManifold` is finitely generated,
via `m.groups.bars`. -/
theorem DetectionManifold.piece_fg (m : DetectionManifold) (i : Fin 2) (j : Fin 3) :
    Group.FG (m.sphere.bars.piece i.castSucc j) := by
  have := Characters.satelliteBarGroups_piece_fg m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂ i j
  exact m.groups.bars.piece_fg i.castSucc j

/-- The handlebody group of bar `45` on a `DetectionManifold` is finitely generated, via
`m.groups.bars`. -/
theorem DetectionManifold.handle_fg (m : DetectionManifold) :
    Group.FG (m.sphere.bars.H 2) := by
  have := Characters.satelliteBarGroups_handle_fg m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂
  exact m.groups.bars.group_fg 2

/-- Every `MatchedPinData` on the bars of a `DetectionManifold` is unconditionally realizable
(paper X, lines 2130–2138), by transporting `satellitePin_realizable` across `m.groups.bars`. -/
theorem DetectionManifold.pin_realizable (m : DetectionManifold)
    (pin : MatchedPinData k m.sphere.bars) : pin.Realizable := by
  have hsat : (pin.transport m.groups.bars).Realizable :=
    Characters.satellitePin_realizable (pin.transport m.groups.bars)
  simpa only [MatchedPinData.transport_symm_transport] using hsat.transport m.groups.bars.symm

/-- Every `DetectionPin` on a `DetectionManifold` has the realization property unconditionally. -/
theorem DetectionPin.realizable {m : DetectionManifold} (D : DetectionPin (k := k) m) :
    D.pin.toMatchedPinData.Realizable :=
  m.pin_realizable D.pin.toMatchedPinData

open Characters.SL2 Characters.MatchedPoint Characters.MatchedCoordinateRing
open scoped PowerSeries LaurentSeries

/-- Unconditional finite-word pole exclusion on any `DetectionPin m` over any Noetherian ring `R`
(paper X, lines 2166–2219). -/
theorem DetectionPin.exists_finite_pole_test {m : DetectionManifold} (D : DetectionPin (k := k) m)
    (R : Type) [CommRing R] [IsNoetherianRing R] :
    ∃ s : Finset (Σ i, ExternalWord m.sphere.bars i),
      Algebra.adjoin R
        (Set.range fun j : s =>
          squareSymbol (universal m.sphere.bars R) R j.val.1 j.val.2) = ⊤ ∧
      ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra k L]
        (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
        (d : ℕ) (A : s → O⟦X⟧) (φ : ExternalAlgebra m.sphere.bars R →+* K'⸨X⸩),
        (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
        (∀ j : s, φ (squareSymbol (universal m.sphere.bars R) R j.val.1 j.val.2) =
          integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
        (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
        (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
          algebraMap k L (tr (D.pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
        (∀ j n, n < d → (A j).coeff n = 0) ∧
        (∀ z : ExternalAlgebra m.sphere.bars R, φ z ∈ (integralSeries O).range) :=
  Characters.exists_finite_pole_test_of_realizable D.pin.toMatchedPinData D.pin.affineRigid
    D.realizable R m.piece_fg m.handle_fg

/-- **Unconditional pole exclusion for any finite collection of `BasedPageLoops.Words` on a
`DetectionPin`** (paper X, lines 1998–2024, 2166–2219).

Given any finite set `W : Finset D.loops.Words` and any Noetherian ring `R`, there is a finite
generating set `s` of external words of `m.sphere.bars` containing the external-word representative
`⟨w.1, D.loops.toExternalWord w⟩` of every `w ∈ W` (whose pin squared trace is `D.loops.atPin w`)
such that whenever a Laurent-series point `φ : ExternalAlgebra m.sphere.bars R →+* K'⸨X⸩` has
integral numerators `A j` over `X^d` reducing to zero below degree `d` and to the pin values in
degree `d` (matching `D.loops.atPin w` on every `w ∈ W`), all coefficients of degree `< d` vanish
and `φ z` is an integral power series for every `z : ExternalAlgebra m.sphere.bars R`. -/
theorem DetectionPin.basedPageLoops_finite_pole_exclusion {m : DetectionManifold}
    (D : DetectionPin (k := k) m) (R : Type) [CommRing R] [IsNoetherianRing R]
    (W : Finset D.loops.Words) :
    ∃ s : Finset (Σ i, ExternalWord m.sphere.bars i),
      (∀ w ∈ W, (⟨w.1, D.loops.toExternalWord w⟩ : Σ i, ExternalWord m.sphere.bars i) ∈ s) ∧
      Algebra.adjoin R
        (Set.range fun j : s =>
          squareSymbol (universal m.sphere.bars R) R j.val.1 j.val.2) = ⊤ ∧
      ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra k L]
        (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
        (d : ℕ) (A : s → O⟦X⟧) (φ : ExternalAlgebra m.sphere.bars R →+* K'⸨X⸩),
        (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
        (∀ j : s, φ (squareSymbol (universal m.sphere.bars R) R j.val.1 j.val.2) =
          integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
        (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
        (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
          algebraMap k L (tr (D.pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
        (∀ j n, n < d → (A j).coeff n = 0) ∧
        (∀ w : D.loops.Words,
          φ (squareSymbol (universal m.sphere.bars R) R w.1 (D.loops.toExternalWord w)) ∈
            (integralSeries O).range) ∧
        (∀ z : ExternalAlgebra m.sphere.bars R, φ z ∈ (integralSeries O).range) := by
  classical
  obtain ⟨s₀, hs₀⟩ := exists_finite_external_generators m.sphere.bars R m.piece_fg m.handle_fg
  let s : Finset (Σ i, ExternalWord m.sphere.bars i) :=
    s₀ ∪ W.image (fun w => ⟨w.1, D.loops.toExternalWord w⟩)
  have hsub : s₀ ⊆ s := Finset.subset_union_left
  have hs : Algebra.adjoin R
      (Set.range fun j : s =>
        squareSymbol (universal m.sphere.bars R) R j.val.1 j.val.2) = ⊤ := by
    rw [eq_top_iff, ← hs₀]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.val, hsub j.property⟩, rfl⟩
  refine ⟨s, fun w hw => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw), hs, ?_⟩
  intro K' L _ _ _ _ _ O base incl d A φ hC hX hres htop
  have hlow := external_low_coeff_zero D.pin.toMatchedPinData D.pin.affineRigid D.realizable
    (fun j : s => j.val) hs O base incl d A φ hC hX hres htop
  have hint := external_integral_series D.pin.toMatchedPinData D.pin.affineRigid D.realizable
    (fun j : s => j.val) hs O base incl d A φ hC hX hres htop
  exact ⟨hlow, fun w => hint _, hint⟩

end DetectionPinAssembly


end ExoticS4
