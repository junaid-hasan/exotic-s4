module

public import ExoticS4.Paper.Characters.ConstituentDensity
public import ExoticS4.Paper.Manifold.SatelliteLink

/-! # Dense restrictions on the marked active satellite presentation (X l.1195–1204) -/

@[expose] public section

namespace ExoticS4.Characters

open Matrix SL2 KnotBar.Satellite LinkGroup

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra F K]
local notation "SL₂" => SpecialLinearGroup (Fin 2) K

private theorem w_as_comm {G : Type*} [Group G] (U V : G) :
    U * (U⁻¹ * V)^2 * U⁻¹ * ((U⁻¹ * V)^2)⁻¹ = DoubleTwist.w U V := by
  simp only [DoubleTwist.w, pow_two]
  group

private theorem map_w {A B : Type*} [Group A] [Group B] (f : A →* B) (x y : A) :
    f (DoubleTwist.w x y) = DoubleTwist.w (f x) (f y) := by
  simp only [DoubleTwist.w, map_mul, map_inv, map_pow]

private def knotRep {n : ℤ} (U V : SL₂)
    (hrel : DoubleTwist.w U V ^ n * U * (DoubleTwist.w U V ^ n)⁻¹ = V) :
    DoubleTwistGroup n →* SL₂ :=
  PresentedGroup.toGroup (f := ![U, V]) (by
    rintro _ (rfl : _ = doubleTwistRelator n)
    simp [doubleTwistRelator, doubleTwistWWord, w_as_comm, map_w, hrel])

/-- Two filled generators and the actual parity character on the marked link
produce one representation with dense link and companion images. This also
applies to a residue realization of the displayed trace tests (X l.1199–1204). -/
theorem dense_presented_satellite_of_pair {p : ℕ} (hp : Odd p) {z : K}
    (hzp : z ^ p = -1) (hz : z ≠ -1) (h2 : (2 : K) ≠ 0) (U V : SL₂)
    (hrel : DoubleTwist.w U V ^ (-(2 * p : ℕ) : ℤ) * U *
      (DoubleTwist.w U V ^ (-(2 * p : ℕ) : ℤ))⁻¹ = V)
    (hW : Transcendental F (tr (DoubleTwist.w U V) ^ 2))
    (hU : Transcendental F (tr U ^ 2)) (hV : tr V ≠ 0) (hc : tr (U * V * U⁻¹ * V⁻¹) ≠ 2) :
    ∃ σ : ActiveSatellite mJ lJ p →* SL₂,
      let iL := link mJ lJ (companionMeridian p) (companionLongitude p)
      let iT := companion mJ lJ (companionMeridian p) (companionLongitude p)
      σ (iL u) = U ∧ σ (iL v) = V ∧ σ (iL lJ) = DoubleTwist.w U V ∧
        tr (σ (iT (PresentedGroup.of 1))) = z + z⁻¹ ∧
        ConstituentDense (σ.comp iL) ∧ ConstituentDense (σ.comp iT) := by
  let n : ℤ := -(2 * p : ℕ)
  let W := DoubleTwist.w U V
  let τ := (knotRep U V hrel).comp (toDoubleTwistAux n)
  have hτu : τ u = U := by simp [τ, knotRep, toDoubleTwistAux, u, doubleTwistGen]
  have hτv : τ v = V := by simp [τ, knotRep, toDoubleTwistAux, v, doubleTwistGen]
  have hτl : τ lJ = W := by
    rw [lJ_eq_doubleTwist_w]
    simp only [DoubleTwist.w, map_mul, map_inv, map_pow, hτu, hτv, W]
  have hτm : τ mJ = (W ^ (2 * p))⁻¹ := by
    simp [τ, knotRep, toDoubleTwistAux, mJ, doubleTwistGen, n, w_as_comm, map_w, W]
    rw [show (2 * (p : ℤ)) = ((2 * p : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  let ρ := signTwist paritySign τ
  have hρu : ρ u = U := (signTwist_positive _ _ paritySign_mD).trans hτu
  have hρv : ρ v = V := (signTwist_positive _ _ paritySign_v).trans hτv
  have hρl : ρ lJ = W := (signTwist_positive _ _ paritySign_lJ).trans hτl
  obtain ⟨β, hμ, hr, hLong, hDense⟩ := exists_dense_companion hp hzp hz h2 W hW
  have hm : ρ mJ = β (companionLongitude p) := by
    change signTwist paritySign τ mJ = _
    rw [signTwist_negative _ _ paritySign_mJ, hτm]
    exact Subtype.ext hLong.symm
  have hl := hρl.trans hμ.symm
  let σ := lift mJ lJ _ _ ρ β hm hl
  have hL : σ.comp (link mJ lJ (companionMeridian p) (companionLongitude p)) = ρ :=
    by
    apply MonoidHom.ext
    intro x
    exact lift_link mJ lJ _ _ ρ β hm hl x
  have hT : σ.comp (companion mJ lJ (companionMeridian p) (companionLongitude p)) = β :=
    by
    apply MonoidHom.ext
    intro x
    exact lift_companion mJ lJ _ _ ρ β hm hl x
  refine ⟨σ, (DFunLike.congr_fun hL u).trans hρu, (DFunLike.congr_fun hL v).trans hρv,
    (DFunLike.congr_fun hL lJ).trans hρl, (congrArg tr (DFunLike.congr_fun hT _)).trans hr,
    ?_, hT ▸ hDense⟩
  rw [hL]
  exact ConstituentDense.of_pair (F := F) ρ u v
    (by rw [hρu, hρv]; exact not_isReduciblePair_of_trace_commutator hc)
    (hρu ▸ hU) (hρv ▸ hV)

/-- The characteristic-zero generic double-twist family supplies all the
matrix witnesses for the actual marked satellite presentation. The two
dense restrictions share its specified longitude trace (X l.1195–1204). -/
theorem exists_dense_presented_satellite [IsAlgClosed F] [CharZero F]
    {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {z s : K} (hzp : z ^ p = -1) (hz : z ≠ -1)
    (hs : Transcendental F s) :
    ∃ σ : ActiveSatellite mJ lJ p →* SL₂,
      let iL := link mJ lJ (companionMeridian p) (companionLongitude p)
      let iT := companion mJ lJ (companionMeridian p) (companionLongitude p)
      tr (σ (iL lJ)) = s ∧ tr (σ (iT (PresentedGroup.of 1))) = z + z⁻¹ ∧
        ConstituentDense (σ.comp iL) ∧ ConstituentDense (σ.comp iT) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hn : 5 ≤ (-(2 * p : ℕ) : ℤ).natAbs := by simp; omega
  obtain ⟨U, V, huv, hw, hr, hc, ht, _⟩ := DoubleTwist.exists_generic_peripheral_representation hn hs
  have hW : Transcendental F (tr (DoubleTwist.w U V) ^ 2) := by
    rw [hw]; exact fun ha => hs (IsAlgebraic.of_pow (by decide : 0 < 2) ha)
  have hv : tr V ≠ 0 := fun hv => ht.ne_zero (by simp [huv,hv])
  obtain ⟨σ, _, _, hl, hZ, hd, hT⟩ :=
    dense_presented_satellite_of_pair hp hzp hz (by norm_num) U V hr hW ht hv hc
  exact ⟨σ, (congrArg tr hl).trans hw, hZ, hd, hT⟩

end ExoticS4.Characters
