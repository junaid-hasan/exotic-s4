module

public import ExoticS4.Paper.Characters.ActiveLinkFamily
public import ExoticS4.Paper.Characters.AffineRigidity
public import ExoticS4.Paper.Characters.CompanionCharacter
public import ExoticS4.Paper.Characters.CompanionPinActivity
public import ExoticS4.Paper.Characters.MarkedSatellitePresentation
public import ExoticS4.Paper.Characters.MatchingTracePoint

/-!
# Rigidity of a marked matching pin

The marked companion is active at the pin, and its four squared traces carry
activity to the generic representation. The twist filling fixes all link
traces. Constancy on the shared gluing meridian then fixes the full companion
character (X 1279–1291). The signed matching-surface theorem gives the
remaining external traces (X 1292–1313).
-/

@[expose] public section

namespace ExoticS4.Characters.MatchedPoint

open Matrix SL2 KnotBar.Satellite

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

private theorem traceSquaresAtPin {G L E : Type*} [Group G] [Field L] [Field E]
    [Algebra (RatFunc L) E] (ρ : G →* SL₂ E) (ρ₀ : G →* SL₂ L) (r : G → RatFunc L)
    (s : L) (hgen : ∀ w, algebraMap (RatFunc L) E (r w) = tr (ρ w) ^ 2)
    (hreg : ∀ w, (r w).denom.eval s ≠ 0)
    (hpin : ∀ w, (r w).eval (RingHom.id L) s = tr (ρ₀ w) ^ 2) (a b : G) :
    FreePairTraceSquaresAtPin (ρ a) (ρ b) (ρ₀ a) (ρ₀ b) s
      (fun j => r (![a, b, a * b, a * b⁻¹] j)) := by
  intro j
  fin_cases j <;>
    simp [freePairTraceSquares, hgen, hreg, hpin, map_mul, map_inv]

private theorem satellite_family_constant {L E : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    [Field E] [IsAlgClosed E] [CharZero E] [Algebra (RatFunc L) E]
    {p : ℕ} (hp : Odd p) (htwist : 5 ≤ 2 * p)
    (ρ : SatelliteKnotGroup p →* SL₂ E) (ρ₀ : SatelliteKnotGroup p →* SL₂ L)
    (rL : LinkGroup → RatFunc L) (rT : TorusKnotGroup p → RatFunc L) (s : L)
    (hL : ∀ w, algebraMap (RatFunc L) E (rL w) = tr (ρ (satelliteLinkHom p w)) ^ 2)
    (hT : ∀ w, algebraMap (RatFunc L) E (rT w) = tr (ρ (satelliteCompanionHom p w)) ^ 2)
    (regL : ∀ w, (rL w).denom.eval s ≠ 0) (regT : ∀ w, (rT w).denom.eval s ≠ 0)
    (pinL : ∀ w, (rL w).eval (RingHom.id L) s = tr (ρ₀ (satelliteLinkHom p w)) ^ 2)
    (pinT : ∀ w, (rT w).eval (RingHom.id L) s = tr (ρ₀ (satelliteCompanionHom p w)) ^ 2)
    (hmer : tr (ρ₀ (satelliteLinkHom p LinkGroup.u)) ≠ 0)
    (hlink : tr (ρ₀ (satelliteLinkHom p
      (LinkGroup.u * LinkGroup.v * LinkGroup.u⁻¹ * LinkGroup.v⁻¹))) ≠ 2)
    (hcomp : tr (ρ₀ (satelliteCompanionHom p
      (companionAxis p * companionB p * (companionAxis p)⁻¹ * (companionB p)⁻¹))) ≠ 2) :
    (∀ w, ∃ c : L, rL w = RatFunc.C c) ∧ (∀ w, ∃ c : L, rT w = RatFunc.C c) := by
  let τ := ρ.comp (satelliteCompanionHom p)
  let τ₀ := ρ₀.comp (satelliteCompanionHom p)
  let f := ρ.comp (satelliteLinkHom p)
  let f₀ := ρ₀.comp (satelliteLinkHom p)
  have h2 : (2 : L) ≠ 0 := by norm_num
  have hactive := (companion_active_of_pin τ
    (traceSquaresAtPin τ τ₀ rT s hT regT pinT (companionAxis p) (companionB p))
    h2 (by simpa only [τ₀, map_mul, map_inv, MonoidHom.comp_apply] using hcomp)).2
  have hmerGen : tr (f LinkGroup.u) ≠ 0 := by
    intro hz
    have hr : rL LinkGroup.u = 0 := (algebraMap (RatFunc L) E).injective (by
      change tr (ρ (satelliteLinkHom p LinkGroup.u)) = 0 at hz
      rw [hL, hz, zero_pow (by decide : 2 ≠ 0), map_zero])
    exact (pow_ne_zero 2 hmer) (by simpa [hr] using (pinL LinkGroup.u).symm)
  have hcommGen := (traceSquaresAtPin f f₀ rL s hL regL pinL LinkGroup.u LinkGroup.v)
    |>.trace_commutator_ne_two h2
      (by simpa only [f₀, map_mul, map_inv, MonoidHom.comp_apply] using hlink)
  have hb : ((τ (companionB p) ^ 2 : SL₂ E) : Matrix (Fin 2) (Fin 2) E) = -1 :=
    congrArg Subtype.val hactive
  have hconst := active_satellite_link_family_constant p htwist ρ hb rL hL hmerGen hcommGen
  refine ⟨hconst, fun w => active_companion_square_trace_constant hp τ hb ?_ w (hT w)⟩
  obtain ⟨c, hc⟩ := hconst LinkGroup.lJ
  refine ⟨c, ?_⟩
  change algebraMap (RatFunc L) E (RatFunc.C c) =
    tr (ρ (satelliteCompanionHom p (KnotBar.Satellite.companionMeridian p))) ^ 2
  rw [← hc, hL]
  exact congrArg (fun v => tr (ρ v) ^ 2) (satelliteGluingMeridian_eq_companion p)

/-- X 1279–1313 gives the rigidity field from the marked presentations and the
open tests at the pin. The degree condition concerns the two chosen knot characters;
the two conic parameters are independent over their algebraically closed field. -/
theorem rigid_of_marked_satellites {B : BarGroups} {k₀ k : Type} [Field k₀] [IsAlgClosed k₀]
    [CharZero k₀] [Field k] [CharZero k] [Algebra k₀ k] (pin : MatchedPinData k B)
    (P : ∀ i, KnotBarPresentation B i) {p : Fin 2 → ℕ}
    (S : ∀ i, (P i).Satellite (p i)) (hodd : ∀ i, Odd (p i))
    (htwist : ∀ i, 5 ≤ 2 * p i)
    (handle_gen : Function.Surjective (FreeGroup.lift ![B.selfA 2, B.selfB 2]))
    (handle_ext : B.ext 2 = B.selfA 2 * B.selfB 2 * (B.selfA 2)⁻¹ * (B.selfB 2)⁻¹)
    {q Q h H' : k₀} (hq : q ≠ 0) (hQ : Q ≠ 0)
    (hdeg : max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36)
    (hdata : let f := algebraMap k₀ k
      pin.c = f (Certificate.tr q) ∧ pin.C = f (Certificate.tr Q) ∧
        pin.h = f h ∧ pin.H' = f H')
    (hgeneric : let f := algebraMap k₀ k
      AlgebraicIndependent k₀ ![pin.x - f (Certificate.x₀ q h) -
        f q * (pin.y - f (Certificate.y₀ q h)), pin.X - f Q * pin.Y])
    (hnz : pin.x ≠ 0 ∧ pin.y ≠ 0 ∧ pin.X ≠ 0 ∧ pin.Y ≠ 0 ∧ pin.c ≠ 0 ∧ pin.C ≠ 0)
    (hlink : ∀ i, tr (pin.ρ i.castSucc (B.incl i.castSucc 1 ((S i).linkEquiv
      (LinkGroup.u * LinkGroup.v * LinkGroup.u⁻¹ * LinkGroup.v⁻¹)))) ≠ 2)
    (hcomp : ∀ i, let a := companionAxis (p i)
      let b := companionB (p i)
      tr (pin.ρ i.castSucc (B.incl i.castSucc 2 ((S i).companionEquiv
        (a * b * a⁻¹ * b⁻¹)))) ≠ 2) :
    pin.Rigid := by
  intro L _ _ _ ρ r t bad s hs hρ hreg hpin hm
  let : CharZero L := Algebra.charZero_of_charZero k L
  let E := AlgebraicClosure (RatFunc L)
  let g := algebraMap k L
  let : Algebra k₀ L := (g.comp (algebraMap k₀ k)).toAlgebra
  let ι : k →ₐ[k₀] L := { g with commutes' := fun _ => rfl }
  have map_knot (a : k₀) : g (algebraMap k₀ k a) = algebraMap k₀ L a := rfl
  have hin : AlgebraicIndependent k₀ ![g pin.x - algebraMap k₀ L (Certificate.x₀ q h) -
      algebraMap k₀ L q * (g pin.y - algebraMap k₀ L (Certificate.y₀ q h)),
      g pin.X - algebraMap k₀ L Q * g pin.Y] := by
    convert hgeneric.map' ι.injective using 1
    funext j
    fin_cases j <;> simp [ι, map_knot, map_mul, map_sub]
  have hdataL : g pin.c = algebraMap k₀ L (Certificate.tr q) ∧
      g pin.C = algebraMap k₀ L (Certificate.tr Q) ∧
      g pin.h = algebraMap k₀ L h ∧ g pin.H' = algebraMap k₀ L H' :=
    ⟨congrArg g hdata.1, congrArg g hdata.2.1, congrArg g hdata.2.2.1,
      congrArg g hdata.2.2.2⟩
  have hreg' i w := hreg i w s hs
  have nz (i : Fin 2) : tr (pin.ρ i.castSucc (B.selfA i.castSucc * B.selfB i.castSucc)) ≠ 0 := by
    fin_cases i
    · change (pin.ρ 0 (B.selfA 0 * B.selfB 0)).val.trace ≠ 0
      rw [pin.tr_c]
      exact hnz.2.2.2.2.1
    · change (pin.ρ 1 (B.selfA 1 * B.selfB 1)).val.trace ≠ 0
      rw [pin.tr_C]
      exact hnz.2.2.2.2.2
  apply external_family_constant_of_fixed_knots pin P handle_gen handle_ext hq hQ hdeg
    hdataL hin hnz ρ r t s hρ hreg' hpin hm
  intro i j w hj
  let π := (Matrix.SpecialLinearGroup.map g).comp (pin.ρ i.castSucc)
  let σ := (ρ i.castSucc).comp (S i).toBar
  let σ₀ := π.comp (S i).toBar
  let rL (v : LinkGroup) := r i.castSucc (.piece 1 ((S i).linkEquiv v))
  let rT (v : TorusKnotGroup (p i)) := r i.castSucc (.piece 2 ((S i).companionEquiv v))
  have hmap (v : B.H i.castSucc) : tr (π v) = g (tr (pin.ρ i.castSucc v)) :=
    (AddMonoidHom.map_trace g (pin.ρ i.castSucc v).val).symm
  have genL (v) : algebraMap (RatFunc L) E (rL v) = tr (σ (satelliteLinkHom (p i) v)) ^ 2 := by
    simpa only [rL, σ, ExternalWord.eval, MonoidHom.comp_apply,
      KnotBarPresentation.Satellite.toBar_link] using hρ i.castSucc (.piece 1 ((S i).linkEquiv v))
  have genT (v) : algebraMap (RatFunc L) E (rT v) =
      tr (σ (satelliteCompanionHom (p i) v)) ^ 2 := by
    simpa only [rT, σ, ExternalWord.eval, MonoidHom.comp_apply,
      KnotBarPresentation.Satellite.toBar_companion] using
      hρ i.castSucc (.piece 2 ((S i).companionEquiv v))
  have pinL (v) : (rL v).eval (RingHom.id L) s = tr (σ₀ (satelliteLinkHom (p i) v)) ^ 2 := by
    simpa only [rL, σ₀, ExternalWord.eval, MonoidHom.comp_apply,
      KnotBarPresentation.Satellite.toBar_link, hmap, map_pow] using
      hpin i.castSucc (.piece 1 ((S i).linkEquiv v))
  have pinT (v) : (rT v).eval (RingHom.id L) s =
      tr (σ₀ (satelliteCompanionHom (p i) v)) ^ 2 := by
    simpa only [rT, σ₀, ExternalWord.eval, MonoidHom.comp_apply,
      KnotBarPresentation.Satellite.toBar_companion, hmap, map_pow] using
      hpin i.castSucc (.piece 2 ((S i).companionEquiv v))
  have mer : tr (σ₀ (satelliteLinkHom (p i) LinkGroup.u)) ≠ 0 := by
    simpa only [σ₀, MonoidHom.comp_apply, KnotBarPresentation.Satellite.toBar_link,
      (S i).meridian, (P i).meridian_word, hmap, map_zero] using g.injective.ne (nz i)
  have linkTest : tr (σ₀ (satelliteLinkHom (p i)
      (LinkGroup.u * LinkGroup.v * LinkGroup.u⁻¹ * LinkGroup.v⁻¹))) ≠ 2 := by
    simpa only [σ₀, MonoidHom.comp_apply, KnotBarPresentation.Satellite.toBar_link,
      hmap, map_ofNat] using g.injective.ne (hlink i)
  have companionTest : tr (σ₀ (satelliteCompanionHom (p i)
      (companionAxis (p i) * companionB (p i) *
        (companionAxis (p i))⁻¹ * (companionB (p i))⁻¹))) ≠ 2 := by
    simpa only [σ₀, MonoidHom.comp_apply, KnotBarPresentation.Satellite.toBar_companion,
      hmap, map_ofNat] using g.injective.ne (hcomp i)
  obtain ⟨constL, constT⟩ := satellite_family_constant (hodd i) (htwist i) σ σ₀ rL rT s
    genL genT (fun v => hreg' i.castSucc (.piece 1 ((S i).linkEquiv v)))
    (fun v => hreg' i.castSucc (.piece 2 ((S i).companionEquiv v)))
    pinL pinT mer linkTest companionTest
  fin_cases j
  · exact (hj rfl).elim
  · obtain ⟨v, rfl⟩ := (S i).linkEquiv.surjective w
    exact constL v
  · obtain ⟨v, rfl⟩ := (S i).companionEquiv.surjective w
    exact constT v

/-- The marked satellite bars supply the rigidity consumed by the one-colour proof of
Theorem 5.A (X 2206–2207): the pin is rigid on the affine line. This is the case of an
empty exceptional set in `rigid_of_marked_satellites`. -/
theorem affineRigid_of_marked_satellites {B : BarGroups} {k₀ k : Type} [Field k₀] [IsAlgClosed k₀]
    [CharZero k₀] [Field k] [CharZero k] [Algebra k₀ k] (pin : MatchedPinData k B)
    (P : ∀ i, KnotBarPresentation B i) {p : Fin 2 → ℕ}
    (S : ∀ i, (P i).Satellite (p i)) (hodd : ∀ i, Odd (p i))
    (htwist : ∀ i, 5 ≤ 2 * p i)
    (handle_gen : Function.Surjective (FreeGroup.lift ![B.selfA 2, B.selfB 2]))
    (handle_ext : B.ext 2 = B.selfA 2 * B.selfB 2 * (B.selfA 2)⁻¹ * (B.selfB 2)⁻¹)
    {q Q h H' : k₀} (hq : q ≠ 0) (hQ : Q ≠ 0)
    (hdeg : max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36)
    (hdata : let f := algebraMap k₀ k
      pin.c = f (Certificate.tr q) ∧ pin.C = f (Certificate.tr Q) ∧
        pin.h = f h ∧ pin.H' = f H')
    (hgeneric : let f := algebraMap k₀ k
      AlgebraicIndependent k₀ ![pin.x - f (Certificate.x₀ q h) -
        f q * (pin.y - f (Certificate.y₀ q h)), pin.X - f Q * pin.Y])
    (hnz : pin.x ≠ 0 ∧ pin.y ≠ 0 ∧ pin.X ≠ 0 ∧ pin.Y ≠ 0 ∧ pin.c ≠ 0 ∧ pin.C ≠ 0)
    (hlink : ∀ i, tr (pin.ρ i.castSucc (B.incl i.castSucc 1 ((S i).linkEquiv
      (LinkGroup.u * LinkGroup.v * LinkGroup.u⁻¹ * LinkGroup.v⁻¹)))) ≠ 2)
    (hcomp : ∀ i, let a := companionAxis (p i)
      let b := companionB (p i)
      tr (pin.ρ i.castSucc (B.incl i.castSucc 2 ((S i).companionEquiv
        (a * b * a⁻¹ * b⁻¹)))) ≠ 2) :
    pin.AffineRigid :=
  (rigid_of_marked_satellites pin P S hodd htwist handle_gen handle_ext hq hQ hdeg hdata
    hgeneric hnz hlink hcomp).affineRigid

end ExoticS4.Characters.MatchedPoint
