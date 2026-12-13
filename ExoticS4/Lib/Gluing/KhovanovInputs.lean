/- The named inputs to the local derived gluing theory (F Theorem 1.1, l.237–287, 1181–1302). -/
module

public import ExoticS4.Lib.Gluing.SignedBandUnits

public import ExoticS4.Lib.Gluing.RotatedDiskAssembly

/-!
# Inputs to the local derived gluing theory

`KhovanovGluingInputs k` lists the inputs from which `DerivedGluingTheory k` (node C3) is
assembled without further hypotheses:

1. `movies`: a signed movie extension of a disk theory with a split input ball and its exterior
   for every geometric ball (F l.1272–1302; nodes GM.1–GM.4, K.4, K.7);
2. `round`, `bend`, `bend_grade`: the bending of matching Homs into the link homology of the
   rounded boundary, with the equatorial unknot for the one-arc matching (Lemma F:2.2,
   F l.1201–1212, 1539–1545);
3. `readings`, `laws`, `states_grade`, `represents`: the Khovanov ball readings with their
   isotopy, radial, graft, shell and vacuum laws (MWW Theorem 5.2, F l.1287–1302).

Three groups of fields of `DiskTurnBallReadings` are consequences and are proved here:

* `Gl2DiskTheory.oneArcParts`: the one-arc Hom is the sum of its unit and dot degrees, from
  the rank formula of Lemma F:2.2 alone;
* `ClosedDiskMovies.op_cylinder`: a one-input ball evaluates to its spherical cobordism map,
  from the shell law;
* `ClosedDiskMovies.op_reindex`: a change of enumeration acts by the Koszul sign, from the
  signed isotopy law.

**The disk turn.** F l.1539–1542 reduces the disk turn of Lemma F:1.2 to "a comparison of the
identity functor on a disk with itself, after straightening the bend", which is the identity
on each actual tangle by the marking. `DerivedGluingTheory` constrains the turn of
`CoherentDiskAlgebra` by quasi-full-faithfulness and by `turn_eq` only. Both hold for the
identity functor with `turnedBend = bend`, and `KhovanovGluingInputs.toTheory` uses that
straightened form. The straightening itself (the rotation by one pair of endpoints of
F l.1455–1546 and its comparison with the identity) is therefore not an input to the existence
of the local package; a consumer that needs the unstraightened rotation must ask for it.
-/

@[expose] public noncomputable section

namespace ExoticS4

open scoped TensorProduct
open Movie

variable {k : Type} [Field k]

namespace Gl2DiskTheory

variable (T : Gl2DiskTheory k)

/-- The one-arc Hom has no cohomology outside the unit degree `0` and the dot degree `2`
(Lemma F:2.2, F l.1201–1212). -/
theorem oneArc_Hdeg_eq_bot {h q : ℤ} (hq : h ≠ 0 ∨ (q ≠ 0 ∧ q ≠ 2)) :
    ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).Hdeg h q = ⊥ := by
  by_cases hh : h = 0
  · subst hh
    have hq' : q ≠ 0 ∧ q ≠ 2 := hq.resolve_left (fun h => h rfl)
    have := T.hom_finite 1 Matching.oneArc Matching.oneArc q
    rw [← Submodule.finrank_eq_zero, T.hom_rank, Matching.circleCount_self, arcRank]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_filter.mp hj
    have : j < 2 := Finset.mem_range.mp hj'.1
    have := hj'.2
    omega
  · exact T.hom_h 1 _ _ h q hh

/-- **Unit and dot parts of the one-arc Hom** (Lemma F:2.2, F l.1201–1212): its cohomology is
the direct sum of the quantum degrees `0` and `2` in homological degree `0`. -/
def oneArcParts :
    let C := (T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)
    (C.Hdeg 0 0 × C.Hdeg 0 2) ≃ₗ[k] C.H := by
  intro C
  refine LinearEquiv.ofBijective ((C.Hdeg 0 0).subtype.coprod (C.Hdeg 0 2).subtype) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ hxy
    have hxy' : x.val + y.val = 0 := hxy
    have key : ∀ {p r : ℤ × ℤ} (u : C.Hdeg p.1 p.2) (w : C.Hdeg r.1 r.2), p ≠ r →
        u.val + w.val = 0 → u.val = 0 := by
      intro p r u w hne huw
      obtain ⟨s, hs⟩ := C.exists_sum_HProj u.val
      have hu : ∀ p' ∈ s, C.HProj p' u.val = 0 := by
        intro p' _
        by_cases hp : p' = p
        · subst hp
          have h1 : C.HProj p' (u.val + w.val) = 0 := by rw [huw, map_zero]
          rwa [map_add, C.HProj_of_mem_ne (Ne.symm hne) w.property, add_zero] at h1
        · exact C.HProj_of_mem_ne (Ne.symm hp) u.property
      rw [hs]
      exact Finset.sum_eq_zero hu
    have hx : x.val = 0 := key (p := (0, 0)) (r := (0, 2)) x y (by decide) hxy'
    have hy : y.val = 0 := key (p := (0, 2)) (r := (0, 0)) y x (by decide)
      ((add_comm _ _).trans hxy')
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  · intro ξ
    obtain ⟨s, hs⟩ := C.exists_sum_HProj ξ
    have hmem : ξ ∈ LinearMap.range ((C.Hdeg 0 0).subtype.coprod (C.Hdeg 0 2).subtype) := by
      rw [hs]
      refine Submodule.sum_mem _ fun p _ => ?_
      have hp := C.HProj_mem p ξ
      by_cases h0 : p = (0, 0)
      · subst h0
        exact ⟨(⟨_, hp⟩, 0), by simp⟩
      by_cases h2 : p = (0, 2)
      · subst h2
        exact ⟨(0, ⟨_, hp⟩), by simp⟩
      · have hbot : C.Hdeg p.1 p.2 = ⊥ := T.oneArc_Hdeg_eq_bot (by
          by_cases hh : p.1 = 0
          · refine Or.inr ⟨fun hq => h0 (Prod.ext hh hq), fun hq => h2 (Prod.ext hh hq)⟩
          · exact Or.inl hh)
        rw [hbot] at hp
        rw [(Submodule.mem_bot k).1 hp]
        exact zero_mem _
    exact hmem

theorem oneArcParts_apply
    (x : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).Hdeg 0 0 ×
      ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).Hdeg 0 2) :
    T.oneArcParts x = x.1.val + x.2.val :=
  rfl

end Gl2DiskTheory

/-- The identity dg functor is a quasi-equivalence on morphisms. -/
theorem DGCat.DGFunctor.id_isQuasiFullyFaithful (C : DGCat k) :
    (DGCat.DGFunctor.id C).IsQuasiFullyFaithful := by
  intro a b
  exact ⟨fun x y h => (GComplex.Hom.mapH_id (C.Hom a b) x).symm.trans
      (h.trans (GComplex.Hom.mapH_id (C.Hom a b) y)),
    fun y => ⟨y, GComplex.Hom.mapH_id (C.Hom a b) y⟩⟩

/-- The stationary disk turn: the identity functor on every disk category. -/
def CoherentDiskAlgebra.stationary (T : Gl2DiskTheory k) : CoherentDiskAlgebra k T where
  turn m := DGCat.DGFunctor.id (T.disk m)
  turn_ff m := DGCat.DGFunctor.id_isQuasiFullyFaithful (T.disk m)

namespace Lasagna.SignedInputs

/-- The position sign of a relabelled enumeration, read on the original balls. -/
theorem signOfPositions_comp_perm {n : ℕ} (h : Fin n → ℤ) (e : Equiv.Perm (Fin n)) :
    signOfPositions (h ∘ e) Fin.val (Fin.val ∘ e) = sign h (Equiv.refl _) e := by
  change ∏ p, pairSignOfPositions (h ∘ e) Fin.val (Fin.val ∘ e) p =
    ∏ p, pairSignOfPositions h (Fin.val ∘ (Equiv.refl _).symm) (Fin.val ∘ e.symm) p
  refine Fintype.prod_bijective (Sym2.map e)
    (Finite.injective_iff_bijective.mp (Sym2.map.injective e.injective)) _ _ fun p => ?_
  induction p using Sym2.ind with
  | _ x y =>
    simp only [pairSignOfPositions, Sym2.map_mk, Sym2.lift_mk, Function.comp_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply]
    split_ifs <;> grind

end Lasagna.SignedInputs

namespace ClosedDiskMovies

variable {T : Gl2DiskTheory k} (D : ClosedDiskMovies T)
  (grade : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (degree : Fin B.n → ℤ) (x : ∀ i, D.signed.linkHomology (B.link i)),
    (∀ i, x i ∈ D.signed.linkGrade (B.link i) (degree i)) →
    D.states B.link (PiTensorProduct.tprod k x) ∈
      D.signed.linkGrade (D.inputs B.link) (∑ i, degree i))
  (R : KhovanovBallReadings D.signed)
  (represents : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ),
    R.represents B (D.splitReading B (grade B)))

include represents in
/-- A certified split reading computes the operation of the closed disk movies
(F l.1294–1302). -/
theorem op_eq_operation {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) :
    D.op B = R.operation B :=
  (R.operation_eq_of_represents (represents B)).symm

include represents in
/-- The operation on the labels of a ball is its Khovanov evaluation (F l.1294–1302). -/
theorem op_labels {ℓ : FramedLink} (B : BallFilling D.signed.linkHomology ℓ) :
    D.op B.geometry (⨂ₜ[k] i, B.label i) = R.eval B :=
  LinearMap.congr_fun (D.op_eq_operation grade R represents B.geometry) _

include represents in
/-- **A one-input ball evaluates to its spherical cobordism map** (F l.1294–1302): the field
`DiskTurnBallReadings.cylinder_eq` follows from the shell law of the Khovanov readings. -/
theorem op_cylinder (laws : KhovanovLasagnaLaws R) {ℓ ℓ' : FramedLink}
    (c : SphericalCobordism ℓ ℓ') (x : ∀ i, D.signed.linkHomology (c.filling.link i)) :
    D.op c.filling (⨂ₜ[k] i, x i) =
      D.signed.cobordismMap c (c.input ▸ x ⟨0, by have := c.one; omega⟩) := by
  rw [← laws.shell c, D.op_eq_operation grade R represents]
  obtain ⟨⟨n, chart, link, label, surface, hb, hd, hf, hc, he⟩, one, input, ic, iu⟩ := c
  dsimp only at one input x ⊢
  subst one
  have hlink : link = fun _ => ℓ := funext fun i => by
    rw [← input]
    exact congrArg link (Subsingleton.elim _ _)
  subst hlink
  have hx : x = fun _ => x ⟨0, by omega⟩ := funext fun i => by
    rw [Subsingleton.elim i ⟨0, by omega⟩]
  rw [hx]
  rfl

include represents in
/-- **A change of enumeration acts by the Koszul sign** (F l.203–207, 1283–1302): the field
`DiskTurnBallReadings.reindex_op` follows from the signed isotopy law of the Khovanov
readings. -/
theorem op_reindex (laws : KhovanovLasagnaLaws R) {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) (e : Equiv.Perm (Fin B.n))
    (h q : Fin B.n → ℤ) (v : ∀ i, D.signed.linkHomology (B.link i))
    (hv : ∀ i, v i ∈ (D.signed.linkComplex (B.link i)).Hdeg (h i) (q i)) :
    D.op (B.reindex e) (⨂ₜ[k] j, v (e j)) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : k) • D.op B (⨂ₜ[k] i, v i) := by
  let F : BallFilling D.signed.linkHomology ℓ := { B with label := v }
  have hd : ∀ j, (F.reindex e).label j ∈
      D.signed.linkGrade ((F.reindex e).link j) ((h ∘ e) j) := fun j =>
    le_iSup ((D.signed.linkComplex (B.link (e j))).Hdeg (h (e j))) (q (e j)) (hv (e j))
  have key := laws.isotopic (F.reindex e) F (.homogeneous (F.reindex_isotopicAlong e) (h ∘ e) hd)
  have hs := congrArg (fun ε : ℤˣ => ((ε : ℤ) : k) • R.eval F)
    (Lasagna.SignedInputs.signOfPositions_comp_perm h e)
  exact ((D.op_labels grade R represents (F.reindex e)).trans (key.trans hs)).trans
    (congrArg _ (D.op_labels grade R represents F).symm)

end ClosedDiskMovies

/-- **The inputs to the local derived gluing theory** (F Theorem 1.1, l.237–287): a signed
movie extension with split balls, the bends of matching Homs, and the Khovanov ball readings
with their laws. No disk turn, one-arc splitting, cylinder or reordering law is an input. -/
structure KhovanovGluingInputs (k : Type) [Field k] where
  /-- The local undeformed gl₂ theory (F l.1181–1247). -/
  gl2 : Gl2DiskTheory k
  /-- The signed movie extension with split input balls and exteriors (F l.1272–1302). -/
  movies : ClosedDiskMovies gl2
  /-- Rounded boundary of a pair of matching generators (F l.1203–1206). -/
  round : ∀ {m}, Matching m → Matching m → FramedLink
  /-- The standard one-arc closure is the equatorial blue unknot in the chosen chart. -/
  unknot_cone : (round Matching.oneArc Matching.oneArc).cone =
    {x | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0}
  /-- The ordered normal coordinates mark its product framing. -/
  unknot_frame : ∀ᶠ x in nhdsSet (round Matching.oneArc Matching.oneArc).cone,
    (round Matching.oneArc Matching.oneArc).f x = ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2)
  /-- The two bends identify the disk Hom with the state space of its rounded link
  (Lemma F:2.2, F l.1201–1212). -/
  bend : ∀ {m} (a b : Matching m),
    ((gl2.disk m).Hom (gl2.web a) (gl2.web b)).H ≃ₗ[k] movies.signed.linkHomology (round a b)
  /-- Quantum shift for rounding the framed Hom. -/
  roundShift : ∀ {m}, Matching m → Matching m → ℤ
  bend_grade : ∀ {m} (a b : Matching m) h q,
    (((gl2.disk m).Hom (gl2.web a) (gl2.web b)).Hdeg h q).map (bend a b).toLinearMap =
      (movies.signed.linkComplex (round a b)).Hdeg h (q + roundShift a b)
  /-- The split Künneth map adds homological degrees (F l.203–207). -/
  states_grade : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (degree : Fin B.n → ℤ) (x : ∀ i, movies.signed.linkHomology (B.link i)),
    (∀ i, x i ∈ movies.signed.linkGrade (B.link i) (degree i)) →
    movies.states B.link (PiTensorProduct.tprod k x) ∈
      movies.signed.linkGrade (movies.inputs B.link) (∑ i, degree i)
  /-- The realized split readings and their tree comparisons (MWW l.1070–1095). -/
  readings : KhovanovBallReadings movies.signed
  /-- Isotopy, radial, graft, shell and vacuum laws (MWW Theorem 5.2, F l.1287–1302). -/
  laws : KhovanovLasagnaLaws readings
  /-- The chosen split ball and exterior of every ball is a realized reading. -/
  represents : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ),
    readings.represents B (movies.splitReading B (states_grade B))

namespace KhovanovGluingInputs

variable (I : KhovanovGluingInputs k)

/-- The disk and ball readings at the stationary turn. The one-arc splitting, the cylinder
law and the Koszul reordering are the theorems above. -/
def readingsAtStationaryTurn :
    DiskTurnBallReadings (CoherentDiskAlgebra.stationary I.gl2).turn where
  toClosedDiskMovies := I.movies
  round := I.round
  unknot_cone := I.unknot_cone
  unknot_frame := I.unknot_frame
  bend := I.bend
  roundShift := I.roundShift
  bend_grade := I.bend_grade
  turnedBend := I.bend
  turn_eq a b x := congrArg (I.bend a b) (GComplex.Hom.mapH_id _ x)
  oneArcParts := I.gl2.oneArcParts
  oneArcParts_apply := I.gl2.oneArcParts_apply
  cylinder_eq c x := I.movies.op_cylinder I.states_grade I.readings I.represents I.laws c x
  reindex_op B e h q v hv :=
    I.movies.op_reindex I.states_grade I.readings I.represents I.laws B e h q v hv

/-- **Assemble node C3 from its named inputs** (F Theorem 1.1, l.237–287, 1294–1302). -/
def toTheory : DerivedGluingTheory k where
  gl2 := I.gl2
  disks := CoherentDiskAlgebra.stationary I.gl2
  lasagna := khovanovLasagnaTheory I.readings I.laws
  marking := (show DiskBallEvaluator (CoherentDiskAlgebra.stationary I.gl2) from
    ⟨I.readingsAtStationaryTurn⟩).markingOfKhovanov I.readings I.laws I.states_grade I.represents

@[simp] theorem toTheory_gl2 : I.toTheory.gl2 = I.gl2 := rfl

@[simp] theorem toTheory_lasagna :
    I.toTheory.lasagna = khovanovLasagnaTheory I.readings I.laws := rfl

end KhovanovGluingInputs

/-- **Reduction of node C3** (F Theorem 1.1, l.237–287): the local derived gluing theory exists
as soon as the inputs of `KhovanovGluingInputs` do. -/
theorem nonempty_derivedGluingTheory_of_inputs (h : Nonempty (KhovanovGluingInputs k)) :
    Nonempty (DerivedGluingTheory k) :=
  h.map KhovanovGluingInputs.toTheory

end ExoticS4
