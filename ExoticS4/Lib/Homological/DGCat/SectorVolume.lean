module

public import ExoticS4.Lib.Homological.DGCat.SheetProjector

/-!
# The volume class determined by a binary sector decomposition

The two sector projections determine the class with eigenvalues `+1` and `-1`.
It has a closed representative of bidegree `(0,0)`. Identifying this class with
the geometric seam volume is a separate requirement (X 6370–6379, 8081–8087).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.SectorSplitting

open GComplex

variable {k : Type} [Field k] {R : DGCat k} {M : R.RightModule} {L : R.LeftModule}
  (S : SectorSplitting R M L)

/-- The two sign identities lift to a homogeneous closed endomorphism
(X 6370–6379, 8081–8086). This uses the given sector decomposition. -/
theorem exists_volume_cycle (a : R.Obj) :
    ∃ (x : (R.Hom a a).V) (hx : (R.Hom a a).d x = 0),
      x ∈ (R.Hom a a).deg 0 0 ∧
      ∀ χ, let D := S.alg χ
        let b := (S.proj χ).obj a
        ((S.proj χ).map a a).mapH ((R.Hom a a).cls x hx) =
          (if χ then (1 : k) else -1) • (D.Hom b b).cls (D.id b) (D.id_closed b) := by
  obtain ⟨ξ, hξ⟩ := (S.alg_split a a).2
    (((S.alg true).Hom _ _).cls ((S.alg true).id _) ((S.alg true).id_closed _),
     -((S.alg false).Hom _ _).cls ((S.alg false).id _) ((S.alg false).id_closed _))
  obtain ⟨x, hx, hdeg, heq⟩ := (R.Hom a a).exists_cls_of_mem_Hdeg
    ((R.Hom a a).HProj_mem (0, 0) ξ)
  refine ⟨x, hx, hdeg, fun χ => ?_⟩
  rw [heq, Hom.mapH_HProj]
  have hpair := Prod.mk.inj hξ
  cases χ <;> simp [hpair.1, hpair.2, HProj_cls, GComplex.proj_of_mem, DGCat.id_deg]

/-- A chosen homogeneous representative of the class `(+id,-id)`.
Its equality with the geometric volume is not asserted (X 6370–6379). -/
def volume (a : R.Obj) : (R.Hom a a).V := (S.exists_volume_cycle a).choose

theorem volume_closed (a : R.Obj) : (R.Hom a a).d (S.volume a) = 0 :=
  (S.exists_volume_cycle a).choose_spec.choose

theorem volume_degree (a : R.Obj) : S.volume a ∈ (R.Hom a a).deg 0 0 :=
  (S.exists_volume_cycle a).choose_spec.choose_spec.1

/-- The volume representative has the prescribed images on cohomology. -/
theorem volume_class_proj : S.ReadsVolume
    (fun a => (R.Hom a a).cls (S.volume a) (S.volume_closed a)) :=
  fun χ a => (S.exists_volume_cycle a).choose_spec.choose_spec.2 χ

/-- The cycle-level sector equations used by `PolygonSectorData` follow from
the cohomology splitting, with no separately chosen primitives (X 8081–8086). -/
theorem volume_proj (χ : Bool) (a : R.Obj) :
    let D := S.alg χ
    let b := (S.proj χ).obj a
    ∃ w, (D.Hom b b).d w = ((S.proj χ).map a a).f (S.volume a) -
      (if χ then (1 : k) else -1) • D.id b := by
  exact (Submodule.Quotient.eq _).mp (S.volume_class_proj χ a)

/-- The two sign identities determine the volume class uniquely. Thus comparing
the geometric volume with this representative loses no cohomological information
(X 6370–6379, 8081–8086). -/
theorem volume_class_unique (u : ∀ a, (R.Hom a a).H) (hu : S.ReadsVolume u)
    (a : R.Obj) : u a = (R.Hom a a).cls (S.volume a) (S.volume_closed a) :=
  (S.alg_split a a).1 (Prod.ext
    ((hu true a).trans (S.volume_class_proj true a).symm)
    ((hu false a).trans (S.volume_class_proj false a).symm))

end ExoticS4.DGCat.SectorSplitting
