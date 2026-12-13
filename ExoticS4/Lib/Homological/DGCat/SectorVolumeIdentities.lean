module

public import ExoticS4.Lib.Homological.DGCat.CohomologyBar
public import ExoticS4.Lib.Homological.DGCat.SectorVolume

/-!
# Centrality and involutivity of the sector volume class

These are consequences of a supplied dg sector decomposition. They do not
construct that decomposition for the geometric volume (X 6370–6379, 8050–8066).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.SectorSplitting

open GComplex

variable {k : Type} [Field k] {R : DGCat k} {M : R.RightModule} {L : R.LeftModule}
  (S : SectorSplitting R M L)

/-- The class determined by the two sector signs (X 6370–6379, 8081–8086). -/
def volumeClass (a : R.Obj) : (R.Hom a a).H :=
  (R.Hom a a).cls (S.volume a) (S.volume_closed a)

private theorem id_compH (C : DGCat k) (a b : C.Obj) (x : (C.Hom a b).H) :
    (C.comp a b b).mapH₂ (C.cohomologyCategory.id b) x = x :=
  ((C.comp a b b).cohomologyTensor_tmul _ _).symm.trans
    (C.cohomologyCategory.id_comp a b x)

private theorem comp_idH (C : DGCat k) (a b : C.Obj) (x : (C.Hom a b).H) :
    (C.comp a a b).mapH₂ x (C.cohomologyCategory.id a) = x :=
  ((C.comp a a b).cohomologyTensor_tmul _ _).symm.trans
    (C.cohomologyCategory.comp_id a b x)

/-- The volume class is central on cohomology, as follows by projecting to
the two dg factors (X 8050–8066, 8081–8086). -/
theorem volumeClass_central (a b : R.Obj) (x : (R.Hom a b).H) :
    (R.comp a b b).mapH₂ (S.volumeClass b) x =
      (R.comp a a b).mapH₂ x (S.volumeClass a) := by
  apply (S.alg_split a b).1
  suffices h : ∀ χ, ((S.proj χ).map a b).mapH
      ((R.comp a b b).mapH₂ (S.volumeClass b) x) =
      ((S.proj χ).map a b).mapH ((R.comp a a b).mapH₂ x (S.volumeClass a))
    from Prod.ext (h true) (h false)
  intro χ
  simp only [volumeClass]
  rw [Hom.mapH₂_natural _ _ ((S.proj χ).map b b) ((S.proj χ).map a b)
      ((S.proj χ).map a b) (fun g f => (S.proj χ).map_comp a b b f g),
    Hom.mapH₂_natural _ _ ((S.proj χ).map a b) ((S.proj χ).map a a)
      ((S.proj χ).map a b) (fun g f => (S.proj χ).map_comp a a b f g),
    S.volume_class_proj χ b, S.volume_class_proj χ a]
  simp only [map_smul, LinearMap.smul_apply]
  rw [id_compH, comp_idH]

/-- The chosen class is an involution on cohomology (X 6374–6379).
This follows from its images in the supplied dg factors. -/
theorem volumeClass_square (a : R.Obj) :
    (R.comp a a a).mapH₂ (S.volumeClass a) (S.volumeClass a) =
      R.cohomologyCategory.id a := by
  apply (S.alg_split a a).1
  suffices h : ∀ χ, ((S.proj χ).map a a).mapH
      ((R.comp a a a).mapH₂ (S.volumeClass a) (S.volumeClass a)) =
      ((S.proj χ).map a a).mapH (R.cohomologyCategory.id a)
    from Prod.ext (h true) (h false)
  intro χ
  simp only [volumeClass]
  rw [Hom.mapH₂_natural _ _ ((S.proj χ).map a a) ((S.proj χ).map a a)
    ((S.proj χ).map a a) (fun g f => (S.proj χ).map_comp a a a f g),
    S.volume_class_proj χ a, Hom.mapH_cls]
  simp only [(S.proj χ).map_id, map_smul, LinearMap.smul_apply, smul_smul]
  rw [id_compH]
  cases χ <;> simp

/-- The square of the chosen closed volume representative differs from the
identity by a boundary (X 6374–6379). No strict equality of cycles is assumed. -/
theorem volume_square_boundary (a : R.Obj) :
    ∃ w, (R.Hom a a).d w = R.compL a a a (S.volume a) (S.volume a) - R.id a := by
  exact (Submodule.Quotient.eq _).mp
    (((R.comp a a a).mapH₂_cls (S.volume_closed a) (S.volume_closed a)).symm.trans
      (S.volumeClass_square a))

end ExoticS4.DGCat.SectorSplitting
