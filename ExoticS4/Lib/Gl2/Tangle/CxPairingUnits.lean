module

public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.CxTensor
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic

/-!
# Unit cylinders on finite complexes

A natural unit comparison for a biadditive pairing acts on the actual signed
tensor differential, including its homological sign (F 1195–1200, 1281–1283).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace ExoticS4.Gl2.Tangle.Pairing

open CategoryTheory

variable {A : Type u} {B : Type v} [Category.{w} A] [Category.{z} B]
  [Preadditive A] [Preadditive B]

/-- A right unit comparison extends to finite complexes with their existing
tensor differential. The differential is not transported by conjugation. -/
def rightUnitComplexIso (T : Pairing A B A) (U : B)
    (u : ∀ X, X ≅ T.obj X U)
    (hu : ∀ {X Y} (f : X ⟶ Y), f ≫ (u Y).hom = (u X).hom ≫ T.map f (𝟙 U))
    (K : Cx A) : K ≅ T.tensor K (Cx.single U 0) :=
  Cx.coordinateIso K (T.tensor K (Cx.single U 0)) (Equiv.prodPUnit K.X.ι).symm
    (fun i => u (K.X.X i))
    (fun i => add_zero (K.deg i)) (fun i j => by
      change K.d i j ≫ (u (K.X.X j)).hom =
        (u (K.X.X i)).hom ≫ (T.tensor K (Cx.single U 0)).d (i, ()) (j, ())
      change K.d i j ≫ (u (K.X.X j)).hom = (u (K.X.X i)).hom ≫
        (T.map (K.d i j) (show U ⟶ U from (𝟙 (Cx.single U 0).X) () ()) +
          T.map (K.sgn i j) (0 : U ⟶ U))
      simpa only [Mat_.id_apply_self, Cx.single, map_zero_right, add_zero] using hu (K.d i j))

/-- A left unit comparison extends to finite complexes. The sign on its
singleton factor is +1 because that factor has homological degree zero. -/
def leftUnitComplexIso (T : Pairing A B B) (U : A)
    (u : ∀ X, X ≅ T.obj U X)
    (hu : ∀ {X Y} (f : X ⟶ Y), f ≫ (u Y).hom = (u X).hom ≫ T.map (𝟙 U) f)
    (K : Cx B) : K ≅ T.tensor (Cx.single U 0) K :=
  Cx.coordinateIso K (T.tensor (Cx.single U 0) K) (Equiv.punitProd K.X.ι).symm
    (fun i => u (K.X.X i)) (fun i => zero_add (K.deg i)) (fun i j => by
      change K.d i j ≫ (u (K.X.X j)).hom =
        (u (K.X.X i)).hom ≫ (T.tensor (Cx.single U 0) K).d ((), i) ((), j)
      change K.d i j ≫ (u (K.X.X j)).hom = (u (K.X.X i)).hom ≫
        (T.map (0 : U ⟶ U) ((𝟙 K.X) i j) +
          T.map (show U ⟶ U from (Cx.single U 0).sgn () ()) (K.d i j))
      simpa only [map_zero_left, zero_add, Cx.sgn, Cx.single, Int.negOnePow_zero,
        one_smul, Mat_.id_apply_self] using hu (K.d i j))

end ExoticS4.Gl2.Tangle.Pairing
