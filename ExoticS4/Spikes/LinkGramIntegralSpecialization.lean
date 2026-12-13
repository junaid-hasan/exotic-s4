import ExoticS4.Spikes.LinkGramIntegralCoordinates

/-!
# Specialization of the integral trace lattice

Given a matrix basis with coefficient-ring pair, triple and single traces and
a unit Gram determinant, its integral span is a unital subalgebra. Given an
injective ambient scalar map and a residue matrix basis with the reduced pair,
triple and single traces, coordinate reduction is a unital ring homomorphism.
This supplies conditional linear algebra for Theorem 5.A and Lemma 6.6
(R09, X lines 2086–2105 and 3495–3501). Construction of such compatible
residue representations and their geometric identifications remains separate.
-/

open Matrix
open Module (Basis)

namespace ExoticS4.GramMatrix

variable {R K k : Type*} [CommRing R] [Field K] [Field k] [Algebra R K] {n m : ℕ}


/-- Pair, triple and unit traces in a coefficient ring for an ambient matrix basis,
with unit Gram determinant (R09, X lines 2086–2105). -/
structure IntegralTraceData (b : Basis (Fin m) K (Matrix (Fin n) (Fin n) K)) where
  /-- The pair-trace Gram matrix over the coefficient ring. -/
  gram : Matrix (Fin m) (Fin m) R
  gram_isUnit : IsUnit gram.det
  gram_map : gram.map (algebraMap R K) = gramMatrix b
  /-- The coefficient-ring traces of products of three basis matrices. -/
  triple : Fin m → Fin m → Fin m → R
  triple_map : ∀ i j h, algebraMap R K (triple i j h) = (b i * b j * b h).trace
  /-- The coefficient-ring traces of the basis matrices. -/
  single : Fin m → R
  single_map : ∀ i, algebraMap R K (single i) = (b i).trace

namespace IntegralTraceData

variable {b : Basis (Fin m) K (Matrix (Fin n) (Fin n) K)}
variable (D : IntegralTraceData (R := R) b)

private noncomputable def expansion (b : Basis (Fin m) K (Matrix (Fin n) (Fin n) K))
    (c : Fin m → R) : Matrix (Fin n) (Fin n) K :=
  ∑ i, algebraMap R K (c i) • b i

private theorem expansion_add (b : Basis (Fin m) K (Matrix (Fin n) (Fin n) K))
    (u v : Fin m → R) :
    expansion b (u + v) = expansion b u + expansion b v := by
  simp [expansion, add_smul, Finset.sum_add_distrib]

private theorem expansion_injective (b : Basis (Fin m) K (Matrix (Fin n) (Fin n) K))
    (hinj : Function.Injective (algebraMap R K)) :
    Function.Injective (expansion (R := R) b) := by
  intro u v huv
  funext i
  apply hinj
  simpa only [expansion, map_sum, Finsupp.finsetSum_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    using congrArg (fun X ↦ b.repr X i) huv

private theorem expansion_one :
    expansion b (traceCoordinates D.gram D.single) = 1 :=
  (traceCoordinates_mul_one (algebraMap R K) b D.gram D.gram_isUnit D.gram_map
    D.triple D.single D.triple_map D.single_map).2

private theorem expansion_mul (u v : Fin m → R) :
    expansion b u * expansion b v =
      expansion b (fun h ↦ ∑ i, ∑ j, u i * v j * traceCoordinates D.gram (D.triple i j) h) :=
  sum_smul_mul_sum_smul (algebraMap R K) b _
    (traceCoordinates_mul_one (algebraMap R K) b D.gram D.gram_isUnit D.gram_map
      D.triple D.single D.triple_map D.single_map).1 u v

/-- Given coefficient-ring pair, triple and single traces for a matrix basis
with unit Gram determinant, its integral coordinate span is a unital subalgebra (R09, X lines
2086–2105). -/
noncomputable def lattice (D : IntegralTraceData (R := R) b) :
    Subalgebra R (Matrix (Fin n) (Fin n) K) where
  carrier := Set.range (expansion (R := R) b)
  zero_mem' := ⟨0, by simp [expansion]⟩
  add_mem' := by
    rintro X Y ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, expansion_add b u v⟩
  mul_mem' := by
    rintro X Y ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨_, (D.expansion_mul u v).symm⟩
  algebraMap_mem' r := by
    refine ⟨r • traceCoordinates D.gram D.single, ?_⟩
    have hc : expansion b (r • traceCoordinates D.gram D.single) =
        algebraMap R K r • expansion b (traceCoordinates D.gram D.single) := by
      simp only [expansion, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum, mul_smul]
    rw [hc, D.expansion_one]
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

variable {D}

/-- A coefficient vector represents an element of the integral lattice
(R09, X lines 2086–2105). -/
noncomputable def ofCoordinates (D : IntegralTraceData (R := R) b) (c : Fin m → R) : D.lattice :=
  ⟨expansion b c, ⟨c, rfl⟩⟩

/-- The ambient matrix of a lattice element given by its coordinates
(R09, X lines 2086–2105). -/
theorem coe_ofCoordinates (c : Fin m → R) :
    (D.ofCoordinates c : Matrix (Fin n) (Fin n) K) = ∑ i, algebraMap R K (c i) • b i := rfl

/-- A lattice element's integral coordinate vector
(R09, X lines 2086–2105). -/
noncomputable def coordinates (D : IntegralTraceData (R := R) b) (X : D.lattice) : Fin m → R :=
  X.property.choose

/-- Expanding the integral coefficient vector recovers the lattice element
(R09, X lines 2086–2105). -/
theorem ofCoordinates_coordinates (X : D.lattice) : D.ofCoordinates (D.coordinates X) = X :=
  Subtype.ext X.property.choose_spec

/-- Given an injective ambient scalar map, the integral coordinate vector is unique
(R09, X lines 2086–2105). -/
theorem coordinates_ofCoordinates (hinj : Function.Injective (algebraMap R K)) (c : Fin m → R) :
    D.coordinates (D.ofCoordinates c) = c :=
  expansion_injective b hinj (D.ofCoordinates c).property.choose_spec

/-- Given an injective ambient scalar map and coefficient-ring lifts of a lattice
element's trace pairings, the inverse Gram formula computes its coordinate vector (R09, X lines
2086–2105). -/
theorem coordinates_eq_traceCoordinates (hinj : Function.Injective (algebraMap R K))
    (X : D.lattice) (y : Fin m → R) (hy : ∀ i, algebraMap R K (y i) = (X.val * b i).trace) :
    (D.coordinates X) = traceCoordinates D.gram y :=
  (sum_smul_eq_iff_eq_traceCoordinates (algebraMap R K) hinj b
    D.gram D.gram_isUnit D.gram_map X.val y hy _).mp X.property.choose_spec

/-- Compatibility of a residue basis with the reduced pair, triple and
unit traces (R09, X lines 2086–2105 and 3495–3501). -/
structure IsResidueBasis (D : IntegralTraceData (R := R) b) (f : R →+* k)
    (c : Basis (Fin m) k (Matrix (Fin n) (Fin n) k)) : Prop where
  gram_map : D.gram.map f = gramMatrix c
  triple_map : ∀ i j h, f (D.triple i j h) = (c i * c j * c h).trace
  single_map : ∀ i, f (D.single i) = (c i).trace

variable {f : R →+* k} {c : Basis (Fin m) k (Matrix (Fin n) (Fin n) k)}
  (H : D.IsResidueBasis f c)

private theorem ofCoordinates_zero : D.ofCoordinates 0 = 0 := by
  apply Subtype.ext
  simp [coe_ofCoordinates]

private theorem ofCoordinates_add (u v : Fin m → R) :
    D.ofCoordinates (u + v) = D.ofCoordinates u + D.ofCoordinates v :=
  Subtype.ext (expansion_add b u v)

private theorem ofCoordinates_one :
    D.ofCoordinates (traceCoordinates D.gram D.single) = 1 :=
  Subtype.ext D.expansion_one

private theorem ofCoordinates_mul (u v : Fin m → R) :
    D.ofCoordinates u * D.ofCoordinates v =
      D.ofCoordinates (fun h ↦ ∑ i, ∑ j, u i * v j * traceCoordinates D.gram (D.triple i j) h) :=
  Subtype.ext (D.expansion_mul u v)

/-- Given an injective ambient scalar map and a residue matrix basis with the
reduced pair, triple and single traces, reducing coordinates defines a unital ring map
(R09, X lines 2086–2105 and 3495–3501). -/
noncomputable def specialize (H : D.IsResidueBasis f c)
    (hinj : Function.Injective (algebraMap R K)) : D.lattice →+* Matrix (Fin n) (Fin n) k where
  toFun X := ∑ i, f (D.coordinates X i) • c i
  map_zero' := by
    rw [← ofCoordinates_zero (D := D), coordinates_ofCoordinates hinj]
    simp
  map_add' X Y := by
    have h := D.ofCoordinates_coordinates X
    have h' := D.ofCoordinates_coordinates Y
    rw [← h, ← h', ← ofCoordinates_add]
    simp [coordinates_ofCoordinates hinj, add_smul, Finset.sum_add_distrib]
  map_one' := by
    rw [← ofCoordinates_one (D := D), coordinates_ofCoordinates hinj]
    exact (traceCoordinates_mul_one f c D.gram D.gram_isUnit H.gram_map
      D.triple D.single H.triple_map H.single_map).2
  map_mul' X Y := by
    have h := D.ofCoordinates_coordinates X
    have h' := D.ofCoordinates_coordinates Y
    rw [← h, ← h', ofCoordinates_mul, coordinates_ofCoordinates hinj,
      coordinates_ofCoordinates hinj, coordinates_ofCoordinates hinj]
    symm
    exact sum_smul_mul_sum_smul f c _
      (traceCoordinates_mul_one f c D.gram D.gram_isUnit H.gram_map
        D.triple D.single H.triple_map H.single_map).1 _ _

/-- Given an injective ambient scalar map and a compatible residue matrix basis,
specialization sends an integral coordinate vector to its reduced linear combination
(R09, X lines 2086–2105 and 3495–3501). -/
theorem specialize_ofCoordinates (hinj : Function.Injective (algebraMap R K))
    (v : Fin m → R) :
    specialize H hinj (D.ofCoordinates v) = ∑ i, f (v i) • c i := by
  simp [specialize, coordinates_ofCoordinates hinj]

/-- Given an injective ambient scalar map and a compatible residue matrix basis,
the specialization has exactly the reduced coordinates in that basis
(R09, X lines 2086–2105 and 3495–3501). -/
theorem repr_specialize (hinj : Function.Injective (algebraMap R K)) (X : D.lattice) (i : Fin m) :
    c.repr (specialize H hinj X) i = f (D.coordinates X i) := by
  simp [specialize, Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq']

/-- Given an injective ambient scalar map, a compatible residue matrix basis and
a representation in the lattice units, specialization gives a representation
in the units of the residue matrix algebra (R09, X lines 2086–2105 and 3495–3501). -/
noncomputable def specializeRep (H : D.IsResidueBasis f c) {Γ : Type*} [Group Γ]
    (hinj : Function.Injective (algebraMap R K)) (ρ : Γ →* D.latticeˣ) :
    Γ →* (Matrix (Fin n) (Fin n) k)ˣ :=
  (Units.map (specialize H hinj).toMonoidHom).comp ρ

/-- Given an injective ambient scalar map, a compatible residue matrix basis and
a representation in the lattice units, the specialized matrices have the reduced
coordinates of that representation (R09, X lines 2086–2105 and 3495–3501). -/
theorem repr_specializeRep {Γ : Type*} [Group Γ]
    (hinj : Function.Injective (algebraMap R K)) (ρ : Γ →* D.latticeˣ) (x : Γ) (i : Fin m) :
    c.repr ((specializeRep H hinj ρ x).val) i = f (D.coordinates (ρ x).val i) :=
  repr_specialize H hinj (ρ x).val i

end IntegralTraceData

end ExoticS4.GramMatrix
