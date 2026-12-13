module

public import ExoticS4.Lib.Gl2.Blanchet.FacetDisjointUnion

/-!
# Isolated disks in elementary interval sewing

The old unsewn circular boundaries have their own elementary disks.
These disks are disjoint from every regular interval and circle sewing
(BHPW l.458–487, 597–627, 728–747).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialSewing

variable {X Y E C B D : Type} [Fintype X] [Fintype Y] [Fintype E]
  [Fintype C] [Fintype B] [Fintype D]
  {p : Equiv.Perm X} {q : Equiv.Perm Y} (i : E ↪ X) (j : E ↪ Y)

/-- The elementary sewn surface after omitting the old unsewn disks
(BHPW l.458–487, 597–627). -/
abbrev reducedDisks := diskSewing (p := p) (q := q) (B := Empty) (D := Empty) (C := C) i j

/-- Insert a component of the reduced elementary sewing into the full
sewing, retaining its original regular boundary circles and corner cycles
(BHPW l.458–487, 597–627). -/
def insertDiskComponent : (reducedDisks (p := p) (q := q) (C := C) i j).Component →
    (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).Component :=
  Quot.lift (Sum.elim
    (Sum.elim Empty.elim (fun a => component i j (leftDisks (p := p) (C := C))
      (rightDisks (q := q) (C := C)) (.inl (.inr a))))
    (Sum.elim Empty.elim (fun a => component i j (leftDisks (p := p) (C := C))
      (rightDisks (q := q) (C := C)) (.inr (.inr a)))))
    (by rintro _ _ ⟨e, rfl, rfl⟩; exact match e with
      | .inl e => FacetGraph.component_circle
          (leftFacet i (leftDisks (p := p) (C := C) (B := B)))
          (rightFacet j (rightDisks (q := q) (C := C) (D := D))) (.inl e)
      | .inr c => FacetGraph.component_circle
          (leftFacet i (leftDisks (p := p) (C := C) (B := B)))
          (rightFacet j (rightDisks (q := q) (C := C) (D := D))) (.inr c))

/-- Separate each old disk from the actual quotient of sewn elementary
facets. The two old disk families remain distinct
(BHPW l.458–487, 597–627). -/
def separateDiskComponent : (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i
  j).Component →
    (B ⊕ D) ⊕ (reducedDisks (p := p) (q := q) (C := C) i j).Component :=
  Quot.lift (Sum.elim
    (Sum.elim (fun b => .inl (.inl b))
      (fun a => .inr (component i j (leftDisks (p := p) (C := C))
        (rightDisks (q := q) (C := C)) (.inl (.inr a)))))
    (Sum.elim (fun d => .inl (.inr d))
      (fun a => .inr (component i j (leftDisks (p := p) (C := C))
        (rightDisks (q := q) (C := C)) (.inr (.inr a))))))
    (by rintro _ _ ⟨e, rfl, rfl⟩; exact match e with
      | .inl e => congrArg Sum.inr (FacetGraph.component_circle
          (leftFacet i (leftDisks (p := p) (C := C) (B := Empty)))
          (rightFacet j (rightDisks (q := q) (C := C) (D := Empty))) (.inl e))
      | .inr c => congrArg Sum.inr (FacetGraph.component_circle
          (leftFacet i (leftDisks (p := p) (C := C) (B := Empty)))
          (rightFacet j (rightDisks (q := q) (C := C) (D := Empty))) (.inr c)))

/-- Restore the isolated old disks and the reduced sewn components
(BHPW l.458–487, 597–627). -/
def restoreDiskComponent : (B ⊕ D) ⊕ (reducedDisks (p := p) (q := q) (C := C) i j).Component →
    (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).Component :=
  Sum.elim (Sum.elim
    (fun b => component i j (leftDisks (p := p) (C := C)) (rightDisks (q := q) (C := C)) (.inl
      (.inl b)))
    (fun d => component i j (leftDisks (p := p) (C := C)) (rightDisks (q := q) (C := C)) (.inr
      (.inl d))))
    (insertDiskComponent (p := p) (q := q) i j)

/-- Inserting and then separating an elementary sewn component fixes it
(BHPW l.458–487, 597–627). -/
theorem separate_insertDiskComponent (k : (reducedDisks (p := p) (q := q) (C := C) i j).Component) :
    separateDiskComponent (p := p) (q := q) (B := B) (D := D) i j (insertDiskComponent (p := p)
      (q := q) i j k) = .inr k := by
  induction k using Quot.ind with
  | mk z => rcases z with (e | a) | (e | a) <;> first | exact e.elim | rfl

/-- The actual elementary sewn components are the disjoint union of the
old disks and the sewn external components (BHPW l.458–487, 597–627). -/
def diskComponentEquiv :
    (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).Component ≃
      (B ⊕ D) ⊕ (reducedDisks (p := p) (q := q) (C := C) i j).Component where
  toFun := separateDiskComponent i j
  invFun := restoreDiskComponent i j
  left_inv := by
    intro k
    induction k using Quot.ind with
    | mk z => rcases z with (b | a) | (d | a) <;> rfl
  right_inv := by
    rintro ((b | d) | k)
    · rfl
    · rfl
    · exact separate_insertDiskComponent i j k

/-- Reorder original disks into the isolated disks and the two reduced
input disk families (BHPW l.458–487, 597–627). -/
def diskVertexEquiv :
    ((B ⊕ (C ⊕ BoundaryCycles p)) ⊕ (D ⊕ (C ⊕ BoundaryCycles q))) ≃
      ((B ⊕ D) ⊕ ((Empty ⊕ (C ⊕ BoundaryCycles p)) ⊕
        (Empty ⊕ (C ⊕ BoundaryCycles q)))) :=
  (Equiv.sumSumSumComm B (C ⊕ BoundaryCycles p) D (C ⊕ BoundaryCycles q)).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr
      (Equiv.emptySum Empty _).symm (Equiv.emptySum Empty _).symm))

/-- The original-disk bijection respects the actual component quotient
(BHPW l.458–487, 597–627). -/
theorem diskComponentEquiv_class
    (v : (B ⊕ (C ⊕ BoundaryCycles p)) ⊕ (D ⊕ (C ⊕ BoundaryCycles q))) :
    diskComponentEquiv i j (component i j (leftDisks (p := p) (C := C)) (rightDisks (q := q) (C
      := C)) v) =
      Sum.map id (component i j (leftDisks (p := p) (C := C)) (rightDisks (q := q) (C := C)))
        (diskVertexEquiv (p := p) (q := q) v) := by
  rcases v with (b | a) | (d | a) <;> rfl

/-- After separating the old disks, computed boundary cycles attach to
the same reduced sewn component (BHPW l.458–487, 597–627). -/
theorem diskComponentEquiv_boundary
    (z : Boundary (p := p) (q := q) i j (B := B) (D := D)) :
    diskComponentEquiv i j ((diskSewing (C := C) i j).boundary z) =
      Sum.map id ((reducedDisks (C := C) i j).boundary ∘ Sum.inr) z := by
  rcases z with (b | d) | k
  · rfl
  · rfl
  · induction k using Quotient.inductionOn with
    | h x => cases x <;> rfl

open Classical in
/-- Additive decorations on a disjoint component separate over its
isolated and sewn summands (BHPW l.458–464, 597–627). -/
theorem sum_isolatedFiber {U V Z M : Type} [Fintype U] [Fintype V]
    [AddCommMonoid M] (f : V → Z) (a : U → M) (b : V → M) (k : U ⊕ Z) :
    (∑ v : {v // Sum.map id f v = k}, Sum.elim a b v.val) =
      Sum.elim a (fun z => ∑ v : {v // f v = z}, b v.val) k := by
  rw [← Equiv.sum_comp Equiv.subtypeSum.symm, Fintype.sum_sum_type]
  change (∑ u : {u // Sum.inl u = k}, a u.val) +
    (∑ v : {v // Sum.inr (f v) = k}, b v.val) = _
  cases k with
  | inl u =>
    let : Unique {v : U // Sum.inl v = (Sum.inl u : U ⊕ Z)} :=
      ⟨⟨⟨u, rfl⟩⟩, fun v => Subtype.ext (Sum.inl.inj v.property)⟩
    let : IsEmpty {v : V // Sum.inr (f v) = (Sum.inl u : U ⊕ Z)} :=
      ⟨fun v => Sum.inr_ne_inl v.property⟩
    simp only [Fintype.sum_unique, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Sum.elim_inl]
    rfl
  | inr z =>
    let : IsEmpty {u : U // Sum.inl u = (Sum.inr z : U ⊕ Z)} :=
      ⟨fun u => Sum.inl_ne_inr u.property⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Sum.elim_inr]
    exact (Equiv.subtypeEquivRight (fun v =>
      show Sum.inr (f v) = (Sum.inr z : U ⊕ Z) ↔ f v = z from
        ⟨Sum.inr.inj, congrArg Sum.inr⟩)).sum_comp (fun v => b v.val)

open Classical in
/-- Every additive disk decoration separates into its old disk value
or its sum on the corresponding reduced sewn component
(BHPW l.458–464, 597–627). -/
theorem disk_facetSum {M : Type} [AddCommMonoid M]
    (f : B ⊕ (C ⊕ BoundaryCycles p) → M)
    (g : D ⊕ (C ⊕ BoundaryCycles q) → M)
    (K : (diskSewing (p := p) (q := q) (C := C) i j).Component) :
    facetSum i j (leftDisks (p := p) (C := C)) (rightDisks (q := q) (C := C)) f g K =
      Sum.elim (Sum.elim (fun b => f (.inl b)) (fun d => g (.inl d)))
        (facetSum i j (leftDisks (p := p) (C := C) (B := Empty)) (rightDisks (q := q) (C := C)
          (D := Empty))
          (Sum.elim Empty.elim (fun a => f (.inr a)))
          (Sum.elim Empty.elim (fun a => g (.inr a)))) (diskComponentEquiv i j K) := by
  let e : {v // component i j (leftDisks (p := p) (C := C)) (rightDisks (q := q) (C := C)) v = K} ≃
      {v // Sum.map id (component i j (leftDisks (p := p) (C := C) (B := Empty))
        (rightDisks (q := q) (C := C) (D := Empty))) v = diskComponentEquiv i j K} :=
    Equiv.subtypeEquiv (diskVertexEquiv (p := p) (q := q) (B := B) (D := D) (C := C))
    (fun v => ((diskComponentEquiv i j).injective.eq_iff).symm.trans
      (Iff.of_eq (congrArg (fun z => z = diskComponentEquiv i j K)
        (diskComponentEquiv_class i j v))))
  refine Eq.trans ?_ (sum_isolatedFiber
    (component i j (leftDisks (p := p) (C := C) (B := Empty)) (rightDisks (q := q) (C := C) (D
      := Empty)))
    (Sum.elim (fun b => f (.inl b)) (fun d => g (.inl d)))
    (Sum.elim (Sum.elim Empty.elim (fun a => f (.inr a)))
      (Sum.elim Empty.elim (fun a => g (.inr a)))) (diskComponentEquiv i j K))
  classical
  dsimp only [facetSum]
  refine Finset.sum_equiv e (fun _ => by simp) ?_
  rintro ⟨(b | a) | (d | a), hv⟩ _ <;> rfl

/-- Boundary counts of the reduced disk sewing can be computed using
only its new boundary cycles (BHPW l.458–487, 597–627). -/
theorem reducedDisks_boundaryCount
    (k : (reducedDisks (p := p) (q := q) (C := C) i j).Component) :
    (reducedDisks (p := p) (q := q) (C := C) i j).boundaryCount k =
      Nat.card {z // (reducedDisks (p := p) (q := q) (C := C) i j).boundary (.inr z) = k} := by
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.emptySum (Empty ⊕ Empty) _)
    (fun z => by rcases z with (e | e) | z <;> first | exact e.elim | rfl))

/-- Every old disk has exactly one boundary; all other boundary counts
are those of the reduced sewn surface (BHPW l.458–487, 597–627). -/
theorem disk_boundaryCount
    (K : (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).Component) :
    (diskSewing (p := p) (q := q) (C := C) i j).boundaryCount K =
      Sum.elim (fun _ => 1) (reducedDisks (p := p) (q := q) (C := C) i j).boundaryCount
        (diskComponentEquiv i j K) := by
  have h := FiberCounting.card_sumMap (id : B ⊕ D → B ⊕ D)
    ((reducedDisks (p := p) (q := q) (C := C) i j).boundary ∘ Sum.inr)
    (diskComponentEquiv i j K)
  refine (Nat.card_congr (Equiv.subtypeEquivRight (fun z =>
    ((diskComponentEquiv i j).injective.eq_iff).symm.trans
      (Iff.of_eq (congrArg (fun v => v = diskComponentEquiv i j K)
        (diskComponentEquiv_boundary i j z)))))).trans ?_
  simpa only [id_eq, Nat.card_unique, Function.comp_apply, ← reducedDisks_boundaryCount] using h

/-- Regular intervals meet only reduced sewn components, and meet no
old isolated disk (BHPW l.458–487, 597–627). -/
theorem disk_intervalCount
    (k : (B ⊕ D) ⊕ (reducedDisks (p := p) (q := q) (C := C) i j).Component) :
    intervalCount i j (leftDisks (p := p) (C := C)) (rightDisks (q := q) (C := C))
      ((diskComponentEquiv (B := B) (D := D) i j).symm k) =
      Sum.elim (fun _ => 0)
        (intervalCount i j (leftDisks (p := p) (C := C) (B := Empty))
          (rightDisks (q := q) (C := C) (D := Empty))) k := by
  have h : intervalCount i j (leftDisks (p := p) (C := C)) (rightDisks (q := q) (C := C))
      ((diskComponentEquiv (B := B) (D := D) i j).symm k) =
      Nat.card {e : E // Sum.inr (component i j (leftDisks (p := p) (C := C) (B := Empty))
        (rightDisks (q := q) (C := C) (D := Empty))
          (.inl (leftFacet i (leftDisks (p := p) (C := C)) (.inl e)))) = k} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => (diskComponentEquiv i j).eq_symm_apply))
  refine h.trans ?_
  cases k with
  | inl b => exact Nat.card_eq_zero.mpr (.inl ⟨fun e => Sum.inr_ne_inl e.property⟩)
  | inr k =>
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨Sum.inr.inj, congrArg Sum.inr⟩))

/-- The original disks on a sewn component are exactly its isolated
single disk or the original disks of its reduced component
(BHPW l.458–487, 597–627). -/
theorem disk_vertexCount
    (K : (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).Component) :
    Nat.card {v // component i j (leftDisks (p := p) (C := C))
      (rightDisks (q := q) (C := C)) v = K} =
      Sum.elim (fun _ => 1) (fun k => Nat.card {v // component i j
        (leftDisks (p := p) (B := Empty) (C := C))
        (rightDisks (q := q) (D := Empty) (C := C)) v = k}) (diskComponentEquiv i j K) := by
  let e : {v // component i j (leftDisks (p := p) (C := C))
      (rightDisks (q := q) (C := C)) v = K} ≃
      {v // Sum.map id (component i j (leftDisks (p := p) (B := Empty) (C := C))
        (rightDisks (q := q) (D := Empty) (C := C))) v = diskComponentEquiv i j K} :=
    Equiv.subtypeEquiv (diskVertexEquiv (p := p) (q := q) (B := B) (D := D) (C := C))
      (fun v => ((diskComponentEquiv i j).injective.eq_iff).symm.trans
        (Iff.of_eq (congrArg (fun z => z = diskComponentEquiv i j K)
          (diskComponentEquiv_class i j v))))
  refine (Nat.card_congr e).trans ?_
  simpa only [id_eq, Nat.card_unique] using
    (FiberCounting.card_sumMap (id : B ⊕ D → B ⊕ D)
      (component i j (leftDisks (p := p) (B := Empty) (C := C))
        (rightDisks (q := q) (D := Empty) (C := C))) (diskComponentEquiv i j K))

/-- The actual Euler characteristic is one on each isolated old disk
and unchanged on the reduced sewn components (BHPW (2.18), l.597–613). -/
theorem disk_eulerChar
    (K : (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).Component) :
    (diskSewing (p := p) (q := q) (C := C) i j).toNilPreFoam.eulerChar K =
      Sum.elim (fun _ => 1) (reducedDisks (p := p) (q := q) (C := C) i j).toNilPreFoam.eulerChar
        (diskComponentEquiv i j K) := by
  have hi := disk_intervalCount i j (diskComponentEquiv (B := B) (D := D) i j K)
  simp only [Equiv.symm_apply_apply] at hi
  rw [diskSewing_eulerChar, disk_vertexCount, hi]
  rcases diskComponentEquiv i j K with b | k
  · rfl
  · exact (diskSewing_eulerChar i j k).symm

/-- The component decomposition preserves all genera. In particular,
each old disk still has genus zero after interval sewing
(BHPW l.458–487, 597–627, 728–747). -/
theorem disk_genus
    (K : (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).Component) :
    (diskSewing (p := p) (q := q) (C := C) i j).genus K =
      Sum.elim (fun _ => 0) (reducedDisks (p := p) (q := q) (C := C) i j).genus
        (diskComponentEquiv i j K) := by
  have hf := (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).toNilPreFoam_eulerChar K
  rw [disk_eulerChar, disk_boundaryCount] at hf
  cases h : diskComponentEquiv i j K with
  | inl b =>
    simp only [h, Sum.elim_inl] at hf ⊢
    change (1 : ℤ) = 2 - 2 * ((diskSewing (p := p) (q := q) (C := C) i j).genus K : ℤ) - 1 at hf
    omega
  | inr k =>
    have hr := (reducedDisks (p := p) (q := q) (C := C) i j).toNilPreFoam_eulerChar k
    simp only [h, Sum.elim_inr] at hf ⊢
    change (reducedDisks (p := p) (q := q) (C := C) i j).toNilPreFoam.eulerChar k =
      2 - 2 * ((diskSewing (p := p) (q := q) (C := C) i j).genus K : ℤ) -
        (reducedDisks (p := p) (q := q) (C := C) i j).boundaryCount k at hf
    omega

/-- The reduced sewing with its empty old boundary summand removed
(BHPW l.458–487, 597–627). -/
abbrev reducedDiskSurface : FacetSurface (BoundaryCycles (next p q i j)) :=
  (reducedDisks (p := p) (q := q) (C := C) i j).reindexBoundary
    (Equiv.emptySum (Empty ⊕ Empty) _).symm

/-- The disjoint union decomposition of the elementary sewn surface
(BHPW l.458–487, 597–627, 728–747). -/
abbrev separatedDiskSurface :=
  (ThetaPrefoam.diskFacets (B ⊕ D)).disjointUnion (reducedDiskSurface (p := p) (q := q) (C :=
    C) i j)

variable (R : Type*) [CommRing R]

/-- Removing old unsewn disks leaves the red state unchanged, since
each red disk has state one (BHPW l.710–714, 728–747). -/
theorem disk_redState :
    (diskSewing (p := p) (q := q) (B := B) (D := D) (C := C) i j).redState R =
      (reducedDisks (p := p) (q := q) (C := C) i j).redState R := by
  have h := FacetSurface.redState_congr R (S := diskSewing (B := B) (D := D) (C := C) i j)
    (T := separatedDiskSurface (p := p) (q := q) (C := C) i j) (Equiv.refl _)
      (diskComponentEquiv i j)
    (diskComponentEquiv_boundary i j) (disk_genus i j)
  simpa only [separatedDiskSurface, FacetSurface.disjointUnion_redState,
    ThetaPrefoam.diskFacets_redState, one_mul, reducedDiskSurface,
    FacetSurface.redState_reindexBoundary] using h

/-- The blue state separates off the original old disks, retaining the
actual dot sum on every reduced sewn component
(BHPW l.458–487, 597–627, 710–714, 728–747). -/
theorem disk_blueState
    (f : B ⊕ (C ⊕ BoundaryCycles p) → ℕ)
    (g : D ⊕ (C ⊕ BoundaryCycles q) → ℕ)
    (k : Boundary (p := p) (q := q) i j (B := B) (D := D) → Fin 2) :
    (diskSewing (C := C) i j).blueState R
      (facetSum i j (leftDisks (p := p) (C := C)) (rightDisks (q := q) (C := C)) f g) k =
      (ThetaPrefoam.diskFacets (B ⊕ D)).blueState R
        (Sum.elim (fun b => f (.inl b)) (fun d => g (.inl d))) (k ∘ Sum.inl) *
      (reducedDiskSurface (p := p) (q := q) (C := C) i j).blueState R
        (facetSum i j (leftDisks (p := p) (B := Empty) (C := C))
          (rightDisks (q := q) (D := Empty) (C := C))
          (Sum.elim Empty.elim (fun a => f (.inr a)))
          (Sum.elim Empty.elim (fun a => g (.inr a)))) (k ∘ Sum.inr) := by
  have h := FacetSurface.blueState_congr R (S := diskSewing (B := B) (D := D) (C := C) i j)
    (T := separatedDiskSurface (p := p) (q := q) (C := C) i j) (Equiv.refl _)
      (diskComponentEquiv i j)
    (diskComponentEquiv_boundary i j) (disk_genus i j) (disk_facetSum i j f g) k
  exact h.trans (FacetSurface.disjointUnion_blueState _ _ R _ _ k)

end ExoticS4.Gl2.Blanchet.PartialSewing
