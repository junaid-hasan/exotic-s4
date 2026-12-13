/-
Relative Heegaard splittings and embedded pants on a marked bar, X l.1445–1503.
-/
module

public import ExoticS4.Paper.Manifold.KnotBarPiece
/-!
# Heegaard markings of a bar factor

The compact piece of a collared factor carries the splitting, compressing disks and cuffs
used by Proposition 3.4 of X. The cuff classes retain their base paths for the comparison
with the bar group.
-/

@[expose] public section

open Set Topology Metric
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar

/-- The compact factor cut off at the marked zero slice of the collar (X l.649–656). -/
def CollaredGenusTwoEnd.closedPiece (H : CollaredGenusTwoEnd) : Set H.carrier :=
  (H.collar '' {p : H.boundary.carrier × ℝ | 0 < p.2})ᶜ

/-- A closed oriented genus-`g` surface smoothly embedded in the interior of the compact bar
factor. The Euler characteristic is that of the actual singular chain complex (X l.1456–1461). -/
structure BarHeegaardSurface (H : CollaredGenusTwoEnd) (g : ℕ) where
  /-- The underlying splitting surface. -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  [charted : ChartedSpace ℂ carrier]
  [smooth : IsManifold 𝓘(ℝ, ℂ) ∞ carrier]
  /-- An orientation of the splitting surface. -/
  orientation : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) carrier (Fin 2)
  euler : OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ carrier (2 - 2 * (g : ℤ))
  /-- The embedding into the bar factor. -/
  incl : C(carrier, H.carrier)
  embedding : IsEmbedding incl
  incl_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ incl
  incl_immersive : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) incl p)
  range_subset : range incl ⊆ interior H.closedPiece

attribute [instance] BarHeegaardSurface.top BarHeegaardSurface.t2 BarHeegaardSurface.compact
  BarHeegaardSurface.connected BarHeegaardSurface.charted BarHeegaardSurface.smooth

/-- A negative collar level is an interior genus-two surface. For the product bar this
is the boundary-parallel surface used for the theta marking (X l.1619–1622). -/
def CollaredGenusTwoEnd.boundaryParallelSurface (H : CollaredGenusTwoEnd)
    {height : ℝ} (hh : height < 0) : BarHeegaardSurface H 2 := by
  let slice (x : H.boundary.carrier) := (x, height)
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ slice :=
    contMDiff_id.prodMk contMDiff_const
  have hc : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ H.collar :=
    contMDiffOn_univ.mp (H.collar_source ▸ H.collar_smooth)
  refine
    { carrier := H.boundary.carrier
      orientation := H.boundary.orientation
      euler := by convert H.boundary.euler using 1; norm_num
      incl := ⟨H.collar ∘ slice, H.continuous_collar.comp hs.continuous⟩
      embedding := H.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft height)
      incl_smooth := hc.comp hs
      incl_immersive := ?_
      range_subset := ?_ }
  · exact fun p =>
      have hm : H.collar.MDifferentiable (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) :=
        ⟨H.collar_smooth.mdifferentiableOn (by simp),
          H.collar_symm_smooth.mdifferentiableOn (by simp)⟩
      have hslice : Function.Injective
          (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) slice p) := by
        rw [show slice = (fun x : H.boundary.carrier => (id x, height)) from rfl,
          mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id, mfderiv_const]
        exact fun _ _ h => congrArg Prod.fst h
      have hcomp := mfderiv_comp p (hc.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
      hcomp.symm ▸ (hm.mfderiv_injective (by simp [H.collar_source])).comp hslice
  · exact
      have ho : IsOpen (H.collar '' {u : H.boundary.carrier × ℝ | u.2 < 0}) :=
        H.isOpenEmbedding_collar.isOpenMap _ (isOpen_lt continuous_snd continuous_const)
      have hsub : H.collar '' {u : H.boundary.carrier × ℝ | u.2 < 0} ⊆ H.closedPiece :=
        fun _ ⟨x, hx, hxq⟩ ⟨y, hy, hyq⟩ =>
          (show x.2 < 0 from hx).not_gt
            (show 0 < x.2 from H.isOpenEmbedding_collar.injective (hyq.trans hxq.symm) ▸ hy)
      fun _ ⟨x, hx⟩ => hx ▸ interior_maximal hsub ho ⟨slice x, hh, rfl⟩

/-- The product between a negative collar level and the marked boundary, parametrized
from the boundary at time zero (X l.1619–1620). -/
def CollaredGenusTwoEnd.boundaryParallelBand (H : CollaredGenusTwoEnd) (height : ℝ) :
    Set H.carrier :=
  range fun p : H.boundary.carrier × I => H.collar (p.1, height * (p.2 : ℝ))

/-- The negative collar component of the boundary-parallel splitting is a product
with the marked boundary (X l.1445–1455, 1619–1620). -/
noncomputable def CollaredGenusTwoEnd.boundaryParallelBandHomeomorph (H : CollaredGenusTwoEnd)
    {height : ℝ} (hh : height < 0) : H.boundary.carrier × I ≃ₜ H.boundaryParallelBand height := by
  let f (p : H.boundary.carrier × I) := H.collar (p.1, height * (p.2 : ℝ))
  have hcont : Continuous f :=
    H.continuous_collar.comp (continuous_fst.prodMk
      (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)))
  have hinj : Function.Injective f := fun p q h =>
    have hcoord := H.isOpenEmbedding_collar.injective h
    have hheight := congrArg (Prod.snd : H.boundary.carrier × ℝ → ℝ) hcoord
    Prod.ext (congrArg (Prod.fst : H.boundary.carrier × ℝ → _) hcoord)
      (Subtype.ext (mul_left_cancel₀ hh.ne hheight))
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective f hinj) (hcont.subtype_mk _)

@[simp]
theorem CollaredGenusTwoEnd.boundaryParallelBandHomeomorph_apply_val (H : CollaredGenusTwoEnd)
    {height : ℝ} (hh : height < 0) (p : H.boundary.carrier × I) :
    (H.boundaryParallelBandHomeomorph hh p).val = H.collar (p.1, height * (p.2 : ℝ)) := rfl

/-- The product band is the image of the closed interval between its two levels
(X l.1619–1620). -/
theorem CollaredGenusTwoEnd.boundaryParallelBand_eq_image (H : CollaredGenusTwoEnd)
    {height : ℝ} (hh : height < 0) :
    H.boundaryParallelBand height =
      H.collar '' ((univ : Set H.boundary.carrier) ×ˢ Icc height 0) := by
  ext x
  constructor
  · exact fun ⟨p, hp⟩ =>
      ⟨(p.1, height * (p.2 : ℝ)),
        ⟨mem_univ _, (by simpa only [mul_one] using
          mul_le_mul_of_nonpos_left p.2.property.2 hh.le),
          mul_nonpos_of_nonpos_of_nonneg hh.le p.2.property.1⟩, hp⟩
  · exact fun ⟨p, hp, he⟩ =>
      let t : I := ⟨p.2 / height, div_nonneg_of_nonpos hp.2.2 hh.le,
        (div_le_iff_of_neg hh).mpr (by simpa only [one_mul] using hp.2.1)⟩
      have ht : height * (t : ℝ) = p.2 :=
        (mul_div_assoc _ _ _).symm.trans (mul_div_cancel_left₀ _ hh.ne)
      ⟨(p.1, t), (congrArg (fun s : ℝ => H.collar (p.1, s)) ht).trans he⟩

/-- The product coordinate is zero exactly on the marked boundary (X l.1619–1620). -/
theorem CollaredGenusTwoEnd.boundaryParallelBand_mem_boundary_iff (H : CollaredGenusTwoEnd)
    {height : ℝ} (hh : height < 0) (p : H.boundaryParallelBand height) :
    p.val ∈ range H.boundaryMap ↔ ((H.boundaryParallelBandHomeomorph hh).symm p).2 = 0 := by
  obtain ⟨q, rfl⟩ := (H.boundaryParallelBandHomeomorph hh).surjective p
  rw [Homeomorph.symm_apply_apply, boundaryParallelBandHomeomorph_apply_val]
  constructor
  · exact fun ⟨b, hb⟩ =>
      have he := H.isOpenEmbedding_collar.injective hb
      have hz : height * (q.2 : ℝ) = 0 :=
        (congrArg (Prod.snd : H.boundary.carrier × ℝ → ℝ) he).symm
      Subtype.ext ((mul_eq_zero.mp hz).resolve_left hh.ne)
  · exact fun h => ⟨q.1, by simp [boundaryMap, h]⟩

/-- The product band in the negative compression body is closed (X l.1619–1620). -/
theorem CollaredGenusTwoEnd.boundaryParallelBand_closed (H : CollaredGenusTwoEnd)
    {height : ℝ} (hh : height < 0) : IsClosed (H.boundaryParallelBand height) := by
  rw [H.boundaryParallelBand_eq_image hh]
  exact ((isCompact_univ.prod isCompact_Icc).image H.continuous_collar).isClosed

/-- The product band lies on the compact side of the marked boundary (X l.1619–1620). -/
theorem CollaredGenusTwoEnd.boundaryParallelBand_subset (H : CollaredGenusTwoEnd)
    {height : ℝ} (hh : height < 0) : H.boundaryParallelBand height ⊆ H.closedPiece := by
  rw [H.boundaryParallelBand_eq_image hh]
  exact fun _ ⟨x, hx, hxq⟩ ⟨y, hy, hyq⟩ =>
    not_lt_of_ge hx.2.2
      (show 0 < x.2 from H.isOpenEmbedding_collar.injective (hyq.trans hxq.symm) ▸ hy)

/-- The product band meets its complement only at the interior parallel surface and
at the marked boundary (X l.1619–1620). -/
theorem CollaredGenusTwoEnd.boundaryParallelBand_frontier (H : CollaredGenusTwoEnd)
    {height : ℝ} (hh : height < 0) :
    frontier (H.boundaryParallelBand height) =
      range (H.boundaryParallelSurface hh).incl ∪ range H.boundaryMap := by
  have hpre := H.isOpenEmbedding_collar.isOpenMap.preimage_frontier_eq_frontier_preimage
    H.continuous_collar (H.boundaryParallelBand height)
  rw [H.boundaryParallelBand_eq_image hh,
    Set.preimage_image_eq _ H.isOpenEmbedding_collar.injective,
    frontier_univ_prod_eq, frontier_Icc hh.le] at hpre
  have hsub : frontier (H.boundaryParallelBand height) ⊆ range H.collar := by
    apply (frontier_subset_closure.trans ((H.boundaryParallelBand_closed hh).closure_eq.le)).trans
    rw [H.boundaryParallelBand_eq_image hh]
    exact image_subset_range _ _
  have himage := image_preimage_eq_of_subset hsub
  rw [H.boundaryParallelBand_eq_image hh] at himage
  rw [H.boundaryParallelBand_eq_image hh, ← himage, hpre]
  exact Set.Subset.antisymm
    (fun _ ⟨p, hp, hx⟩ =>
      have h : p.2 = height ∨ p.2 = 0 := by simpa using hp.2
      h.elim
        (fun he => Or.inl ⟨p.1, (congrArg (fun t => H.collar (p.1, t)) he).symm.trans hx⟩)
        (fun he => Or.inr ⟨p.1, (congrArg (fun t => H.collar (p.1, t)) he).symm.trans hx⟩))
    (fun _ hx => hx.elim
      (fun ⟨p, hp⟩ => ⟨(p, height), ⟨mem_univ _, by simp⟩, hp⟩)
      (fun ⟨p, hp⟩ => ⟨(p, 0), ⟨mem_univ _, by simp⟩, hp⟩))

/-- A complete disk system on one side of a Heegaard surface (X l.1459–1461, 1477–1480).
A disk is the middle slice of an embedded thickening `D² × [-1,1]`. Its lateral annulus is on
the splitting surface. Cutting out the thickened disks leaves a ball on the positive side,
or a product with the boundary on the negative side. -/
structure BarDiskSystem {H : CollaredGenusTwoEnd} {g : ℕ} (S : BarHeegaardSurface H g)
    (side : Set H.carrier) (n : ℕ) where
  /-- Product charts extending the closed disk thickenings. -/
  disk : Fin n → OpenPartialHomeomorph (ℂ × ℝ) H.carrier
  source_contains : ∀ i, (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ (disk i).source
  disk_smooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (disk i) (disk i).source
  disk_symm_smooth : ∀ i,
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (disk i).symm (disk i).target
  disk_subset : ∀ i, disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ side
  disk_disjoint : Pairwise fun i j ↦ Disjoint
    (disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (disk j '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
  meets_surface : ∀ i, (disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∩ range S.incl =
    disk i '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)
  nonseparating : ∀ i, IsConnected (S.incl ⁻¹' (disk i '' (sphere (0 : ℂ) 1 ×ˢ {0})))ᶜ

/-- The cut-open side retains the two end disks of each thickening. -/
noncomputable def BarDiskSystem.cutSide {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSurface H g} {side : Set H.carrier} {n : ℕ}
    (D : BarDiskSystem S side n) : Set H.carrier :=
  side \ ⋃ i, D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)

/-- A relative Heegaard splitting of `H` with all of its marked boundary on the negative side.
The embedded complete disk systems realize a handlebody and a compression body, respectively
(X l.1445–1461, 1477–1480). -/
structure BarHeegaardSplitting (H : CollaredGenusTwoEnd) (g : ℕ) where
  /-- The shared surface of the two compression bodies. -/
  surface : BarHeegaardSurface H g
  /-- The positive handlebody inside the bar factor. -/
  positive : Set H.carrier
  /-- The negative compression body inside the bar factor. -/
  negative : Set H.carrier
  positive_closed : IsClosed positive
  negative_closed : IsClosed negative
  covers : positive ∪ negative = H.closedPiece
  meets : positive ∩ negative = range surface.incl
  boundary_negative : range H.boundaryMap ⊆ negative
  positive_frontier : frontier positive = range surface.incl
  negative_frontier : frontier negative = range surface.incl ∪ range H.boundaryMap
  /-- The complete disk system of the positive handlebody. -/
  positiveDisks : BarDiskSystem surface positive g
  /-- The complete disk system of the negative compression body. -/
  negativeDisks : BarDiskSystem surface negative (g - 2)
  /-- Cutting all positive disks leaves a three-ball. -/
  positiveComplete : positiveDisks.cutSide ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- Cutting all negative disks leaves a product on the marked boundary. -/
  negativeComplete : negativeDisks.cutSide ≃ₜ (H.boundary.carrier × I)
  negative_boundary : ∀ p : negativeDisks.cutSide,
    p.val ∈ range H.boundaryMap ↔ (negativeComplete p).2 = 0

/-- The part of the bar on the inward side of a parallel collar level (X l.1619–1620). -/
def CollaredGenusTwoEnd.boundaryParallelCore (H : CollaredGenusTwoEnd) (height : ℝ) :
    Set H.carrier :=
  (H.collar '' ((univ : Set H.boundary.carrier) ×ˢ Ioi height))ᶜ

/-- A closed outward ray makes the parallel surface the full frontier of the core
(X l.1619–1620). -/
theorem CollaredGenusTwoEnd.boundaryParallelCore_frontier (H : CollaredGenusTwoEnd)
    {height : ℝ} (hh : height < 0)
    (hclosedRay : IsClosed (H.collar '' {p | height ≤ p.2})) :
    frontier (H.boundaryParallelCore height) = range (H.boundaryParallelSurface hh).incl := by
  let ray := (univ : Set H.boundary.carrier) ×ˢ Ioi height
  have hray : ray ⊆ {p | height ≤ p.2} := fun _ hp => hp.2.le
  have hsub : frontier (H.collar '' ray) ⊆ range H.collar :=
    frontier_subset_closure.trans
      ((closure_minimal (image_mono hray) hclosedRay).trans (image_subset_range _ _))
  have hpre := H.isOpenEmbedding_collar.isOpenMap.preimage_frontier_eq_frontier_preimage
    H.continuous_collar (H.collar '' ray)
  rw [Set.preimage_image_eq _ H.isOpenEmbedding_collar.injective, show ray = _ from rfl,
    frontier_univ_prod_eq, frontier_Ioi] at hpre
  change frontier (H.collar '' ray)ᶜ = _
  rw [frontier_compl, ← image_preimage_eq_of_subset hsub, hpre]
  exact Set.Subset.antisymm
    (fun _ ⟨p, hp, hx⟩ =>
      ⟨p.1, (congrArg (fun t => H.collar (p.1, t)) (mem_singleton_iff.mp hp.2)).symm.trans hx⟩)
    (fun _ ⟨p, hp⟩ => ⟨(p, height), ⟨mem_univ _, mem_singleton _⟩, hp⟩)

/-- Assemble the boundary-parallel relative splitting from a complete pair of disks
on its positive core. The rounded product bar supplies the closed-ray hypothesis
by `ProductBar.roundedEnd_isClosed_ray`. The negative side is the actual product
collar and has no disks (X l.1445–1455, 1619–1620). -/
noncomputable def CollaredGenusTwoEnd.boundaryParallelSplitting (H : CollaredGenusTwoEnd)
    {height : ℝ} (hh : height < 0)
    (hclosedRay : IsClosed (H.collar '' {p | height ≤ p.2}))
    (disks : BarDiskSystem (H.boundaryParallelSurface hh) (H.boundaryParallelCore height) 2)
    (complete : disks.cutSide ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    BarHeegaardSplitting H 2 := by
  let D : BarDiskSystem (H.boundaryParallelSurface hh) (H.boundaryParallelBand height) (2 - 2) :=
    { disk := Fin.elim0
      source_contains := fun i => Fin.elim0 i
      disk_smooth := fun i => Fin.elim0 i
      disk_symm_smooth := fun i => Fin.elim0 i
      disk_subset := fun i => Fin.elim0 i
      disk_disjoint := fun {i} => Fin.elim0 i
      meets_surface := fun i => Fin.elim0 i
      nonseparating := fun i => Fin.elim0 i }
  have hcut : D.cutSide = H.boundaryParallelBand height := by simp [BarDiskSystem.cutSide]
  refine
    { surface := H.boundaryParallelSurface hh
      positive := H.boundaryParallelCore height
      negative := H.boundaryParallelBand height
      positive_closed := (H.isOpenEmbedding_collar.isOpenMap _
        (isOpen_univ.prod isOpen_Ioi)).isClosed_compl
      negative_closed := H.boundaryParallelBand_closed hh
      covers := ?_
      meets := ?_
      boundary_negative := fun _ ⟨b, hb⟩ => ⟨(b, 0), by simpa [boundaryMap] using hb⟩
      positive_frontier := H.boundaryParallelCore_frontier hh hclosedRay
      negative_frontier := H.boundaryParallelBand_frontier hh
      positiveDisks := disks
      negativeDisks := D
      positiveComplete := complete
      negativeComplete := (Homeomorph.setCongr hcut).trans
        (H.boundaryParallelBandHomeomorph hh).symm
      negative_boundary := fun p =>
        H.boundaryParallelBand_mem_boundary_iff hh ((Homeomorph.setCongr hcut) p) }
  · exact Set.Subset.antisymm
      (union_subset
        (fun _ hx ⟨p, hp, he⟩ => hx ⟨p, ⟨mem_univ _, hh.trans hp⟩, he⟩)
        (H.boundaryParallelBand_subset hh))
      (fun x hx => (Classical.em (x ∈ H.boundaryParallelCore height)).elim Or.inl (fun h =>
        let ⟨p, hp, he⟩ := (not_not.mp h :
          x ∈ H.collar '' ((univ : Set H.boundary.carrier) ×ˢ Ioi height))
        have hle : p.2 ≤ 0 := le_of_not_gt fun hc => hx ⟨p, hc, he⟩
        Or.inr ((Set.ext_iff.mp (H.boundaryParallelBand_eq_image hh) x).mpr
          ⟨p, ⟨mem_univ _, hp.2.le, hle⟩, he⟩)))
  · rw [H.boundaryParallelBand_eq_image hh]
    exact Set.Subset.antisymm
      (fun _ ⟨hcore, p, hp, he⟩ =>
        have hle : p.2 ≤ height := le_of_not_gt fun h => hcore ⟨p, ⟨mem_univ _, h⟩, he⟩
        ⟨p.1, (congrArg (fun t => H.collar (p.1, t)) (hle.antisymm hp.2.1)).symm.trans he⟩)
      (fun _ ⟨p, he⟩ =>
        ⟨fun ⟨q, hq, h⟩ =>
          have hEq : q = (p, height) := H.isOpenEmbedding_collar.injective (h.trans he.symm)
          (show height < q.2 from hq.2).ne
            (congrArg (Prod.snd : H.boundary.carrier × ℝ → ℝ) hEq).symm,
          ⟨(p, height), ⟨mem_univ _, le_rfl, hh.le⟩, he⟩⟩)

/-- Parametrized cuffs on one interior surface, with their actual basing paths
(X l.1456–1464, 1621–1624). Complementary pants are separate geometric data. -/
structure BarCuffPlacement {H : CollaredGenusTwoEnd} {g : ℕ}
    (S : BarHeegaardSurface H g) where
  /-- The parametrized circles. -/
  cuff : Fin (3 * g - 3) → C(Circle, S.carrier)
  /-- A basing path from the bar basepoint to each circle. -/
  tail : ∀ e, Path H.basepoint (S.incl (cuff e 1))

/-- The class of the actual parametrized cuff with its specified base path
(X l.1621–1624). -/
noncomputable def BarCuffPlacement.cuffClass {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSurface H g} (C : BarCuffPlacement S)
    (e : Fin (3 * g - 3)) : PathGroup H.carrier H.basepoint :=
  let loop := (Circle.expLoop.map (C.cuff e).continuous).map S.incl.continuous
  pathClass (((C.tail e).trans loop).trans (C.tail e).symm)

/-- Annular collars and complementary smooth pants for already placed circles
(X l.1456–1464 and 1490–1496). Every field is used by `complete`. -/
structure BarPantsComplement {H : CollaredGenusTwoEnd} {g : ℕ}
    (S : BarHeegaardSurface H g) (legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3))
    (cuff : Fin (3 * g - 3) → C(Circle, S.carrier)) where
  /-- Disjoint smooth annular neighborhoods of the cuffs. -/
  cuffCollar : Fin (3 * g - 3) → OpenPartialHomeomorph (Circle × ℝ) S.carrier
  collar_source : ∀ e, (cuffCollar e).source = univ
  collar_zero : ∀ e u, cuffCollar e (u, 0) = cuff e u
  collar_smooth : ∀ e, ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
    (cuffCollar e) (cuffCollar e).source
  collar_symm_smooth : ∀ e, ContMDiffOn 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
    (cuffCollar e).symm (cuffCollar e).target
  collars_disjoint : Pairwise fun e f ↦ Disjoint (cuffCollar e).target (cuffCollar f).target
  /-- The parametrizations of the complementary open pants. -/
  chart : Fin (2 * g - 2) → OpenPartialHomeomorph S.carrier ℂ
  chart_target : ∀ P, (chart P).target = PantsShear.pants
  chart_smooth : ∀ P, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chart P) (chart P).source
  chart_symm_smooth : ∀ P, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chart P).symm (chart P).target
  charts_disjoint : Pairwise fun P Q ↦ Disjoint (chart P).source (chart Q).source
  complement_eq : (⋃ P, (chart P).source) = (⋃ e, range (cuff e))ᶜ
  /-- The positive or negative side of the collar used by each leg. -/
  side : Fin (2 * g - 2) → Fin 3 → Bool
  /-- Whether the leg parameter runs opposite to the cuff parameter. -/
  reversed : Fin (2 * g - 2) → Fin 3 → Bool
  leg_collar : ∀ P r t, (chart P).symm (PantsShear.legLoop r t) =
    cuffCollar (legs P r)
      ((if reversed P r then Circle.expLoop.symm t else Circle.expLoop t),
        (if side P r then 1 else -1 : ℝ))
  both_sides : ∀ e b, ∃! p : Fin (2 * g - 2) × Fin 3, legs p.1 p.2 = e ∧ side p.1 p.2 = b
/-- Actual based cuffs, disjoint annuli and complementary smooth pants on the
same interior surface (X l.1456–1464 and 1490–1496). -/
structure BarPantsDecomposition {H : CollaredGenusTwoEnd} {g : ℕ}
    (S : BarHeegaardSurface H g) (legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3))
    extends BarCuffPlacement S, BarPantsComplement S legs toBarCuffPlacement.cuff

/-- Complete the already based circles by their annular and pants charts
(X l.1490–1496). No new cuff or base path is chosen. -/
def BarPantsComplement.complete {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSurface H g} {legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)}
    (C : BarCuffPlacement S) (D : BarPantsComplement S legs C.cuff) :
    BarPantsDecomposition S legs where
  toBarCuffPlacement := C
  toBarPantsComplement := D

/-- Read the actual loop with its tail in the bar's path-order fundamental group. -/
noncomputable def BarPantsDecomposition.cuffClass {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSurface H g} {legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)}
    (D : BarPantsDecomposition S legs) (e : Fin (3 * g - 3)) : PathGroup H.carrier H.basepoint :=
  D.toBarCuffPlacement.cuffClass e

/-- Completion preserves the actual based cuff class (X l.1621–1624). -/
@[simp] theorem BarPantsComplement.complete_cuffClass {H : CollaredGenusTwoEnd} {g : ℕ}
    {S : BarHeegaardSurface H g} {legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)}
    (C : BarCuffPlacement S) (D : BarPantsComplement S legs C.cuff) (e : Fin (3 * g - 3)) :
    (D.complete C).cuffClass e = C.cuffClass e := rfl

end ExoticS4.KnotBar
