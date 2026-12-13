module

/-
Simultaneous attachment of the two pants collars of a knot bar.
-/
public import ExoticS4.Paper.Manifold.BarPantsCollar
public import ExoticS4.Paper.Manifold.OpenGlueMap
public import ExoticS4.Paper.Manifold.Corner

/-!
# Open knot-bar attachments

In X l.636–656, both attaching pants of `S¹ × H` are glued to the indicated seams.
Their intersection is disconnected; attaching one pants and forgetting the other changes the
space. We use the entire disjoint union of pants parameters in one `OpenGlue`.

The bar-side maps are the actual sheared collars of `BarPantsCollar`. The seam-side map is an
explicit input open embedding of the same parameters, with a constructor from two disjoint
collars. `attachment` constructs the attaching map and `Space` its quotient. Hausdorffness
follows from properness of the joint collar parametrization, checked separately on both pants.

No seam collar, properness certificate, geometric knot exterior or unknot handlebody is
invented here. Smoothness of the attaching map is proved in the two pieces' native models;
the common four-dimensional atlas is supplied separately in `BarFourModel`.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.BarAttachment

open BarPantsCollar

/-- The full, disconnected overlap for one handle-bar attachment (X l.652–656). -/
abbrev Parameters := Domain ⊕ Domain

variable {M : Type} [TopologicalSpace M]

/-- Two pants collars in the receiving manifold, parametrized simultaneously.
The summands distinguish the two indicated seams; the source must contain both in full. -/
structure SeamPair (M : Type) [TopologicalSpace M] where
  /-- The actual seam-side collar parametrization. -/
  chart : OpenPartialHomeomorph Parameters M
  /-- The whole parameter manifold is used. -/
  source : chart.source = univ

namespace SeamPair

/-- Construct the seam pair from two disjoint open embeddings. -/
noncomputable def ofEmbeddings (f g : Domain → M) (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (hfg : Disjoint (range f) (range g)) : SeamPair M where
  chart := (hf.sumElim hg (Sum.elim_injective.mpr
    ⟨hf.injective, hg.injective, Set.disjoint_range_iff.mp hfg⟩)).toOpenPartialHomeomorph
      (Sum.elim f g)
  source := rfl

/-- The seam-side collar is an open embedding on the full disconnected overlap. -/
theorem isOpenEmbedding (S : SeamPair M) : IsOpenEmbedding S.chart :=
  S.chart.isOpenEmbedding S.source

/-- Its target is its entire geometric image. -/
theorem target_eq_range (S : SeamPair M) : S.chart.target = range S.chart := by
  simpa only [S.source, image_univ] using S.chart.image_source_eq_target.symm

end SeamPair

/-- The attaching partial homeomorphism from the two seam collars to the sheared bar collars.
The exponents specify the changes `(a,b,−a−b)` of the two reference pants sections. -/
noncomputable def attachment (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    OpenPartialHomeomorph M H.Bar :=
  S.chart.symm.trans (pairedPartial H a b)

/-- The attaching region in the receiving manifold is exactly its two given seam collars. -/
theorem attachment_source (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    (attachment S H a b).source = S.chart.target := by
  simp [attachment, pairedPartial_source]

/-- Both geometric pants collars of the bar, and no other points, are attached. -/
theorem attachment_target (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    (attachment S H a b).target =
      (H.barPantsCollar 0).target ∪ (H.barPantsCollar 1).target := by
  simp [attachment, S.source, pairedPartial_target]

/-- On either component the attaching map identifies equal collar parameters. -/
theorem attachment_chart (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (p : Parameters) : attachment S H a b (S.chart p) = paired H a b p := by
  simpa only [attachment, OpenPartialHomeomorph.trans_apply, pairedPartial,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] using
      congrArg (paired H a b) (S.chart.left_inv (S.source.symm ▸ mem_univ p))

/-- The space with this bar attached, used successively in `W = O ∪ bars` (X l.692–709).
This is a topological construction; smooth and Hausdorff certificates are separate theorems. -/
def Space (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :=
  OpenGlue (attachment S H a b)

instance (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    TopologicalSpace (Space S H a b) := inferInstanceAs (TopologicalSpace (OpenGlue _))

/-- The receiving piece remains an open embedded subspace after attaching both pants. -/
theorem isOpenEmbedding_core (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    IsOpenEmbedding (OpenGlue.inl (attachment S H a b)) := OpenGlue.isOpenEmbedding_inl

/-- The whole knot bar remains an open embedded subspace of the attachment. -/
theorem isOpenEmbedding_bar (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    IsOpenEmbedding (OpenGlue.inr (attachment S H a b)) := OpenGlue.isOpenEmbedding_inr

/-- Precisely the pairs of points with common pants parameters are identified. -/
theorem core_eq_bar_iff (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (x : M) (y : H.Bar) :
    OpenGlue.inl (attachment S H a b) x = OpenGlue.inr (attachment S H a b) y ↔
      ∃ p : Parameters, S.chart p = x ∧ paired H a b p = y := by
  rw [OpenGlue.inl_eq_inr_iff, attachment_source]
  exact ⟨fun ⟨hx, hxy⟩ ↦ ⟨S.chart.symm x, S.chart.right_inv hx, hxy⟩,
    fun ⟨p, hp, hq⟩ ↦ ⟨hp ▸ S.chart.map_source (S.source.symm ▸ mem_univ p),
      (congrArg (attachment S H a b) hp).symm.trans ((attachment_chart S H a b p).trans hq)⟩⟩

/-- The joint collar parametrization: its properness prevents doubled boundary limit points. -/
noncomputable def joint (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (p : Parameters) : M × H.Bar := (S.chart p, paired H a b p)

/-- The graph of the attaching map is exactly the image of its joint collar parameters. -/
theorem graph_eq_range (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    OpenGlue.graph (attachment S H a b) = range (joint S H a b) := by
  ext p
  exact (OpenGlue.inl_eq_inr_iff (e := attachment S H a b) (x := p.1) (y := p.2)).symm.trans
    ((core_eq_bar_iff S H a b p.1 p.2).trans (exists_congr fun _ ↦
      ⟨fun h ↦ Prod.ext h.1 h.2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩))

/-- Hausdorffness of the quotient forces the collar graph to be closed: it is the equalizer
of the two continuous inclusions. Thus a seam input cannot hide doubled collar limit points. -/
theorem isClosed_graph_of_t2Space (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    [T2Space (Space S H a b)] : IsClosed (OpenGlue.graph (attachment S H a b)) :=
  letI : T2Space (OpenGlue (attachment S H a b)) := inferInstanceAs (T2Space (Space S H a b))
  (show OpenGlue.graph (attachment S H a b) =
      {p : M × H.Bar | OpenGlue.inl (attachment S H a b) p.1 =
        OpenGlue.inr (attachment S H a b) p.2} from
    Set.ext fun _ ↦ OpenGlue.inl_eq_inr_iff.symm).symm ▸
      isClosed_eq (OpenGlue.continuous_inl.comp continuous_fst)
        (OpenGlue.continuous_inr.comp continuous_snd)

/-- Closedness of the joint collar image is exactly the missing Hausdorff condition. -/
theorem t2Space_iff_closed_joint [T2Space M] (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) : T2Space (Space S H a b) ↔ IsClosed (range (joint S H a b)) :=
  ⟨fun h ↦ letI := h; (graph_eq_range S H a b) ▸ isClosed_graph_of_t2Space S H a b,
    fun h ↦ OpenGlue.t2Space ((graph_eq_range S H a b).symm ▸ h)⟩

/-- Properness of the joint collar parameters is a sufficient Hausdorff certificate. -/
theorem isClosed_graph_of_proper (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (h : IsProperMap (joint S H a b)) : IsClosed (OpenGlue.graph (attachment S H a b)) :=
  (graph_eq_range S H a b).symm ▸ h.isClosed_range

/-- The one-bar attachment is Hausdorff when the joint collar parameters are proper.
Open embeddings on the two sides alone do not imply this condition. -/
theorem t2Space_of_proper [T2Space M] (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) (h : IsProperMap (joint S H a b)) : T2Space (Space S H a b) :=
  OpenGlue.t2Space (isClosed_graph_of_proper S H a b h)

/-- Hausdorffness can be checked separately on the two attaching pants. -/
theorem graph_eq_union (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    OpenGlue.graph (attachment S H a b) =
      range (fun p : Domain ↦ joint S H a b (Sum.inl p)) ∪
      range (fun p : Domain ↦ joint S H a b (Sum.inr p)) := by
  rw [graph_eq_range]
  exact (congrArg Set.range (Sum.elim_comp_inl_inr (joint S H a b))).symm.trans
    (Set.Sum.elim_range _ _)

/-- Separate properness certificates on the two pants imply Hausdorffness of the attachment. -/
theorem t2Space_of_proper_pants [T2Space M] (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ)
    (h₀ : IsProperMap (fun p : Domain ↦ joint S H a b (Sum.inl p)))
    (h₁ : IsProperMap (fun p : Domain ↦ joint S H a b (Sum.inr p))) :
    T2Space (Space S H a b) :=
  OpenGlue.t2Space ((graph_eq_union S H a b).symm ▸ h₀.isClosed_range.union h₁.isClosed_range)

/-- The two pieces cover the attachment. -/
theorem cover (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    range (OpenGlue.inl (attachment S H a b)) ∪
      range (OpenGlue.inr (attachment S H a b)) = univ :=
  OpenGlue.range_inl_union_range_inr

/-- The receiving piece meets the bar in precisely its prescribed seam collar images. -/
theorem core_preimage_bar (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    OpenGlue.inl (attachment S H a b) ⁻¹' range (OpenGlue.inr (attachment S H a b)) =
      S.chart.target :=
  OpenGlue.inl_preimage_range_inr.trans (attachment_source S H a b)

/-- Inside the bar, its intersection with the receiving piece is exactly the two pants collars. -/
theorem bar_preimage_core (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    OpenGlue.inr (attachment S H a b) ⁻¹' range (OpenGlue.inl (attachment S H a b)) =
      (H.barPantsCollar 0).target ∪ (H.barPantsCollar 1).target :=
  OpenGlue.inr_preimage_range_inl.trans (attachment_target S H a b)

/-- The overlap is nonempty, although it has two pants components. -/
theorem source_nonempty (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    (attachment S H a b).source.Nonempty := by
  simpa only [attachment_source, S.target_eq_range] using (Set.range_nonempty S.chart)

/-- Attaching both pants of a connected bar preserves preconnectedness of the receiving piece. -/
theorem preconnectedSpace [PreconnectedSpace M] (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) : PreconnectedSpace (Space S H a b) :=
  OpenGlue.preconnectedSpace (source_nonempty S H a b)

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : Type*} [TopologicalSpace J] [ChartedSpace J M]
  (I : ModelWithCorners ℝ E J)

/-- The attaching map is smooth in the native models, provided that seam inverse coordinates
are smooth. The concrete geometric seam marking remains an explicit input. -/
theorem attachment_smooth (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (hS : ContMDiffOn I model ∞ S.chart.symm S.chart.target) :
    ContMDiffOn I ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ∞ (attachment S H a b)
      (attachment S H a b).source := by
  simpa only [attachment, OpenPartialHomeomorph.coe_trans,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    pairedPartial_source, preimage_univ, inter_univ] using
    (pairedPartial_smooth H a b).comp_contMDiffOn hS

/-- The inverse attaching map is smooth in the native models when the seam parametrization is
smooth. This does not silently identify the two different four-dimensional model spaces. -/
theorem attachment_symm_smooth (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (hS : ContMDiff model I ∞ S.chart) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) I ∞ (attachment S H a b).symm
      (attachment S H a b).target :=
  hS.comp_contMDiffOn ((pairedPartial_symm_smooth H a b).mono inter_subset_left)

end Smooth

/-- The first attachment into the actual bundle-and-corner space of Route B.
Its seam pair must be constructed in `OSpace`, with the paper's normal and slope conventions. -/
abbrev AttachToO (S : SeamPair OSpace) (H : KnotBarPiece) (a b : Fin 2 → ℤ) := Space S H a b

end ExoticS4.KnotBar.BarAttachment
