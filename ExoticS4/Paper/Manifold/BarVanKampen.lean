module

/-
Marked groupoid van Kampen for the two-pants knot-bar attachment.
-/
public import ExoticS4.Paper.Manifold.BarAttachment
public import ExoticS4.Paper.Manifold.OpenGlueVanKampen

/-!
# Two overlap markings for a knot-bar attachment

Paper X l.652–656 attaches both pants of a knot bar, and l.718–732 uses their disconnected
overlap in groupoid van Kampen. We mark one point in each pants component of the actual
`BarAttachment.Space`. Path-connectedness of the pants parameters is proved, rather than
postulated. For a path-connected receiving space these two markings meet every component of
both pieces and of their intersection.

The receiving seam pair and certified `KnotBarPiece` remain explicit geometric inputs.
This theorem supplies a pushout, not yet the marked presentation of the whole exterior W.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology CategoryTheory Limits

namespace ExoticS4.KnotBar.BarAttachment

open BarPantsCollar

attribute [local instance] finrank_real_complex_fact'

/-- The planar pants parameters are path connected: they omit just two points of ℂ. -/
theorem isPathConnected_pants : IsPathConnected (pants : Set ℂ) := by
  convert Set.Countable.isPathConnected_compl_of_one_lt_rank (E := ℂ)
    (by norm_num [Complex.rank_real_complex])
    (Set.toFinite ({0, 1} : Set ℂ)).countable using 1
  ext z
  simp [pants, PantsShear.pants]

/-- Path connectedness of the actual collar parameter surface. -/
instance pantsPathConnected : PathConnectedSpace pants :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pants

/-- A connected smooth knot-bar interior is path connected, as is its circle product. -/
theorem barPathConnected (H : KnotBarPiece) : PathConnectedSpace H.Bar := by
  let : LocallyPathConnectedSpace H.space.carrier :=
    ChartedSpace.locallyPathConnectedSpace (ℂ × ℝ) H.space.carrier
  let : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  exact PathConnectedSpace.of_locallyPathConnectedSpace

variable {M : Type} [TopologicalSpace M]

/-- Collar parameters mapped into the actual attached space through the receiving piece. -/
noncomputable def overlapParam (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (p : Parameters) : Space S H a b := OpenGlue.inl (attachment S H a b) (S.chart p)

/-- The full disconnected overlap parametrization is continuous. -/
theorem continuous_overlapParam (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    Continuous (overlapParam S H a b) :=
  OpenGlue.continuous_inl.comp S.isOpenEmbedding.continuous

/-- Its image is exactly the intersection of the two geometric pieces. -/
theorem range_overlapParam (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    range (overlapParam S H a b) =
      OpenGlue.leftImage (attachment S H a b) ∩ OpenGlue.rightImage (attachment S H a b) := by
  rw [OpenGlue.range_inl_inter_range_inr, attachment_source, S.target_eq_range]
  change range (fun p : Parameters ↦ OpenGlue.inl (attachment S H a b) (S.chart p)) =
    OpenGlue.inl (attachment S H a b) '' range S.chart
  exact Set.range_comp' _ _

/-- The whole disjoint union of collars embeds openly into the attached space. -/
theorem isOpenEmbedding_overlapParam (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) : IsOpenEmbedding (overlapParam S H a b) := by
  change IsOpenEmbedding (fun p : Parameters ↦
    OpenGlue.inl (attachment S H a b) (S.chart p))
  exact (isOpenEmbedding_core S H a b).comp S.isOpenEmbedding

/-- The geometric overlap is homeomorphic to the full disjoint union of its two pants
parameter spaces, rather than to one connected collar. -/
noncomputable def overlapHomeomorph (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) : Parameters ≃ₜ
      ↥(OpenGlue.leftImage (attachment S H a b) ∩ OpenGlue.rightImage (attachment S H a b)) :=
  (isOpenEmbedding_overlapParam S H a b).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_overlapParam S H a b))

/-- Every collar parameter is a point of the actual overlap. -/
theorem overlapParam_mem (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (p : Parameters) : overlapParam S H a b p ∈
      OpenGlue.leftImage (attachment S H a b) ∩ OpenGlue.rightImage (attachment S H a b) :=
  range_overlapParam S H a b ▸ mem_range_self p

/-- A concrete parameter point, avoiding both omitted pants punctures. -/
noncomputable def markingParameter : Domain :=
  (1, (⟨2, by norm_num [pants, PantsShear.pants]⟩, 0))

/-- The marking on the first attaching pants. -/
noncomputable def leftMark (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    Space S H a b := overlapParam S H a b (Sum.inl markingParameter)

/-- The marking on the second attaching pants. -/
noncomputable def rightMark (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    Space S H a b := overlapParam S H a b (Sum.inr markingParameter)

/-- Two actual points of the attachment, one on each pants component (X l.718–732). -/
noncomputable def markings (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    Set (Space S H a b) := {leftMark S H a b, rightMark S H a b}

/-- The first marking can also be represented in the actual bar. -/
theorem leftMark_eq_bar (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    leftMark S H a b =
      OpenGlue.inr (attachment S H a b) (paired H a b (Sum.inl markingParameter)) := by
  exact (core_eq_bar_iff S H a b _ _).2 ⟨Sum.inl markingParameter, rfl, rfl⟩

/-- The two markings are distinct since the full collar parametrization is embedded. -/
theorem leftMark_ne_rightMark (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    leftMark S H a b ≠ rightMark S H a b := by
  intro h
  change OpenGlue.inl (attachment S H a b) (S.chart (Sum.inl markingParameter)) =
    OpenGlue.inl (attachment S H a b) (S.chart (Sum.inr markingParameter)) at h
  cases S.isOpenEmbedding.injective (OpenGlue.isOpenEmbedding_inl.injective h)

/-- Paths in either pants parameter space stay in the actual disconnected overlap. -/
theorem joinedIn_overlapParam (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (i : Domain → Parameters) (hi : Continuous i) (x y : Domain) :
    JoinedIn (OpenGlue.leftImage (attachment S H a b) ∩
      OpenGlue.rightImage (attachment S H a b))
      (overlapParam S H a b (i x)) (overlapParam S H a b (i y)) := by
  exact ⟨(PathConnectedSpace.joined x y).somePath.map
    ((continuous_overlapParam S H a b).comp hi),
    fun t ↦ overlapParam_mem S H a b (i ((PathConnectedSpace.joined x y).somePath t))⟩

/-- The two chosen markings meet every component of the overlap; neither pants is omitted. -/
theorem overlap_meets_markings (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    ∀ x ∈ OpenGlue.leftImage (attachment S H a b) ∩
      OpenGlue.rightImage (attachment S H a b),
      ∃ y ∈ markings S H a b,
        JoinedIn (OpenGlue.leftImage (attachment S H a b) ∩
          OpenGlue.rightImage (attachment S H a b)) x y := by
  intro x hx
  rw [← range_overlapParam S H a b] at hx
  obtain ⟨p, rfl⟩ := hx
  cases p with
  | inl p => exact ⟨leftMark S H a b, by simp [markings],
      joinedIn_overlapParam S H a b Sum.inl continuous_inl p markingParameter⟩
  | inr p => exact ⟨rightMark S H a b, by simp [markings],
      joinedIn_overlapParam S H a b Sum.inr continuous_inr p markingParameter⟩

/-- For a path-connected receiving piece, the two markings meet its image component. -/
theorem core_meets_markings [PathConnectedSpace M] (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) :
    ∀ x ∈ OpenGlue.leftImage (attachment S H a b), ∃ y ∈ markings S H a b,
      JoinedIn (OpenGlue.leftImage (attachment S H a b)) x y := by
  rintro x ⟨m, rfl⟩
  refine ⟨leftMark S H a b, by simp [markings], ?_⟩
  exact (isPathConnected_range (OpenGlue.continuous_inl (e := attachment S H a b))).joinedIn
    _ ⟨m, rfl⟩ _ ⟨S.chart (Sum.inl markingParameter), rfl⟩

/-- The bar is connected and locally path connected, so its image meets the first marking. -/
theorem bar_meets_markings (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    ∀ x ∈ OpenGlue.rightImage (attachment S H a b), ∃ y ∈ markings S H a b,
      JoinedIn (OpenGlue.rightImage (attachment S H a b)) x y := by
  let : PathConnectedSpace H.Bar := barPathConnected H
  rintro x ⟨m, rfl⟩
  refine ⟨leftMark S H a b, by simp [markings], ?_⟩
  rw [leftMark_eq_bar]
  exact (isPathConnected_range (OpenGlue.continuous_inr (e := attachment S H a b))).joinedIn
    _ ⟨m, rfl⟩ _ ⟨paired H a b (Sum.inl markingParameter), rfl⟩

/-- A two-pants bar attachment preserves path connectedness, so the marked theorem can be
applied again at the next attachment in `W = O ∪ bars` (paper X l.692–709, 718–732). -/
theorem pathConnectedSpace [PathConnectedSpace M] (S : SeamPair M) (H : KnotBarPiece)
    (a b : Fin 2 → ℤ) : PathConnectedSpace (Space S H a b) := by
  let : PathConnectedSpace H.Bar := barPathConnected H
  apply pathConnectedSpace_iff_univ.mpr
  change IsPathConnected (univ : Set (OpenGlue (attachment S H a b)))
  rw [← cover S H a b]
  exact (isPathConnected_range OpenGlue.continuous_inl).union
    (isPathConnected_range OpenGlue.continuous_inr)
    ⟨leftMark S H a b, overlapParam_mem S H a b (Sum.inl markingParameter)⟩

/-- Groupoid van Kampen for the actual two-pants attachment on its two explicit markings.
All three component-meeting conditions are proved here; the receiving space must be path
connected. The overlap may be disconnected (paper X l.718–732). -/
theorem isPushout_fundamentalGroupoidOn [PathConnectedSpace M]
    (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    IsPushout (C := Grpd.{0, 0})
      (Z := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' markings S H a b :
          Set ↥(OpenGlue.leftImage (attachment S H a b) ∩
            OpenGlue.rightImage (attachment S H a b)))))
      (X := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' markings S H a b : Set (OpenGlue.leftImage (attachment S H a b)))))
      (Y := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' markings S H a b : Set (OpenGlue.rightImage (attachment S H a b)))))
      (P := Grpd.of (TauCeti.FundamentalGroupoidOn (markings S H a b)))
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.inclusion inter_subset_left) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.inclusion inter_subset_right) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.subtypeVal (OpenGlue.leftImage (attachment S H a b))) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.subtypeVal (OpenGlue.rightImage (attachment S H a b))) fun _ h ↦ h) := by
  exact OpenGlue.isPushout_fundamentalGroupoidOn (attachment S H a b) (markings S H a b)
    (core_meets_markings S H a b) (bar_meets_markings S H a b)
    (overlap_meets_markings S H a b)

end ExoticS4.KnotBar.BarAttachment
