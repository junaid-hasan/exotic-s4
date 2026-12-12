import ExoticS4.Paper.Manifold.SatellitePhysicalPolarCollar

/-!
# Parametrizing the signed exterior collar by its logarithmic radius

The radius of the uncollapsed sector gives a signed depth affine in its
distance from the slit. The logarithmic and ordinary reciprocal radii enter
the two polar parametrizations separately. This computes coordinates for the
three-annulus marking in X (2.2), lines 652–656, and the knot-bar exterior in
X §2.4, (2.6), lines 864–883. Smooth compatibility with the compact-bar atlas
remains a separate comparison.
-/

open Filter Metric Set Topology NormedSpace
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open DrilledTube CornerRounding SectorCollapse

open private magnitude magnitude_cont magnitude_lo magnitude_strict
  from ExoticS4.Paper.Manifold.SatelliteSectorRadialInverse

/-- The collapsed logarithmic radius as a real function of the physical
direction and radius (X l.652–656, 864–883). -/
abbrev collapsedLogRadius (v : SectorRim) (r : ℝ) : ℝ := magnitude v r

@[simp]
theorem collapsedLogRadius_one (v : SectorRim) : collapsedLogRadius v 1 = 0 :=
  magnitude_lo v

/-- The collapsed logarithmic radius increases strictly up to and including
the slit endpoint (X l.652–656, 864–883). -/
theorem collapsedLogRadius_strictMonoOn (v : SectorRim) :
    StrictMonoOn (collapsedLogRadius v) (Icc 1 (6 / 5)) :=
  magnitude_strict v

private theorem collapsedLogRadius_continuous :
    Continuous (fun q : SectorRim × ℝ ↦ collapsedLogRadius q.1 q.2) :=
  magnitude_cont

private theorem collapsedLogRadius_pos (v : SectorRim) (r : SectorDepth) (hr : 1 < r.val) :
    0 < collapsedLogRadius v r.val := by
  have h := collapsedLogRadius_strictMonoOn v (by norm_num : (1 : ℝ) ∈ Icc 1 (6 / 5))
    r.property hr
  rwa [collapsedLogRadius_one] at h

private theorem sectorMap_zero : sectorMap 0 = 1 := by simp [sectorMap]

/-- The ordinary reciprocal planar coordinate associated to the logarithmic
direction and the physical radius (X l.652–656, 864–883). -/
def sectorReciprocal (v : SectorRim) (r : ℝ) : ℂ :=
  1 - sectorMap (collapsedLogRadius v r • v.val)

private theorem sectorReciprocal_continuous :
    Continuous (fun q : SectorRim × ℝ ↦ sectorReciprocal q.1 q.2) :=
  continuous_const.sub (sector_cont.comp (collapsedLogRadius_continuous.smul
    (continuous_subtypeVal.comp continuous_fst)))

@[simp]
theorem sectorReciprocal_one (v : SectorRim) : sectorReciprocal v 1 = 0 := by
  rw [sectorReciprocal, collapsedLogRadius_one, zero_smul, sectorMap_zero, sub_self]

/-- Both radii are below two thirds on one closed radial interval starting at
the slit, uniformly in the direction (X l.652–656, 864–883). -/
theorem exists_uniform_sectorReciprocal_bound :
    ∃ R : ℝ, 1 < R ∧ R ≤ 6 / 5 ∧ ∀ (v : SectorRim) (r : ℝ), r ∈ Icc 1 R →
      collapsedLogRadius v r < 2 / 3 ∧ ‖sectorReciprocal v r‖ < 2 / 3 := by
  let U := {q : SectorRim × ℝ | collapsedLogRadius q.1 q.2 < 2 / 3 ∧
    ‖sectorReciprocal q.1 q.2‖ < 2 / 3}
  have hU : IsOpen U := (isOpen_lt collapsedLogRadius_continuous continuous_const).inter
    (isOpen_lt sectorReciprocal_continuous.norm continuous_const)
  have hc : (univ : Set SectorRim) ×ˢ ({1} : Set ℝ) ⊆ U := by
    rintro ⟨v,r⟩ ⟨_,hr⟩
    have he : r = 1 := mem_singleton_iff.mp hr
    subst r
    simp [U]
  obtain ⟨W,V,_,hV,hW,h1,hWV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU hc
  have h1V : (1 : ℝ) ∈ V := h1 (mem_singleton _)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h1V)
  let R := min (6 / 5 : ℝ) (1 + δ / 2)
  have hR : 1 < R := lt_min (by norm_num) (by linarith)
  refine ⟨R,hR,min_le_left _ _,?_⟩
  intro v r hr
  have hup : r ≤ 1 + δ / 2 := hr.2.trans (min_le_right _ _)
  have hball : r ∈ Metric.ball 1 δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith
  have hm : (v,r) ∈ U := hWV ⟨hW (mem_univ v),hsub hball⟩
  exact hm

private def signedLevel (b : Bool) (x : ℝ) : ℝ := if b then x else -x

private theorem abs_signedLevel (b : Bool) {x : ℝ} (h : 0 ≤ x) :
    |signedLevel b x| = x := by cases b <;> simp [signedLevel,abs_of_nonneg h]

private theorem signedLevel_nonzero (b : Bool) {x : ℝ} (h : 0 < x) :
    signedLevel b x ≠ 0 := by cases b <;> simp [signedLevel,h.ne']

private theorem signedLevel_side (b : Bool) {x : ℝ} (h : 0 < x) :
    decide (0 < signedLevel b x) = b := by cases b <;> simp [signedLevel,h,h.le]

private def inversePolarRadius (x : ℝ) : ℝ := x / (2 - 3 * x)

private theorem inversePolarRadius_nonneg {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 2 / 3) :
    0 ≤ inversePolarRadius x := div_nonneg h₀ (by linarith)

private theorem inversePolarRadius_pos {x : ℝ} (h₀ : 0 < x) (h₁ : x < 2 / 3) :
    0 < inversePolarRadius x := div_pos h₀ (by linarith)

private theorem inversePolarRadius_strict :
    StrictMonoOn inversePolarRadius (Iio (2 / 3)) := by
  intro x hx y hy hxy
  change x / (2 - 3*x) < y / (2 - 3*y)
  rw [div_lt_div_iff₀ (by linarith [show x < 2 / 3 from hx])
    (by linarith [show y < 2 / 3 from hy])]
  nlinarith

open private rad rad_lt rad_nonneg from ExoticS4.Paper.Manifold.SatellitePhysicalPolarCollar

private theorem rad_signed_inverse (b : Bool) {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 2 / 3) :
    rad (signedLevel b (inversePolarRadius x)) = x := by
  unfold rad
  rw [abs_signedLevel b (inversePolarRadius_nonneg h₀ h₁)]
  unfold inversePolarRadius
  have hd : 2 - 3 * x ≠ 0 := by linarith
  have hden : 1 + 3 * (x / (2 - 3 * x)) = 2 / (2 - 3 * x) := by
    apply (eq_div_iff hd).mpr
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd]
    ring
  rw [hden, div_eq_iff (div_ne_zero (by norm_num) hd)]
  ring

/-- The signed input whose old scalar polar-radius law gives the collapsed
logarithmic radius (X l.652–656, 864–883). -/
def collapsedLogLevel (b : Bool) (v : SectorRim) (r : ℝ) : ℝ :=
  signedLevel b (inversePolarRadius (collapsedLogRadius v r))

/-- The signed logarithmic reparametrization is continuous on every region
where the radius is below two thirds (X l.652–656, 864–883). -/
theorem continuousOn_collapsedLogLevel (b : Bool) :
    ContinuousOn (fun q : SectorRim × ℝ ↦ collapsedLogLevel b q.1 q.2)
      {q | collapsedLogRadius q.1 q.2 < 2 / 3} := by
  have h : ContinuousOn
      (fun q : SectorRim × ℝ ↦ inversePolarRadius (collapsedLogRadius q.1 q.2))
      {q | collapsedLogRadius q.1 q.2 < 2 / 3} := by
    unfold inversePolarRadius
    exact collapsedLogRadius_continuous.continuousOn.div
      (continuous_const.sub (continuous_const.mul collapsedLogRadius_continuous)).continuousOn
      (fun q hq ↦ by linarith [show collapsedLogRadius q.1 q.2 < 2 / 3 from hq])
  cases b
  · exact h.neg
  · exact h

@[simp]
theorem collapsedLogLevel_one (b : Bool) (v : SectorRim) : collapsedLogLevel b v 1 = 0 := by
  cases b <;> simp [collapsedLogLevel, signedLevel, inversePolarRadius]

/-- Given `R ≤ 6/5` and collapsed radii below `2/3` on `[1, R]`, the signed
logarithmic input increases with the radius on the positive side and decreases
with the radius on the negative side, including the cuff
(X l.652–656, 864–883). -/
theorem collapsedLogLevel_strict_mono (v : SectorRim) {R : ℝ} (hR : R ≤ 6 / 5)
    (hsmall : ∀ r ∈ Icc 1 R, collapsedLogRadius v r < 2 / 3) :
    StrictMonoOn (collapsedLogLevel true v) (Icc 1 R) ∧
      StrictAntiOn (collapsedLogLevel false v) (Icc 1 R) := by
  have hh : StrictMonoOn (fun r ↦ inversePolarRadius (collapsedLogRadius v r)) (Icc 1 R) := by
    intro x hx y hy hxy
    exact inversePolarRadius_strict (hsmall _ hx) (hsmall _ hy)
      (collapsedLogRadius_strictMonoOn v ⟨hx.1,hx.2.trans hR⟩ ⟨hy.1,hy.2.trans hR⟩ hxy)
  exact ⟨hh, fun x hx y hy hxy ↦ neg_lt_neg (hh hx hy hxy)⟩

/-- Recover physical sector direction and radius from a signed level whose
polar-radius law is interpreted in logarithmic coordinates (X l.652–656, 864–883). -/
def sectorLift (v : SectorRim) (t : ℝ) : SectorRim × SectorDepth :=
  sectorRadialHomeomorph.symm (v,⟨rad t,rad_nonneg t,(rad_lt t).le.trans (by norm_num)⟩)

/-- Given a collapsed logarithmic radius below `2/3`, the signed level has
exactly the original direction and radius under the sector radial inverse (X l.652–656, 864–883). -/
theorem sectorLift_collapsedLogLevel (b : Bool) (v : SectorRim) (r : SectorDepth)
    (hr : collapsedLogRadius v r.val < 2 / 3) :
    sectorLift v (collapsedLogLevel b v r.val) = (v,r) := by
  apply sectorRadialHomeomorph.injective
  change sectorRadialHomeomorph (sectorRadialHomeomorph.symm _) = _
  rw [sectorRadialHomeomorph.apply_symm_apply]
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [sectorRadialHomeomorph_apply]
  exact rad_signed_inverse b (sectorRadialHomeomorph (v,r)).2.property.1 hr

/-- The signed radial depth corresponding to the radius before collapse is
affine in the radius, with zero at the physical slit (X l.652–656, 864–883). -/
def signedRadialDepth (b : Bool) (r : SectorDepth) : SignedSectorDepth :=
  ⟨signedLevel b (r.val - 1), by
    have h₀ := r.property.1
    have h₁ := r.property.2
    cases b <;> simp only [signedLevel, Bool.false_eq_true, ite_false, ite_true] <;>
      exact ⟨by linarith, by linarith⟩⟩

/-- The signed radial depth, expressed directly in the physical radius
(X l.652–656, 864–883). -/
theorem signedRadialDepth_val (b : Bool) (r : SectorDepth) :
    (signedRadialDepth b r).val = if b then r.val - 1 else 1 - r.val := by
  cases b <;> simp [signedRadialDepth, signedLevel, neg_sub]

/-- Given a collapsed logarithmic radius below `2/3`, computing the signed
radial depth gives exactly the affine function of the original radius (X l.652–656, 864–883). -/
theorem signedRadialDepth_sectorLift (b : Bool) (v : SectorRim) (r : SectorDepth)
    (hr : collapsedLogRadius v r.val < 2 / 3) :
    (signedRadialDepth b (sectorLift v (collapsedLogLevel b v r.val)).2).val =
      if b then r.val - 1 else 1 - r.val := by
  rw [sectorLift_collapsedLogLevel b v r hr, signedRadialDepth_val]


private theorem norm_collapsedLogRay (v : SectorRim) (r : SectorDepth) :
    ‖collapsedLogRadius v r.val • v.val‖ = collapsedLogRadius v r.val := by
  have hn := (sectorRadialHomeomorph (v,r)).2.property.1
  change 0 ≤ collapsedLogRadius v r.val at hn
  rw [norm_smul, Real.norm_of_nonneg hn, mem_sphere_zero_iff_norm.mp v.property, mul_one]

private theorem sectorReciprocal_ne_zero (v : SectorRim) (r : SectorDepth) (hr : 1 < r.val) :
    sectorReciprocal v r.val ≠ 0 := by
  intro he
  have hs : sectorMap (collapsedLogRadius v r.val • v.val) = sectorMap 0 :=
    (sub_eq_zero.mp he).symm.trans sectorMap_zero.symm
  have hnorm : ‖collapsedLogRadius v r.val • v.val‖ ≤ 6 / 5 := by
    rw [norm_collapsedLogRay]
    exact (sectorRadialHomeomorph (v,r)).2.property.2
  have hn := congrArg sectorRead hs
  rw [sectorRead_sectorMap hnorm, sectorRead_sectorMap (by norm_num)] at hn
  have hd := congrArg norm hn
  rw [norm_collapsedLogRay, norm_zero] at hd
  exact (collapsedLogRadius_pos v r hr).ne' hd

private def sectorReciprocalPhase (v : SectorRim) (r : SectorDepth) : Circle :=
  if h : sectorReciprocal v r.val = 0 then polarRim.symm v
  else ⟨NormedSpace.normalize (sectorReciprocal v r.val),
    mem_sphere_zero_iff_norm.mpr (norm_normalize h)⟩

private theorem abs_mul_sectorReciprocalPhase (v : SectorRim) (r : SectorDepth) (hr : 1 < r.val) :
    (‖sectorReciprocal v r.val‖ : ℂ) * (sectorReciprocalPhase v r : ℂ) =
      sectorReciprocal v r.val := by
  have he : sectorReciprocalPhase v r =
      ⟨NormedSpace.normalize (sectorReciprocal v r.val),
        mem_sphere_zero_iff_norm.mpr (norm_normalize (sectorReciprocal_ne_zero v r hr))⟩ :=
    dite_eq_right (sectorReciprocal_ne_zero v r hr)
  rw [he]
  exact Complex.real_smul.symm.trans (norm_smul_normalize _)

/-- The input of the ordinary physical polar collar. Its radius is the norm
of the reciprocal planar coordinate obtained from the logarithmic ray; the
positive side uses the inverse phase (X l.652–656, 864–883). -/
def sectorPolarInput (b : Bool) (v : SectorRim) (r : SectorDepth) : Circle × ℝ :=
  (if b then (sectorReciprocalPhase v r)⁻¹ else sectorReciprocalPhase v r,
    signedLevel b (inversePolarRadius ‖sectorReciprocal v r.val‖))

open private collapsedBand collapsedBand_pos
  from ExoticS4.Paper.Manifold.SatellitePhysicalPolarLimit
open private polarBand polarBand_zero zeroPolar
  from ExoticS4.Paper.Manifold.SatellitePhysicalPolarCollar

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- Given an ordinary reciprocal radius below `2/3`, the physical collar at
the converted input places the exact logarithmic sector point, including
the zero section
(X l.652–656, 864–883). -/
theorem polarCollar_sectorPolarInput (s : I) (b : Bool) (v : SectorRim) (r : SectorDepth)
    (hsmall : ‖sectorReciprocal v r.val‖ < 2 / 3) :
    polarCollar p hp n s (sectorPolarInput b v r) =
      physicalAmbient p hp n s (closedSectorBand p hp n b (v,r)) := by
  rcases r.property.1.eq_or_lt with he | hr
  · have h : r = ⟨1,by norm_num⟩ := Subtype.ext he.symm
    subst r
    have hc : sectorReciprocal v (⟨1,by norm_num⟩ : SectorDepth).val = 0 := sectorReciprocal_one v
    have hphase : sectorReciprocalPhase v ⟨1,by norm_num⟩ = polarRim.symm v :=
      dite_eq_left hc
    simp only [sectorPolarInput,hphase,hc,norm_zero,inversePolarRadius,zero_div,
      signedLevel,neg_zero,ite_self]
    change polarBand p hp n s (_,0) = physicalAmbient p hp n s (sectorSlit p hp n b v)
    rw [polarBand_zero]
    cases b
    · simp [zeroPolar]
    · simpa only [ite_true, inv_inv, Homeomorph.apply_symm_apply, zeroPolar] using
        (polarSlit_opposite p hp n s ((polarRim.symm v)⁻¹)).symm
  · let d := (sectorRadialHomeomorph (v,r)).2
    have hd : 0 < d.val := collapsedLogRadius_pos v r hr
    let q := physicalAmbient p hp n s (closedSectorBand p hp n b (v,r))
    have hq : collapsedBand p hp n s b (v,d) = q := by
      change physicalAmbient p hp n s (closedSectorBand p hp n b
        (sectorRadialHomeomorph.symm (sectorRadialHomeomorph (v,r)))) = q
      rw [sectorRadialHomeomorph.symm_apply_apply]
    have hread := collapsedBand_pos p hp n s b v d hd
    change collapsedBand p hp n s b (v,d) ∈ (roundedChart p hp n s b).source ∧
      sectorRead (1-(roundedChart p hp n s b (collapsedBand p hp n s b (v,d)))⁻¹) =
        d.val • v.val at hread
    rw [hq] at hread
    let C := roundedChart p hp n s b
    have hC : C q ∈ PantsShear.pants := by
      rw [← roundedChart_target p hp n s b]
      exact C.map_source hread.1
    have hleft : 1 - (C q)⁻¹ ≠ 0 := fun h ↦
      hC.2 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
    have hnorm : ‖d.val • v.val‖ ≤ 6 / 5 := by
      change ‖collapsedLogRadius v r.val • v.val‖ ≤ 6 / 5
      rw [norm_collapsedLogRay]
      exact d.property.2
    have heq : (C q)⁻¹ = sectorReciprocal v r.val := by
      have hh := sectorRead_injOn hleft (sectorMap_ne_zero _) (hread.2.trans
        (sectorRead_sectorMap hnorm).symm)
      change 1 - (C q)⁻¹ = sectorMap (collapsedLogRadius v r.val • v.val) at hh
      unfold sectorReciprocal
      linear_combination -hh
    have hphase : (‖sectorReciprocal v r.val‖ : ℂ) * (sectorReciprocalPhase v r : ℂ) =
        sectorReciprocal v r.val := abs_mul_sectorReciprocalPhase v r hr
    let t := (sectorPolarInput b v r).2
    have hrad : rad t = ‖sectorReciprocal v r.val‖ := rad_signed_inverse b (norm_nonneg _) hsmall
    have hpos : 0 < inversePolarRadius ‖sectorReciprocal v r.val‖ :=
      inversePolarRadius_pos (norm_pos_iff.mpr (sectorReciprocal_ne_zero v r hr)) hsmall
    have ht : t ≠ 0 := signedLevel_nonzero b hpos
    have hside : decide (0 < t) = b := signedLevel_side b hpos
    have hangle :
        (if 0 < t then (sectorPolarInput b v r).1⁻¹ else (sectorPolarInput b v r).1) =
          sectorReciprocalPhase v r := by
      change decide (0 < t) = b at hside
      cases b
      · have ht' : ¬ 0 < t := of_decide_eq_false hside
        simp [sectorPolarInput, ht']
      · have ht' : 0 < t := of_decide_eq_true hside
        simp [sectorPolarInput, ht']
    change polarCollar p hp n s ((sectorPolarInput b v r).1,t) = q
    rw [polarCollar_apply_ne_zero p hp n s _ ht, hside]
    have hrad' : 2 * |t| / (1 + 3 * |t|) = ‖sectorReciprocal v r.val‖ := hrad
    rw [hrad', hangle, hphase, ← heq, inv_inv]
    exact C.left_inv hread.1

/-- Given ordinary reciprocal radii below `2/3` on the closed band of radii
at most `R`, the polar inputs vary continuously jointly in direction and
radius through the cuff
(X l.652–656, 864–883). -/
theorem continuousOn_sectorPolarInput (b : Bool) {R : ℝ}
    (hsmall : ∀ (v : SectorRim) (r : SectorDepth), r.val ≤ R →
      ‖sectorReciprocal v r.val‖ < 2 / 3) :
    ContinuousOn (fun a : SectorRim × SectorDepth ↦ sectorPolarInput b a.1 a.2)
      {a | a.2.val ≤ R} := by
  let s : I := 0
  let p : ℕ := 1
  let hp : Odd p := by simp [p]
  let n : ℤ := 0
  let C := polarCollar p hp n s
  let f := (physicalAmbient p hp n s).toContinuousMap.comp (closedSectorBand p hp n b)
  have he (x : SectorRim × SectorDepth) (hx : x.2.val ≤ R) :
      C (sectorPolarInput b x.1 x.2) = f x :=
    polarCollar_sectorPolarInput p hp n s b x.1 x.2 (hsmall _ _ hx)
  have hc (x : SectorRim × SectorDepth) : sectorPolarInput b x.1 x.2 ∈ C.source := by
    change sectorPolarInput b x.1 x.2 ∈ (polarCollar p hp n s).source
    rw [polarCollar_source]
    exact mem_univ _
  have hm : MapsTo f {a | a.2.val ≤ R} C.target := by
    intro x hx
    rw [← he x hx]
    exact C.map_source (hc x)
  refine (C.symm.continuousOn.comp f.continuous.continuousOn hm).congr ?_
  intro x hx
  change sectorPolarInput b x.1 x.2 = C.symm (f x)
  rw [← he x hx, C.left_inv (hc x)]

/-- The direction of each side from the common signed sector direction
(X l.652–656, 864–883). -/
def signedSectorDirection (b : Bool) (v : SectorRim) : SectorRim :=
  if b then reflectSector v else v

open private radius from ExoticS4.Paper.Manifold.SatelliteSectorSignedBand

/-- The signed band at the affine depth uses the original radius and
the side's reflected direction on the positive side (X l.652–656, 864–883). -/
theorem signedSectorBand_signedRadialDepth (b : Bool) (v : SectorRim) (r : SectorDepth) :
    signedSectorBand p hp n (v,signedRadialDepth b r) =
      closedSectorBand p hp n b (signedSectorDirection b v,r) := by
  have hn : (0 : ℝ) ≤ r.val - 1 := sub_nonneg.mpr r.property.1
  have hr : radius (signedRadialDepth b r) = r := by
    apply Subtype.ext
    change 1 + |signedLevel b (r.val - 1)| = r.val
    rw [abs_signedLevel b hn]
    ring
  change (if (signedRadialDepth b r).val ≤ 0 then
    closedSectorBand p hp n false (v,radius (signedRadialDepth b r))
    else closedSectorBand p hp n true (reflectSector v,radius (signedRadialDepth b r))) = _
  rw [hr]
  cases b
  · have h : (signedRadialDepth false r).val ≤ 0 := by
      change -(r.val - 1) ≤ 0
      linarith
    rw [ite_eq_left h]
    rfl
  · rcases r.property.1.eq_or_lt with he | hrgt
    · have h1 : r = ⟨1,by norm_num⟩ := Subtype.ext he.symm
      have h : (signedRadialDepth true r).val ≤ 0 := by
        change r.val - 1 ≤ 0
        linarith
      rw [ite_eq_left h, h1]
      exact (sectorSlit_reflect p hp n v).symm
    · have h : ¬ (signedRadialDepth true r).val ≤ 0 := by
        change ¬ r.val - 1 ≤ 0
        linarith
      rw [ite_eq_right h]
      rfl

/-- Given an ordinary reciprocal radius below `2/3`, the polar collar at the
converted input agrees with the signed logarithmic band at its affine radial
depth, with the original cuff
at zero (X l.652–656, 864–883). -/
theorem polarCollar_sectorPolarInput_signedRadialDepth (s : I) (b : Bool) (v : SectorRim)
    (r : SectorDepth) (hsmall : ‖sectorReciprocal (signedSectorDirection b v) r.val‖ < 2 / 3) :
    polarCollar p hp n s (sectorPolarInput b (signedSectorDirection b v) r) =
      physicalAmbient p hp n s (signedSectorBand p hp n (v,signedRadialDepth b r)) := by
  rw [polarCollar_sectorPolarInput p hp n s b _ r hsmall, signedSectorBand_signedRadialDepth]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
