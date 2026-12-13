module

public import ExoticS4.Paper.Manifold.ProductBarPlanePosition
public import ExoticS4.Paper.Manifold.ProductBarPlaneInfinity
import all ExoticS4.Paper.Manifold.ProductBarPlanePosition
import all Mathlib.Geometry.Manifold.Diffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # A planar parametrization adapted to the marked circle

The normalized coordinate puts the old third cuff in an annulus about
the unit circle. In each of the two complementary disks, using inversion
for the exterior, the punctures are at zero and the same positive real
number. The two punctures belong to opposite self cuffs (X l.1619–1624).
-/

public noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

open ThetaBand

/-- Side of self cuff `b` incident to the component indexed by `i`
(X l.1619–1624). -/
@[expose] def sign (i b : Bool) := if b then upperSign i else i

theorem sign_bijective (b : Bool) : Function.Bijective (fun i => sign i b) := by
  cases b
  · exact Function.bijective_id
  · exact ⟨upperSign_injective, upperSign_surjective⟩

/-- Position of the two self punctures in a unit disk after using the
reciprocal coordinate for the exterior (X l.1619–1624). -/
@[expose] def point (r : ℝ) (i b : Bool) : ℂ := if b = i then 0 else r

/-- The parametrization after moving the punctures relative to the marked
circle (X l.649–656, 1619–1624). -/
structure MarkedPlane where
  /-- The four-punctured sphere in the plane after placing the ends (X l.1619–1624). -/
  p : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) RoundedBoundary ℂ ∞
  /-- The smaller nonzero puncture radius (X l.1619–1624). -/
  r : ℝ
  pos : 0 < r
  small : r < Real.exp (-2)
  source : p.source = cut
  target : p.target = region r
  cuff : ∀ u, r < ‖p (smoothThetaCuff u)‖ ∧ ‖p (smoothThetaCuff u)‖ < r⁻¹
  ends : ∀ i b, AtEnd (side i ∘ p) b (sign i b) (point r i b)

private theorem region_iff_upper (d : Coordinates) (z : ℂ) :
    z ∈ region d.k ↔ (z ≠ d.upper true ∧ z ≠ d.upper false ∧ z ≠ (d.k : ℂ)⁻¹) := by
  rw [mem_region]
  have h : upperSign true ≠ upperSign false := upper_side_ne
  unfold Coordinates.upper
  cases he : upperSign true <;> cases hf : upperSign false <;> simp_all
  tauto

private theorem transfer_target (d : Coordinates) {r : ℝ}
    (σ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (h0 : σ (d.upper true) = 0)
    (h1 : σ (d.upper false) = (r : ℂ)⁻¹) (h2 : σ (d.k : ℂ)⁻¹ = r) :
    (d.plane.trans σ.toPartialDiffeomorph).target = region r := by
  have he (z : ℂ) : σ z ∈ region r ↔ z ∈ region d.k := by
    rw [mem_region, region_iff_upper, ← h0, ← h1, ← h2]
    have hh (x y : ℂ) : σ x = σ y ↔ x = y := σ.injective.eq_iff
    simp only [Ne, hh]
    tauto
  ext z
  change z ∈ Set.univ ∩ σ.symm ⁻¹' d.plane.target ↔ _
  rw [univ_inter, mem_preimage, d.plane_target, ← he, σ.apply_symm_apply]

private theorem transfer_ends (d : Coordinates) {r : ℝ} (hr : 0 < r)
    (ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hψ : ψ 0 = 0)
    (hB : ψ ((d.k : ℂ)⁻¹ - d.upper true) = r)
    (hA : ψ (d.upper false - d.upper true) = (r : ℂ)⁻¹)
    {R : ℝ} (hR : ∀ z, R < ‖z‖ → ψ z = z) (i b : Bool) :
    AtEnd (fun x => side i (ψ (d.plane x - d.upper true))) b (sign i b) (point r i b) := by
  let σ := (shift (d.upper true)).symm.trans ψ
  have hu (s) : AtEnd (fun x => ψ (d.plane x - d.upper true)) true (upperSign s)
      (ψ (d.upper s - d.upper true)) :=
    (d.upper_end (upperSign s)).comp (σ.isLocalDiffeomorph _)
  cases i <;> cases b
  · have hn (x) (hx : x ∈ cut) := (d.plane_mem hx).1
    have ha (x) (hx : x ∈ cut) := d.plane_ne_upper hx true
    have h := d.lower_infinite_end.translate hn ha
    exact h.compact_change (fun x hx => sub_ne_zero.mpr (ha x hx)) hR
  · have h := hu false
    rw [hA] at h
    have h' := h.inv (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'))
    rw [inv_inv] at h'
    exact h'
  · have h := d.lower_finite_end.comp (σ.isLocalDiffeomorph _)
    change AtEnd _ _ _ (ψ ((d.k : ℂ)⁻¹ - d.upper true)) at h
    rw [hB] at h
    exact h
  · have h := hu true
    rw [sub_self, hψ] at h
    exact h

/-- On the twice-cut surface of bar 45 the third circle lies in the
annulus between the two normalized nonzero punctures, with the correct
pairing of ends at zero and infinity (X l.1619–1624). -/
theorem exists_marked_plane : Nonempty MarkedPlane := by
  obtain ⟨d⟩ := exists_coordinates
  obtain ⟨r, hr, hr', ψ, hψ, hB, hA, he, R, hR⟩ := d.position
  let σ := (shift (d.upper true)).symm.trans ψ
  have h0 : σ (d.upper true) = 0 := by
    change ψ (d.upper true - d.upper true) = 0
    rw [sub_self, hψ]
  refine ⟨⟨d.plane.trans σ.toPartialDiffeomorph, r, hr, hr', ?_,
    transfer_target d σ h0 hA hB, he, transfer_ends d hr ψ hψ hB hA hR⟩⟩
  rw [PartialDiffeomorph.trans_source]
  change d.plane.source ∩ d.plane ⁻¹' univ = _
  rw [d.plane_source, preimage_univ, inter_univ]

end ExoticS4.KnotBar.ProductBar.Plane
