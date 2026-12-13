module

public import ExoticS4.Paper.Manifold.ProductBarPlanePolar
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import all ExoticS4.Paper.Manifold.ProductBarPlaneBand
import all ExoticS4.Paper.Manifold.ProductBarPlanePolar

/-! # Smoothness across the two cuts in the external annulus of bar 45

The two rescaled parametrizations agree with a single polar coordinate
on neighborhoods of both boundary circles of the annulus (X l.649–656,
1619–1624).
-/

public noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane.Coordinates

variable (d : Coordinates)

local notation "E" => externalCuffCollar

/-- Given compatible sheet and annulus coordinates, define the planar
coordinate on the surface cut along the two self circles (X l.649–656,
1619–1624). -/
def coord (x : RoundedBoundary) : ℂ := by
  classical
  exact if x ∈ d.band then d.polar (externalCuffCollar.symm x)
    else if x ∈ sheet true then d.k * d.p true x else (d.k * d.p false x)⁻¹

theorem coord_band (p : Circle × ℝ) (hp : |p.2| ≤ d.a) :
    d.coord (E p) = d.polar p := by
  rw [coord, ite_eq_left ((d.mem_band p.1 p.2).mpr hp)]
  exact congrArg d.polar (externalCuffCollar.left_inv (by simp))

theorem coord_sheet {b : Bool} {x} (hx : x ∈ sheet b) (hb : x ∉ d.band) :
    d.coord x = side b (d.k * d.p b x) := by
  rw [coord, ite_eq_right hb]
  cases b
  · rw [ite_eq_right (fun h => disjoint_left.mp sheets_disjoint h hx)]
    rfl
  · rw [ite_eq_left hx]
    rfl

private theorem coord_local_sheet {b : Bool} {x} (hx : x ∈ sheet b) (hb : x ∉ d.band) :
    IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ d.coord x := by
  have hk : (d.k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d.hk.ne'
  have hp := (d.p b).isLocalDiffeomorphAt _ _ _ ((d.source b).symm ▸ hx)
  have hs := (scale d.k hk).isLocalDiffeomorph (d.p b x)
  have hi := side_local b (mul_ne_zero hk (d.map_sheet _ hx).1)
  have h := IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp
    (hf := hp) (hg := hs)) (hg := hi)
  apply h.congr_of_eventuallyEq
  filter_upwards [(roundedPantsChart b).open_source.mem_nhds hx,
    d.band_closed.isOpen_compl.mem_nhds hb] with y hy hyb
  exact d.coord_sheet hy hyb

private theorem coord_local_polar (p : Circle × ℝ) (hp : |p.2| ≤ d.a) :
    ∀ᶠ q in 𝓝 p, d.coord (E q) = d.polar q := by
  rcases p with ⟨u, s⟩
  change |s| ≤ d.a at hp
  rcases hp.eq_or_lt with h | h
  · rcases (abs_eq d.ha.le).mp h with rfl | rfl
    · have ht : Tendsto Prod.snd (𝓝 (u, d.a)) (𝓝 d.a) := continuous_snd.tendsto _
      filter_upwards [ht.eventually (d.match_polar true), ht.eventually (Ioi_mem_nhds d.ha)]
        with q he hq
      by_cases hb : |q.2| ≤ d.a
      · exact d.coord_band q hb
      · have hq' : E q ∈ sheet true := waist_mem true q.1 hq
        rw [d.coord_sheet hq' (mt (d.mem_band q.1 q.2).mp hb)]
        exact he _
    · have ht : Tendsto (fun q : Circle × ℝ => -q.2) (𝓝 (u, -d.a)) (𝓝 d.a) := by
        have hh := continuous_snd.neg.tendsto (u, -d.a)
        simp only [Pi.neg_apply, neg_neg] at hh
        exact hh
      filter_upwards [ht.eventually (d.match_polar false), ht.eventually (Ioi_mem_nhds d.ha)]
        with q he hq
      by_cases hb : |q.2| ≤ d.a
      · exact d.coord_band q hb
      · have hq' : E q ∈ sheet false := by simpa [waist] using waist_mem false q.1⁻¹ hq
        rw [d.coord_sheet hq' (mt (d.mem_band q.1 q.2).mp hb)]
        simpa [waist] using he q.1⁻¹
  · have ht : Tendsto (fun q : Circle × ℝ => |q.2|) (𝓝 (u, s)) (𝓝 |s|) :=
      continuous_snd.abs.tendsto _
    filter_upwards [ht.eventually (Iio_mem_nhds h)] with q hq
    exact d.coord_band q (le_of_lt hq)

private theorem coord_local_band {x} (hx : x ∈ d.band) :
    IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ d.coord x := by
  obtain ⟨p, ⟨_, hp⟩, rfl⟩ := hx
  have he := externalCuffCollar.map_source (x := p) (by simp)
  have h := externalCuffCollar.symm.isLocalDiffeomorphAt _ _ _ he
  apply (IsLocalDiffeomorphAt.comp (hf := h) (hg := d.polar_local _)).congr_of_eventuallyEq
  have ht := h.contMDiffAt.continuousAt.tendsto
  rw [show externalCuffCollar.symm (E p) = p from externalCuffCollar.left_inv (by simp)] at ht
  filter_upwards [ht.eventually (d.coord_local_polar p (abs_le.mpr hp)),
    externalCuffCollar.open_target.mem_nhds he] with y hy hyt
  rwa [show E (externalCuffCollar.symm y) = y from externalCuffCollar.right_inv hyt] at hy

theorem local_coord : IsLocalDiffeomorphOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ d.coord cut := by
  rintro ⟨x, hx⟩
  by_cases hb : x ∈ d.band
  · exact d.coord_local_band hb
  rcases (d.cases_cut hx).resolve_left hb with h | h <;> exact d.coord_local_sheet h hb

end ExoticS4.KnotBar.ProductBar.Plane.Coordinates
