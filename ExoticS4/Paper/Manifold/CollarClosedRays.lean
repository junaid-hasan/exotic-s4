module

public import ExoticS4.Paper.Manifold.SeamBarAttachment

/-!
# Closed rays of the marked genus-two end

The connected positive collar of a noncompact bar escapes every compact
neighborhood of its core. In particular its closed rays are closed in the
bar, as required for the attachments of X l.618–623, 652–656.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology

namespace ExoticS4.KnotBar.CollaredGenusTwoEnd

variable (E : CollaredGenusTwoEnd)

private theorem mem_core_or_band (x : E.carrier) :
    x ∈ E.core ∨ x ∈ E.collar '' {p | 0 ≤ p.2} := by
  change x ∈ E.core ∪ E.collar '' _
  rw [E.core_cover]
  exact mem_univ x

private theorem compact_band (r t : ℝ) :
    IsCompact (E.collar '' {p | r ≤ p.2 ∧ p.2 ≤ t}) := by
  have h := (isCompact_univ (X := E.boundary.carrier)).prod (isCompact_Icc (a := r) (b := t))
  simpa only [univ_prod, preimage, mem_Icc] using h.image E.continuous_collar

private theorem tail_outside {K : Set E.carrier} (hK : IsCompact K)
    (hc : E.core ⊆ interior K) (hn : ¬ IsCompact (univ : Set E.carrier)) :
    ∃ t : ℝ, E.collar '' {p | t ≤ p.2} ⊆ Kᶜ := by
  have hfront : frontier K ⊆ E.collar.target := by
    intro x hx
    obtain h | ⟨p, _, rfl⟩ := E.mem_core_or_band x
    · exact False.elim (hx.2 (hc h))
    · exact E.collar.map_source (E.collar_source.symm ▸ mem_univ p)
  have hfk := hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  obtain ⟨b, hb⟩ := hfk.bddAbove_image
    (continuous_snd.comp_continuousOn (E.collar.continuousOn_symm.mono hfront))
  let t := b + 1
  let T := E.collar '' {p | t ≤ p.2}
  have hsep : T ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hi : E.collar p ∈ interior K
    · exact Or.inl hi
    right
    intro hk
    have hf : E.collar p ∈ frontier K := ⟨subset_closure hk, hi⟩
    have hh := hb ⟨_, hf, rfl⟩
    change (E.collar.symm (E.collar p)).2 ≤ b at hh
    rw [E.collar.left_inv (E.collar_source.symm ▸ mem_univ p)] at hh
    change b + 1 ≤ p.2 at hp
    linarith
  have hT : IsPreconnected T := by
    refine IsPreconnected.image ?_ _ E.continuous_collar.continuousOn
    simpa only [univ_prod, preimage, mem_Ici] using
      (isPreconnected_univ (α := E.boundary.carrier)).prod (isPreconnected_Ici (a := t))
  refine ⟨t, ?_⟩
  rcases hT.subset_or_subset isOpen_interior hK.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hsep with hin | hout
  · apply False.elim ∘ hn
    apply (hK.union (E.compact_band 0 t)).of_isClosed_subset isClosed_univ
    intro x _
    obtain h | ⟨p, hp, rfl⟩ := E.mem_core_or_band x
    · exact Or.inl (interior_subset (hc h))
    · rcases le_total t p.2 with ht | ht
      · exact Or.inl (interior_subset (hin ⟨p, ht, rfl⟩))
      · exact Or.inr ⟨p, ⟨hp, ht⟩, rfl⟩
  · exact hout

/-- In the compact-core collar model, closed outward rays are equivalent
to noncompactness of the marked open manifold (X l.618–623, 652–656). -/
theorem isClosedRays_iff_noncompact :
    E.IsClosedRays ↔ ¬ IsCompact (univ : Set E.carrier) := by
  constructor
  · intro h hcompact
    have hc := hcompact.of_isClosed_subset (h 0 le_rfl) (subset_univ _)
    have hd := E.isOpenEmbedding_collar.isEmbedding.isCompact_iff.mpr hc
    obtain ⟨b, hb⟩ := hd.bddAbove_image continuous_snd.continuousOn
    let a : E.boundary.carrier := Classical.choice inferInstance
    have hh := hb ⟨(a, max b 0 + 1), (show 0 ≤ max b 0 + 1 by positivity), rfl⟩
    linarith [le_max_left b (0 : ℝ)]
  · intro hn r _
    let : LocallyCompactSpace E.carrier := ChartedSpace.locallyCompactSpace (ℂ × ℝ) E.carrier
    obtain ⟨K, hK, hc⟩ := exists_compact_superset E.compact_core
    obtain ⟨t, hout⟩ := E.tail_outside hK hc hn
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxt : x ∈ E.collar.target
    · let V := {p : E.boundary.carrier × ℝ | p.2 < r}
      refine ⟨E.collar '' V, ?_,
        E.isOpenEmbedding_collar.isOpenMap _ (isOpen_lt continuous_snd continuous_const), ?_⟩
      · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
        have he' := E.isOpenEmbedding_collar.injective he
        subst q
        exact (not_lt_of_ge (show r ≤ p.2 from hq)) (show p.2 < r from hp)
      · refine ⟨E.collar.symm x, ?_, E.collar.right_inv hxt⟩
        change (E.collar.symm x).2 < r
        exact lt_of_not_ge (fun h ↦ hx ⟨E.collar.symm x, h, E.collar.right_inv hxt⟩)
    · have hxc : x ∈ E.core := (E.mem_core_or_band x).resolve_right (by
        rintro ⟨p, _, rfl⟩
        exact hxt (E.collar.map_source (E.collar_source.symm ▸ mem_univ p)))
      refine ⟨interior K \ E.collar '' {p | r ≤ p.2 ∧ p.2 ≤ t}, ?_,
        isOpen_interior.sdiff (E.compact_band r t).isClosed, hc hxc, ?_⟩
      · rintro _ ⟨hi, hband⟩ ⟨p, hp, rfl⟩
        rcases le_total t p.2 with ht | ht
        · exact hout ⟨p, ht, rfl⟩ (interior_subset hi)
        · exact hband ⟨p, ⟨hp, ht⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact hx ⟨p, hp.1, rfl⟩

end ExoticS4.KnotBar.CollaredGenusTwoEnd
