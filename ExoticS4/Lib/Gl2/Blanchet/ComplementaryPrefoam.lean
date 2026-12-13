module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryWeb
public import ExoticS4.Lib.Gl2.Blanchet.WebPrefoamTransport
public import ExoticS4.Lib.Gl2.Blanchet.WebUniversalConstruction

/-!
# Constructing the complementary closing prefoam

Given a partial composite and an arbitrary compatible closing test, sew
the reflected exterior to the test along its retained boundary. Transport
the result to the original input web, keeping all bindings and cut facets
(BHPW l.597–627, 728–774; F l.1213–1219).

This construction alone does not identify the two closed evaluations.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ComplementaryPrefoam

open PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
  (H : WebPrefoam (externalWeb ι κ))
  (hH : (webPrefoam F G ι κ h).BlueCornersCompatible H)

include hH in
/-- The actual closing compatibility supplies the ordered blue sides
needed to sew the reflected exterior to the test. No compatibility of
evaluations is assumed (BHPW Figure 1, l.478–487, 728–774). -/
theorem compatible : Compatible G.reverse H (ComplementaryWeb.selection κ)
    (ComplementaryWeb.closingSelection ι κ) := by
  intro v s
  refine ⟨⟨⟨(G.blueEdgeAt v.val s).val, G.blueEdgeAt_not_selected κ v s⟩,
    (G.blueEdgeAt v.val s).property⟩, ?_, ?_⟩
  · exact G.reverse_blueEdgeAt v.val s
  · apply Subtype.ext
    exact (congrArg Subtype.val (hH (.inr v) s)).symm.trans
      (webPrefoam_blueEdgeAt_right F G ι κ h v s)

/-- Sew the reflected exterior to the closing test along every retained
exterior component (BHPW l.597–627, 728–774). -/
def sewn : WebPrefoam (externalWeb (ComplementaryWeb.selection κ)
    (ComplementaryWeb.closingSelection ι κ)) :=
  webPrefoam G.reverse H (ComplementaryWeb.selection κ)
    (ComplementaryWeb.closingSelection ι κ) (compatible F G ι κ h H hH)

/-- The complementary closing prefoam on the original input web. Its
bindings, facet attachments, genera and dots are the actual partial-sewing
data, transported through the proved boundary isomorphism
(BHPW l.597–627, 728–774; F l.1213–1219). -/
def prefoam : WebPrefoam V :=
  WebPrefoam.Transport.prefoam (sewn F G ι κ h H hH) (ComplementaryWeb.iso ι κ)
    (ComplementaryWeb.red_edge ι κ) (ComplementaryWeb.red_circle ι κ)

/-- The complementary construction retains the full sewn prefoam,
including its ordered attachments and all decorations
(BHPW l.458–487, 597–627, 728–774). -/
def iso : (sewn F G ι κ h H hH).Iso (prefoam F G ι κ h H hH) :=
  WebPrefoam.Transport.iso (sewn F G ι κ h H hH) (ComplementaryWeb.iso ι κ)
    (ComplementaryWeb.red_edge ι κ) (ComplementaryWeb.red_circle ι κ)

/-- The ordered blue corners of the complement agree with those of
the original input (BHPW Figure 1, l.478–487, 728–774). -/
theorem blueCornersCompatible : F.BlueCornersCompatible (prefoam F G ι κ h H hH) := by
  intro v s
  obtain ⟨x, rfl⟩ := (ComplementaryWeb.vertexEquiv ι κ).surjective v
  refine Eq.trans ?_ ((iso F G ι κ h H hH).toIncidenceIso.blueEdgeAt x s)
  apply Subtype.ext
  change (F.blueEdgeAt (ComplementaryWeb.vertexEquiv ι κ x) s).val =
    ComplementaryWeb.edgeEquiv ι κ ((sewn F G ι κ h H hH).blueEdgeAt x s).val
  rcases x with x | ⟨x | x, hx⟩
  · obtain ⟨a, ha, hb⟩ := h (ComplementaryWeb.doubleComplement κ.vertex x) s
    rw [show κ.vertex (ComplementaryWeb.doubleComplement κ.vertex x) = x.val from
      ComplementaryWeb.doubleComplement_apply κ.vertex x] at hb
    have hb' := congrArg Subtype.val ((G.reverse_blueEdgeAt x.val s).trans hb)
    have hs := webPrefoam_blueEdgeAt_left G.reverse H (ComplementaryWeb.selection κ)
      (ComplementaryWeb.closingSelection ι κ) (compatible F G ι κ h H hH) x s
    refine (congrArg Subtype.val ha).trans ?_
    simp only [sewn, hs, hb']
    exact congrArg ι.edge (ComplementaryWeb.doubleComplement_mk κ.edge a.val _).symm
  · have ht := (congrArg Subtype.val (hH (.inl x) s)).symm.trans
      (webPrefoam_blueEdgeAt_left F G ι κ h x s)
    have hs := webPrefoam_blueEdgeAt_right G.reverse H (ComplementaryWeb.selection κ)
      (ComplementaryWeb.closingSelection ι κ) (compatible F G ι κ h H hH) ⟨.inl x, hx⟩ s
    simp only [sewn, hs, ht]
    rfl
  · exact (hx ⟨x, rfl⟩).elim

/-- The constructed complement depends on the exterior and closing test,
not on the input filling used to certify compatibility. This remains
true when its interval matching or facet topology changes
(BHPW l.597–627, 728–774). -/
theorem prefoam_eq (F' : WebPrefoam V) (h' : Compatible F' G ι κ)
    (hH' : (webPrefoam F' G ι κ h').BlueCornersCompatible H) :
    prefoam F G ι κ h H hH = prefoam F' G ι κ h' H hH' := rfl

/-- The complement is an actual compatible closing test in the universal
construction, without an additional matching or evaluation hypothesis
(BHPW l.728–774). -/
def closingTest : F.CompatiblePrefoam :=
  ⟨prefoam F G ι κ h H hH, blueCornersCompatible F G ι κ h H hH⟩

variable (R : Type*) [CommRing R]

/-- Closing arbitrary input combinations against the constructed
complement is a linear functional (BHPW l.728–774). -/
def functional : F.WebCombinations R →ₗ[Coeff R] Coeff R :=
  (F.webClosurePairing R).flip (Finsupp.single (closingTest F G ι κ h H hH) 1)

/-- On an arbitrary compatible input generator, the functional is the
actual reflected closure against the constructed complement
(BHPW l.597–627, 728–774). -/
@[simp] theorem functional_single (J : F.CompatiblePrefoam) (a : Coeff R) :
    functional F G ι κ h H hH R (Finsupp.single J a) =
      a * (J.val.closedWebComposite (prefoam F G ι κ h H hH)
        (fun v s => (J.property v s).symm.trans
          (blueCornersCompatible F G ι κ h H hH v s))).eval R := by
  simp [functional, LinearMap.flip_apply, WebPrefoam.webClosurePairing_single, closingTest]

/-- Every input evaluation-radical element vanishes against this actual
complement. Comparing this with closure after partial sewing remains a
separate obligation (BHPW l.728–774; F l.1213–1219). -/
theorem functional_eq_zero (x : F.WebCombinations R) (hx : x ∈ F.webRadical R) :
    functional F G ι κ h H hH R x = 0 :=
  congrArg (fun L : F.WebCombinations R →ₗ[Coeff R] Coeff R =>
    L (Finsupp.single (closingTest F G ι κ h H hH) 1)) hx

end ExoticS4.Gl2.Blanchet.ComplementaryPrefoam
