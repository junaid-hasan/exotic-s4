module

public import TauCeti.Logic.Equiv.Trace
public import ExoticS4.Lib.Gl2.Blanchet.WebBoundary

/-!
# Successive continuation of binding intervals

Gluing web boundaries continues a binding interval through identified vertices
until it reaches an external vertex or closes to a circle. TauCeti's finite
trace describes the external endpoints. We prove that eliminating two finite
sets of internal vertices successively has the same external endpoints as
eliminating their union. This is the endpoint part of associative foam gluing
(BHPW §2.2, l.458–487; F l.1213–1219). The new closed binding circles and the
cut-facet genera are separate data; no full foam composition is asserted here.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BindingIntervals

variable {W : BicoloredWeb} (I : BindingIntervals W)

/-- Follow a binding interval to its other boundary vertex
(BHPW Figure 1, l.458–487; F l.1213–1219). -/
def pairing : Equiv.Perm W.Vertex :=
  I.endpoint.symm.trans ((Equiv.prodCongr (Equiv.refl _) Equiv.boolNot).trans I.endpoint)

/-- Interval continuation exchanges the two oriented endpoints
(BHPW Figure 1, l.458–487). -/
@[simp] theorem pairing_endpoint (i : I.Interval) (b : Bool) :
    I.pairing (I.endpoint (i, b)) = I.endpoint (i, !b) := by
  simp [pairing]

/-- Following the same interval twice returns to the original vertex
(BHPW Figure 1, l.458–487). -/
@[simp] theorem pairing_pairing (v : W.Vertex) : I.pairing (I.pairing v) = v := by
  simp [pairing, Prod.map]

/-- The initial and terminal vertices are exchanged by interval
continuation (BHPW Figure 1, l.458–487). -/
@[simp] theorem terminalAt_pairing (v : W.Vertex) :
    I.terminalAt (I.pairing v) = !I.terminalAt v := by
  simp [pairing, terminalAt]

/-- A binding interval has two distinct endpoint occurrences
(BHPW Figure 1, l.458–487). -/
@[simp] theorem pairing_ne_self (v : W.Vertex) : I.pairing v ≠ v := by
  intro h
  have h' := congrArg I.terminalAt h
  simp only [terminalAt_pairing, Bool.not_eq_self] at h'

/-- Interval continuation reverses the merge/split orientation of the
boundary vertex (BHPW Figure 1, l.458–487). -/
theorem pairing_orientation (v : W.Vertex) :
    (W.ends (I.pairing v, 0)).2 = !(W.ends (v, 0)).2 := by
  obtain ⟨⟨i, b⟩, rfl⟩ := I.endpoint.surjective v
  simp only [pairing_endpoint, I.orientation]

end ExoticS4.Gl2.Blanchet.BindingIntervals

namespace ExoticS4.Gl2.Blanchet.BindingContinuation

/-- A finite directed path obtained by iterating the indicated successor
map (BHPW l.458–487; F l.1213–1219). -/
def Continues {X : Type*} (f : X → X) (x y : X) : Prop :=
  ∃ n : ℕ, f^[n] x = y

namespace Continues

variable {X Y : Type*} {f : X → X} {g : Y → Y} {x y z : X}

/-- A path of length zero fixes its endpoint (BHPW l.458–487). -/
theorem refl (x : X) : Continues f x x := ⟨0, rfl⟩

/-- A single directed segment is a continuation (BHPW l.458–487). -/
theorem step (x : X) : Continues f x (f x) := ⟨1, rfl⟩

/-- Directed paths concatenate (BHPW l.458–487). -/
theorem trans (h : Continues f x y) (k : Continues f y z) : Continues f x z := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := k
  exact ⟨m + n, by rw [Function.iterate_add_apply, hn, hm]⟩

/-- Replacing each directed step by a finite directed path preserves
continuation (BHPW l.458–487; F l.1213–1219). -/
theorem map (j : X → Y) (hs : ∀ x, Continues g (j x) (j (f x)))
    (h : Continues f x y) : Continues g (j x) (j y) := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => exact Continues.refl _
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using ih.trans (hs (f^[n] x))

end Continues

variable {A B U V : Type*} (φ : (A ⊕ U) ⊕ V ≃ (B ⊕ U) ⊕ V)

/-- Reassociate the two internal vertex sets into their disjoint union
(BHPW l.458–487; F l.1213–1219). -/
def reassociate : A ⊕ (U ⊕ V) ≃ B ⊕ (U ⊕ V) :=
  (Equiv.sumAssoc A U V).symm.trans (φ.trans (Equiv.sumAssoc B U V))

/-- Include the first external or internal endpoint in the simultaneous
continuation problem (BHPW l.458–487). -/
def includeEndpoints : B ⊕ U → B ⊕ (U ⊕ V) := Sum.map id Sum.inl

/-- A step of the first continuation is zero or one step in the
simultaneous continuation (BHPW l.458–487; F l.1213–1219). -/
theorem first_step (x : (B ⊕ U) ⊕ V) :
    Continues (reassociate φ).traceStep ((Equiv.sumAssoc B U V) x)
      ((Equiv.sumAssoc B U V) (φ.traceStep x)) := by
  cases x with
  | inl x => exact ⟨0, by simp only [Function.iterate_zero_apply, φ.traceStep_inl]⟩
  | inr v => exact ⟨1, by simp [reassociate, Equiv.traceStep_inr]⟩

variable [Finite V]

/-- Continuing through the second internal vertex set is a finite path
in the simultaneous continuation (BHPW l.458–487; F l.1213–1219). -/
theorem first_trace (x : A ⊕ U) :
    Continues (reassociate φ).traceStep ((Equiv.sumAssoc B U V) (φ (.inl x)))
      (includeEndpoints (V := V) (φ.trace x)) := by
  obtain ⟨n, hn⟩ := φ.exists_iterate_traceStep_eq_trace x
  exact Continues.map (Equiv.sumAssoc B U V) (first_step φ) ⟨n, hn⟩

/-- One step after the first elimination is a finite path before either
elimination (BHPW l.458–487; F l.1213–1219). -/
theorem second_step (x : B ⊕ U) :
    Continues (reassociate φ).traceStep (includeEndpoints (V := V) x)
      (includeEndpoints (V := V) (φ.trace.traceStep x)) := by
  cases x with
  | inl b => exact ⟨0, by simp only [Function.iterate_zero_apply, Equiv.traceStep_inl]⟩
  | inr u =>
    obtain ⟨n, hn⟩ := first_trace φ (.inr u)
    exact ⟨n + 1, by simpa [Function.iterate_succ_apply, includeEndpoints,
      Equiv.traceStep_inr, reassociate] using hn⟩

variable [Finite U]

/-- External binding endpoints do not depend on whether two finite sets
of internal web vertices are eliminated successively or simultaneously
(BHPW §2.2, l.458–487; F l.1213–1219). This concerns endpoints, not the
closed binding circles or genera of the glued facet surfaces. -/
theorem trace_trace : φ.trace.trace = (reassociate φ).trace := by
  ext a
  have h := Continues.map (includeEndpoints (V := V)) (second_step φ)
    (φ.trace.exists_iterate_traceStep_eq_trace a)
  exact ((reassociate φ).trace_eq_iff.mpr ((first_trace φ (.inl a)).trans h)).symm

end ExoticS4.Gl2.Blanchet.BindingContinuation
