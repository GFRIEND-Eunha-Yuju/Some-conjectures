import PureFrameTate
import QuotientLift

/-!
# Descent of the effective grading in the selected real frames

The overlap maps preserve the individual Hodge summands, hence also all
projectors and the degree operator. On the coarse base we use the same
path-and-arrow labels as the restriction of the actual frame system.
Only changes of lift over a fixed point are required to respect the grading.
-/
noncomputable section
open Filter Set Topology Module AlgebraicGeometry CategoryTheory Bridge434.Cech
open scoped TensorProduct ComplexConjugate
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Hodge.PeriodTransport
open Q478.Twelve Q478.Twelve.PeriodFrames Q478.Twelve.PolarizedFrames
open Q478.Twelve.CentralPolarization Q478.Twelve.CentralVariation
open Positive Positive.PathGeneration Positive.PathGeneration.FlagIsometry
open Positive.TransportAdapter Positive.HodgeAdapter
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.PureFrameDescent
open PureFrameTate OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec

section Linear
variable {U W T : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup T] [Module ℂ T]

/-- An isometry identifying every homogeneous summand. -/
structure Matches (a : U ≃ₗ[ℂ] W) (D : HodgeGrading ℂ U) (E : HodgeGrading ℂ W)
    (q : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (r : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) : Prop where
  piece : ∀ k v, a v ∈ E.piece k ↔ v ∈ D.piece k
  pair : ∀ v w, r (a v) (a w) = q v w

namespace Matches
variable {a : U ≃ₗ[ℂ] W} {D : HodgeGrading ℂ U} {E : HodgeGrading ℂ W}
  {q : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ} {r : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (h : Matches a D E q r)
include h

theorem trans {b : W ≃ₗ[ℂ] T} {F : HodgeGrading ℂ T} {s : T →ₗ⋆[ℂ] T →ₗ[ℂ] ℂ}
    (k : Matches b E F r s) : Matches (a.trans b) D F q s :=
  ⟨fun i v ↦ (k.piece i (a v)).trans (h.piece i v),
    fun v w ↦ (k.pair (a v) (a w)).trans (h.pair v w)⟩

theorem symm : Matches a.symm E D r q := by
  constructor
  · intro i v
    simpa using (h.piece i (a.symm v)).symm
  · intro v w
    simpa using (h.pair (a.symm v) (a.symm w)).symm

/-- The equality includes the degree operator, even though `piece` alone
already forces it by finite decomposition. -/
theorem pull : PeriodHodge.pullGrading a E = D := by
  let F := PeriodHodge.pullGrading a E
  have he : ∀ i v, v ∈ F.piece i ↔ v ∈ D.piece i := h.piece
  have hp : F.piece = D.piece := funext fun k ↦ Submodule.ext (he k)
  have hd : F.degree = D.degree := F.ext_on_pieces fun k v hv ↦
    (F.homogeneous k v hv).trans (D.homogeneous k v ((he k v).mp hv)).symm
  suffices ∀ A B : HodgeGrading ℂ U, A.piece = B.piece → A.degree = B.degree → A = B from
    this F D hp hd
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ hp' hd'
  congr

theorem degree (v : U) : a (D.degree v) = E.degree (a v) := by
  rw [← h.pull]
  exact a.apply_symm_apply _

theorem proj (k : ℤ) (v : U) : a (D.proj k v) = E.proj k (a v) := by
  obtain ⟨s, f, hf, he⟩ := D.decompose v
  rw [he, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [D.proj_piece k i _ (hf i hi), E.proj_piece k i _ ((h.piece i _).mpr (hf i hi))]
  split <;> simp

theorem step (k : ℤ) (v : U) : a v ∈ E.step k ↔ v ∈ D.step k := by
  have aux {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
      {l : A ≃ₗ[ℂ] B} {D₁ : HodgeGrading ℂ A} {D₂ : HodgeGrading ℂ B}
      {q₁ : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ} {q₂ : B →ₗ⋆[ℂ] B →ₗ[ℂ] ℂ}
      (h₁ : Matches l D₁ D₂ q₁ q₂) : D₁.step k ≤ (D₂.step k).comap l.toLinearMap :=
    iSup₂_le fun i hi v hv ↦ D₂.piece_le_step hi ((h₁.piece i v).mpr hv)
  exact ⟨fun hv ↦ by simpa using (show a.symm (a v) ∈ D.step k from aux h.symm hv),
    fun hv ↦ aux h hv⟩

end Matches
end Linear

section Frames
variable {W V N G : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup N] [Module ℝ N] [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
  {X A I : Type} [TopologicalSpace X] [TopologicalSpace A]
  {M : Model V} [MulAction G (Flag M)] {U : I → Set X} {q : I → X → Flag M}
  {s t : A → X} {e : X → A} {m : Composition s t}
  (C : FrameCover G W N U q s t e m) {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V}
  (H : PureFrameGrading.Compatible b G U q)

theorem frame_matches (i : I) (u : U i) (x : X) (hx : x ∈ U i)
    (z : C.Z.TotalSpace) (hz : C.Z.proj z = x) :
    Matches (identify i C b z) (grading (flagsAt H i u x)) (effective C H z)
      (modelAt H i u).h (pairing C b z) := by
  obtain ⟨_,hg,hq⟩ := at_frame C H i u x hx z hz
  exact ⟨fun k v ↦ (hg k v).symm,fun v w ↦ (hq v w).symm⟩

theorem transition_matches (i j : I) (u : U i) (v : U j) (a : A)
    (hi : s a ∈ U i) (hj : t a ∈ U j) :
    Matches (transition C b i j a) (grading (flagsAt H i u (s a)))
      (grading (flagsAt H j v (t a))) (modelAt H i u).h (modelAt H j v).h := by
  obtain ⟨_,hg,hq⟩ := transition_preserves C H i j u v a hi hj
  exact ⟨hg,hq⟩

theorem overlap_matches {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    (J : Window s t B D) (i j : I) (u : U i) (v : U j) (p : Double J)
    (hi : J.obj p.val.1 ∈ U i) (hj : J.obj p.val.2 ∈ U j) :
    Matches (overlap C b J i j p) (grading (flagsAt H i u (J.obj p.val.1)))
      (grading (flagsAt H j v (J.obj p.val.2))) (modelAt H i u).h (modelAt H j v).h := by
  obtain ⟨_,hg,hq⟩ := overlap_preserves C H J i j u v p hi hj
  exact ⟨hg,hq⟩

/-- Recover the graded, rather than just filtered, deck transformation law
from the actual homogeneous endomorphisms in a common chart. -/
theorem deck_matches (d : N ≃ₗ[ℝ] N) (z : C.Z.TotalSpace) :
    Matches (LinearEquiv.baseChange ℝ ℂ N N d) (effective C H z)
      (effective C H (retDeck C.Z d z)) (pairing C b z) (pairing C b (retDeck C.Z d z)) := by
  refine ⟨?_, (PureFrameTate.deck C H d z).2⟩
  intro p w
  let i := C.Z.indexAt (C.Z.proj z)
  have hi : C.Z.proj z ∈ U i := by
    have h := C.Z.mem_baseSet_at (C.Z.proj z)
    rw [C.base] at h
    exact h
  have hj : C.Z.proj (retDeck C.Z d z) ∈ U i := by rw [C.deck.proj]; exact hi
  change _ ∈ (H.frameGrading C (retDeck C.Z d z)).piece (p - width M) ↔
    w ∈ (H.frameGrading C z).piece (p - width M)
  rw [H.mem_piece C i _ hj, H.mem_piece C i z hi, PureFrameGrading.coord_deck, C.deck.proj]

theorem identify_deck (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (i : I) (z : C.Z.TotalSpace)
    (d : N ≃ₗ[ℝ] N) (v : chartSpace G b U q i) :
    identify i C b (retDeck C.Z d z) v = LinearEquiv.baseChange ℝ ℂ N N d (identify i C b z v) := by
  apply (PureFrameGrading.coord b C i (retDeck C.Z d z)).injective
  rw [PureFrameGrading.coord_deck]
  simp [identify]

end Frames
section ActualRestriction
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀}
  {J : ComplexAtlas R} {J₀ : ComplexAtlas R₀}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [DistribMulAction G H] [SMulCommClass G ℝ H]
  {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
  {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  (F : SelectedFrame G H L f P)
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V}
  (h : PureFrameGrading.Compatible b G F.A F.q) (r : F.Restriction)
attribute [local instance] SelectedFrame.Restriction.top

def effectiveOnRestriction (y : r.V) : HodgeGrading ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀) :=
  PureFrameTate.effective F.C h (r.representative y)

def formOnRestriction (b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V) (y : r.V) :
    (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀) →ₗ⋆[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀) →ₗ[ℂ] ℂ :=
  PureFrameTate.pairing F.C b (r.representative y)

theorem restriction_polarized (y : r.V) :
    Polarizes (formOnRestriction F r b y) (effectiveOnRestriction F h r y) :=
  PureFrameTate.polarized F.C h (r.representative y)

theorem restriction_effective_at (x : P.T.ratPt) (y : r.V)
    (hy : r.v y = F.B.base x) :
    effectiveOnRestriction F h r y =
      PureFrameTate.effective F.C h (r.comparison.fiber x ⟨y,hy⟩).val := by
  exact r.invariant (PureFrameTate.effective F.C h)
    (fun a z hz ↦ (PureFrameTate.arrow F.C h a z hz).1) x y hy

include h in
theorem restriction_form_at (x : P.T.ratPt) (y : r.V)
    (hy : r.v y = F.B.base x) :
    formOnRestriction F r b y =
      PureFrameTate.pairing F.C b (r.comparison.fiber x ⟨y,hy⟩).val := by
  exact r.invariant (PureFrameTate.pairing F.C b)
    (fun a z hz ↦ (PureFrameTate.arrow F.C h a z hz).2) x y hy

theorem restriction_piece_at (x : P.T.ratPt) (y : r.V)
    (hy : r.v y = F.B.base x) (k : ℤ) :
    (effectiveOnRestriction F h r y).piece k =
      (PureFrameTate.effective F.C h (r.comparison.fiber x ⟨y,hy⟩).val).piece k := by
  rw [restriction_effective_at F h r x y hy]

theorem restriction_projector_at (x : P.T.ratPt) (y : r.V)
    (hy : r.v y = F.B.base x) (k : ℤ)
    (w : ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀) :
    (effectiveOnRestriction F h r y).proj k w =
      (PureFrameTate.effective F.C h (r.comparison.fiber x ⟨y,hy⟩).val).proj k w := by
  rw [restriction_effective_at F h r x y hy]

end ActualRestriction

end Positive.Active.PureFrameDescent
end
#print axioms Positive.Active.PureFrameDescent.Matches.pull
#print axioms Positive.Active.PureFrameDescent.Matches.proj
#print axioms Positive.Active.PureFrameDescent.overlap_matches
#print axioms Positive.Active.PureFrameDescent.deck_matches
#print axioms Positive.Active.PureFrameDescent.restriction_effective_at
#print axioms Positive.Active.PureFrameDescent.restriction_projector_at
#print axioms Positive.Active.PureFrameDescent.restriction_polarized
#print axioms Positive.Active.PureFrameDescent.restriction_form_at
