import PositiveCornerTube
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

namespace Positive
noncomputable section
set_option maxHeartbeats 1800000

abbrev FlatTube (r : Type) := {z : r → ℂ // High 0 z}

abbrev FlatPunctured (r : Type) [Fintype r] :=
  {q : r → ℂ // ‖q‖ < 1 ∧ ∀ i, q i ≠ 0}

theorem flat_tube_convex (r : Type) : Convex ℝ {z : r → ℂ | High 0 z} := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, ← Complex.coe_smul, smul_eq_mul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rcases ha.eq_or_lt with h | h
  · have hb' : 0 < b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hx i).le) (mul_pos hb' (hy i))
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)

instance flat_tube_contractible (r : Type) : ContractibleSpace (FlatTube r) :=
  (flat_tube_convex r).contractibleSpace ⟨fun _ => Complex.I, fun _ => by simp⟩

theorem flat_tube_simplyConnected (r : Type) : SimplyConnectedSpace (FlatTube r) :=
  inferInstance

instance flat_tube_locallyPathConnected (r : Type) [Fintype r] :
    LocallyPathConnectedSpace (FlatTube r) :=
  (flat_tube_convex r).locallyPathConnectedSpace

variable {r : Type} [Fintype r]

theorem flat_qexp_mem {z : r → ℂ} (hz : High 0 z) :
    ‖qexp z‖ < 1 ∧ ∀ i, qexp z i ≠ 0 :=
  ⟨by simpa using high_iff.mp hz, fun _ => Complex.exp_ne_zero _⟩

def flatQexp (z : FlatTube r) : FlatPunctured r := ⟨qexp z.val, flat_qexp_mem z.property⟩

@[simp] theorem flatQexp_val (z : FlatTube r) : (flatQexp z).val = qexp z.val := rfl

theorem flatQexp_continuous : Continuous (flatQexp (r := r)) := by
  have h : Continuous (qexp : (r → ℂ) → r → ℂ) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_qexp z).continuousAt
  exact (h.comp continuous_subtype_val).subtype_mk _

theorem flat_exists_qexp {q : r → ℂ} (hq : ‖q‖ < 1) (hoff : ∀ i, q i ≠ 0) :
    ∃ z, High 0 z ∧ qexp z = q := by
  obtain ⟨z, he, _⟩ := exists_qexp hoff
  exact ⟨z, high_iff.mpr (by simpa [he] using hq), he⟩

theorem flatQexp_surjective : Function.Surjective (flatQexp (r := r)) := by
  intro q
  obtain ⟨z, hz, he⟩ := flat_exists_qexp q.property.1 q.property.2
  exact ⟨⟨z, hz⟩, Subtype.ext he⟩

#print axioms flat_tube_simplyConnected
#print axioms flat_tube_locallyPathConnected
#print axioms flatQexp_surjective
end
end Positive

