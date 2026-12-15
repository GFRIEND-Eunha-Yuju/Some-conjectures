import PositiveMixedTube
import PositiveMixedOpen

open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open scoped Classical
namespace Positive
noncomputable section
set_option maxHeartbeats 3200000
variable {r : Type} [Fintype r] (J : Set r)

theorem mixedExp_mem (z : MixedTube J) :
    ‖mixedExp J z.val‖ < 1 ∧ ∀ i ∈ J, mixedExp J z.val i ≠ 0 := by
  have hz : High 0 (fun i : J => z.val i.val) := fun i => (z.property i.val).1 i.property
  have hq := (flat_qexp_mem hz).1
  constructor
  · apply (pi_norm_lt_iff zero_lt_one).mpr
    intro i
    by_cases hi : i ∈ J
    · rw [mixedExp,if_pos hi]
      exact (pi_norm_lt_iff zero_lt_one).mp hq ⟨i,hi⟩
    · rw [mixedExp,if_neg hi]
      exact (z.property i).2 hi
  · intro i hi
    rw [mixedExp,if_pos hi]
    exact Complex.exp_ne_zero _

def mixedQ : C(MixedTube J, MixedBase J) :=
  ⟨fun z => ⟨mixedExp J z.val,mixedExp_mem J z⟩,
    ((mixedExp_continuous J).comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem mixedQ_val (z : MixedTube J) : (mixedQ J z).val = mixedExp J z.val := rfl

theorem mixedQ_open : IsOpenMap (mixedQ J) := by
  intro V hV
  have h : mixedQ J '' V = Subtype.val ⁻¹' (mixedExp J '' (Subtype.val '' V)) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,he⟩
      exact ⟨z,hz,Subtype.ext he⟩
  rw [h]
  exact (mixedExp_open J _ ((mixed_tube_open J).isOpenMap_subtype_val V hV)).preimage
    continuous_subtype_val

theorem mixedQ_surjective : Function.Surjective (mixedQ J) := by
  intro q
  have hq (i : r) : ‖q.val i‖ < 1 := (pi_norm_lt_iff zero_lt_one).mp q.property.1 i
  have hsmall : ‖fun i : J => q.val i.val‖ < 1 :=
    (pi_norm_lt_iff zero_lt_one).mpr fun i => hq i.val
  obtain ⟨w,hw,he⟩ := flat_exists_qexp hsmall (fun i => q.property.2 i.val i.property)
  let z : r → ℂ := fun i => if h : i ∈ J then w ⟨i,h⟩ else q.val i
  have hz : ∀ i, (i ∈ J → 0 < (z i).im) ∧ (i ∉ J → ‖z i‖ < 1) := by
    intro i
    constructor
    · intro hi
      rw [show z i = w ⟨i,hi⟩ from dif_pos hi]
      exact hw ⟨i,hi⟩
    · intro hi
      rw [show z i = q.val i from dif_neg hi]
      exact hq i
  refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
  change mixedExp J z = q.val
  funext i
  by_cases hi : i ∈ J
  · rw [mixedExp,if_pos hi,qexp_apply,show z i = w ⟨i,hi⟩ from dif_pos hi]
    exact congrFun he ⟨i,hi⟩
  · rw [mixedExp,if_neg hi]
    exact dif_neg hi

#print axioms mixedQ_open
#print axioms mixedQ_surjective
end
end Positive
