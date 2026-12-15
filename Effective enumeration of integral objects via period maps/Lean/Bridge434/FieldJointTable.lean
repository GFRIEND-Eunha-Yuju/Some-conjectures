import FrameTable
import FieldJointContain

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta
namespace Q478.External
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def jointMap {K E : IntermediateField ℚ ℂ} (h : K ≤ E) :
    Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)

def jointBase (K : IntermediateField ℚ ℂ) [NumberField K] :
    Spec (CommRingCat.of qbar) ⟶ Spec (CommRingCat.of K) :=
  jointMap (nf_le_qbar K)

theorem joint_comp {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E] (h : K ≤ E) :
    jointBase E ≫ jointMap h = jointBase K := by
  unfold jointBase jointMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext <;> rfl

instance joint_epi (K : IntermediateField ℚ ℂ) [NumberField K] : Epi (jointBase K) :=
  int_field_epi _

theorem joint_table {V W X Y : Scheme.{0}} (π : W ⟶ V) [Epi π]
    (f : X ⟶ Y) (p : V ⟶ Y) {n : ℕ}
    (r : Fin n ≃ {u : W ⟶ X // u ≫ f = π ≫ p})
    (hr : ∀ j, ∃ v : V ⟶ X, π ≫ v = (r j).val) :
    ∃ e : Fin n ≃ {u : V ⟶ X // u ≫ f = p},
      ∀ j, π ≫ (e j).val = (r j).val := by
  choose v hv using hr
  have h (j : Fin n) : v j ≫ f = p := by
    apply (cancel_epi π).mp
    rw [← Category.assoc, hv, (r j).property]
  let g : Fin n → {u : V ⟶ X // u ≫ f = p} := fun j => ⟨v j, h j⟩
  have hg : Function.Bijective g := by
    constructor
    · intro j k he
      apply r.injective
      apply Subtype.ext
      rw [← hv, ← hv, show v j = v k from congrArg Subtype.val he]
    · intro u
      let t : {w : W ⟶ X // w ≫ f = π ≫ p} := ⟨π ≫ u.val, by rw [Category.assoc, u.property]⟩
      refine ⟨r.symm t, Subtype.ext ((cancel_epi π).mp ?_)⟩
      exact (hv _).trans (congrArg Subtype.val (r.apply_symm_apply t))
  exact ⟨Equiv.ofBijective g hg, hv⟩

#print axioms joint_table
end
end Q478.External

