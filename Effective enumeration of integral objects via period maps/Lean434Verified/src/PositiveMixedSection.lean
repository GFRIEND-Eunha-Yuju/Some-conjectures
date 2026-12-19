import PositiveMixedExp
import PositiveMixedPeriodic
import PositiveFlatDescent
namespace Positive
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5500
open scoped Classical
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
variable {r : Type} [Fintype r] [DecidableEq r] {J : Set r}

def mixedTranslate (i : J) (z : MixedTube J) : MixedTube J :=
  ⟨z.val + Pi.single i.val 1,fun j => by
    by_cases hj : j = i.val
    · subst j
      exact ⟨fun _ => by simpa using (z.property i.val).1 i.property,
        fun h => False.elim (h i.property)⟩
    · simpa [hj] using z.property j⟩

theorem mixedTranslate_continuous (i : J) : Continuous (mixedTranslate i) :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

theorem mixedTranslate_exp (i : J) (z : MixedTube J) :
    mixedQ J (mixedTranslate i z) = mixedQ J z := by
  have he : qexp (z.val + Pi.single i.val 1) = qexp z.val := by
    apply qexp_eq_iff.mpr
    intro j
    by_cases hj : j = i.val
    · exact ⟨1,by simp [hj]⟩
    · exact ⟨0,by simp [hj]⟩
  apply Subtype.ext
  change mixedExp J (z.val + Pi.single i.val 1) = mixedExp J z.val
  funext j
  by_cases hj : j ∈ J
  · simp [mixedExp,hj,he]
  · have hji : j ≠ i.val := fun e => hj (e.symm ▸ i.property)
    simp [mixedExp,hj,hji]

theorem mixed_section {E : Type} [TopologicalSpace E] {p : E → MixedBase J}
    (hp : IsCoveringMap p) (a : MixedTube J) (e : E) (he : p e = mixedQ J a)
    (γ : ∀ i : J, Path a (mixedTranslate i a))
    (hclosed : ∀ i, hp.liftPath ((γ i).map (mixedQ J).continuous).toContinuousMap e
      (((γ i).map (mixedQ J).continuous).source.trans he.symm) 1 = e) :
    ∃ s : C(MixedBase J,E), s (mixedQ J a) = e ∧ ∀ x, p (s x) = x := by
  refine flat_descent hp (mixedQ J) (mixedQ_open J) (mixedQ_surjective J) a e he mixedTranslate
    mixedTranslate_continuous mixedTranslate_exp ?_ γ hclosed
  intro f h y z hyz
  apply mixed_periodic f _ y z (congrArg Subtype.val hyz)
  intro i u v hv
  rw [show v = mixedTranslate i u from Subtype.ext hv]
  exact h i u

#print axioms mixed_section
end
end Positive
