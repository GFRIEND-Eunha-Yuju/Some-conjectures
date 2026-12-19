import PositiveFlatTube
import PositiveFlatOpen
import PositiveFlatPeriodic
import PositiveFlatDescent
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Topology
namespace Positive
noncomputable section
set_option maxHeartbeats 3000000
variable {r : Type} [Fintype r]

def flatExp : C(FlatTube r, FlatPunctured r) := ⟨flatQexp,flatQexp_continuous⟩

theorem flatExp_open : IsOpenMap (flatExp (r := r)) := by
  intro V hV
  have h : flatExp '' V = Subtype.val ⁻¹' (qexp '' (Subtype.val '' V)) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,he⟩
      exact ⟨z,hz,Subtype.ext he⟩
  rw [h]
  exact (flat_qexp_open _ ((isOpen_high 0).isOpenMap_subtype_val V hV)).preimage continuous_subtype_val

variable [DecidableEq r]
def flatTranslate (i : r) (z : FlatTube r) : FlatTube r :=
  ⟨z.val + Pi.single i 1,fun j => by
    by_cases hj : j = i
    · simpa [hj] using z.property i
    · simpa [hj] using z.property j⟩

theorem flatTranslate_continuous (i : r) : Continuous (flatTranslate i) :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

theorem flatTranslate_exp (i : r) (z : FlatTube r) : flatExp (flatTranslate i z) = flatExp z := by
  apply Subtype.ext
  change qexp (z.val + Pi.single i 1) = qexp z.val
  apply qexp_eq_iff.mpr
  intro j
  by_cases hj : j = i
  · exact ⟨1,by simp [hj]⟩
  · exact ⟨0,by simp [hj]⟩

theorem flatTranslate_gen {E : Type} (f : FlatTube r → E)
    (h : ∀ i y, f (flatTranslate i y) = f y)
    (y z : FlatTube r) (he : flatExp y = flatExp z) : f y = f z := by
  classical
  let F : (r → ℂ) → E := fun w => if hw : High 0 w then f ⟨w,hw⟩ else f y
  have e (w : FlatTube r) : F w.val = f w := by simp [F,w.property]
  have hh (w : r → ℂ) (hw : High 0 w) (i : r) : F (w + Pi.single i 1) = F w :=
    (e (flatTranslate i ⟨w,hw⟩)).trans ((h i _).trans (e ⟨w,hw⟩).symm)
  exact (e y).symm.trans ((flat_periodic F hh y.property z.property
    (congrArg Subtype.val he)).trans (e z))

theorem flat_section {E : Type} [TopologicalSpace E] {p : E → FlatPunctured r}
    (hp : IsCoveringMap p) (a : FlatTube r) (e : E) (he : p e = flatExp a)
    (γ : ∀ i : r, Path a (flatTranslate i a))
    (hclosed : ∀ i, hp.liftPath ((γ i).map flatExp.continuous).toContinuousMap e
      (((γ i).map flatExp.continuous).source.trans he.symm) 1 = e) :
    ∃ s : C(FlatPunctured r,E), s (flatExp a) = e ∧ ∀ x, p (s x) = x :=
  flat_descent hp flatExp flatExp_open flatQexp_surjective a e he flatTranslate
    flatTranslate_continuous flatTranslate_exp flatTranslate_gen γ hclosed

#print axioms flat_section
end
end Positive
