import ZeroJoinChart
import IntSchemeFixed

open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence Q478.External

namespace ZeroJoin

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} {U A B : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k : ℕ}

theorem Chart.joint_arrow (T : Chart D U A B d w k)
    (E : IntermediateField ℚ ℂ) [NumberField E] (r : Spec (CommRingCat.of qbar) ⟶ D.R)
    (h : ∀ σ : GK E, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ r ≫ D.t = r ≫ D.t)
    (hc : ∀ j, (coord T.r r (T.P.val j) : ℂ) ∈ E) :
    ∃ v : Spec (CommRingCat.of E) ⟶ D.R,
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar E)).toRingHom) ≫ v = r := by
  apply int_scheme_fixed E r
  intro σ hσ
  apply T.arrow_ext
  · rw [Category.assoc]
    exact h ⟨σ, hσ⟩
  · intro j
    rw [coord_pre, RingHom.comp_apply]
    exact (mem_GK E).mp hσ _ (hc j)

#print axioms Chart.joint_arrow

end ZeroJoin
