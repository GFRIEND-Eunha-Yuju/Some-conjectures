import PositiveGlueCoordinates
import PositiveRegularSpan
import PositiveGlueScalar
import PositiveGlueTestEff
import PositiveSectionFixed

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta MvPolynomial
open OAI.NumberTheory.Transcendence.LineBundle OAI.NumberTheory.Vojta.Geometry Bridge434.Jac

namespace Positive
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp k} {L : X.Line} {r : ℕ} {v : Fin r → X.Raw}

theorem glue_regular (e : ProjectiveEmbedding π) (l : Fin e.n) [hl : Nonempty (e.patch l).U]
    (hv : L.Generates v) (B : Fin r → MvPolynomial (Fin e.n) k)
    (m d : ℕ) {c : X.Fn} (hc : c ≠ 0)
    (hB : letI := π.spFn.toAlgebra
      ∀ j, aeval ((e.patch l).ev X.ptFn) (B j) = c * X.atGen (v j)) :
    (∃ a b, GlueTest (e.patch l).ideal m d B a b) ↔ Eff (L ^ m / pullLine e ^ d) := by
  letI := π.spFn.toAlgebra
  have hu := congrFun (generic_ratio e l hl)
  have hh := glue_scalar_iff ((e.patch l).ev X.ptFn) B (fun j => X.atGen (v j))
    hc hB (genericCoords e) l ((generic_mem e l).mp hl) hu m d
  rw [eff_iff_regular]
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨s,hs,_,hb⟩ := (hh a b).mp ((glueTest_iff (e.patch l) m d B a b).mp h)
    refine ⟨s,hs,regular_of_patch_polynomials e hv (pullCoords_generates e)
      (fun i x hx => (pullCoords_mem_chart e i x).mp hx) ?_⟩
    intro i hi
    refine ⟨b i,?_⟩
    rw [generic_ratio e i hi]
    exact hb i ((generic_mem e i).mp hi)
  · rintro ⟨s,hs,hr⟩
    have hp := patch_polynomials_of_regular e hv (pullCoords_generates e) hr
    choose! b hb using hp
    refine ⟨b l,b,(glueTest_iff (e.patch l) m d B (b l) b).mpr
      ((hh (b l) b).mpr ⟨s,hs,hb l hl,?_⟩)⟩
    intro i hi
    have hi' := (generic_mem e i).mpr hi
    have he := hb i hi'
    rw [generic_ratio e i hi'] at he
    exact he

#print axioms glue_regular
end
end Positive
