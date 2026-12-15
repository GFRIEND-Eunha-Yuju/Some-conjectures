import PositiveSAQuant
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sa_qe

theorem sa_aeval {X ι : Type} [SACoord X] (p : MvPolynomial ι qbar)
    {f : X → ι → ℂ} (hf : SA ∅ f) :
    SA ∅ (fun x => aeval (f x) p) :=
  SA.mv_aeval p hf fun d => SA.complex_alg (mem_algebraicClosure_iff.mp (p.coeff d).property)

theorem Transfers.polynomial {X Y ι : Type} [SACoord X] (i : Y → X)
    (p : MvPolynomial ι qbar) (f : X → ι → ℂ) (g : Y → ι → qbar)
    (hf : SA ∅ f) (hg : ∀ y j, f (i y) j = (g y j : ℂ)) :
    Transfers i (fun x => aeval (f x) p = 0) (fun y => aeval (g y) p = 0) := by
  refine ⟨(sa_aeval p hf).eq SA.zero, ?_⟩
  intro y _
  have he : algebraMap qbar ℂ (aeval (g y) p) = aeval (f (i y)) p := by
    rw [funext (hg y)]
    exact map_eval₂Hom (algebraMap qbar qbar) (g y) (algebraMap qbar ℂ) p
  change aeval (f (i y)) p = 0 ↔ aeval (g y) p = 0
  rw [← he, map_eq_zero_iff _ (algebraMap qbar ℂ).injective]

#print axioms Transfers.polynomial
end Positive
