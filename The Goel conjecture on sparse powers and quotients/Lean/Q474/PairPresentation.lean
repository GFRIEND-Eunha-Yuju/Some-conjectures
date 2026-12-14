import Q474.Nonnegative

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta

namespace Q474
variable {X : Scheme.{0}} {B D M A N : X.Line}
    {ι κ τ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype μ] [Fintype ν]

/-- An effective section of B^l D M⁻¹ lets the two heights be chosen
simultaneously.  No bounded-error comparison of height functions is used. -/
theorem pair_presentation {U W : X.Modules} (hB : Represents B U) (hD : Represents D W)
    (l : ℕ) (z : X.Raw) (hz : (B^l * D / M).Reg z)
    (r : ι → X.Raw) (s : κ → X.Raw) (t : τ → X.Raw)
    (v : μ → X.Raw) (w : ν → X.Raw)
    (hr : (B * A).Generates r) (hs : A.Generates s) (ht : M.Generates t)
    (hv : (B^l * D / M * N).Generates v) (hw : N.Generates w) :
    ∃ (H : Presentation U) (G : Presentation W),
      ∀ (F : Type) [Field F] [NumberField F] (x : X.pt F), x.eval z ≠ 0 →
        projectiveHeight (fun i => x.eval (t i)) ≤ (l : ℝ) * H.height x + G.height x := by
  let u := Sum.elim v (fun j => z * w j)
  have hu := append_generates hv hw hz
  have hst := (hs.pow l).mul ht
  have hrw := (hr.pow l).mul hw
  have eq : D * ((B * A)^l * N) = A^l * M * (B^l * D / M * N) := by
    rw [mul_pow, ← mul_assoc (A^l * M), mul_assoc (A^l) M, mul_comm M (_ / M), div_mul_cancel]
    ac_rfl
  have hpos := hst.mul hu
  rw [← eq] at hpos
  obtain ⟨H,hH⟩ := exact_presentation hB r s hr hs
  obtain ⟨G,hG⟩ := exact_presentation hD _ _ hpos hrw
  refine ⟨H,G,?_⟩
  intro F _ _ x hx
  rw [hH F x, hG F x, tensor_height x _ _ hst hu, tensor_height x _ _ (hr.pow l) hw,
    tensor_height x _ _ (hs.pow l) ht, tensor_power_height, tensor_power_height]
  linarith only [append_height v w x z hx]

end Q474
