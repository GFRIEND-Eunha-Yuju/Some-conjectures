import LiteralPower
import LiteralMonomial
import LiteralRaw

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta Bridge434.Jac

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {H : X.Line} {d r : ℕ} {e : ProjectiveEmbedding π} {s : Fin e.n → X.Raw}

theorem literal_negative_realizes (hg : H.Generates s) (i : Fin e.n) (α : K)
    (a : Fin r ≃ (Fin d → Fin e.n))
    (hs : ∀ {F : Type} [Field F] [Algebra K F] (y : X.pt F),
      π.pt y = Sp.pt (algebraMap K F) → y.support ∈ (e.patch i).U →
      e.Rep y (fun j => y.eval (s j))) :
    (rawGenerator (literal_power_generates hg a)).Realizes (𝟙 X) (e.patch i) α
      (Recipe.literal [] (List.ofFn (fun j =>
        literalMonomial (List.ofFn (fun l => (a j l).val))))) := by
  apply literal_raw_realizes
  intro F _ _ y hy hu
  have hr := hs y hy hu
  have hunit : y.eval (s i) ≠ 0 := ((hr.mem_patch_iff i).mp hu).ne_zero
  have hscale : ∃ c : F, c ≠ 0 ∧ ∀ j : Fin e.n,
      (e.patch i).ev y j = c * y.eval (s j) := by
    refine ⟨(y.eval (s i))⁻¹, inv_ne_zero hunit, fun j => ?_⟩
    have hmul : y.eval (s i) * (e.patch i).ev y j = y.eval (s j) := hr.mul_patch_ev hu j
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hunit, one_mul]
  obtain ⟨c, hc, hp⟩ := literal_power_scale (s := s) a y _ hscale
  refine ⟨c, hc, fun j => ?_⟩
  exact (literalMonomial_eval (a j) (algebraMap K F α) ((e.patch i).ev y)).trans (hp j)

#print axioms literal_negative_realizes

end Q478.External
