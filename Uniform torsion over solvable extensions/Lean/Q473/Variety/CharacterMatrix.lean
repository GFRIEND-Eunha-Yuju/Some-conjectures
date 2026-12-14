import Q473.Main.Fixed

namespace Q473.Variety

/-- Restricting a continuous torus homomorphism to each coordinate circle
and projecting to each output circle recovers its integral matrix. -/
theorem continuous_torus_matrix
    (hcircle : ∀ f : Additive Circle →+ Additive Circle, Continuous f →
      ∃ z : ℤ, ∀ x, f x = z • x)
    {d : ℕ} (F : (Fin d → Additive Circle) →+ (Fin d → Additive Circle))
    (hc : Continuous F) :
    ∃ M : Matrix (Fin d) (Fin d) ℤ, ∀ x a, F x a = ∑ b, M a b • x b := by
  have hentry (a b : Fin d) :
      ∃ z : ℤ, ∀ t : Additive Circle, F (Pi.single b t) a = z • t := by
    let f : Additive Circle →+ Additive Circle :=
      { toFun := fun t => F (Pi.single b t) a
        map_zero' := by simp
        map_add' := by
          intro s t
          have hs : (Pi.single b (s + t) : Fin d → Additive Circle) =
              Pi.single b s + Pi.single b t := by
            funext i
            by_cases hi : i = b <;> simp [Pi.single_apply, hi]
          rw [hs, map_add, Pi.add_apply] }
    have hb : Continuous (fun t : Additive Circle => (Pi.single b t : Fin d → Additive Circle)) := by
      apply continuous_pi
      intro i
      by_cases hi : i = b
      · simp only [Pi.single_apply, if_pos hi]
        exact continuous_id
      · simp only [Pi.single_apply, if_neg hi]
        exact continuous_const
    exact hcircle f ((continuous_apply a).comp (hc.comp hb))
  choose z hz using hentry
  refine ⟨Matrix.of z, ?_⟩
  intro x a
  have hx : (∑ b, (Pi.single b (x b) : Fin d → Additive Circle)) = x := by
    funext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  calc
    F x a = F (∑ b, Pi.single b (x b)) a := by rw [hx]
    _ = ∑ b, F (Pi.single b (x b)) a := by rw [map_sum, Finset.sum_apply]
    _ = ∑ b, (Matrix.of z) a b • x b := Finset.sum_congr rfl fun b _ => hz a b (x b)

end Q473.Variety
