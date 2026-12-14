import Q475.RotundBase
import Q475.DenominatorBase
import Q475.RotundPull

namespace Q475

/-- If all the rows vanish on a stabilizer element, every function in the
coordinate algebra of the image is invariant under that translation. -/
theorem stabilizer_coord {n m : ℕ} (V : Set (Point n)) (_ht : Toric V)
    (A : Fin m → Fin n → ℤ) (z : Fin n → ℂ) (hz : z ∈ pureStabilizer V)
    (hA : ∀ a, character (A a) z = 1) (f : V → ℂ) (hf : f ∈ rowCoord V A) :
    f ∈ coord V ∧ ∀ p : V,
      f ⟨(p.val.1, z * p.val.2), (hz.2 p.val).mp p.property⟩ = f p := by
  have hspan (u : Fin n → ℤ) (hu : u ∈ Submodule.span ℤ (Set.range A)) :
      character u z = 1 := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, rfl⟩ := hu
      exact hA a
    | zero => simp [character]
    | add u v _ _ hu hv =>
      change (∏ i, z i ^ (u i + v i)) = 1
      simp only [zpow_add₀ (hz.1 _), Finset.prod_mul_distrib]
      change character u z * character v z = 1
      rw [hu, hv, one_mul]
    | smul c u _ hu =>
      calc
        character (c • u) z = character u z ^ c := by
          simp only [character, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow, ← zpow_mul,
            mul_comm c]
        _ = 1 := by rw [hu, one_zpow]
  refine ⟨rowCoord_le_coord V A hf, ?_⟩
  unfold rowCoord at hf
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (⟨u, _, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact fun _ => rfl
    · intro p
      change character u (z * p.val.2) = character u p.val.2
      simp only [character, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
      change character u z * character u p.val.2 = character u p.val.2
      rw [hspan u hu, one_mul]
  | algebraMap c => exact fun _ => rfl
  | add g h _ _ hg hh => exact fun p => congrArg₂ (· + ·) (hg p) (hh p)
  | mul g h _ _ hg hh => exact fun p => congrArg₂ (· * ·) (hg p) (hh p)

end Q475
