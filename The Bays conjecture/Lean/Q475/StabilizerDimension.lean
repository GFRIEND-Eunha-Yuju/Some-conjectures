import Q475.DenominatorBase
import Q475.EACIndependent

namespace Q475

/-- An infinite orbit in one multiplicative coordinate supplies one further
algebraically independent function over any invariant independent family. -/
theorem stabilizer_dimension {n : ℕ} (V : Set (Point n)) (ht : Toric V)
    (hd : DimLE V n) (z : ℝ → Fin n → ℂ) (i : Fin n)
    (hinj : Function.Injective (fun s => z s i)) (hz : ∀ s, z s ∈ pureStabilizer V)
    (f : Fin n → V → ℂ) (hf : ∀ j, f j ∈ coord V) (hind : AlgebraicIndependent ℂ f)
    (hinv : ∀ s j (p : V), f j ⟨(p.val.1, z s * p.val.2), ((hz s).2 p.val).mp p.property⟩ =
      f j p) : False := by
  let π := fun p : V => fun j => f j p
  let g := fun (j : Fin n) (v : Fin n → ℂ) => v j
  let u := fun p : V => p.val.2 i
  have hfiber (p : V) : Set.Infinite (u '' {q | π q = π p}) := by
    have hu : Function.Injective (fun s => z s i * p.val.2 i) := by
      intro s t h
      exact hinj (mul_right_cancel₀ (ht p i) h)
    apply (Set.infinite_range_of_injective hu).mono
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨(p.val.1, z s * p.val.2), ((hz s).2 p.val).mp p.property⟩,
      funext fun j => hinv s j p, rfl⟩
  let F : Fin (n+1) → V → ℂ := Fin.cons u f
  have hF : AlgebraicIndependent ℂ F :=
    independent_cons_of_infinite_fibers π g u hind hfiber
  have hm (j : Fin (n+1)) : F j ∈ coord V := by
    cases j using Fin.cases with
    | zero =>
      rw [show F 0 = u from rfl]
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    | succ j =>
      simpa only [F, Fin.cons_succ] using hf j
  apply hd (F ∘ (finSuccEquiv n).symm) (fun t => hm _)
  exact hF.comp _ (finSuccEquiv n).symm.injective

end Q475
