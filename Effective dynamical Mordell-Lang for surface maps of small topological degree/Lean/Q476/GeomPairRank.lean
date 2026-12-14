import Q476.GeomGraphLinear
import Q476.GeomChartRank
import Q476.GeomProductTransfer

/-!
# Q476. Ranks of the two coordinate spaces of a curve

Pad the given pair by the constant coordinate one in a third factor.
In degree zero that factor contributes the unit submodule. The product
rank formula is exact also on the two coordinate axes.
-/

namespace Q476.GeomPairRank

open scoped Pointwise
open GeomGraphLinear

variable {X K E A J : Type*} [Field K] [Field E] [Algebra K E] [Fintype A] [Fintype J]

theorem pair_eq_finrank (x : X → Fin 1 → A → K) (y : X → J → K)
    (B : Subalgebra K (X → K)) (hx : ∀ i, (fun z => x z 0 i) ∈ B)
    (hy : ∀ j, (fun z => y z j) ∈ B) (η : B →ₐ[K] E) (hη : Function.Injective η)
    (p q : ℕ) :
    Module.finrank K (GeomGraded.values (D := fun _ : Fin 1 => A) x y ![p] q) =
      Module.finrank K
        ↥((Submodule.span K (Set.range fun i : A => η ⟨fun z => x z 0 i, hx i⟩)) ^ p *
          (Submodule.span K (Set.range fun j : J => η ⟨fun z => y z j, hy j⟩)) ^ q) := by
  have hmem (i : Sigma (PadIndex A) ⊕ J) :
      (fun z => GeomLocal.coordinates (pad (x z) 1) (y z) i) ∈ B := by
    rcases i with ⟨i, j⟩ | j
    · fin_cases i
      · exact hx j
      · exact B.one_mem
    · exact hy j
  let coord : Sigma (PadIndex A) ⊕ J → B := fun i => ⟨_, hmem i⟩
  have h := GeomChartRank.hilbert_eq_finrank_ranges
    (D := PadIndex A) (fun z => pad (x z) 1) y B coord (fun _ => rfl) η hη ![p, q, 0]
  rw [hilbert_pad] at h
  let U := Submodule.span K (Set.range fun i : A => η ⟨fun z => x z 0 i, hx i⟩)
  let V := Submodule.span K (Set.range fun j : J => η ⟨fun z => y z j, hy j⟩)
  let W := Submodule.span K (Set.range fun j : PadIndex A 1 => η (coord (Sum.inl ⟨1, j⟩)))
  change _ = Module.finrank K ↥(U ^ p * V ^ q * W ^ (0 : ℕ)) at h
  have heq : U ^ p * V ^ q * W ^ (0 : ℕ) = U ^ p * V ^ q := by
    rw [pow_zero, mul_one]
  exact h.trans (congrArg (fun S : Submodule K E => Module.finrank K S) heq)

/-- Transfer the eventual linear formula with the same two integral slopes,
the same constant and the same threshold. -/
theorem pair_linear (x : X → Fin 1 → A → K) (y : X → J → K)
    (m : MonomialOrder (Sigma (PadIndex A) ⊕ J)) (B : Subalgebra K (X → K))
    (hx : ∀ i, (fun z => x z 0 i) ∈ B) (hy : ∀ j, (fun z => y z j) ∈ B)
    (η : B →ₐ[K] E) (hη : Function.Injective η) (hE : Algebra.trdeg K E = 1) :
    ∃ (a b : ℕ) (c : ℝ) (N : ℕ), ∀ p q : ℕ, N ≤ p → N ≤ q →
      (Module.finrank K
        ↥((Submodule.span K (Set.range fun i : A => η ⟨fun z => x z 0 i, hx i⟩)) ^ p *
          (Submodule.span K (Set.range fun j : J => η ⟨fun z => y z j, hy j⟩)) ^ q) : ℝ) =
        (a : ℝ) * p + (b : ℝ) * q + c := by
  obtain ⟨a, b, c, N, hN⟩ := GeomGraphLinear.pair_linear x y m B hx hy η hη hE
  refine ⟨a, b, c, N, ?_⟩
  intro p q hp hq
  rw [← pair_eq_finrank x y B hx hy η hη p q]
  exact hN p q hp hq

end Q476.GeomPairRank
