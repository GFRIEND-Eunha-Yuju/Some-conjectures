import Q476.GeomBuildInverse
import Q476.GeomSecondBounds

/-! Only an upper bound for the powers of the image coordinates is
needed. Repeating that block gives its slope, without changing fields. -/

namespace Q476.GeomImageBound

open GeomPairSlope GeomProjection GeomPairDegrees
open scoped Pointwise

variable {L E X : Type*} [Field L] [Field E] [Algebra L E] {d : ℕ}

theorem image_bound (y : X → Fin d → L)
    (m : MonomialOrder (Sigma (GeomGraphLinear.PadIndex (Fin d)) ⊕ Fin d))
    (R : Subalgebra L (X → L)) (hy : ∀ i, (fun z => y z i) ∈ R)
    (η : R →ₐ[L] E) (hη : Function.Injective η) (hE : Algebra.trdeg L E = 1)
    (V : Submodule L E)
    (hV : V = Submodule.span L (Set.range fun i : Fin d => η ⟨fun z => y z i, hy i⟩))
    (Δ r : ℕ)
    (upper : ∀ n : ℕ, (Module.finrank L ↥(V^n) : ℝ) ≤ Δ * (n : ℝ) + Δ)
    (rank : V = 1 ∨ 0 < Module.finrank (functionField V) E ∧
      Module.finrank (functionField V) E ≤ r) :
    ImageBound V Δ r := by
  rcases rank with h | ⟨pos,bound⟩
  · exact Or.inl h
  obtain ⟨a,b,c,N,hN⟩ := GeomPairRank.pair_linear (fun z => ![y z]) y m R hy hy η hη hE
  have pair : Affine V V (a : ℝ) (b : ℝ) c := by
    rw [hV]
    exact ⟨N,hN⟩
  obtain ⟨M, hM⟩ := pair
  have slope : HasSlope (fun n => Module.finrank L ↥(V^n)) (a : ℝ) := by
    refine HasSlope.of_affine ((b : ℝ) * M + c - (a : ℝ) * M) (M+M) ?_
    intro n hn
    have h := hM (n-M) M (by omega) le_rfl
    rw [← pow_add, Nat.sub_add_cancel (by omega : M ≤ n), Nat.cast_sub (by omega : M ≤ n)] at h
    rw [h]
    ring
  have linear : HasSlope (fun n => Δ*n + Δ) (Δ : ℝ) := by
    exact HasSlope.of_affine (Δ : ℝ) 0 (fun n _ => by push_cast; rfl)
  refine Or.inr ⟨pos,bound,a,slope.mono linear ⟨0,?_⟩,slope⟩
  intro n _
  exact_mod_cast upper n

end Q476.GeomImageBound
