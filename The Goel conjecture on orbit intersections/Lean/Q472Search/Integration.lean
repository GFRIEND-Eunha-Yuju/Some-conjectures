import Q472.FullMatch
import Q472Search.ToCore
import Q472.Univariate.Arithmetic

namespace Q472.FullMatch
open Q472.Arithmetic.Readout Q472.Spectral Q472.Height.Blocks Q472.Exponential
variable {K I J ι : Type} [Field K] [NumberField K] [DecidableEq K]
    [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]

theorem fromJacobian (coords : List ι) (hcoords : ∀ i, i ∈ coords) (σ : K →+* ℂ)
    (a : I → Kˣ) (b : J → Kˣ) (i : I) (j : J)
    (ha : ¬ IsOfFinOrder (a i)) (hb : ¬ IsOfFinOrder (b j))
    (hl : ∀ u v : I, u ≠ v → ¬ IsOfFinOrder (a u / a v))
    (hr : ∀ u v : J, u ≠ v → ¬ IsOfFinOrder (b u / b v))
    (x : I → ℕ → ι → ℂ) (y : J → ℕ → ι → ℂ)
    (L : I → (ι → ℂ) →ₗ[ℂ] ℂ) (M : J → (ι → ℂ) →ₗ[ℂ] ℂ)
    (hx : ∀ u k, L u (x u k) = 1) (hy : ∀ v k, M v (y v k) = 1)
    (hx' : ∀ u v, v ≠ u → ∀ k, L u (x v k) = 0)
    (hy' : ∀ u v, v ≠ u → ∀ k, M u (y v k) = 0)
    (p q : I → J → Polynomial K)
    (hp : ∀ u v (k : ℕ), L u (y v k) = σ ((p u v).eval (k : K)))
    (hq : ∀ u v (k : ℕ), M v (x u k) = σ ((q u v).eval (k : K)))
    (P : I → ι → Polynomial K) (Q : J → ι → Polynomial K)
    (hP : ∀ u n l, x u n l = σ ((P u l).eval (n : K)))
    (hQ : ∀ v m l, y v m l = σ ((Q v l).eval (m : K)))
    (D : Lattice.TraceSearch.Data K) (indices : List I) (perms : List (I ≃ J))
    (hall : ∀ z, z ∈ indices) (hperm : ∀ e, e ∈ perms)
    (u : I → List (ι → K)) (v : J → List (ι → K))
    (hu : ∀ i (n : ℕ) k, x i n k = σ (Residual.Vector.eval (u i) n k))
    (hv : ∀ j (m : ℕ) k, y j m k = σ (Residual.Vector.eval (v j) m k))
    (fs : I → List ((ι → K) →+ ℚ))
    (hfs : ∀ e : I ≃ J, Residual.Compile.Separates
      (fun i => scaled (fun r s => (p r s).eval 0) u i (e i)) (fun i => v (e i)) fs)
    (N : ℕ) (hN : Encoding.Tail.bound coords σ a b i j p q P Q (Q472Search.envelope (Fintype.card (I ⊕ J)) (Module.finrank ℚ K) (NumberField.discr K).natAbs : ℝ) ≤ N)
    (test : ℕ → ℕ → Bool)
    (htest : ∀ n m, test n m = true ↔
      (∑ l, term (roots σ a) x n l) = (∑ l, term (roots σ b) y m l)) :
    Decision.Solver.Valid test
      (solution D indices perms a b (fun r s => (p r s).eval 0) u v fs N) := by
  exact valid coords hcoords σ a b i j ha hb hl hr x y L M hx hy hx' hy'
    p q hp hq P Q hP hQ (Nat.cast_nonneg _) Q472Search.block_estimate_all D indices
    perms hall hperm u v hu hv fs hfs N hN test htest

theorem projective (K : Type) [Field K] [NumberField K] :
    Q472.Univariate.Arithmetic.ProjectiveInput (Arithmetic.FinitePlaces.standard K) := by
  intro s
  exact ⟨_, Nat.cast_nonneg _, Q472Search.block_estimate_all⟩

end Q472.FullMatch

#print axioms Q472.FullMatch.fromJacobian
#print axioms Q472.FullMatch.projective
