import Mathlib
import Q473.Limit.FixedPrime
import Q473.DepthBridge.GLTopology
import Q473.DepthBridge.GLFaithful
import Q473.DepthBridge.GLReduction
import Q473.DepthBridge.Primitive

/-! The depth bound for a finite list of integral models. -/

namespace Q473.DepthBridge

open Q473.Limit Q473.Rank

variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]

/-- The degree bound may depend on the number of factors and the subgroup index. -/
def IsogenyBounds {σ : Type} [Fintype σ] (A : σ → Matrix N N ℤ)
    (family : Set (Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))) : Prop :=
  ∀ r B : ℕ, letI := padicBlockAction p N (Matrix.GeneralLinearGroup N ℤ_[p]) r;
    ∃ C : ℕ, ∀ H ∈ family, ∀ U : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]), U ≤ H →
    0 < U.relIndex H → U.relIndex H ≤ B →
    ∀ (W : Submodule ℚ_[p] (Fin r × N → ℚ_[p])) (k : ℕ),
    let S := thickening (padicLattice p (Fin r × N)) W (p : ℚ_[p]) k
    (∀ g ∈ U, Set.MapsTo (g • ·) S S) → HasIsogenyData A S k C

theorem gl_depth_bound {σ : Type} [Fintype σ] (A : σ → Matrix N N ℤ)
    (hsplit : ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (y : σ → F),
      HasRepeatedBlocks (linComb A y))
    (family : Set (Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])))
    (hiso : IsogenyBounds A family) (h : ℕ) :
    ∃ B : ℕ, ∀ H ∈ family, ∀ (n : ℕ) (v : N → ZMod (p ^ n)),
      addOrderOf v = p ^ n →
      (∀ z ∈ Subgroup.derivedSeries H h,
        ((z : Matrix.GeneralLinearGroup N ℤ_[p]).val.map (PadicInt.toZModPow n)).mulVec v = v) →
      n ≤ B := by
  letI := gl_compact p N
  letI := gl_topologicalGroup p N
  obtain ⟨B, hb⟩ := fixed_prime_depth_bound A hsplit
    (fun (g : Matrix.GeneralLinearGroup N ℤ_[p]) i j => ((g.val i j : ℤ_[p]) : ℚ_[p]))
    (glAction_apply p N) family hiso h
  refine ⟨B, ?_⟩
  intro H hH n v hv hfix
  by_cases hn : 0 < n
  · obtain ⟨x, hx, hprim⟩ := exists_primitive_lift p N hn v hv
    apply hb H hH x hprim n
    intro z hz
    rw [glReduction_apply p N n, hx]
    exact hfix z hz
  · omega

/-- One bound works simultaneously for every allowed model, subgroup and level. -/
theorem uniform_finite_models_depth {T : Type} [Fintype T] {σ : T → Type}
    [∀ t, Fintype (σ t)] (A : ∀ t, σ t → Matrix N N ℤ)
    (hsplit : ∀ t (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (y : σ t → F),
      HasRepeatedBlocks (linComb (A t) y))
    (family : T → Set (Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])))
    (hiso : ∀ t, IsogenyBounds (A t) (family t)) (h : ℕ) :
    ∃ B : ℕ, ∀ t, ∀ H ∈ family t, ∀ (n : ℕ) (v : N → ZMod (p ^ n)),
      addOrderOf v = p ^ n →
      (∀ z ∈ Subgroup.derivedSeries H h,
        ((z : Matrix.GeneralLinearGroup N ℤ_[p]).val.map (PadicInt.toZModPow n)).mulVec v = v) →
      n ≤ B := by
  classical
  have hlocal := fun t => gl_depth_bound (A t) (hsplit t) (family t) (hiso t) h
  choose b hb using hlocal
  refine ⟨Finset.univ.sup b, ?_⟩
  intro t H hH n v hv hf
  exact (hb t H hH n v hv hf).trans (Finset.le_sup (f := b) (Finset.mem_univ t))

end Q473.DepthBridge
