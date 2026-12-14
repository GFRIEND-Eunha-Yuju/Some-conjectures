import Q476.ClosureFind
import Q476.ClosureLinear
import Q476.ClosurePure
import Q476.ClosureCone
import Q476.ConeIdeal
import Q476.ConeDrop

/-!
# Q476. A uniform linear bound for a fixed hypersurface section

Each nonempty irreducible closed subset has a cone of positive
transcendence degree. The minimal primes of a principal section bound
that degree by two. This gives a pencil and a linear Hilbert bound
before any return length is chosen.
-/

namespace Q476.GeomTargetUpper

open MvPolynomial TopologicalSpace Order Algebra Algo GeomPencilSpace
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {d : ℕ}

/-- Imposing additional equations can only decrease the dimension. -/
theorem piece_le {I J : Ideal (MvPolynomial (Fin d) K)} (h : I ≤ J) (n : ℕ) :
    Module.finrank K (piece J n) ≤ Module.finrank K (piece I n) := by
  let φ := (Ideal.Quotient.factorₐ K h).toLinearMap
  have incl : piece J n ≤ (piece I n).map φ := by
    intro x hx
    obtain ⟨p, hp, heq⟩ := Submodule.mem_map.mp hx
    refine Submodule.mem_map.mpr ⟨Ideal.Quotient.mk I p,
      Submodule.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    exact (Ideal.Quotient.factorₐ_apply_mk K h p).trans heq
  exact (Submodule.finrank_mono incl).trans (Submodule.finrank_map_le φ (piece I n))

private theorem cone_rank_le (J : Ideal (MvPolynomial (Fin d) K))
    (hj : J.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (components : ∀ P ∈ J.minimalPrimes, Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ P) = 2)
    (Z : Set (NormalPoint K d)) (irr : IsIrreducible Z)
    (sub : Z ⊆ {x : NormalPoint K d | x.val ∈ zeroLocus K J}) :
    Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ coneIdeal Z) ≤ 2 := by
  have van : J ≤ vanishingIdeal K (Subtype.val '' Z) := by
    intro f hf
    rintro _ ⟨x, hx, rfl⟩
    exact sub hx f hf
  have incl : J ≤ coneIdeal Z := hj.toIdeal_homogeneousCore_eq_self.symm.trans_le
    (Ideal.homogeneousCore_mono _ van)
  letI : (coneIdeal Z).IsPrime := cone_prime irr
  obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le incl
  exact (trdeg_le_of_surjective (Ideal.Quotient.factorₐ K hle)
    (Ideal.Quotient.factor_surjective hle)).trans_eq (components P hP)

/-- The empty section is allowed. A chain of length two in a nonempty
projective section would give a cone of transcendence degree at least three. -/
theorem pure_curve_dimension (J : Ideal (MvPolynomial (Fin d) K))
    (hj : J.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (components : ∀ P ∈ J.minimalPrimes, Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ P) = 2) :
    topologicalKrullDim {x : NormalPoint K d | x.val ∈ zeroLocus K J} ≤ 1 := by
  let S := {x : NormalPoint K d | x.val ∈ zeroLocus K J}
  have closed : IsClosed S := cone_closed J hj
  change topologicalKrullDim S ≤ 1
  rw [topologicalKrullDim, krullDim]
  refine iSup_le fun c => ?_
  suffices c.length ≤ 1 by exact_mod_cast this
  by_contra! hlen
  let f := IrreducibleCloseds.map (Subtype.val : S → NormalPoint K d) continuous_subtype_val
  have hf : StrictMono f := IrreducibleCloseds.map_strictMono_of_isInducing .subtypeVal
  let z := fun i : Fin (c.length + 1) => f (c i)
  let r := fun i => Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ coneIdeal (z i))
  have grow : StrictMono r := by
    intro i j hij
    have strict : z i < z j := hf (c.strictMono hij)
    have less : (z i : Set (NormalPoint K d)) ⊂ (z j : Set (NormalPoint K d)) := strict
    exact cone_drop _ _ (cone_prime (z j).isIrreducible) (cone_prime (z i).isIrreducible)
      (cone_strict (z i).isClosed less)
  have low (n : ℕ) (hn : n < c.length + 1) : (n : Cardinal) < r ⟨n, hn⟩ := by
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      have prime : (RingHom.ker (eval (0 : Fin d → K))).IsPrime := RingHom.ker_isPrime _
      have irr := (z ⟨0, hn⟩).isIrreducible
      exact lt_of_le_of_lt bot_le (cone_drop _ _ (cone_prime irr) prime (cone_vertex irr.nonempty))
    | succ n ih =>
      rw [Nat.cast_succ]
      exact lt_of_le_of_lt (Cardinal.natCast_add_one_le_iff.mpr (ih (by omega)))
        (grow (by simp))
  let i : Fin (c.length + 1) := ⟨2, by omega⟩
  have upper : r i ≤ 2 := by
    apply cone_rank_le J hj components _ (z i).isIrreducible
    apply closure_minimal _ closed
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  exact (not_lt_of_ge upper) (by simpa [i] using low 2 (by omega))

private theorem extend_upper (H : ℕ → ℕ) (A : ℕ)
    (upper : ∃ N : ℕ, ∀ n ≥ N, (H n : ℝ) ≤ A * (n : ℝ) + A) :
    ∃ Δ : ℕ, 0 < Δ ∧ ∀ n : ℕ, (H n : ℝ) ≤ Δ * (n : ℝ) + Δ := by
  obtain ⟨N, hN⟩ := upper
  let Δ := A + (Finset.range N).sup H + 1
  have hA : (A : ℝ) ≤ Δ := Nat.cast_le.mpr (by unfold Δ; omega)
  refine ⟨Δ, by unfold Δ; omega, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (add_le_add (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)) hA)
  · have hsmall : H n ≤ (Finset.range N).sup H :=
      Finset.le_sup (f := H) (Finset.mem_range.mpr (lt_of_not_ge hn))
    have hle : (H n : ℝ) ≤ Δ := Nat.cast_le.mpr (by unfold Δ; omega)
    exact hle.trans (le_add_of_nonneg_left (by positivity))

variable [IsAlgClosed K] [CharZero K]

theorem upper_of_pure (J : Ideal (MvPolynomial (Fin d) K))
    (hj : J.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (components : ∀ P ∈ J.minimalPrimes, Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ P) = 2) :
    ∃ Δ : ℕ, 0 < Δ ∧ ∀ n : ℕ,
      (Module.finrank K (piece J n) : ℝ) ≤ Δ * (n : ℝ) + Δ := by
  obtain ⟨r, L, M, _, _, step⟩ := exists_reduction J hj _ (cone_closed J hj)
    (pure_curve_dimension J hj components) (fun _ => Iff.rfl)
  exact extend_upper (fun n => Module.finrank K (piece J n)) (monomialCount d r)
    (linear_upper J L M r step)

/-- The bound depends only on the surface ideal and the cutting form. -/
theorem target_upper (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (ht : Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ I) = 3)
    (F : MvPolynomial (Fin d) K) {m : ℕ} (hF : F.IsHomogeneous m) (hne : F ∉ I) :
    ∃ Δ : ℕ, 0 < Δ ∧ ∀ n : ℕ,
      (Module.finrank K (piece (I ⊔ Ideal.span {F}).radical n) : ℝ) ≤ Δ * (n : ℝ) + Δ := by
  have homogeneous : (I ⊔ Ideal.span {F}).IsHomogeneous (homogeneousSubmodule (Fin d) K) := by
    refine hi.sup ?_
    apply Ideal.homogeneous_span
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact ⟨m, hF⟩
  obtain ⟨Δ, hΔ, upper⟩ := upper_of_pure _ homogeneous
    (fun _ h => Q476.Algo.Closure.trdeg_minimal_hypersurface ht hne h)
  refine ⟨Δ, hΔ, fun n => ?_⟩
  have hle : (Module.finrank K (piece (I ⊔ Ideal.span {F}).radical n) : ℝ) ≤
      Module.finrank K (piece (I ⊔ Ideal.span {F}) n) :=
    Nat.cast_le.mpr (piece_le Ideal.le_radical n)
  exact hle.trans (upper n)

end Q476.GeomTargetUpper
