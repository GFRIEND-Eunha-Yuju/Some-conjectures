import Mathlib

/-! An affine factor of an automorphism preserving a weighted linear system. -/

namespace Q476.CurveInvariant

open Module

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Lift an eigenvector modulo an eigenline. This also covers a nontrivial
Jordan block with a repeated eigenvalue. -/
theorem exists_flag {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : Module.End K V) (hdim : 2 ≤ finrank K V) :
    ∃ (x y : V) (l u v : K), x ≠ 0 ∧ (∀ c : K, c • x ≠ y) ∧
      T x = l • x ∧ T y = u • y + v • x := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (show 0 < finrank K V by omega)
  obtain ⟨l, hl⟩ := T.exists_eigenvalue
  obtain ⟨x, hx⟩ := hl.exists_hasEigenvector
  let line := Submodule.span K ({x} : Set V)
  have one : finrank K line = 1 := finrank_span_singleton hx.2
  have : Nontrivial (V ⧸ line) := by
    have h := line.finrank_quotient_add_finrank
    apply Module.nontrivial_of_finrank_pos (R := K)
    omega
  have stable : line ≤ line.comap T := by
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    change T (c • x) ∈ line
    rw [map_smul, hx.apply_eq_smul]
    exact line.smul_mem _ (line.smul_mem _ (Submodule.mem_span_singleton_self x))
  obtain ⟨u, hu⟩ := Module.End.exists_eigenvalue (line.mapQ line T stable)
  obtain ⟨q, hq⟩ := hu.exists_hasEigenvector
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective line q
  have hy : y ∉ line := by
    intro h
    exact hq.2 (by simpa only [Submodule.Quotient.mk_eq_zero] using h)
  have diff : T y - u • y ∈ line := by
    rw [← Submodule.Quotient.eq line, Submodule.Quotient.mk_smul]
    exact hq.apply_eq_smul
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp diff
  refine ⟨x, y, l, u, v, hx.2, fun c hc => hy (Submodule.mem_span_singleton.mpr
    ⟨c, hc⟩), hx.apply_eq_smul, ?_⟩
  exact (sub_eq_iff_eq_add.mp hv.symm).trans (add_comm _ _)

variable {F : Type*} [Field F] [Algebra K F]

/-- The weight cancels in the quotient of two sections. Over an algebraically
closed constant field the quotient is transcendental by independence. -/
theorem exists_affine_coordinate (σ : F ≃ₐ[K] F) (L : Submodule K F)
    [FiniteDimensional K L] (hdim : 2 ≤ finrank K L) (h : F) (hne : h ≠ 0)
    (stable : ∀ x ∈ L, h * σ x ∈ L) :
    ∃ t : F, Transcendental K t ∧ ∃ a b : K, a ≠ 0 ∧
      σ t = algebraMap K F a * t + algebraMap K F b := by
  let T : Module.End K L :=
    ((LinearMap.mul K F h).comp σ.toLinearEquiv.toLinearMap).restrict (p := L) (q := L) stable
  obtain ⟨x, y, l, u, v, hx, hy, ex, ey⟩ := exists_flag T hdim
  have hxF : (x : F) ≠ 0 := fun e => hx (Subtype.ext e)
  have exF : h * σ x = algebraMap K F l * (x : F) := by
    rw [← Algebra.smul_def]
    exact congrArg L.subtype ex
  have eyF : h * σ y = algebraMap K F u * (y : F) + algebraMap K F v * (x : F) := by
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    exact congrArg L.subtype ey
  have hl : algebraMap K F l ≠ 0 := by
    intro e
    rw [e, zero_mul] at exF
    exact mul_ne_zero hne ((map_ne_zero_iff σ σ.injective).mpr hxF) exF
  have nonconstant (c : K) : algebraMap K F c ≠ (y : F) / (x : F) := by
    intro e
    apply hy c
    apply Subtype.ext
    change c • (x : F) = (y : F)
    rw [Algebra.smul_def]
    exact (eq_div_iff hxF).mp e
  have affine : σ ((y : F) / (x : F)) =
      algebraMap K F (u / l) * ((y : F) / (x : F)) + algebraMap K F (v / l) := by
    rw [map_div₀, ← mul_div_mul_left (σ y) (σ x) hne, eyF, exF,
      map_div₀, map_div₀]
    field_simp
    <;> ring
  refine ⟨(y : F) / (x : F), ?_, u / l, v / l, ?_, affine⟩
  · intro alg
    have hm : (y : F) / (x : F) ∈ algebraicClosure K F :=
      mem_algebraicClosure_iff.mpr alg
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K F)] at hm
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    exact nonconstant c hc
  · intro hz
    rw [hz, map_zero, zero_mul, zero_add] at affine
    apply nonconstant (v / l)
    apply σ.injective
    rw [σ.commutes, affine]

end Q476.CurveInvariant
