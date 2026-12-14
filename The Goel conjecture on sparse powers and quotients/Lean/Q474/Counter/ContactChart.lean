import Q474.Counter.UniformReduction
import Q474.Counter.HomogeneousReduction

/-! A single integer controls contact on a whole chart, including all
specializations of auxiliary variables. The equations of the chart may
include inverses of unit monomials. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.EffectiveVojta.HomogContact
open scoped NumberField Classical

namespace Q474.Counter
variable {k K σ ι : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    {X : Scheme.{0}} {π : X ⟶ Sp k} {D : Set X}

theorem product_guard (v : FinPlace K) (a b : ℕ) (h : v.valuation K ((a * b : ℕ) : K) = 1) :
    v.valuation K (a : K) = 1 ∧ v.valuation K (b : K) = 1 := by
  have hu (m : ℕ) : v.valuation K (m : K) ≤ 1 := (v.abv_le_one_iff _).mp
    (v.isNonarchimedean.apply_natCast_le_one (map_zero_le v.abv 1) (map_one v.abv))
  rw [Nat.cast_mul, map_mul] at h
  exact ⟨le_antisymm (hu a) (h.symm.le.trans (mul_le_of_le_one_right zero_le (hu b))),
    le_antisymm (hu b) (h.symm.le.trans (mul_le_of_le_one_left zero_le (hu a)))⟩

theorem chart_contact [Fintype ι] (c : Homogeneous π D) (r : k →+* K)
    (coord : Fin c.embedding.n → σ)
    (p : ι → MvPolynomial σ k) (f : MvPolynomial σ k)
    (h : ∀ (F : Type) [Field F] (e : k →+* F) (u : σ → F),
      (∀ i, (p i).eval₂ e u = 0) →
      (∀ q ∈ c.equations, q.eval₂ e (u ∘ coord) = 0) → f.eval₂ e u = 0) :
    ∃ B : ℕ, 0 < B ∧ ∀ v : FinPlace K, v.valuation K (B : K) = 1 →
      ∀ x : X.pt K, (π.pt x).toRingHom = r →
      ∀ u : σ → K, (∀ j, v.valuation K (u j) ≤ 1) →
      c.embedding.Rep x (u ∘ coord) → Primitive (v.valuation K) (u ∘ coord) →
      (∀ i, (p i).eval₂ r u = 0) → c.hit x v → v.valuation K (f.eval₂ r u) < 1 := by
  let q := fun t : ↥(c.equations.toFinset) => t.val
  let eqs := Sum.elim p (fun t => MvPolynomial.rename coord (q t))
  obtain ⟨A,hA,ha⟩ := uniform_reduction r eqs f (by
    intro F _ e u he
    refine h F e u (fun i => he (.inl i)) ?_
    intro b hb
    have h' := he (.inr ⟨b, List.mem_toFinset.mpr hb⟩)
    change (MvPolynomial.rename coord b).eval₂ e u = 0 at h'
    rwa [MvPolynomial.eval₂_rename] at h')
  obtain ⟨E,hE,he⟩ := coefficient_denominator r q
  refine ⟨A * E, Nat.mul_pos hA hE, ?_⟩
  intro v hv x hx u hu hr hprim hp hit
  obtain ⟨hvA, hvE⟩ := product_guard v A E hv
  apply (ha v hvA).2 u hu
  rintro (i|t)
  · change v.valuation K ((p i).eval₂ r u) < 1
    rw [hp i, map_zero]
    exact zero_lt_one
  · change v.valuation K ((MvPolynomial.rename coord (q t)).eval₂ r u) < 1
    rw [MvPolynomial.eval₂_rename, ← hx]
    refine equation_of_contact hit hr hprim (List.mem_toFinset.mp t.property) ?_
    rw [hx]
    exact he v hvE t

end Q474.Counter
