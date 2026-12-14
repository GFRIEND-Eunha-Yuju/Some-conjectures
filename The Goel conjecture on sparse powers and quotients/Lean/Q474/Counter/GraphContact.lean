import Q474.Counter.ContactChart

/-! Closed graph over integral affine parameters. A primitive representative
of the projective point is chosen separately at each finite place. No
projective coordinate needs to remain a unit along the orbit. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.EffectiveVojta.HomogContact
open scoped NumberField Classical

namespace Q474.Counter
variable {k K σ ι : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    {X : Scheme.{0}} {π : X ⟶ Sp k} {D : Set X}

theorem guard_of_dvd (v : FinPlace K) {a b : ℕ} (hd : a ∣ b)
    (h : v.valuation K (b : K) = 1) : v.valuation K (a : K) = 1 := by
  obtain ⟨c,rfl⟩ := hd
  exact (product_guard v a c h).1

set_option maxHeartbeats 600000 in
theorem graph_contact [Fintype ι] (c : Homogeneous π D) (r : k →+* K)
    (p : ι → MvPolynomial (Fin c.embedding.n ⊕ σ) k) (f : MvPolynomial σ k)
    (h : ∀ (F : Type) [Field F] (e : k →+* F) (w : Fin c.embedding.n → F) (t : σ → F),
      (∃ j, w j ≠ 0) → (∀ i, (p i).eval₂ e (Sum.elim w t) = 0) →
      (∀ q ∈ c.equations, q.eval₂ e w = 0) → f.eval₂ e t = 0) :
    ∃ B : ℕ, 0 < B ∧ ∀ v : FinPlace K, v.valuation K (B : K) = 1 →
      ∀ x : X.pt K, (π.pt x).toRingHom = r →
      ∀ t : σ → K, (∀ j, v.valuation K (t j) ≤ 1) →
      (∀ w, c.embedding.Rep x w → ∀ i, (p i).eval₂ r (Sum.elim w t) = 0) →
      c.hit x v → v.valuation K (f.eval₂ r t) < 1 := by
  let g (j : Fin c.embedding.n) : MvPolynomial (Fin c.embedding.n ⊕ σ) k :=
    MvPolynomial.X (Sum.inl j) * MvPolynomial.rename Sum.inr f
  have he (j : Fin c.embedding.n) (F : Type) [Field F] (e : k →+* F)
      (u : Fin c.embedding.n ⊕ σ → F)
      (hp : ∀ i, (p i).eval₂ e u = 0)
      (hq : ∀ q ∈ c.equations, q.eval₂ e (u ∘ Sum.inl) = 0) : (g j).eval₂ e u = 0 := by
    unfold g
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_rename]
    by_cases hj : u (.inl j) = 0
    · rw [hj, zero_mul]
    apply mul_eq_zero_of_right
    apply h F e (u ∘ Sum.inl) (u ∘ Sum.inr) ⟨j,hj⟩ _ hq
    have hu : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by
      funext a
      cases a <;> rfl
    rwa [hu]
  choose b hb htest using fun j => chart_contact c r Sum.inl p (g j) (he j)
  refine ⟨∏ j, b j, Finset.prod_pos (fun j _ => hb j), ?_⟩
  intro v hv x hx t ht hp hit
  obtain ⟨w,hw,hw'⟩ := exists_primitive_rep (v.valuation K) c.embedding x
  obtain ⟨j,hj⟩ := hw'.2
  have hb' := guard_of_dvd v (Finset.dvd_prod_of_mem b (Finset.mem_univ j)) hv
  have hu : ∀ i, v.valuation K (Sum.elim w t i) ≤ 1 := by
    rintro (i|i)
    · exact hw'.1 i
    · exact ht i
  have hlt := htest j v hb' x hx (Sum.elim w t) hu hw hw' (hp w hw) hit
  simp only [g, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_rename,
    Sum.elim_inl, map_mul, hj, one_mul] at hlt
  exact hlt

end Q474.Counter
