import Q474.Counter.ClosedGraph

/-! Specialize the support identity in the coordinate ring of the actual
closed graph. The graph point is allowed to vary with the place. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.EffectiveVojta.HomogContact
open OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

namespace Q474.Counter

variable {k R K : Type} [Field k] [NumberField k] [CommRing R] [Field K] [NumberField K]
    {X Y : Scheme.{0}} {π : X ⟶ Sp k} {D : Set X}

set_option maxHeartbeats 800000 in
theorem closed_graph_contact (c : Homogeneous π D) (b : k →+* R) (p : Y ⟶ X) (g : Y ⟶ Sp R)
    [IsClosedImmersion (prod.lift g (p ≫ c.embedding.j))] (a : R)
    (hbase : ∀ (F : Type) [Field F] (y : Y.pt F),
      (π.pt (p.pt y)).toRingHom = (g.pt y).toRingHom.comp b)
    (hs : ∀ (F : Type) [Field F] (y : Y.pt F), (p.pt y).support ∈ D →
      (g.pt y).toRingHom a = 0)
    (test : FinPlace K → (R →+* K) → Prop)
    (hb : ∀ a, ∀ᶠ v in cofinite, ∀ e, test v e → v.valuation K (e a) ≤ 1) :
    ∀ᶠ v in cofinite, ∀ y : Y.pt K, test v (g.pt y).toRingHom →
      c.hit (p.pt y) v → v.valuation K ((g.pt y).toRingHom a) < 1 := by
  letI : Finite c.embedding.ι := Finite.of_equiv _ c.embedding.index
  have hc : ∀ᶠ v in cofinite, ∀ q : ↥(c.equations.toFinset), ∀ d : ↥(q.val.support),
      ∀ e, test v e → v.valuation K (e (b (q.val.coeff d.val))) ≤ 1 :=
    eventually_all.mpr fun q => eventually_all.mpr fun d => hb _
  have htest := fun i => polynomial_reduction _ _ (graph_radical c b p g a hbase hs i) test hb
  filter_upwards [hc, eventually_all.mpr htest] with v hv h y hy hit
  obtain ⟨u,hu,hprim⟩ := exists_primitive_rep (v.valuation K) c.embedding (p.pt y)
  let w := u ∘ c.embedding.index.symm
  have hw : PSpace.Rep ((p ≫ c.embedding.j).pt y) w := by
    rw [Scheme.pt.pt_comp]
    exact hu
  obtain ⟨i,hi⟩ := hprim.2
  have he : ∀ q ∈ graphIdealSet c b p g,
      v.valuation K (q.eval₂ (g.pt y).toRingHom w) < 1 := by
    intro q hq
    rcases hq with hq | ⟨q,hq,rfl⟩
    · have hq' := (PSpace.Rep.exists_lift_iff g (p ≫ c.embedding.j) (g.pt y) hw).mp
        ⟨y,rfl,rfl⟩ q hq
      rw [MvPolynomial.coe_eval₂Hom] at hq'
      rw [hq', map_zero]
      exact zero_lt_one
    · rw [MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map, ← hbase K y]
      have heq : w ∘ c.embedding.index = u := by funext j; simp [w]
      rw [heq]
      apply equation_of_contact hit hu hprim hq
      intro d
      rw [hbase K y, RingHom.comp_apply]
      by_cases hd : q.coeff d = 0
      · simp [hd]
      exact hv ⟨q,List.mem_toFinset.mpr hq⟩ ⟨d,MvPolynomial.mem_support_iff.mpr hd⟩ _ hy
  have hlt := h (c.embedding.index i) _ hy w (fun j => hprim.1 _) he
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, map_mul] at hlt
  simpa [w, hi] using hlt

end Q474.Counter
