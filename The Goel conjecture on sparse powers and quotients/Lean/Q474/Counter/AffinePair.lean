import Q474.Counter.AffineContact

/-! Both counts above an affine open, with one exceptional set of places
valid for all points of the orbit. The boundary is the pullback of the
complement. The second support also contains the pulled-back zero loci. -/

open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

namespace Q474.Counter
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    {X Y W : Scheme.{0}} [IsAffine W] {B D : Set Y} {n : ℕ}

theorem affine_pair (π : X ⟶ Sp k) [IsSeparated π] (p : Y ⟶ X) (q : W ⟶ X)
    [IsOpenImmersion q]
    (first : Homogeneous (p ≫ π) B) (second : Homogeneous (p ≫ π) D)
    (Z : Fin n → Set W) (a : Fin n → Γ(W, ⊤))
    (hB : B ⊆ p ⁻¹' (Set.range q)ᶜ)
    (hD : D ⊆ p ⁻¹' ((Set.range q)ᶜ ∪ ⋃ i, q '' Z i))
    (hz : ∀ (F : Type) [Field F] (z : W.pt F) (i : Fin n), z.support ∈ Z i →
      (W.isoSpec.hom.pt z).toRingHom (a i) = 0)
    (test : FinPlace K → W.pt K → Prop)
    (hb : ∀ b : Γ(W, ⊤), ∀ᶠ v in cofinite, ∀ z, test v z →
      v.valuation K ((W.isoSpec.hom.pt z).toRingHom b) ≤ 1) :
    ∃ T : Finset (FinPlace K), ∀ v ∉ T, ∀ (y : Y.pt K) (z : W.pt K),
      p.pt y = q.pt z → test v z → ¬ first.hit y v ∧
      (second.hit y v → v.valuation K (∏ i, (W.isoSpec.hom.pt z).toRingHom (a i)) < 1) := by
  have hs (F : Type) [Field F] (y : Y.pt F) (z : W.pt F)
      (hy : p.pt y = q.pt z) (hd : y.support ∈ D) :
      (W.isoSpec.hom.pt z).toRingHom (∏ i, a i) = 0 := by
    have he : q z.support = p y.support := by
      rw [← Scheme.pt.support_pt, ← Scheme.pt.support_pt, hy]
    rcases hD hd with h | h
    · exact (h ⟨z.support,he⟩).elim
    obtain ⟨i,w,hw,hew⟩ := Set.mem_iUnion.mp h
    have hw' : w = z.support := q.isEmbedding.injective (hew.trans he.symm)
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hz F z i (hw' ▸ hw))
  have h₁ := affine_boundary π p q first (fun _ hy h => hB h hy) test hb
  have h₂ := affine_contact π p q second (∏ i, a i) hs test hb
  have hh := eventually_cofinite.mp (h₁.and h₂)
  refine ⟨hh.toFinset, ?_⟩
  intro v hv y z hy ht
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hv
  refine ⟨hv.1 y z hy ht, ?_⟩
  intro hit
  simpa only [map_prod] using hv.2 y z hy ht hit

end Q474.Counter
