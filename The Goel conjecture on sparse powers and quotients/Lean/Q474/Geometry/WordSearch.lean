import Q474.Geometry.WordContact

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode Q474.Counter

namespace Q474.Geometry
noncomputable section

set_option maxHeartbeats 2400000 in
theorem effective_word_open :
    Can (ALL (α K L : Type) [Fintype α] [Field K] [NumberField K] [Field L] [NumberField L]
        [ERep α] [ERep K] (σ : K ≃+* L) (X Y : SchFT K) (b : ProjectiveEmbedding X.π)
        (p : Y ⟶ X) (T : X.X.Opens) (Q : Patch Y.π)
        (c : Homogeneous Y.π (p.hom ⁻¹' (T : Set X.X)ᶜ)),
      finData α ⟶ₑ enumField K ⟶ₑ getE b.n ⟶ₑ getE Q.n ⟶ₑ getE c.embedding.n ⟶ₑ
      getE c.equations ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : α → K)
        (s : List (MvPolynomial (Bool × Option α) K))
        (k j : Fin b.n) (u : EqPatch) (E : List Poly) (cut : Poly)
        (w : Fin b.n → Option α → ℤ)
        (ps : Fin c.embedding.n → List (MvPolynomial (Fin b.n ⊕ Fin c.embedding.n) K))
        (D C : ℕ),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (hg : ∀ i, g i ≠ 0)
        (_ : ∀ t : α → ℤ, t ≠ 0 → Function.Injective (fun m : ℕ => (∏ l, g l ^ t l) ^ m))
        (_ : ∀ x, x ∈ T ↔ ∀ t, IsUnit (b.j.rawMap (PSpace.X (b.index t)) x))
        (_ : u.Encodes a (b.patch k)) (_ : GraphEqs (b.patch k) Q p.hom a E)
        (_ : Function.Injective (fun m : ℕ => (∏ l, g l ^ w j (some l)) ^ m))
        (_ : ∃ d, torusGraphOpen s a u.2 E cut Q.n (fun l => torusWord K (w l)) d)
        (_ : ∀ i, FiberChart (standardAP K (quotientShape b) k)
          (standardMap K (quotientShape b) k) (quotientMap b p) c.embedding i (ps i))
        (_ : ∀ y : Y.X.pt K, Y.π.pt y = Sp.pt (RingHom.id K) →
          y.support ∈ Q.outside a cut → y.support ∉ p.hom ⁻¹' (T : Set X.X)ᶜ →
          projectiveHeight (fun i => (b.j.pt (p.hom.pt y)).eval (PSpace.X i)) ≤
            (D : ℝ) * (Contact.count (π := Y.π) (D := p.hom ⁻¹' (T : Set X.X)ᶜ)
              (Sum.inr c) (y.map σ.toRingHom) + normalizedLogDiscriminant L + C)),
      FIND t : MvPolynomial (Bool × Option α) K × ℕ,
        torusPresentation K (Option α) t.1 ∉ nodeRadical (torusPresentation K (Option α)) s ∧
        ∀ m, nodeHit (torusPresentation K (Option α))
          (fun m => torusEvaluation (orbitTuple g hg m)) s m →
          torusEvaluation (orbitTuple g hg m) (torusPresentation K (Option α) t.1) ≠ 0 →
          m ≤ t.2) := by
  eff_intro α K L _ _ _ _ _ _ _ σ X Y b p T Q c fd ek bn qn cn eqs a rel g s k j u E cut
    w ps D C hgen ha hr hg hind hT hu hE hinj hopen hf upper
  eff_obtain d hd : FIND d, wordTest s a u.2 E cut Q.n w j d
  · eff_search
    · obtain ⟨d,hd⟩ := hopen
      exact ⟨d,wordTest.of_graph g hinj hd⟩
    · eff_change enumerate (AddMonoidAlgebra K ((Bool × Option α) →₀ ℕ))
      eff
    eff_intro d
    eff_apply semi_wordTest α K s a u.2 E cut Q.n b.n w j d <;> eff
  have hz := quotient_fiber_zeros b p k c hf hT
  eff_obtain B hb := effective_quotient_width α K a rel g b.n c.embedding.n ps c.equations
    (w j none) D C hgen ha hr hg hz
  all_goals try (eff; done)
  eff_use (d,B)
  · eff
  exact wordTest.of_contact hgen ha hr g hg hind s b k j p T hT u Q E cut hu hE w d hd
    c hf σ D C B hb upper

end
end Q474.Geometry
