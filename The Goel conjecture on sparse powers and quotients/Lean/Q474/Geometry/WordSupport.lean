import Q474.Geometry.WordSearch
import Q474.GroundPoint

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode Q474.Counter

namespace Q474.Geometry
noncomputable section

local instance groundNumberSupport (K : Type) [Field K] [NumberField K] :
    NumberField (ground K) := NumberField.of_module_finite K _

set_option maxHeartbeats 2400000 in
theorem effective_word_support :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K]
        [ERep α] [ERep K] (X Y : SchFT K) (b : ProjectiveEmbedding X.π)
        (p : Y ⟶ X) (T : X.X.Opens) (Q : Patch Y.π)
        (A : Set Y.X) (_ : A = p.hom ⁻¹' (T : Set X.X)ᶜ) (c : Homogeneous Y.π A),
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
          y.support ∈ Q.outside a cut → y.support ∉ A →
          projectiveHeight (fun i => y.eval ((p.hom ≫ b.j).rawMap (PSpace.X i))) ≤
            (D : ℝ) * (Contact.count (π := Y.π) (D := A)
              (Sum.inr c) (y.map (algebraMap K (ground K))) + normalizedLogDiscriminant (ground K) + C)),
      FIND t : MvPolynomial (Bool × Option α) K × ℕ,
        torusPresentation K (Option α) t.1 ∉ nodeRadical (torusPresentation K (Option α)) s ∧
        ∀ m, nodeHit (torusPresentation K (Option α))
          (fun m => torusEvaluation (orbitTuple g hg m)) s m →
          torusEvaluation (orbitTuple g hg m) (torusPresentation K (Option α) t.1) ≠ 0 →
          m ≤ t.2) := by
  eff_intro α K _ _ _ _ _ X Y b p T Q A hA c fd ek bn qn cn eqs a rel g s k j u E cut
    w ps D C hgen ha hr hg hind hT hu hE hinj hopen hf upper
  subst A
  let σ := (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.toRingEquiv
  have heq : σ.toRingHom = algebraMap K (ground K) := by
    apply RingHom.ext
    intro x
    have h := (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.commutes x
    rw [Algebra.algebraMap_self_apply] at h
    exact h
  have up : ∀ y : Y.X.pt K, Y.π.pt y = Sp.pt (RingHom.id K) →
      y.support ∈ Q.outside a cut → y.support ∉ p.hom ⁻¹' (T : Set X.X)ᶜ →
      projectiveHeight (fun i => (b.j.pt (p.hom.pt y)).eval (PSpace.X i)) ≤
        (D : ℝ) * (Contact.count (π := Y.π) (D := p.hom ⁻¹' (T : Set X.X)ᶜ)
          (Sum.inr c) (y.map σ.toRingHom) + normalizedLogDiscriminant (ground K) + C) := by
    intro y hy hq hy'
    rw [heq]
    simpa only [← Scheme.pt.eval_pt, Scheme.pt.pt_comp] using upper y hy hq hy'
  eff_apply effective_word_open α K (ground K) σ X Y b p T Q c a rel g s k j u E cut w ps
    D C hgen ha hr hg hind hT hu hE hinj hopen hf up
  all_goals eff

end
end Q474.Geometry
