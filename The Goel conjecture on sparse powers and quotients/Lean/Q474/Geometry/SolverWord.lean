import Q474.Geometry.WordSupport
import Q474.Geometry.SolverOpen

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode Q474.Counter

namespace Q474.Geometry
noncomputable section

local instance groundNumberSolver (K : Type) [Field K] [NumberField K] :
    NumberField (ground K) := NumberField.of_module_finite K _

set_option synthInstance.maxSize 3000
set_option maxHeartbeats 4000000 in
theorem effective_solver_word :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K]
        [ERep α] [ERep K] (X Y : SchFT K) (b : ProjectiveEmbedding X.π)
        (p : Y ⟶ X) (T : X.X.Opens) (Q : Patch Y.π)
        [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
        (J : Y.X.IdealSheafData) (_ : (J.support : Set Y.X) = p.hom ⁻¹' (T : Set X.X)ᶜ)
        (c : Homogeneous Y.π J.support) (nc : HasNormalCrossings J)
        (A : Y.X.Modules) (line : IsLine A) (big : Big Y.π A)
        (H : Presentation (FixedRank.logCanonicalBundle Y.π J)) (G : Presentation A)
        (hp : (Q.U : Set Y.X).Nonempty),
      finData α ⟶ₑ enumField K ⟶ₑ getE b.n ⟶ₑ getE Q.n ⟶ₑ getE c.embedding.n ⟶ₑ
      getE c.equations ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : α → K)
        (s : List (MvPolynomial (Bool × Option α) K))
        (k j : Fin b.n) (u : EqPatch) (E : List Poly) (input : Input)
        (w : Fin b.n → Option α → ℤ)
        (ps : Fin c.embedding.n → List (MvPolynomial (Fin b.n ⊕ Fin c.embedding.n) K))
        (D : ℕ),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (hg : ∀ i, g i ≠ 0)
        (_ : ∀ t : α → ℤ, t ≠ 0 → Function.Injective (fun m : ℕ => (∏ l, g l ^ t l) ^ m))
        (_ : ∀ x, x ∈ T ↔ ∀ t, IsUnit (b.j.rawMap (PSpace.X (b.index t)) x))
        (_ : u.Encodes a (b.patch k)) (_ : GraphEqs (b.patch k) Q p.hom a E)
        (_ : Function.Injective (fun m : ℕ => (∏ l, g l ^ w j (some l)) ^ m))
        (_ : ∀ cut, (Q.outside a cut : Set Y.X).Nonempty →
          ∃ d, torusGraphOpen s a u.2 E cut Q.n (fun l => torusWord K (w l)) d)
        (_ : ∀ i, FiberChart (standardAP K (quotientShape b) k)
          (standardMap K (quotientShape b) k) (quotientMap b p) c.embedding i (ps i))
        (hd : 0 < D)
        (_ : ∀ (F : Type) [Field F] [NumberField F] (x : Y.X.pt F),
          G.height x = (D : ℝ) * H.height x -
            projectiveHeight (fun j => x.eval ((p.hom ≫ b.j).rawMap (PSpace.X j))))
        (_ : (projectiveInput Y.π J nc A line big H G (Sum.inr c) Q hp
          (1 / (D : ℚ)) (by positivity)).Encoded a input),
      FIND t : MvPolynomial (Bool × Option α) K × ℕ,
        torusPresentation K (Option α) t.1 ∉ nodeRadical (torusPresentation K (Option α)) s ∧
        ∀ m, nodeHit (torusPresentation K (Option α))
          (fun m => torusEvaluation (orbitTuple g hg m)) s m →
          torusEvaluation (orbitTuple g hg m) (torusPresentation K (Option α) t.1) ≠ 0 →
          m ≤ t.2) := by
  eff_intro α K _ _ _ _ _ X Y b p T Q _ _ _ J hJ c nc A line big H G hp fd ek bn qn cn eqs
    a rel g s k j u E input w ps D hgen ha hr hg hind hT hu hE hinj hopen hf hd he henc
  letI : Fintype b.ι := Fintype.ofEquiv _ b.index
  eff_obtain v hv := effective_projected_cut input K Y.X Y.π b.ι J nc A line big H G
    (Sum.inr c) Q hp D hd (fun j => (p.hom ≫ b.j).rawMap (PSpace.X j)) he a henc
  · eff
  eff_apply effective_word_support α K X Y b p T Q J.support hJ c a rel g s k j u E v.1 w ps
    D v.2 hgen ha hr hg hind hT hu hE hinj (hopen _ hv.1) hf hv.2
  all_goals eff

end
end Q474.Geometry
