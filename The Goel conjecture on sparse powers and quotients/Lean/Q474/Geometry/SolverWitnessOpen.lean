import Q474.Geometry.SolverWitness


open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode Q474.Counter

namespace Q474.Geometry
noncomputable section

local instance groundNumberWitness (K : Type) [Field K] [NumberField K] :
    NumberField (ground K) := NumberField.of_module_finite K _

set_option synthInstance.maxSize 3000
set_option maxHeartbeats 4000000 in
theorem effective_solver_witness_open :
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
        (k : Fin b.n) (u : EqPatch) (E : List Poly) (input : Input)

        (ps : Fin c.embedding.n → List (MvPolynomial (Fin b.n ⊕ Fin c.embedding.n) K))
        (D : ℕ),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (hg : ∀ i, g i ≠ 0)
        (_ : ∀ t : α → ℤ, t ≠ 0 → Function.Injective (fun m : ℕ => (∏ l, g l ^ t l) ^ m))
        (_ : ∀ x, x ∈ T ↔ ∀ t, IsUnit (b.j.rawMap (PSpace.X (b.index t)) x))
        (_ : u.Encodes a (b.patch k)) (_ : GraphEqs (b.patch k) Q p.hom a E)
        (_ : solverWitness s a u.2 E Q.n b.n input)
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
    a rel g s k u E input ps D hgen ha hr hg hind hT hu hE hw hf hd he henc
  letI : Fintype b.ι := Fintype.ofEquiv _ b.index
  let P := projectiveInput Y.π J nc A line big H G (Sum.inr c) Q hp
    (1 / (D : ℚ)) (by positivity)
  eff_obtain v hv := effective_solver_run input ⟨P,a,henc⟩
  · eff
  have hs : 0 < v.2 ∧ P.Solved a v.1 v.2 := by
    obtain ⟨e,C,hm,hC,h⟩ := solverRun_correct input P a henc
    rw [Part.mem_unique hv hm]
    exact ⟨hC,h⟩
  have up := projected_solver_cut Y.π J nc A line big H G (Sum.inr c) Q hp D hd
    (fun i => (p.hom ≫ b.j).rawMap (PSpace.X i)) he a v.1 v.2 hs.1 hs.2
  eff_have : enumerate (MvPolynomial (Bool × Option α) K)
  · eff_change enumerate (AddMonoidAlgebra K ((Bool × Option α) →₀ ℕ))
    eff
  eff_obtain z hz : FIND z : (Fin b.n → Option α → ℤ) × Fin b.n × MvPolynomial (Bool × Option α) K,
      wordTest s a u.2 E v.1.2 Q.n z.1 z.2.1 z.2.2
  · eff_search
    · exact (solverWitness_iff _ _ _ _ _ _ _ hv).mp hw
    · eff
    eff_intro z
    eff_apply semi_wordTest α K s a u.2 E v.1.2 Q.n b.n z.1 z.2.1 z.2.2 <;> eff
  obtain ⟨l,hl⟩ := hz.1
  have hinj := hind (fun i => z.1 z.2.1 (some i)) (fun h => hl (congrFun h l))
  eff_apply effective_word_support α K X Y b p T Q J.support hJ c a rel g s k z.2.1 u E
    v.1.2 z.1 ps D v.2.toNat hgen ha hr hg hind hT hu hE hinj ⟨z.2.2,hz.2⟩ hf up.2
  all_goals eff

end
end Q474.Geometry
