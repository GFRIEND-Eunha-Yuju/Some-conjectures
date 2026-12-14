import Q474.Geometry.ProjectionQuery

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode Q474.Counter

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData
set_option synthInstance.maxSize 3000

set_option maxHeartbeats 3000000 in
theorem effective_query_open :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K]
        [ERep α] [ERep K] (X Y : SchFT K) (b : ProjectiveEmbedding X.π)
        (p : Y ⟶ X) [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
        (J : Y.X.IdealSheafData) (_ : (J.support : Set Y.X) = p.hom ⁻¹'
          (embeddingOpen b : Set X.X)ᶜ),
      finData α ⟶ₑ enumField K ⟶ₑ getE b.n ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : α → K)
        (s : List (MvPolynomial (Bool × Option α) K)) (k : Fin b.n)
        (z : ProjectionQuery K b.n),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : _root_.IsIntegral ℤ a) (_ : Rational.Relation a rel) (hg : ∀ i, g i ≠ 0)
        (_ : ∀ t : α → ℤ, t ≠ 0 → Function.Injective (fun m : ℕ => (∏ l, g l ^ t l) ^ m))
        (_ : queryValid a p b J k z) (_ : queryHit s a z),
      FIND t : MvPolynomial (Bool × Option α) K × ℕ,
        torusPresentation K (Option α) t.1 ∉ nodeRadical (torusPresentation K (Option α)) s ∧
        ∀ m, nodeHit (torusPresentation K (Option α))
          (fun m => torusEvaluation (orbitTuple g hg m)) s m →
          torusEvaluation (orbitTuple g hg m) (torusPresentation K (Option α) t.1) ≠ 0 →
          m ≤ t.2) := by
  eff_intro' α K X Y b p J hJ a rel g s k z hgen ha hr hg hind hv hh
  obtain ⟨Q,hp,c,nc,A,line,big,H,G,ps,hD,hu,hE,hn,he,hf,hheight,henc⟩ := hv
  unfold queryHit at hh
  rw [← hn] at hh
  eff_have : getE Q.n
  · rw [hn]
    eff
  eff_have raw : getE (⟨c.embedding.n,c.equations,ps⟩ : ProjectionFibers K b.n)
  · rw [he]
    eff
  let data : ProjectionFibers K b.n := ⟨c.embedding.n,c.equations,ps⟩
  eff_have : getE data
  · eff_apply raw
  eff_have : getE c.embedding.n
  · eff_change getE data.1
    eff
  eff_have : getE c.equations
  · eff_change getE data.2.1
    eff
  eff_have : getE ps
  · eff_change getE data.2.2
    eff
  eff_apply effective_solver_witness_open α K X Y b p (embeddingOpen b) Q J hJ c nc
    A line big H G hp a rel g s k z.1 z.2.1 z.2.2.2.1 ps z.2.2.2.2.1 hgen ha hr hg hind
    (embeddingOpen_iff b) hu hE hh hf hD hheight henc <;> eff

end
end Q474.Geometry

