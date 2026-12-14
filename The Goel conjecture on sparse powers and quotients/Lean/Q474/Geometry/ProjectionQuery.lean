import Q474.Geometry.ProjectionCode
import Q474.Geometry.SolverWitnessOpen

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

abbrev ProjectionFibers (K : Type) [Field K] (n : ℕ) :=
  Σ m : ℕ, List (MvPolynomial (Fin m) K) ×
    (Fin m → List (MvPolynomial (Fin n ⊕ Fin m) K))

abbrev ProjectionQuery (K : Type) [Field K] (n : ℕ) :=
  EqPatch × List Poly × ℕ × Input × ℕ × ProjectionFibers K n

variable {α K : Type} [Fintype α] [Field K] [NumberField K]
    {X Y : SchFT K}

def queryValid (a : K) (p : Y ⟶ X) (b : ProjectiveEmbedding X.π)
    (J : Y.X.IdealSheafData) (k : Fin b.n) [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    (z : ProjectionQuery K b.n) : Prop :=
  ∃ (Q : Patch Y.π) (hp : (Q.U : Set Y.X).Nonempty) (c : Homogeneous Y.π J.support)
    (nc : HasNormalCrossings J) (A : Y.X.Modules) (line : IsLine A) (big : Big Y.π A)
    (H : Presentation (FixedRank.logCanonicalBundle Y.π J)) (G : Presentation A)
    (ps : Fin c.embedding.n → List (MvPolynomial (Fin b.n ⊕ Fin c.embedding.n) K))
    (hd : 0 < z.2.2.2.2.1),
    z.1.Encodes a (b.patch k) ∧ GraphEqs (b.patch k) Q p.hom a z.2.1 ∧
    Q.n = z.2.2.1 ∧ (⟨c.embedding.n,c.equations,ps⟩ : ProjectionFibers K b.n) = z.2.2.2.2.2 ∧
    (∀ i, FiberChart (standardAP K (quotientShape b) k)
      (standardMap K (quotientShape b) k) (quotientMap b p) c.embedding i (ps i)) ∧
    (∀ (F : Type) [Field F] [NumberField F] (x : Y.X.pt F),
      G.height x = (z.2.2.2.2.1 : ℝ) * H.height x -
        projectiveHeight (fun j => x.eval ((p.hom ≫ b.j).rawMap (PSpace.X j)))) ∧
    (projectiveInput Y.π J nc A line big H G (Sum.inr c) Q hp
      (1 / (z.2.2.2.2.1 : ℚ)) (by positivity)).Encoded a z.2.2.2.1

def queryHit (s : List (MvPolynomial (Bool × Option α) K)) (a : K)
    {n : ℕ} (z : ProjectionQuery K n) : Prop :=
  solverWitness s a z.1.2 z.2.1 z.2.2.1 n z.2.2.2.1

theorem queryHit.of_display (g : α → K) (s : List (MvPolynomial (Bool × Option α) K))
    (a : K) (p : Y ⟶ X) (b : ProjectiveEmbedding X.π) (J : Y.X.IdealSheafData)
    (k : Fin b.n) [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    (hd : displayData g s X Y p (embeddingOpen b) b J k)
    (z : ProjectionQuery K b.n) (hv : queryValid a p b J k z) : queryHit s a z := by
  obtain ⟨Q,hp,c,nc,A,line,big,H,G,ps,hD,hu,hE,hn,_,_,_,henc⟩ := hv
  obtain ⟨j,w,hinj,ho⟩ := hd.2.2.2.2.2.2.2.2
  let P := projectiveInput Y.π J nc A line big H G (Sum.inr c) Q hp
    (1 / (z.2.2.2.2.1 : ℚ)) (by positivity)
  unfold queryHit
  rw [← hn]
  exact solverWitness.of_nonempty s a z.1.2 z.2.1 Q.n b.n z.2.2.2.1 P a henc Q rfl
    g w j hinj (fun cut => ho a z.1 Q z.2.1 cut hu hE)

theorem queryValid.encoded (a : K) (p : Y ⟶ X) (b : ProjectiveEmbedding X.π)
    (J : Y.X.IdealSheafData) (k : Fin b.n) [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    (z : ProjectionQuery K b.n) (hv : queryValid a p b J k z) :
    ∃ (P : Solvers.Problem) (u : P.K), P.Encoded u z.2.2.2.1 := by
  obtain ⟨Q,hp,c,nc,A,line,big,H,G,ps,hD,_,_,_,_,_,_,henc⟩ := hv
  exact ⟨projectiveInput Y.π J nc A line big H G (Sum.inr c) Q hp
    (1 / (z.2.2.2.2.1 : ℚ)) (by positivity),a,henc⟩

end
end Q474.Geometry
