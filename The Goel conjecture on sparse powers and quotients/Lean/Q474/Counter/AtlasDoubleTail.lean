import Q474.Counter.DoubleContactTail
import Q474.Geometry.DoublePacket

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic
open scoped Classical NumberField
namespace Q474.Counter
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 5000000 in
theorem effective_atlas_double_tail :
    Can (INPUT (rel : List Rational.Code) (E : EqProjective) (i : ℕ)
        (h₁ h₂ g : HeightCode) (ps qs : List Poly) (d l : ℕ),
      ALL (K : Type) [Field K] [NumberField K] (Y : SchFT K) [IsIntegral Y.X]
        [Smooth Y.π] [IsProjective Y.π]
        (I J : Y.X.IdealSheafData) (nc₁ : HasNormalCrossings I) (nc₂ : HasNormalCrossings J)
        (A : Y.X.Modules) (line : IsLine A) (big : Big Y.π A)
        (H₁ : Presentation (FixedRank.logCanonicalBundle Y.π I))
        (H₂ : Presentation (FixedRank.logCanonicalBundle Y.π J)) (G : Presentation A)
        (first : Homogeneous Y.π I.support) (second : Homogeneous Y.π J.support)
        (e : ProjectiveEmbedding Y.π) (o : Fin e.n) (_ : i = o.val)
        (hp : ((e.patch o).U : Set Y.X).Nonempty) (hd : 0 < d)
        (a : K) (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : Rational.Relation a rel) (_ : E.Encodes a e)
        (_ : H₁.Realizes (𝟙 Y.X) (e.patch o) a h₁)
        (_ : H₂.Realizes (𝟙 Y.X) (e.patch o) a h₂)
        (_ : G.Realizes (𝟙 Y.X) (e.patch o) a g)
        (_ : first.HasCode a (e.patch o) (chartContact e.n ps))
        (_ : second.HasCode a (e.patch o) (chartContact e.n qs))
        (α : Type) [Fintype α] (n k P : ℕ) (w : α → K) (hw : ∀ i, w i ≠ 0)
        (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (X : SchFT K)
        (r : (Bool × Option α) ≃ Fin k) (j : Sp (AddMonoidAlgebra K (Option α → ℤ)) ⟶ X.X)
        (hj : j ≫ X.π = Sp.map singleZeroRingHom) (q : Y ⟶ X)
        (_ : LabelSupport j q I.support 1 ∧ LabelSupport j q J.support (∏ i, p i))
        (data : ∃ (us : Fin first.embedding.n → List (MvPolynomial (Fin k ⊕ Fin first.embedding.n) K))
              (vs : Fin second.embedding.n → List (MvPolynomial (Fin k ⊕ Fin second.embedding.n) K)),
            (∀ i, FiberChart (orbitAP K r) (orbitInclusion r j hj) q first.embedding i (us i)) ∧
            (∀ i, FiberChart (orbitAP K r) (orbitInclusion r j hj) q second.embedding i (vs i)) ∧
            PatchBound P us first.equations 1 ∧
            PatchBound P vs second.equations (MvPolynomial.rename r (torusPolynomial (∏ i, p i)))),
      FIND v : Poly × Poly × ℕ,
        0 < v.2.2 ∧ (((e.patch o).outside a v.1 : Set Y.X) ∩
          ((e.patch o).outside a v.2.1 : Set Y.X)).Nonempty ∧
        ∀ B : ℕ, (∀ m : ℕ, B < m → ∀ i, torusEvaluation (orbitTuple w hw m) (p i) ≠ 0) →
          liftedContactTail w hw p j q I J H₁ H₂ G (e.patch o) a l B v →
          PatchTailExists w hw p l d P v.2.2 B) := by
  eff_intro rel E i h₁ h₂ g ps qs d l K _ _ Y _ _ _ I J nc₁ nc₂ A line big H₁ H₂ G
    first second e o hio hp hd a ha hr he h1 h2 hG hc1 hc2 α _ n k P w hw p X r j hj q hs data
  eff_obtain v hv := effective_double_packet rel E i h₁ h₂ g ps qs d l K Y.X Y.π I J
    nc₁ nc₂ A line big H₁ H₂ G first second e o hio hp hd a ha hr he h1 h2 hG hc1 hc2
  all_goals try eff
  eff_use v
  · eff
  refine ⟨hv.1,hv.2.1,?_⟩
  intro B hz hlift
  letI : NumberField (ground K) := NumberField.of_module_finite K _
  have ht := torusContactTail_of_doublePacket w hw p j q I J H₁ H₂ G first second
    (e.patch o) a l d B v hv hs hz hlift
  let σ := (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.toRingEquiv
  exact .intro (ground K) σ (patchGraphTail_of_contact_data σ w hw p l d P v.2.2 B
    r j hj q first second data hz ht)

end
end Q474.Counter
