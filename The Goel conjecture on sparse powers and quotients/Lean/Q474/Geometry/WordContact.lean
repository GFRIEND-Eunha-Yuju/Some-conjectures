import Q474.Geometry.QuotientContact
import Q474.Geometry.QuotientWidth
import Q474.Geometry.WordTest

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open Q474.Decision Q474.Decision.FieldCode Q474.Counter

namespace Q474.Geometry
noncomputable section
variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Fintype α] {X Y : SchFT K}

set_option maxHeartbeats 2000000 in
theorem wordTest.of_contact {a : K} {rel : List Rational.Code}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ t : α → ℤ, t ≠ 0 → Function.Injective (fun m : ℕ => (∏ l, g l ^ t l) ^ m))
    (s : List (MvPolynomial (Bool × Option α) K))
    (b : ProjectiveEmbedding X.π) (k j : Fin b.n) (p : Y ⟶ X) (T : X.X.Opens)
    (hT : ∀ x, x ∈ T ↔ ∀ t, IsUnit (b.j.rawMap (PSpace.X (b.index t)) x))
    (u : EqPatch) (Q : Patch Y.π) (E : List Poly) (cut : Poly)
    (hu : u.Encodes a (b.patch k)) (hE : GraphEqs (b.patch k) Q p.hom a E)
    (w : Fin b.n → Option α → ℤ) (d : MvPolynomial (Bool × Option α) K)
    (ht : wordTest s a u.2 E cut Q.n w j d)
    (c : Homogeneous Y.π (p.hom ⁻¹' (T : Set X.X)ᶜ))
    {ps : Fin c.embedding.n → List (MvPolynomial (Fin b.n ⊕ Fin c.embedding.n) K)}
    (h : ∀ j, FiberChart (standardAP K (quotientShape b) k)
      (standardMap K (quotientShape b) k) (quotientMap b p) c.embedding j (ps j))
    (σ : K ≃+* L) (D C B : ℕ)
    (hB : ∃ P W, PatchBound P ps c.equations (coordinateProduct K b.n) ∧
      PatchWidth g P W ∧ B = quotientCut rel (w j none) D W C)
    (upper : ∀ y : Y.X.pt K, Y.π.pt y = Sp.pt (RingHom.id K) →
      y.support ∈ Q.outside a cut → y.support ∉ p.hom ⁻¹' (T : Set X.X)ᶜ →
      projectiveHeight (fun i => (b.j.pt (p.hom.pt y)).eval (PSpace.X i)) ≤
        (D : ℝ) * (Contact.count (π := Y.π) (D := p.hom ⁻¹' (T : Set X.X)ᶜ)
          (Sum.inr c) (y.map σ.toRingHom) + normalizedLogDiscriminant L + C)) :
    let z := fun m => torusEvaluation (orbitTuple g hg m)
    torusPresentation K (Option α) d ∉ nodeRadical (torusPresentation K (Option α)) s ∧
      ∀ m, nodeHit (torusPresentation K (Option α)) z s m →
        z m (torusPresentation K (Option α) d) ≠ 0 → m ≤ B := by
  obtain ⟨P,W,hp,hw,rfl⟩ := hB
  apply wordTest.bound hgen ha hr g hg hind s b k j p.hom T hT p.over u Q E cut hu hE w d ht D W C
  intro m hm y hy hyQ hopen hx hv
  rw [Scheme.pt.support_pt] at hopen
  refine (upper y hy hyQ (fun hn => hn hopen)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact add_le_add (quotient_contact b p k c h hp σ g hw w m hm y hy hx hv) le_rfl

end
end Q474.Geometry
