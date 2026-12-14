import Q474.Geometry.StandardAP
import Q474.Geometry.QuotientOpen
import Q474.Counter.FiberReduction

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers Q474.Decision.FieldCode

namespace Q474.Geometry
open ProjectiveTest
noncomputable section

variable {K : Type} [Field K] {X Y : SchFT K}

abbrev quotientShape {Z : Scheme.{0}} {π : Z ⟶ Sp K} (b : ProjectiveEmbedding π) : Shape :=
  ⟨b.ι, b.n, b.index.symm⟩

def quotientMap (b : ProjectiveEmbedding X.π) (p : Y ⟶ X) :
    Y ⟶ target (quotientShape b) (base (Sp K)) where
  hom := prod.lift Y.π (p.hom ≫ b.j)
  «over» := by
    change _ ≫ prod.fst ≫ 𝟙 _ = _
    rw [prod.lift_fst_assoc, Category.comp_id]

theorem quotientMap_iff (b : ProjectiveEmbedding X.π) (p : Y ⟶ X) (k : Fin b.n)
    {F : Type} [Field F] (y : Y.X.pt F) (t : Fin b.n → F) :
    (∃ z, (standardMap K (quotientShape b) k).hom.pt z = (quotientMap b p).hom.pt y ∧
      (standardAP K (quotientShape b) k).atPt z = t) ↔
      t k = 1 ∧ b.Rep (p.hom.pt y) t := by
  rw [standard_iff]
  rw [← Scheme.pt.pt_comp]
  have h : (quotientMap b p).hom ≫ vectorMap (quotientShape b) (base (Sp K)) = p.hom ≫ b.j :=
    prod.lift_snd ..
  rw [h, Scheme.pt.pt_comp]
  rfl

def coordinateProduct (K : Type) [Field K] (n : ℕ) : MvPolynomial (Fin n) K :=
  ∏ i, MvPolynomial.X i

variable [NumberField K] {T : X.X.Opens} (b : ProjectiveEmbedding X.π)
    (p : Y ⟶ X) (k : Fin b.n)
    (c : Homogeneous Y.π (p.hom ⁻¹' (T : Set X.X)ᶜ))
    {ps : Fin c.embedding.n → List (MvPolynomial (Fin b.n ⊕ Fin c.embedding.n) K)}
    (h : ∀ j, FiberChart (standardAP K (quotientShape b) k)
      (standardMap K (quotientShape b) k) (quotientMap b p) c.embedding j (ps j))

include h in
theorem quotient_fiber_zeros
    (hT : ∀ x, x ∈ T ↔ ∀ t, IsUnit (b.j.rawMap (PSpace.X (b.index t)) x)) :
    ∀ j, Q474.Counter.ChartZeros j (ps j) c.equations (coordinateProduct K b.n) := by
  classical
  refine Q474.Counter.fiber_chart_zeros c h _ ?_
  intro F _ z y hy hd
  have hu := ((quotientMap_iff b p k y _).mp ⟨z,hy.symm,rfl⟩).2
  have hn : (p.hom.pt y).support ∉ T := by
    rw [Scheme.pt.support_pt]
    exact hd
  rw [quotient_unit_open b T hT _ _ hu] at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  rw [isUnit_iff_ne_zero, not_not] at hj
  rw [coordinateProduct, MvPolynomial.eval₂_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [MvPolynomial.eval₂_X]; exact hj)

include h in
theorem quotient_fiber_point {F : Type} [Field F] (y : Y.X.pt F)
    (σ : K →+* F) (hy : Y.π.pt y = Sp.pt σ)
    (t : Fin b.n → F) (ht : t k = 1) (hr : b.Rep (p.hom.pt y) t) :
    ∀ j w, c.embedding.Rep y w → w j = 1 → ∀ q ∈ ps j, q.eval₂ σ (Sum.elim t w) = 0 := by
  obtain ⟨z,hz,he⟩ := (quotientMap_iff b p k y t).mpr ⟨ht,hr⟩
  refine Q474.Counter.fiber_chart_orbit c h z y ?_ he hz.symm
  rw [← (standardMap K (quotientShape b) k).pt_over, hz, (quotientMap b p).pt_over, hy]

end
end Q474.Geometry
