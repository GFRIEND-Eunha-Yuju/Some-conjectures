import Q473.Variety.Chart

/-! Point stabilisers are open for the Krull topology. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.Variety.AbelianVariety
variable {K : Type} [Field K]

private theorem isOpen_of_coordinates {R : Type} [CommRing R]
    (a : K →+* R) (f : R →+* AlgebraicClosure K) (h : a.FiniteType)
    (ha : ∀ t : K, f (a t) = algebraMap K (AlgebraicClosure K) t) :
    IsOpen {σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K | ∀ r : R, σ (f r) = f r} := by
  let : Algebra K R := a.toAlgebra
  have ht : Algebra.FiniteType K R := h
  obtain ⟨s, hs⟩ := ht.out
  have eq : {σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K | ∀ r : R, σ (f r) = f r} =
      ⋂ r : ↥s, {σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K | σ (f r.val) = f r.val} := by
    ext σ
    rw [Set.mem_iInter]
    constructor
    · exact fun hσ r => hσ r.val
    · intro hσ r
      have hr : r ∈ Algebra.adjoin K (↑s : Set R) := by rw [hs]; trivial
      refine Algebra.adjoin_induction (p := fun x _ => σ (f x) = f x) ?_ ?_ ?_ ?_ hr
      · exact fun x hx => hσ ⟨x, hx⟩
      · intro t
        change σ (f (a t)) = f (a t)
        rw [ha, σ.commutes]
      · intro x y _ _ hx hy
        rw [map_add, map_add, hx, hy]
      · intro x y _ _ hx hy
        rw [map_mul, map_mul, hx, hy]
  rw [eq]
  apply isOpen_iInter_of_finite
  intro r
  exact stabilizer_isOpen_of_isIntegral (K := K) (f r.val)

/-- Finite-type affine coordinates detect the stabiliser of any geometric point. -/
theorem point_stabilizer_isOpen (A : AbelianVariety K) (x : A.Points) :
    IsOpen {σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K |
      (show Field.absoluteGaloisGroup K from σ) • x = x} := by
  obtain ⟨c⟩ := A.has_chart x
  let a := Spec.preimage (c.j ≫ A.obj.hom)
  have af : Spec.map a = c.j ≫ A.obj.hom := Spec.map_preimage _
  have ht : LocallyOfFiniteType (Spec.map a) := by
    have := A.proper
    rw [af]
    infer_instance
  have hf : RingHom.FiniteType a.hom := HasRingHomProperty.Spec_iff.mp ht
  have comp : CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) =
      a ≫ CommRingCat.ofHom c.f := by
    apply Spec.map_injective
    rw [Spec.map_comp, af, ← Category.assoc, ← c.heq]
    exact (show geometricSpec K ⟶ A.obj from x).w.symm
  simp_rw [c.smul_eq_iff]
  exact isOpen_of_coordinates a.hom c.f hf
    (fun t => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom comp.symm) t)

end Q473.Variety.AbelianVariety
