import Q473.CountBridge.Weil

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Q473.CountBridge

universe u
noncomputable section

variable {R K A S : Type u} [CommRing R] [CommRing K] [CommRing A] [CommRing S]
  [Algebra R K] [Algebra R A] [Algebra K S]

/-- The spectrum of a presentation of the base-changed algebra. -/
def affineFiberIso (h : K ⊗[R] A ≃ₐ[K] S) :
    Spec (CommRingCat.of S) ≅ pullback (Spec.algebraMap R K) (Spec.algebraMap R A) :=
  Scheme.Spec.mapIso h.toCommRingCatIso.op ≪≫ (pullbackSpecIso R K A).symm

theorem affineFiberIso_fst (h : K ⊗[R] A ≃ₐ[K] S) :
    (affineFiberIso h).hom ≫ pullback.fst _ _ = Spec.algebraMap K S := by
  change (Spec.map (CommRingCat.ofHom h.toRingEquiv.toRingHom) ≫
    (pullbackSpecIso R K A).inv) ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (algebraMap K S))
  rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of S => Spec.map f)
  ext x
  exact h.commutes x

/-- A specialization of the parameter algebra that fixes scalars gives
    a rational point of the parameter scheme. -/
theorem affineFiberSection [Algebra K R]
    (h : ∀ x : K, algebraMap R K (algebraMap K R x) = x) :
    Spec.algebraMap R K ≫ Spec.algebraMap K R = 𝟙 _ := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => Spec.map f)
  ext x
  exact h x

/-- Presenting the fibre algebra turns points of the target into rational
    lifts of the section of the parameter scheme. -/
def weilAffineFiberEquiv {Y W : Scheme.{u}}
    {β : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)}
    {y : Y ⟶ Spec (CommRingCat.of K)} {w : W ⟶ Spec (CommRingCat.of R)}
    (e : WeilRepresentation (Spec.algebraMap R A) β y w)
    (hb : Spec.algebraMap R K ≫ β = 𝟙 _)
    (h : K ⊗[R] A ≃ₐ[K] S) :
    {a : Spec (CommRingCat.of S) ⟶ Y // a ≫ y = Spec.algebraMap K S} ≃
      {f : Spec (CommRingCat.of K) ⟶ W // f ≫ w = Spec.algebraMap R K} :=
  weilRingFiberEquiv e (Spec.algebraMap R K) (affineFiberIso h) (by
    rw [weilFiberStructure hb, affineFiberIso_fst])

end
end Q473.CountBridge
