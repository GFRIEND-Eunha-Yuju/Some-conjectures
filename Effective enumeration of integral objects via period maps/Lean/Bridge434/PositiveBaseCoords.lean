import PositiveRawMatrix
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace Positive
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {U F : Type} [CommRing U] [Field F] {k : ℕ} {X : Scheme.{0}}

def baseCoords (l : Fin k → U) (p : X ⟶ Sp (F ⊗[ℤ] U)) (i : Fin k) : X.Raw :=
  p.spCoord ((Algebra.TensorProduct.includeRight : U →ₐ[ℤ] F ⊗[ℤ] U) (l i))

theorem baseCoords_reg (l : Fin k → U) (p : X ⟶ Sp (F ⊗[ℤ] U)) (W : X.Opens) :
    ∀ i, X.RegOn W (baseCoords l p i) := fun _ x _ => p.regAt_spCoord _ x

theorem baseCoords_eval (l : Fin k → U) (p : X ⟶ Sp (F ⊗[ℤ] U))
    (π : X ⟶ Sp F) (hc : p ≫ Sp.map
      (Algebra.TensorProduct.includeLeft : F →ₐ[ℤ] F ⊗[ℤ] U).toRingHom = π)
    (z : X.pt F) (hz : π.pt z = Sp.pt (RingHom.id F)) :
    ∃ x : U →+* F, (∀ i, z.eval (baseCoords l p i) = x (l i)) ∧
      (p.pt z).toRingHom = tensorEval x := by
  subst π
  rw [Scheme.pt.pt_comp, Sp.map_pt] at hz
  have he := congrArg Scheme.pt.toRingHom hz
  rw [Sp.toRingHom_pt, Sp.toRingHom_pt] at he
  have h := tensor_lift (p.pt z).toRingHom (fun c => DFunLike.congr_fun he c)
  refine ⟨_,?_,h⟩
  intro i
  rw [baseCoords,p.eval_spCoord]
  rfl

theorem baseCoords_ext (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)
    (p : X ⟶ Sp (F ⊗[ℤ] U)) (π : X ⟶ Sp F) (hc : p ≫ Sp.map
      (Algebra.TensorProduct.includeLeft : F →ₐ[ℤ] F ⊗[ℤ] U).toRingHom = π)
    (z z' : X.pt F) (hz : π.pt z = Sp.pt (RingHom.id F))
    (hz' : π.pt z' = Sp.pt (RingHom.id F))
    (he : ∀ i, z.eval (baseCoords l p i) = z'.eval (baseCoords l p i)) :
    p.pt z = p.pt z' := by
  obtain ⟨u,hu,hm⟩ := baseCoords_eval l p π hc z hz
  obtain ⟨v,hv,hn⟩ := baseCoords_eval l p π hc z' hz'
  have huv := ringHom_ext_generators l hl u v (fun i => (hu i).symm.trans ((he i).trans (hv i)))
  have h := congrArg Sp.pt (hm.trans ((congrArg tensorEval huv).trans hn.symm))
  simpa only [Sp.pt_toRingHom] using h

#print axioms baseCoords_ext
end
end Positive
