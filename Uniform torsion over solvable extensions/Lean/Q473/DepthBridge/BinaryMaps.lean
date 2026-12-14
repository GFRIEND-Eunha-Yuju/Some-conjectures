import Q473.DepthBridge.BinaryScheme
import Q473.DepthBridge.ProductDimension

noncomputable section
namespace Q473.DepthBridge
open Q473.Variety AlgebraicGeometry CategoryTheory

theorem binaryProduct_of_comparison {K : Type} [Field K] (A B : AbelianVariety K)
    (comparison : ∀ C : AbelianVariety K, ∃ ι : AlgebraicClosure K →+* ℂ,
      Nonempty (C.ComplexPoints ι ≃+ (Fin (2*C.dim) → Additive Circle))) :
    Nonempty (BinaryProduct A B) := by
  obtain ⟨P, e, nat⟩ := product_exists A B
  let left : GroundMap A P := {
    app := fun T => (e T).symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)
    natural := by
      intro S T v x
      change (e S).symm (A.restrict v x, 0) = P.restrict v ((e T).symm (x, 0))
      apply (e S).injective
      simp only [AddEquiv.apply_symm_apply, nat, map_zero]
  }
  let first : GroundMap P A := {
    app := fun T => (AddMonoidHom.fst _ _).comp (e T).toAddMonoidHom
    natural := fun v x => congrArg Prod.fst (nat v x)
  }
  let right : GroundMap B P := {
    app := fun T => (e T).symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)
    natural := by
      intro S T v x
      change (e S).symm (0, B.restrict v x) = P.restrict v ((e T).symm (0, x))
      apply (e S).injective
      simp only [AddEquiv.apply_symm_apply, nat, map_zero]
  }
  let second : GroundMap P B := {
    app := fun T => (AddMonoidHom.snd _ _).comp (e T).toAddMonoidHom
    natural := fun v x => congrArg Prod.snd (nat v x)
  }
  let pts := e (geometricSpec K)
  exact ⟨⟨P, product_dim A B P pts comparison, pts, left, right, first, second,
    fun x => pts.apply_symm_apply (x, 0), fun x => pts.apply_symm_apply (0, x),
    fun _ => rfl, fun _ => rfl⟩⟩

end Q473.DepthBridge
