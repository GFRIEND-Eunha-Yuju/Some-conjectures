import Q473.DepthBridge.ProductGeometry

namespace Q473.DepthBridge

open Q473.Variety Q473.ModelBridge Q473.Main

variable {K : Type} [Field K] {A : AbelianVariety K}
    {F : IntermediateField K (AlgebraicClosure K)} {r : ℕ}
    (X : BaseChangePoints A F) (P : FinitePower X.variety r)
    {B : AbelianVariety ↥F} (D : BinaryProduct P.variety B)

/-- Identify the points on the power with tuples of points before base change. -/
noncomputable def powerEquiv : P.variety.Points ≃+ (Fin r → A.Points) :=
  P.points.trans {
    toFun := fun x j => X.points (x j)
    invFun := fun x j => X.points.symm (x j)
    left_inv := fun x => funext fun j => X.points.symm_apply_apply (x j)
    right_inv := fun x => funext fun j => X.points.apply_symm_apply (x j)
    map_add' := fun x y => funext fun j => map_add X.points (x j) (y j)
  }

theorem powerEquiv_apply (z : P.variety.Points) (j : Fin r) :
    powerEquiv X P z j = X.points (P.points z j) := rfl

/-- Split off the complementary factor while keeping its coordinates unchanged. -/
noncomputable def splitEquiv : D.variety.Points ≃+ ((Fin r → A.Points) × B.Points) :=
  D.points.trans ((powerEquiv X P).prodCongr (AddEquiv.refl B.Points))

theorem splitEquiv_apply (z : D.variety.Points) :
    splitEquiv X P D z = (powerEquiv X P (D.points z).1, (D.points z).2) := rfl

theorem powerEquiv_stable (L : AddSubgroup (Fin r → A.Points))
    (hs : ∀ z ∈ F.fixingSubgroup,
      Set.MapsTo (fun (x : Fin r → A.Points) j => (show Gal K from z) • x j)
        (L : Set (Fin r → A.Points)) (L : Set (Fin r → A.Points))) :
    ∀ z : Field.absoluteGaloisGroup ↥F, ∀ x : P.variety.Points,
      powerEquiv X P x ∈ L → powerEquiv X P (z • x) ∈ L := by
  intro z x hx
  obtain ⟨w, hw, he⟩ := X.galois z
  have h : powerEquiv X P (z • x) =
      (fun j => (show Gal K from w) • powerEquiv X P x j) := by
    funext j
    rw [powerEquiv_apply, powerEquiv_apply, ← P.proj_apply, ← P.proj_apply,
      (P.proj j).equivariant, he]
  rw [h]
  exact hs w hw hx

end Q473.DepthBridge
