import Q474.PolynomialTuple
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
namespace Q474
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
  {n m : ℕ} {P : Patch π} {r : Fin n → X.Raw}
  {b : Fin n → MvPolynomial (Fin P.n) K}

theorem PolynomialTuple.scale (h : PolynomialTuple P r b) (u : X.Rawˣ) :
    PolynomialTuple P (fun i => u.val * r i) b := by
  intro F _ _ x hx hu
  obtain ⟨v,hv⟩ := h x hx hu
  let z := Units.map x.eval.toMonoidHom u
  refine ⟨v * z⁻¹,fun i => ?_⟩
  rw [hv,map_mul,Units.val_mul,mul_assoc,← mul_assoc (↑z⁻¹ : F)]
  change _ = v.val * ((↑z⁻¹ * z.val) * _)
  rw [Units.inv_mul,one_mul]

theorem PolynomialTuple.of_coords {f : X ⟶ PSpace (Fin n)}
    (h : PolynomialTuple P r b) (hf : PSpace.HasCoords f r) :
    PolynomialTuple P (fun i => f.rawMap (PSpace.X i)) b := by
  obtain ⟨u,hu⟩ := hf
  have he : (fun i => (u⁻¹).val * r i) = fun i => f.rawMap (PSpace.X i) := by
    funext i
    rw [← hu,← mul_assoc,Units.inv_mul,one_mul]
  rw [← he]
  intro F _ _ x hx hu
  exact PolynomialTuple.scale h (u⁻¹) x hx hu

theorem generated_pair_iff (L : X.Line) (P : Patch π)
    (b : Fin n → MvPolynomial (Fin P.n) K) (c : Fin m → MvPolynomial (Fin P.n) K) :
    (∃ (M : X.Line) (r : Fin n → X.Raw) (u : Fin m → X.Raw),
      (L*M).Generates r ∧ M.Generates u ∧ PolynomialTuple P r b ∧ PolynomialTuple P u c) ↔
    ∃ (f : X ⟶ PSpace (Fin n)) (g : X ⟶ PSpace (Fin m)),
      (f.lineMap (PSpace.O1 _)).Isomorphic (L * g.lineMap (PSpace.O1 _)) ∧
      PolynomialTuple P (fun i => f.rawMap (PSpace.X i)) b ∧
      PolynomialTuple P (fun i => g.rawMap (PSpace.X i)) c := by
  constructor
  · rintro ⟨M,r,u,hr,hu,hb,hc⟩
    refine ⟨hr.hom,hu.hom,?_,PolynomialTuple.of_coords hb hr.hasCoords,
      PolynomialTuple.of_coords hc hu.hasCoords⟩
    obtain ⟨v,hv⟩ := hr.hom_lineMap
    obtain ⟨z,hz⟩ := hu.hom_lineMap
    refine ⟨z⁻¹ * v,?_⟩
    rw [map_mul,mul_assoc,hv,map_inv,mul_left_comm]
    congr 1
    exact inv_mul_eq_of_eq_mul hz.symm
  · rintro ⟨f,g,⟨u,hu⟩,hb,hc⟩
    have hr := (PSpace.generates_pull_X f).scale u
    rw [hu] at hr
    exact ⟨_,_,_,hr,PSpace.generates_pull_X g,PolynomialTuple.scale hb u,hc⟩

end Q474
