import Q474.Geometry.GraphDenominator

/-! Every lift of the generic point gives a finite family of polynomial
tests. The coordinates on the target patch are assumed to be represented
by regular functions on the affine source. -/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open Polynomial

namespace Q474.Geometry

variable {X Y : Scheme.{0}} {K F R : Type} [Field K] [Field F] [Algebra K F]
    [CommRing R] [Algebra K R] {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {P : Patch π} {Q : Patch ρ} {f : Y ⟶ X} {α : K} {E : List Poly}

theorem common_fraction_data {ι : Type} [Fintype ι] (η : R →ₐ[K] F)
    (hf : ∀ x : F, ∃ a d, η d ≠ 0 ∧ η a = x * η d) (v : ι → F) :
    ∃ d : R, η d ≠ 0 ∧ ∃ w : ι → R,
      ∀ i, aevalTower η (η d)⁻¹ (C (w i) * Polynomial.X) = v i := by
  classical
  choose a d hd ha using fun i => hf (v i)
  have hprod : η (∏ i, d i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  refine ⟨∏ i, d i, hprod, fun i => a i * ∏ j ∈ Finset.univ.erase i, d j, ?_⟩
  intro i
  rw [map_mul, aevalTower_C, aevalTower_X, map_mul, ha, mul_assoc (v i), ← map_mul,
    Finset.mul_prod_erase _ d (Finset.mem_univ i), mul_assoc, mul_inv_cancel₀ hprod, mul_one]

theorem graph_data_on_open (hf : f ≫ π = ρ) (h : GraphEqs P Q f α E)
    (cut : Poly) (η : R →ₐ[K] F) (hη : ∀ t : F, ∃ a d, η d ≠ 0 ∧ η a = t * η d)
    (u : Fin P.n → R) (x : X.pt F) (hx : π.pt x = Sp.pt (algebraMap K F))
    (hP : x.support ∈ P.U) (hcoord : P.ev x = fun i => η (u i))
    (y : Y.pt F) (hxy : f.pt y = x) (hy : y.support ∈ Q.outside α cut) :
    ∃ d : R, η d ≠ 0 ∧ ∃ (v : Fin Q.n → R[X]) (inverse : R[X]),
      (∀ p ∈ E, clearInverse d
        (MvPolynomial.aeval (Fin.append (fun i => C (u i)) v)
          (p.val α (P.n + Q.n))) ∈ RingHom.ker η) ∧
      clearInverse d (MvPolynomial.aeval v (cut.val α Q.n) * inverse - 1) ∈
        RingHom.ker η := by
  obtain ⟨t, r, he, hi⟩ := graph_generic_data hf h cut x hx hP y hxy hy
  obtain ⟨d, hd, w, hw⟩ := common_fraction_data η hη (fun i : Option (Fin Q.n) => i.elim r t)
  let v := fun j => C (w (some j)) * Polynomial.X
  let inverse := C (w none) * Polynomial.X
  have hv (j) : aevalTower η (η d)⁻¹ (v j) = t j := hw (some j)
  have hinv : aevalTower η (η d)⁻¹ inverse = r := hw none
  refine ⟨d, hd, v, inverse, ?_, ?_⟩
  · intro p hp
    have hcat : (fun j => aevalTower η (η d)⁻¹ (Fin.append (fun i => C (u i)) v j)) =
        Fin.append (P.ev x) t := by
      funext j
      induction j using Fin.addCases with
      | left i => rw [Fin.append_left, Fin.append_left, aevalTower_C, hcoord]
      | right i => rw [Fin.append_right, Fin.append_right, hv]
    rw [clearInverse_zero η d hd, MvPolynomial.comp_aeval_apply, hcat]
    exact he p hp
  · rw [clearInverse_zero η d hd, map_sub, map_one, map_mul,
      MvPolynomial.comp_aeval_apply, funext hv, hinv, hi, sub_self]

end Q474.Geometry
