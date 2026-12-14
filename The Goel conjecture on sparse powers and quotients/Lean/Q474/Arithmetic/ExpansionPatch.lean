import Q474.Arithmetic.ExpansionEstimate

namespace Q474.Arithmetic
open Q474.Geometry Q474.Counter Q474.Decision.FieldCode
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta
open scoped NumberField Classical
noncomputable section
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {n : ℕ}
  [NumberField K] [NumberField L]
local notation "A" => AddMonoidAlgebra K (Option ι → ℤ)

set_option maxHeartbeats 2800000 in
theorem expansion_patch (e : K ≃+* L) (g : ι → K) (hg : ∀ j, g j ≠ 0)
    (p : Fin n → A) (hp : ∀ i, p i ≠ 0) (d : Fin n → ℕ)
    (b : Option ι → ℤ) (c : K) (hc : c ≠ 0)
    (x : A) (hx : x = AddMonoidAlgebra.single b c * ∏ i, p i ^ d i)
    (D k l E W C R G B P : ℕ) (hD : 0 < D) (hd : ∀ i, d i ≤ D)
    (hk : Module.finrank ℚ L = k)
    (hP : 0 < P) (T : Finset (FinPlace L))
    (hT : ∀ v : FinPlace L, v.resPrime.val ∣ P → v ∈ T)
    (hgood : ∀ v : FinPlace L, v ∉ T →
      (∀ r, ∀ u : ↥(p r).coeff.support, v.abv (e ((p r).coeff u.val)) ≤ 1) ∧
      (∀ i, v.abv (e (g i)) = 1))
    (hdeg : ∀ u ∈ x.coeff.support, (u none).natAbs ≤ E)
    (hcost : (∑ r, localCost (coeffError (fun u : ↥(p r).coeff.support =>
      e ((p r).coeff u.val)))) ≤ R)
    (hscalar : height (e c) ≤ G)
    (hw : (∑ v ∈ T, primeWeight v) + normalizedLogDiscriminant L ≤ W)
    (hroots : (∑ j, height (g j)) ≤ G)
    (htail : PatchGraphTail e g hg p l (errorDen (expansionScale D k) l G) P C B) :
    TorusExpansionCut g hg x (max B (graphCut (expansionScale D k) l (2 * E) W C (R + G))) := by
  obtain ⟨X,π,U,V,first,second,r,s,us,vs,hb,hc',hgraph⟩ := htail
  intro m hm
  obtain ⟨hmB,hmN⟩ := max_lt_iff.mp hm
  have hm0 := Nat.zero_lt_of_lt hmN
  obtain ⟨hz,y,hy,hfirst,hsecond,hh⟩ := hgraph m hmB
  let z := fun j => e (torusEvaluation (orbitTuple g hg m) (p j))
  have hz' (j : Fin n) : z j ≠ 0 := (map_ne_zero_iff _ e.injective).mpr (hz j)
  have hheight := torus_height g hg m hm0
  simp only [stratumUnits_eval, Scheme.pt.pt_id, torusOrbit, Sp.toRingHom_pt,
    torusEvaluation_basis] at hheight
  have ht (v : FinPlace L) (hv : v ∉ T) (ht : v.valuation L (m : L) = 1)
      (j : Fin r) : v.valuation L ((patchOrbit e.toRingHom g hg m ∘ s.symm) j) ≤ 1 :=
    patchOrbit_integral e.toRingHom g hg m hm0 v ht (hgood v hv).2 (s.symm j)
  have hprod : (MvPolynomial.rename s (torusPolynomial (∏ i, p i))).eval₂
      e.toRingHom (patchOrbit e.toRingHom g hg m ∘ s.symm) = ∏ i, z i := by
    rw [MvPolynomial.eval₂_rename]
    have he : (patchOrbit e.toRingHom g hg m ∘ s.symm) ∘ s = patchOrbit e.toRingHom g hg m := by
      funext j
      simp
    rw [he]
    exact patchOrbit_product e.toRingHom g hg m p
  have h := total_of_patches first second hb hc' hP (dvd_refl P) (dvd_refl P) T hT l m hm0
    z hz' y e.toRingHom hy _ ht (MvPolynomial.eval₂_one _ _) hprod hfirst hsecond hh
  exact expansion_estimate e g hg p hp d b c hc x hx D k l E W C R G m hD hd hk hmN T
    hgood hdeg hcost hscalar _ _ _ hw hroots hheight (by exact le_of_eq (by ring))
    z hz' (fun _ => rfl) h

end
end Q474.Arithmetic
