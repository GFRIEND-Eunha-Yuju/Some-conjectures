import Q474.Arithmetic.ExpansionMass
import Q474.Arithmetic.ExpansionGap

namespace Q474.Arithmetic
open Q474.Geometry Q474.Counter Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical NumberField
noncomputable section
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {n : ℕ}
  [NumberField K] [NumberField L]
local notation "A" => AddMonoidAlgebra K (Option ι → ℤ)

set_option maxHeartbeats 2400000 in
theorem expansion_estimate (e : K ≃+* L) (g : ι → K) (hg : ∀ j, g j ≠ 0)
    (p : Fin n → A) (hp : ∀ i, p i ≠ 0) (d : Fin n → ℕ) (b : Option ι → ℤ) (c : K) (hc : c ≠ 0)
    (x : A) (hx : x = AddMonoidAlgebra.single b c * ∏ i, p i ^ d i)
    (D k l E W C R G m : ℕ) (hD : 0 < D) (hd : ∀ i, d i ≤ D)
    (hk : Module.finrank ℚ L = k)
    (hm : graphCut (expansionScale D k) l (2 * E) W C (R + G) < m)
    (T : Finset (FinPlace L))
    (hgood : ∀ v : FinPlace L, v ∉ T →
      (∀ r, ∀ u : ↥(p r).coeff.support, v.abv (e ((p r).coeff u.val)) ≤ 1) ∧
      (∀ i, v.abv (e (g i)) = 1))
    (hdeg : ∀ u ∈ x.coeff.support, (u none).natAbs ≤ E)
    (hcost : (∑ r, localCost (coeffError (fun u : ↥(p r).coeff.support =>
      e ((p r).coeff u.val)))) ≤ R)
    (hscalar : height (e c) ≤ G)
    (width H loss : ℝ) (hw : width ≤ W)
    (hroots : (∑ j, height (g j)) ≤ G) (hh : H ≤ Real.log m + (m : ℝ) * ∑ j, height (g j))
    (hloss : loss ≤ ((l : ℝ) + 1) * (Real.log m + width +
      (1 / (errorDen (expansionScale D k) l G : ℝ)) * H) + C)
    (z : Fin n → L) (hz : ∀ i, z i ≠ 0)
    (he : ∀ i, z i = e (torusEvaluation (orbitTuple g hg m) (p i)))
    (h : (∑ i, projectiveHeight (fun u : ↥(p i).coeff.support =>
      expansionTerm e g m u.val)) ≤ radical (radicalPlaces T m z hz) z + loss)
    (v : FinPlace K) (hv : v.valuation K (torusEvaluation (orbitTuple g hg m) x) ≤ 1)
    (u : Option ι → ℤ) (hu : u ∈ x.coeff.support) :
    v.valuation K (∏ i, g i ^ u (some i)) ≤ 1 := by
  let w : FinPlace L := IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv
    (NumberField.RingOfIntegers.mapRingEquiv e) v
  by_contra! hn
  have hwv : 1 < w.valuation L (e (∏ i, g i ^ u (some i))) := by
    rw [show ∀ t, w.valuation L (e t) = v.valuation K t from valuation_equiv e v]
    exact hn
  have hwt : w ∈ T := by
    by_contra hwt
    have hunit := (hgood w hwt).2
    have hw' : w.abv (e (∏ i, g i ^ u (some i))) = 1 := by
      simp only [map_prod,map_zpow₀,hunit,one_zpow,Finset.prod_const_one]
    exact hwv.not_ge ((w.abv_le_one_iff _).mp hw'.le)
  have hm0 := Nat.zero_lt_of_lt hm
  let S := fun i => (p i).coeff.support
  let y := fun i => fun j : ↥(S i) => expansionTerm e g m j.val
  let a := fun i => fun j : ↥(S i) => e ((p i).coeff j.val)
  have hsum (i : Fin n) : z i = ∑ j, a i j * y i j :=
    (he i).trans (patchOrbit_expansion e.toRingHom g hg m hm0 (p i))
  letI : ∀ i, Nonempty ↥(S i) := fun i => by
    have hne : (S i).Nonempty := Finsupp.support_nonempty_iff.mpr
      (fun h => hp i (AddMonoidAlgebra.coeff_eq_zero.mp h))
    obtain ⟨j,hj⟩ := hne
    exact ⟨⟨j,hj⟩⟩
  let V := radicalPlaces T m z hz
  have hV (r : FinPlace L) (hr : r ∈ V) := (mem_radicalPlaces T m z hz r).mp hr
  have hy (r : FinPlace L) (hr : r ∈ V) (i : Fin n) :
      (Place.fin r).abvMax (y i) = 1 := by
    have hunit := (hgood r (hV r hr).1).2
    simp only [Place.abvMax,Place.abv_fin,y,expansionTerm,map_mul,map_pow,map_prod,
      map_zpow₀,hunit,abv_eq_one_of_valuation r (hV r hr).2.1,one_zpow,one_pow,
      one_mul,Finset.prod_const_one,ciSup_const]
  have hy0 (i : Fin n) : y i ≠ 0 := by
    intro hzero
    apply hz i
    rw [hsum i,hzero]
    simp
  have heq : (fun i => ∑ j, a i j * y i j) = z := funext fun i => (hsum i).symm
  have hheight (i : Fin n) : absoluteHeight (y i) = projectiveHeight (y i) :=
    (projectiveHeight_eq (Set.finite_range _)).symm
  have hupper := omitted_mass_products V w (fun hw => (hV w hw).1 hwt)
    (fun i => ↥(S i)) y a loss hy0 (fun i => (hsum i) ▸ hz i)
    (fun r hr => (hgood r (hV r hr).1).1) hy
    (by rw [heq]; simp only [hheight]; exact h) d D hd
  simp only [← hsum] at hupper
  have hval : w.valuation L (e (torusEvaluation (orbitTuple g hg m) x)) ≤ 1 :=
    (valuation_equiv e v _).trans_le hv
  have hlow := expansion_mass e g hg hm0 w p d b c hc x hx u hu hval z hz he
  exact (expansion_gap w _ hwv D k l E W C R G m hD hk hm
    ((u none).natAbs : ℝ) _ _ _ _ _ _ (Nat.cast_le.mpr (hdeg u hu))
    hcost hw hroots hh hscalar hloss).not_ge
    (hlow.trans (add_le_add (add_le_add hupper le_rfl) le_rfl))

end
end Q474.Arithmetic
