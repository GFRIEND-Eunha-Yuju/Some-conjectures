import Q474.Geometry.VolumeControl
import Q474.Geometry.DoubleLogLine
import Q474.Geometry.BoundaryDvd

/-! Effective line comparison on the resolved monomial graph, obtained
from the actual torus volume. The retained open controls interior divisors
and the logarithmic differential controls exterior divisors. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {T X Y : Scheme.{0}} [IsIntegral T] [IsIntegral X] [IsIntegral Y]
    {K ι : Type} [Field K] [CharZero K] {n : ℕ}

private theorem reg_section_product {L : ι → Y.Line} {s : ι → Y.Raw}
    (h : ∀ i, (L i).Reg (s i)) (a : Finset ι) :
    (∏ i ∈ a, L i).Reg (∏ i ∈ a, s i) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact reg_one _
  | @insert i a hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

private theorem unit_section_product {s : ι → Y.Raw} {y : Y}
    (h : ∀ i, IsUnit (s i y)) (a : Finset ι) :
    IsUnit ((∏ i ∈ a, s i) y) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    rw [Finset.prod_insert hi, Pi.mul_apply]
    exact (h i).mul ih

set_option maxHeartbeats 3000000 in
/-- For a graph resolving the common isolated open, this proves the
line comparison with coefficient one in front of every graph factor.
The divisibility hypothesis on the retained open follows from the
reduced labelled equations by `graph_product_dvd_boundarySection`. -/
theorem graph_comparison [CompactSpace Y] [QuasiSeparatedSpace Y] [Fintype ι]
    {π : X ⟶ Sp K} {p : Y ⟶ X} [QuasiCompact (p ≫ π)]
    {e : T ⟶ X} [IsOpenImmersion e] {U : T.Opens}
    (hb : Birat p) (h : SmoothN π n)
    (k : SNCN (p ≫ π) (p ⁻¹' (Set.range e)ᶜ) n)
    {D : Set Y} (hD : SNC (p ≫ π) D) (hsub : p ⁻¹' (Set.range e)ᶜ ⊆ D)
    (chain : ∀ t : T, t ∉ U → ∃ b : T, e b ∈ isoLocus p ∧
      genericPoint T ⤳ b ∧ genericPoint T ≠ b ∧ b ⤳ t ∧ b ≠ t)
    (hg : p (genericPoint Y) ∈ Set.range (U.ι ≫ e))
    (f : Fin n → X.Raw) (hf : ∀ i, X.RegOn (Set.range e) (f i))
    (hu : ∀ i x, x ∈ Set.range e → IsUnit (f i x))
    (S : ι → Finset (Fin n → ℤ)) (φ : ∀ i, Y ⟶ PSpace ↥(S i))
    (c : ι → (Fin n → ℤ) → K) (hc : ∀ i a, a ∈ S i → c i a ≠ 0)
    (hcoord : ∀ i (a b : ↥(S i)),
      Y.atGen ((φ i).rawMap (PSpace.X a)) *
        (∏ j, Y.atGen (p.rawMap (f j)) ^ b.val j) =
      Y.atGen ((φ i).rawMap (PSpace.X b)) *
        (∏ j, Y.atGen (p.rawMap (f j)) ^ a.val j))
    (hd : ∀ y : Y, p y ∈ Set.range (U.ι ≫ e) →
      (∏ i, graphHyperplane (p ≫ π) (φ i) (fun a => c i a.val)) y ∣ boundarySection D y) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin K (Set.range fun i => X.atGen (f i)) = ⊤ →
    ∃ l : ℕ, Eff (logCanonical (p ≫ π) (p ⁻¹' (Set.range e)ᶜ) ^ l *
      logCanonical (p ≫ π) D / (∏ i, (φ i).lineMap (PSpace.O1 ↥(S i)))) := by
  let _ := π.spFn.toAlgebra
  intro hgen
  obtain ⟨s, hs, hs0, hgood⟩ := controlled_volume hb h k f hf hu hgen
  let t := fun i => graphHyperplane (p ≫ π) (φ i) (fun a => c i a.val)
  have ht := reg_section_product
    (fun i => graphHyperplane_reg (p ≫ π) (φ i) (fun a => c i a.val)) Finset.univ
  have ht0 : Y.atGen (∏ i, t i) ≠ 0 := by
    intro hz
    have hv := hd _ hg
    change (∏ i, t i) (genericPoint Y) ∣ _ at hv
    change (∏ i, t i) (genericPoint Y) = (0 : Y.Os (genericPoint Y)) at hz
    obtain ⟨w, hw⟩ := hv
    rw [hz, zero_mul] at hw
    exact nonZeroDivisors.ne_zero
      ((cuts_boundary hD.nc.isCartier).regular hD.nc.isCartier (genericPoint Y)) hw
  refine eff_double_log_line (p ≫ π) k hD hs hs0 ht ht0 ?_
  intro y hy hdvr hsy
  obtain ⟨inside, outside⟩ := hgood y hsy
  by_cases he : p y ∈ Set.range e
  · have hyU : p y ∈ Set.range (U.ι ≫ e) := by
      by_contra hout
      exact not_etaleAt_over_deleted chain hy.le he hout (inside he)
    have hb' := (isUnit_boundarySection k.snc.nc.isClosed k.snc.nc.isCartier
      (x := y)).mpr (fun hx => hx he)
    exact dvd_trans (mul_dvd_mul_left _ (show _ ∣ (1 : Y.Os y) from hb'.dvd))
      (by rw [mul_one]; exact hd y hyU)
  · have hunit : IsUnit ((∏ i, t i) y) := unit_section_product
      (s := t) (fun i => outside he inferInstance (S i) (φ i) (c i) (hc i) (hcoord i))
      Finset.univ
    exact dvd_trans (mul_dvd_mul_right (show _ ∣ (1 : Y.Os y) from hunit.dvd) _) (by
      rw [one_mul]
      exact boundarySection_dvd k.snc hD hsub y)

end Q474.Geometry
