import Q474.Geometry.StandardFiber
import Q474.Counter.PatchWidth

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta Q474.Decision.FieldCode Q474.Counter
open scoped NumberField

namespace Q474.Geometry
open ProjectiveTest
noncomputable section

variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Fintype α] {X Y : SchFT K}

theorem word_valuation (σ : K →+* L) (v : FinPlace L) (g : α → K)
    (hu : ∀ i, v.abv (σ (g i)) = 1) (m : ℕ) (hv : v.valuation L (m : L) = 1)
    (w : Option α → ℤ) :
    v.valuation L (σ (((m : K) ^ (w none).toNat / (m : K) ^ (-w none).toNat) *
      (∏ i, g i ^ w (some i)) ^ m)) = 1 := by
  rw [← map_one (v.valuation L), le_antisymm_iff, ← v.abv_le_iff, ← v.abv_le_iff,
    ← le_antisymm_iff, map_one]
  simp only [map_mul, map_div₀, map_pow, map_natCast, map_prod, map_zpow₀,
    abv_eq_one_of_valuation v hv, hu, one_zpow, one_pow, one_div, inv_one,
    Finset.prod_const_one, one_mul]

set_option maxHeartbeats 1600000 in
theorem quotient_contact {T : X.X.Opens} (b : ProjectiveEmbedding X.π)
    (p : Y ⟶ X) (k : Fin b.n)
    (c : Homogeneous Y.π (p.hom ⁻¹' (T : Set X.X)ᶜ))
    {ps : Fin c.embedding.n → List (MvPolynomial (Fin b.n ⊕ Fin c.embedding.n) K)}
    (h : ∀ j, FiberChart (standardAP K (quotientShape b) k)
      (standardMap K (quotientShape b) k) (quotientMap b p) c.embedding j (ps j))
    {P W : ℕ} (hb : PatchBound P ps c.equations (coordinateProduct K b.n))
    (σ : K ≃+* L) (g : α → K) (hw : PatchWidth g P W)
    (w : Fin b.n → Option α → ℤ) (m : ℕ) (hm : 0 < m)
    (y : Y.X.pt K) (hy : Y.π.pt y = Sp.pt (RingHom.id K))
    (hx : (p.hom.pt y).support ∈ (b.patch k).U)
    (hv : ∀ j, (b.patch k).ev (p.hom.pt y) j =
      ((m : K) ^ (w j none).toNat / (m : K) ^ (-w j none).toNat) *
        (∏ i, g i ^ w j (some i)) ^ m) :
    Contact.count (π := Y.π) (D := p.hom ⁻¹' (T : Set X.X)ᶜ) (Sum.inr c)
      (y.map σ.toRingHom) + normalizedLogDiscriminant L ≤ Real.log m + W := by
  obtain ⟨S, hW, hP, hu⟩ := hw L σ
  let z := y.map σ.toRingHom
  let t : Fin b.n → L := fun j => σ.toRingHom ((b.patch k).ev (p.hom.pt y) j)
  have hz : Y.π.pt z = Sp.pt σ.toRingHom := by
    unfold z
    rw [Scheme.pt.pt_map, hy, Sp.pt_map]
    rfl
  have hr : b.Rep (p.hom.pt z) t := by
    unfold z
    rw [Scheme.pt.pt_map]
    exact (ProjectiveEmbedding.rep_patch hx).map _
  have hk : t k = 1 := by
    exact (congrArg σ.toRingHom (ProjectiveEmbedding.patch_ev_self hx)).trans (map_one _)
  have he := quotient_fiber_point b p k c h z σ.toRingHom hz t hk hr
  have hc : Contact.count (π := Y.π) (D := p.hom ⁻¹' (T : Set X.X)ᶜ)
      (Sum.inr c) z ≤ Real.log m + ∑ v ∈ S, primeWeight v := by
    apply boundary_count (Sum.inr c) z S m hm
    intro v hvS hm' hit
    have ht (j : Fin b.n) : v.valuation L (t j) = 1 := by
      unfold t

      erw [hv j]
      exact word_valuation σ.toRingHom v g (hu v hvS) m hm' (w j)
    have hlt := contact_of_patchBound c hb v (patch_unit_outside hb.1 (dvd_refl P) hP v hvS)
      σ.toRingHom t (fun j => (ht j).le) z (by rw [hz, Sp.toRingHom_pt]) he hit
    change v.valuation L (MvPolynomial.eval₂Hom σ.toRingHom t (coordinateProduct K b.n)) < 1 at hlt
    simp only [coordinateProduct, map_prod, MvPolynomial.eval₂Hom_X', ht,
      Finset.prod_const_one] at hlt
    exact lt_irrefl _ hlt
  change Contact.count (π := Y.π) (D := p.hom ⁻¹' (T : Set X.X)ᶜ) (Sum.inr c) z + _ ≤ _
  linarith only [hc, hW]

end
end Q474.Geometry
