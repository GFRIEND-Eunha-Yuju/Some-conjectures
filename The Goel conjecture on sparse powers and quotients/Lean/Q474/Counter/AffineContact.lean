import Q474.Counter.PullbackContact

/-! Contact for points above an arbitrary affine stratum. A boundary
disjoint from the image contributes nothing at every good place. -/

open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

namespace Q474.Counter
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    {X Y W : Scheme.{0}} [IsAffine W] {D : Set Y}

set_option maxHeartbeats 1000000 in
theorem affine_contact (π : X ⟶ Sp k) [IsSeparated π] (p : Y ⟶ X) (q : W ⟶ X)
    (c : Homogeneous (p ≫ π) D) (a : Γ(W, ⊤))
    (hs : ∀ (F : Type) [Field F] (y : Y.pt F) (z : W.pt F),
      p.pt y = q.pt z → y.support ∈ D → (W.isoSpec.hom.pt z).toRingHom a = 0)
    (test : FinPlace K → W.pt K → Prop)
    (hb : ∀ b : Γ(W, ⊤), ∀ᶠ v in cofinite, ∀ z, test v z →
      v.valuation K ((W.isoSpec.hom.pt z).toRingHom b) ≤ 1) :
    ∀ᶠ v in cofinite, ∀ (y : Y.pt K) (z : W.pt K), p.pt y = q.pt z →
      test v z → c.hit y v → v.valuation K ((W.isoSpec.hom.pt z).toRingHom a) < 1 := by
  let t : Sp Γ(W, ⊤) ⟶ X := W.isoSpec.inv ≫ q
  let base : (Sp k).pt Γ(W, ⊤) := ⟨t ≫ π⟩
  have ht : t ≫ π = Sp.map base.toRingHom := by rw [← Sp.hom_pt, Sp.pt_toRingHom]
  have hzero (F : Type) [Field F] (y : Y.pt F) (r : Γ(W, ⊤) →+* F)
      (hy : p.pt y = t.pt (Sp.pt r)) (hd : y.support ∈ D) : r a = 0 := by
    have h := hs F y (W.isoSpec.inv.pt (Sp.pt r))
      (by rw [← Scheme.pt.pt_comp]; exact hy) hd
    rwa [← Scheme.pt.pt_comp, W.isoSpec.inv_hom_id, Scheme.pt.pt_id, Sp.toRingHom_pt] at h
  let passes := fun (v : FinPlace K) (r : Γ(W, ⊤) →+* K) =>
    ∃ z, test v z ∧ (W.isoSpec.hom.pt z).toRingHom = r
  have hb' (b : Γ(W, ⊤)) :
      ∀ᶠ v in cofinite, ∀ r, passes v r → v.valuation K (r b) ≤ 1 := by
    filter_upwards [hb b] with v hv r hr
    obtain ⟨z,hz,rfl⟩ := hr
    exact hv z hz
  filter_upwards [pullback_contact π p c t base.toRingHom ht a hzero passes hb']
    with v hv y z hy hz
  apply hv y (W.isoSpec.hom.pt z).toRingHom _ ⟨z,hz,rfl⟩
  rw [Sp.pt_toRingHom, ← Scheme.pt.pt_comp]
  simpa [t] using hy

theorem affine_boundary (π : X ⟶ Sp k) [IsSeparated π] (p : Y ⟶ X) (q : W ⟶ X)
    (c : Homogeneous (p ≫ π) D) (hdisj : ∀ y : Y, p y ∈ Set.range q → y ∉ D)
    (test : FinPlace K → W.pt K → Prop)
    (hb : ∀ b : Γ(W, ⊤), ∀ᶠ v in cofinite, ∀ z, test v z →
      v.valuation K ((W.isoSpec.hom.pt z).toRingHom b) ≤ 1) :
    ∀ᶠ v in cofinite, ∀ (y : Y.pt K) (z : W.pt K), p.pt y = q.pt z →
      test v z → ¬ c.hit y v := by
  have hs (F : Type) [Field F] (y : Y.pt F) (z : W.pt F)
      (hy : p.pt y = q.pt z) (hd : y.support ∈ D) :
      (W.isoSpec.hom.pt z).toRingHom 1 = 0 := by
    exact (hdisj y.support ⟨z.support, by rw [← Scheme.pt.support_pt, ← Scheme.pt.support_pt, hy]⟩
      hd).elim
  filter_upwards [affine_contact π p q c 1 hs test hb] with v hv y z hy hz hit
  have h := hv y z hy hz hit
  rw [map_one, map_one] at h
  exact lt_irrefl _ h

end Q474.Counter
