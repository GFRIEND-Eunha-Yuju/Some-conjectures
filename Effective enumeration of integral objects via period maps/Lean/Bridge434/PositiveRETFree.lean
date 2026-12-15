import PositiveRETFinite

open scoped TensorProduct
namespace Positive
set_option maxHeartbeats 1500000

variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra ℂ B] [Algebra.FiniteType ℂ B] [Group G] [Fintype G]
    (σ : G →* (B ≃ₐ[A] B))

theorem ret_equalizer_empty
    (hfree : ∀ p : B →ₐ[ℂ] ℂ, ∀ g : G, (∀ b, p (σ g b) = p b) → g = 1)
    {i j : G} (hne : i ≠ j) (I : Ideal B)
    (hI : ∀ b, σ i b - σ j b ∈ I) : I = ⊤ := by
  by_contra h
  obtain ⟨m,hm,hs⟩ := Ideal.exists_le_maximal I h
  letI : m.IsMaximal := hm
  letI := Ideal.Quotient.field m
  let q : B →ₐ[ℂ] (B ⧸ m) := Ideal.Quotient.mkₐ ℂ m
  letI : Algebra.FiniteType ℂ (B ⧸ m) :=
    Algebra.FiniteType.of_surjective q Ideal.Quotient.mk_surjective
  letI : FiniteDimensional ℂ (B ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ m)
  let φ : (B ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  have he (b : B) : (φ.comp q) (σ i b) = (φ.comp q) (σ j b) := by
    have hz : q (σ i b - σ j b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hs (hI b))
    rw [← sub_eq_zero,← map_sub,AlgHom.comp_apply,hz,map_zero]
  apply hne
  apply mul_inv_eq_one.mp
  apply hfree (φ.comp q)
  intro b
  have e : σ j (σ j⁻¹ b) = b := by
    change (σ j * σ j⁻¹) b = b
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [map_mul]
  change (φ.comp q) (σ i (σ j⁻¹ b)) = _
  rw [he,e]

theorem ret_free_coprime
    (hfree : ∀ p : B →ₐ[ℂ] ℂ, ∀ g : G, (∀ b, p (σ g b) = p b) → g = 1) :
    Pairwise fun i j => IsCoprime (RingHom.ker (ret_proj σ i).toRingHom)
      (RingHom.ker (ret_proj σ j).toRingHom) := by
  intro i j hij
  rw [Ideal.isCoprime_iff_sup_eq]
  let J := RingHom.ker (ret_proj σ i).toRingHom ⊔ RingHom.ker (ret_proj σ j).toRingHom
  let f := algebraMap B (B ⊗[A] B)
  have hh : J.comap f = ⊤ := by
    apply ret_equalizer_empty σ hfree hij
    intro b
    change f (σ i b - σ j b) ∈ J
    rw [map_sub]
    let t : B ⊗[A] B := 1 ⊗ₜ[A] b
    have hi : f (σ i b) - t ∈ RingHom.ker (ret_proj σ i).toRingHom := by
      change ret_proj σ i (algebraMap B (B ⊗[A] B) (σ i b) - t) = 0
      rw [map_sub,AlgHom.commutes]
      change σ i b - ret_proj σ i (1 ⊗ₜ[A] b) = 0
      rw [ret_proj_apply,one_mul,sub_self]
    have hj : t - f (σ j b) ∈ RingHom.ker (ret_proj σ j).toRingHom := by
      change ret_proj σ j (t - algebraMap B (B ⊗[A] B) (σ j b)) = 0
      rw [map_sub,AlgHom.commutes]
      change ret_proj σ j (1 ⊗ₜ[A] b) - σ j b = 0
      rw [ret_proj_apply,one_mul,sub_self]
    exact Submodule.mem_sup.mpr ⟨_,hi,_,hj,sub_add_sub_cancel ..⟩
  have ho : (1 : B) ∈ J.comap f := by rw [hh]; trivial
  change f 1 ∈ J at ho
  rw [map_one] at ho
  change J = ⊤
  apply top_unique
  intro y _
  simpa only [mul_one] using J.mul_mem_left y ho

#print axioms ret_equalizer_empty
#print axioms ret_free_coprime
end Positive
