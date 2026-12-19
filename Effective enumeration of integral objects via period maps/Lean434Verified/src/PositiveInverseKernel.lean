import Mathlib

open MvPolynomial
namespace Positive
set_option maxHeartbeats 1200000

private theorem radical_all_fields {k σ : Type} [Field k]
    (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) :
    f ∈ I.radical ↔ ∀ (F : Type) [Field F] [Algebra k F] (x : σ → F),
      I ≤ RingHom.ker (aeval (R := k) x) → aeval x f = 0 := by
  constructor
  · intro h F _ _ x hx
    obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp h
    have he : aeval x (f ^ n) = 0 := hx hn
    rw [map_pow] at he
    exact IsNilpotent.eq_zero ⟨n,he⟩
  · intro h
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro J ⟨hle,hJ⟩
    letI : J.IsPrime := hJ
    let ρ := algebraMap (MvPolynomial σ k) J.ResidueField
    letI : Algebra k J.ResidueField := (ρ.comp C).toAlgebra
    let φ : MvPolynomial σ k →ₐ[k] J.ResidueField :=
      { ρ with commutes' := fun _ => rfl }
    have he : aeval (R := k) (fun i => φ (X i)) = φ := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
    apply Ideal.algebraMap_residueField_eq_zero.mp
    change φ f = 0
    have hz := h J.ResidueField (fun i => φ (X i))
    rw [he] at hz
    exact hz (fun _ hp => Ideal.algebraMap_residueField_eq_zero.mpr (hle hp))

theorem inverse_kernel_iff {k σ : Type} [Field k] (I : Ideal (MvPolynomial σ k))
    (i : σ) (f : MvPolynomial (Option σ) k) :
    f ∈ (I.map (rename some) + Ideal.span {X (some i) * X none - 1}).radical ↔
      ∀ (F : Type) [Field F] [Algebra k F] (v : σ → F),
        (∀ p ∈ I, aeval v p = 0) → v i ≠ 0 →
        aeval (fun j : Option σ => j.elim (v i)⁻¹ v) f = 0 := by
  rw [radical_all_fields]
  constructor
  · intro h F _ _ v hv hi
    apply h F
    rw [Ideal.add_eq_sup, sup_le_iff, Ideal.map_le_iff_le_comap,
      Ideal.span_singleton_le_iff_mem]
    constructor
    · intro p hp
      change aeval (fun j : Option σ => j.elim (v i)⁻¹ v) (rename some p) = 0
      rw [aeval_rename]
      exact hv p hp
    · change aeval (fun j : Option σ => j.elim (v i)⁻¹ v)
        (X (some i) * X none - 1 : MvPolynomial (Option σ) k) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X, map_one, sub_eq_zero]
      exact mul_inv_cancel₀ hi
  · intro h F _ _ x hx
    rw [Ideal.add_eq_sup, sup_le_iff, Ideal.map_le_iff_le_comap,
      Ideal.span_singleton_le_iff_mem] at hx
    obtain ⟨hp,hz⟩ := hx
    change aeval x (X (some i) * X none - 1 : MvPolynomial (Option σ) k) = 0 at hz
    rw [map_sub, map_mul, aeval_X, aeval_X, map_one, sub_eq_zero] at hz
    have hi : x (some i) ≠ 0 := by
      intro he
      rw [he,zero_mul] at hz
      exact zero_ne_one hz
    have hv : ∀ p ∈ I, aeval (x ∘ some) p = 0 := by
      intro p hmem
      rw [← aeval_rename]
      exact hp hmem
    have he : (fun j : Option σ => j.elim (x (some i))⁻¹ (x ∘ some)) = x := by
      funext j
      cases j with
      | none => exact inv_eq_of_mul_eq_one_right hz
      | some j => rfl
    have hf := h F (x ∘ some) hv hi
    change aeval (fun j : Option σ => j.elim (x (some i))⁻¹ (x ∘ some)) f = 0 at hf
    rwa [he] at hf

#print axioms inverse_kernel_iff
end Positive
