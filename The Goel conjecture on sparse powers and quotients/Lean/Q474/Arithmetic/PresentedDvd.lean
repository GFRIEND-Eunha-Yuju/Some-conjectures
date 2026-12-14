import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! One ideal membership test for divisibility in a presented ring. -/
namespace Q474.Arithmetic
variable {P R : Type*} [CommRing P] [CommRing R]

theorem presented_dvd_iff (φ : P →+* R) (hs : Function.Surjective φ)
    (s : Set P) (hk : RingHom.ker φ = Ideal.span s) (G F : P) :
    φ G ∣ φ F ↔ F ∈ Ideal.span (insert G s) := by
  rw [show Ideal.span (insert G s) = Submodule.span P (insert G s) from rfl,
    Submodule.mem_span_insert]
  constructor
  · rintro ⟨H, hh⟩
    obtain ⟨h, rfl⟩ := hs H
    refine ⟨h, F - h * G, ?_, ?_⟩
    · change F - h * G ∈ Ideal.span s
      rw [← hk, RingHom.mem_ker, map_sub, map_mul, hh, mul_comm (φ G), sub_self]
    · rw [smul_eq_mul, add_comm, sub_add_cancel]
  · rintro ⟨h, y, hy, he⟩
    change y ∈ Ideal.span s at hy
    rw [← hk, RingHom.mem_ker] at hy
    refine ⟨φ h, ?_⟩
    rw [he, smul_eq_mul, map_add, hy, add_zero, map_mul, mul_comm]

theorem presented_dvd_list (φ : P →+* R) (hs : Function.Surjective φ)
    (s : List P) (hk : RingHom.ker φ = Ideal.span {x | x ∈ s}) (G F : P) :
    φ G ∣ φ F ↔ F ∈ Ideal.span {x | x ∈ G :: s} := by
  rw [presented_dvd_iff φ hs _ hk]
  have he : insert G {x | x ∈ s} = {x | x ∈ G :: s} := by ext; simp
  rw [he]

end Q474.Arithmetic

