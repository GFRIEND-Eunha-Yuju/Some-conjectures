import InertiaExtend

namespace Bridge434.Inertia

section
variable {R D F : Type*} [CommRing R] [CommRing D] [Field F]
    [Algebra R D] [Algebra D F] [Algebra R F] [IsScalarTower R D F]

def integralAt (p : Ideal D) (x : F) : Prop :=
  ∃ s : D, s ∉ p ∧ ∃ a : D, algebraMap D F s * x = algebraMap D F a

def localAlgebra (R : Type*) [CommRing R] [Algebra R D] [Algebra R F]
    [IsScalarTower R D F] (p : Ideal D) [hp : p.IsPrime] : Subalgebra R F where
  carrier := {x | integralAt p x}
  zero_mem' := ⟨1, hp.one_notMem, 0, by simp⟩
  one_mem' := ⟨1, hp.one_notMem, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs, a, ha⟩ ⟨t, ht, b, hb⟩
    refine ⟨s*t, hp.mul_notMem hs ht, t*a + s*b, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← ha, ← hb]
    ring
  mul_mem' := by
    rintro x y ⟨s, hs, a, ha⟩ ⟨t, ht, b, hb⟩
    refine ⟨s*t, hp.mul_notMem hs ht, a*b, ?_⟩
    rw [map_mul, map_mul, ← ha, ← hb]
    ring
  algebraMap_mem' := by
    intro r
    exact ⟨1, hp.one_notMem, algebraMap R D r, by
      rw [map_one, one_mul, IsScalarTower.algebraMap_apply R D F]⟩

variable {A : Type*} [CommRing A] [Algebra R A]

theorem local_extend_iff (φ : A →ₐ[R] F) (p : Ideal D) [p.IsPrime]
    {S : Set A} (hS : Algebra.adjoin R S = ⊤) :
    (∀ s ∈ S, integralAt p (φ s)) ↔
      ∃! ψ : A →ₐ[R] (localAlgebra (F := F) R p),
        (localAlgebra (F := F) R p).val.comp ψ = φ :=
  extend_iff φ (localAlgebra (F := F) R p) hS

end
#print axioms local_extend_iff
end Bridge434.Inertia
