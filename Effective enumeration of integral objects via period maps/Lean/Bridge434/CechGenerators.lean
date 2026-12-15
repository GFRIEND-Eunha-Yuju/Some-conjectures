import Mathlib

open Filter
namespace Bridge434.Cech
universe u v
set_option maxHeartbeats 2000000

variable {R A F : Type u} [CommRing R] [CommRing A] [CommRing F]
  {ι : Type v} {l : Filter ι}

theorem finite_generators_ext (f : R →+* A) (hf : f.FiniteType)
    (g : A →+* F) (k : ι → F →+* F)
    (hbase : ∀ᶠ i in l, (k i).comp (g.comp f) = g.comp f)
    (hfix : ∀ x : F, ∀ᶠ i in l, k i x = x) :
    ∀ᶠ i in l, (k i).comp g = g := by
  classical
  letI : Algebra R A := f.toAlgebra
  change Algebra.FiniteType R A at hf
  obtain ⟨S, hS⟩ := hf.out
  have hgen : ∀ᶠ i in l, ∀ a ∈ S, k i (g a) = g a := by
    apply (Filter.eventually_all_finite S.finite_toSet).mpr
    intro a _
    exact hfix (g a)
  filter_upwards [hbase, hgen] with i hb hi
  let B : Subalgebra R A := {
    carrier := {a | k i (g a) = g a}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := by
      intro a b ha hb'
      change k i (g a) = g a at ha
      change k i (g b) = g b at hb'
      change k i (g (a + b)) = g (a + b)
      rw [map_add, map_add, ha, hb']
    mul_mem' := by
      intro a b ha hb'
      change k i (g a) = g a at ha
      change k i (g b) = g b at hb'
      change k i (g (a * b)) = g (a * b)
      rw [map_mul, map_mul, ha, hb']
    algebraMap_mem' := fun r => DFunLike.congr_fun hb r }
  have hle : Algebra.adjoin R (S : Set A) ≤ B := Algebra.adjoin_le hi
  rw [hS] at hle
  exact RingHom.ext fun a => hle (show a ∈ (⊤ : Subalgebra R A) from trivial)

#print axioms finite_generators_ext
end Bridge434.Cech
