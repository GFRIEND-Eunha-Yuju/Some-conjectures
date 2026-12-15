import PadicAutomorphism

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.Local

namespace Q478.External
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {n : ℕ}

theorem positive_orthogonal (ι : qbar →+* Qpbar p) (a b : Fin n → qbar)
    (ha : ∀ i, ‖ι (a i)‖ ≤ 1) (hb : ∀ i, ‖ι (b i)‖ ≤ 1)
    (h : ∑ i, a i * b i = 1) (g : GQp p) (hg : g ∈ inertia p) :
    ∑ i, ι (a i) * g (ι (b i)) ≠ 0 := by
  let A : Fin n → integers (Qpbar p) := fun i => ⟨ι (a i), ha i⟩
  let B : Fin n → integers (Qpbar p) := fun i => ⟨ι (b i), hb i⟩
  let j := algebraMap (integers (Qpbar p)) (Qpbar p)
  have hj : Function.Injective j := Subtype.val_injective
  have hone : ∑ i, A i * B i = 1 := by
    apply hj
    rw [map_sum, map_one]
    simp only [map_mul]
    have hh := congrArg ι h
    rw [map_sum, map_one] at hh
    simp only [map_mul] at hh
    exact hh
  intro hz
  have hzero : ∑ i, A i * inertiaMap g (B i) = 0 := by
    apply hj
    rw [map_sum, map_zero]
    simp only [map_mul]
    exact hz
  let r := IsLocalRing.residue (integers (Qpbar p))
  have hr (i : Fin n) : r (inertiaMap g (B i)) = r (B i) :=
    DFunLike.congr_fun (inertiaMap_residue g hg) (B i)
  have he : r (∑ i, A i * inertiaMap g (B i)) = r (∑ i, A i * B i) := by
    simp only [map_sum, map_mul, hr]
  rw [hzero, hone, map_zero, map_one] at he
  exact zero_ne_one he

#print axioms positive_orthogonal
end Q478.External
