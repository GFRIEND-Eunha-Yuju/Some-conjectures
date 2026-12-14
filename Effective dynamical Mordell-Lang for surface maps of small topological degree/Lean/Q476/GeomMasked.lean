import Q476.GeomSeparatedInverse
import Q476.GeomPairSeparator

/-! The separator vanishes on the other components and makes each
vector satisfy the cross equations everywhere on the return graph. -/

namespace Q476.GeomMasked

open Algo GeomCurveKernel GeomReturnGraph GeomInverse GeomGraded MvPolynomial

variable {L : Type*} [Field L] {d Δ b : ℕ}

def Separated (C : Component d Δ b L) (S : Set (NormalPoint L d × NormalPoint L d)) : Prop :=
  ∃ (u : C.Z) (F : MvPolynomial (Fin d) L) (n : ℕ),
    F.IsHomogeneous n ∧ eval (C.x u) F ≠ 0 ∧
    ∀ x y, (x,y) ∈ S → eval x.val F ≠ 0 → ∃ z, C.x z = x.val ∧ C.y z = y.val

theorem component (C : Component d Δ b L)
    (S : Set (NormalPoint L d × NormalPoint L d))
    (sep : Separated C S) (hb : 0 < b) (hΔ : 0 < Δ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ p : GeomArithmeticBridge.Vector L d 1,
        (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d)
          (p j) m ![slope d Δ b]) ∧
        (∀ x y, (x,y) ∈ S → ∀ i j,
          vector p ![x.val] y.val i * y.val j ^ (m * (1+1)) =
          vector p ![x.val] y.val j * y.val i ^ (m * (1+1))) ∧
        {z | vector p ![C.x z] (C.y z) = 0}.Finite := by
  obtain ⟨u,F,n,hF,hFu,cover⟩ := sep
  have hd : 0 < d := Nat.zero_lt_of_lt C.pivotIndex.isLt
  have pos : 0 < b ^ (length d Δ) * (2*d*Δ) := by positivity
  obtain ⟨M,hM⟩ := C.data_for _ pos (GeomSeparatedInverse.spare C pos)
  refine ⟨max M n, ?_⟩
  intro m hm
  obtain ⟨hMm,hnm⟩ := max_le_iff.mp hm
  obtain ⟨p,hp,cross,hzero⟩ := hM m hMm
  obtain ⟨r,G,hG,ev,nz⟩ := GeomPairSeparator.exists_separator F hF hnm (C.x u) (C.hx u) hFu
  have evmul (x y : Fin d → L) (i : Fin d) :
      vector (fun j => G * p j) ![x] y i =
      eval (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![x] y) G *
        vector p ![x] y i := map_mul _ _ _
  refine ⟨fun j => G * p j, ?_, ?_, ?_⟩
  · intro j
    have hl := hG.mul (hasDegrees_scaled_iff.mpr (hp j))
    have deg : ![m] + (fun i => m * ![b ^ (length d Δ) * (2*d*Δ)] i) =
        (fun i => m * ![slope d Δ b] i) := by
      funext i
      fin_cases i
      simp [GeomReturnGraph.slope, Nat.mul_add, Nat.add_comm]
    rw [deg, zero_add] at hl
    exact hasDegrees_scaled_iff.mp hl
  · intro x y hxy i j
    rw [evmul, evmul, ev]
    by_cases he : eval x.val F = 0
    · simp only [he, zero_mul]
    obtain ⟨z,hx,hy⟩ := cover x y hxy he
    rw [← hx, ← hy, mul_assoc _ (vector p _ _ i), mul_assoc _ (vector p _ _ j), cross z i j]
  · have finite := GeomSeparatedInverse.finite_zeros C G hG u (nz _)
    apply (finite.union hzero).subset
    intro z hz
    by_cases he : eval (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d)
        ![C.x z] (C.y z)) G = 0
    · exact Or.inl he
    right
    change vector p ![C.x z] (C.y z) = 0
    funext i
    have h := congrFun (show vector (fun j => G * p j) ![C.x z] (C.y z) = 0 from hz) i
    rw [evmul, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left he

end Q476.GeomMasked
