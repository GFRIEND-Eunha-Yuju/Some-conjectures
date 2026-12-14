import Q472.Arithmetic.Frame
import Q472.Arithmetic.Entries
import Q472.Arithmetic.DiscrLower
import Q472.Arithmetic.DiscrUpper

/-!
# A degree and discriminant estimate from rational coordinates

Scale each frame element by a positive integral denominator. The resulting
independent algebraic integers span a sublattice of finite index. Every
complex conjugate is bounded via the integer relations on these elements.
The executable bound never computes an integral basis or its index.
-/

namespace Q472.Arithmetic.Discriminant

open NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

def scaled (F : Frame K) (i : Fin F.n) : K :=
  (Compute.denominator (F.basis i) : K) * F.basis i

theorem independent (F : Frame K) : LinearIndependent ℚ (scaled F) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h : (∑ j, (c j * (Compute.denominator (F.basis j) : ℚ)) • F.basis j) = 0 := by
    simpa only [scaled, Rat.smul_def, Rat.cast_mul, Rat.cast_natCast, mul_assoc] using hc
  have he := (Fintype.linearIndependent_iff.mp F.independent) _ h i
  exact (mul_eq_zero.mp he).resolve_right
    (Nat.cast_ne_zero.mpr (Compute.denominator_spec (F.basis i)).1.ne')

def size (F : Frame K) : ℕ :=
  Catalog.limit (Entries.table [] (List.ofFn (scaled F))) + 1

theorem size_spec (F : Frame K) (i : Fin F.n) (σ : K →+* ℂ) :
    ‖σ (scaled F i)‖ ≤ (size F : ℝ) := by
  have hi : scaled F i ∈ List.ofFn (scaled F) := List.mem_ofFn.mpr ⟨i, rfl⟩
  exact Certificates.norm_le (Entries.value_cert (autos := []) σ hi)

def bound (F : Frame K) : ℕ := (F.n.factorial * size F ^ F.n) ^ 2

theorem discr_le (F : Frame K) : (NumberField.discr K).natAbs ≤ bound F := by
  let y : Fin F.n → 𝓞 K := fun i =>
    ⟨scaled F i, (Compute.denominator_spec (F.basis i)).2⟩
  have hlow := DiscrLower.discr_le y F.degree (independent F)
  have hh := DiscrUpper.bound (scaled F) F.degree (size F) (size_spec F)
  exact Nat.cast_le.mp (hlow.trans hh)

end Q472.Arithmetic.Discriminant
