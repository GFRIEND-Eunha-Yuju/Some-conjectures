import Mathlib

/-!
# Equality after removing torsion in Q472, §5

The inputs are a free-coordinate homomorphism whose kernel is killed by a
specified positive integer, and (for finiteness) a generating list given as
a surjection from an integer lattice. Constructing these from rational points
is a separate arithmetic step. The representative bound uses the length of
the generating list, so it requires no basis or independent generators.
-/

namespace Q472.Geometry.Torsion

variable {G F : Type*} [AddCommGroup G] [AddCommGroup F]

/-- The free projection separates points lying in the same coset of `eG`. -/
theorem eq_iff_free_nsmul (π : G →+ F) (e : ℕ)
    (hker : ∀ z : G, π z = 0 → e • z = 0)
    (hinj : Function.Injective (fun t : F => e • t)) (x y : G) :
    x = y ↔ π x = π y ∧ ∃ z : G, x - y = e • z := by
  constructor
  · rintro rfl
    exact ⟨rfl, 0, by simp⟩
  · rintro ⟨hxy, z, hz⟩
    have hzπ : π z = 0 := by
      apply hinj
      change e • π z = e • (0 : F)
      rw [← map_nsmul, ← hz, map_sub, hxy, sub_self, smul_zero]
    exact sub_eq_zero.mp (hz.trans (hker z hzπ))

theorem lattice_nsmul_injective (r : ℕ) {e : ℕ} (he : 0 < e) :
    Function.Injective (fun t : Fin r → ℤ => e • t) := by
  intro x y h
  funext i
  have hi : e • x i = e • y i := congrFun h i
  rw [nsmul_eq_mul, nsmul_eq_mul] at hi
  have he' : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  exact mul_left_cancel₀ he' hi

/-- Reduction modulo the image of multiplication by `e`. -/
def modMap (G : Type*) [AddCommGroup G] (e : ℕ) :
    G →+ G ⧸ (nsmulAddMonoidHom (α := G) e).range :=
  QuotientAddGroup.mk' _

theorem modMap_eq_iff (e : ℕ) (x y : G) :
    modMap G e x = modMap G e y ↔ ∃ z : G, x - y = e • z := by
  rw [← sub_eq_zero, ← map_sub]
  unfold modMap
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  change (∃ z : G, e • z = x - y) ↔ _
  exact exists_congr fun _ => eq_comm

theorem eq_iff_free_mod {r : ℕ} (π : G →+ (Fin r → ℤ)) (e : ℕ)
    (he : 0 < e) (hker : ∀ z : G, π z = 0 → e • z = 0) (x y : G) :
    x = y ↔ π x = π y ∧ modMap G e x = modMap G e y := by
  rw [modMap_eq_iff]
  exact eq_iff_free_nsmul π e hker (lattice_nsmul_injective r he) x y

/-- Each affine step respects the finite-state comparison. -/
theorem modMap_affine (φ : G →+ G) (b : G) (e : ℕ) {x y : G}
    (h : modMap G e x = modMap G e y) :
    modMap G e (φ x + b) = modMap G e (φ y + b) := by
  obtain ⟨z, hz⟩ := (modMap_eq_iff e x y).mp h
  apply (modMap_eq_iff e _ _).mpr
  exact ⟨φ z, by rw [add_sub_add_right_eq_sub, ← map_sub, hz, map_nsmul]⟩

/-- Reducing each coefficient modulo `e` gives an enumeration with `e^d`
entries. Repetitions are allowed. -/
theorem representatives_surjective {d : ℕ} (γ : (Fin d → ℤ) →+ G)
    (hγ : Function.Surjective γ) (e : ℕ) (he : 0 < e) :
    Function.Surjective (fun v : Fin d → Fin e =>
      modMap G e (γ (fun i => ((v i).val : ℤ)))) := by
  intro q
  obtain ⟨x, rfl⟩ := (QuotientAddGroup.mk'_surjective
    (nsmulAddMonoidHom (α := G) e).range) q
  obtain ⟨u, rfl⟩ := hγ x
  have he' : 0 < (e : ℤ) := by exact_mod_cast he
  let v : Fin d → Fin e := fun i =>
    ⟨(u i % (e : ℤ)).toNat, by
      have hlt := Int.emod_lt_of_pos (u i) he'
      omega⟩
  refine ⟨v, ?_⟩
  change modMap G e (γ (fun i => ((v i).val : ℤ))) = modMap G e (γ u)
  symm
  apply (modMap_eq_iff e _ _).mpr
  refine ⟨γ (fun i => u i / (e : ℤ)), ?_⟩
  rw [← map_sub, ← map_nsmul]
  apply congrArg γ
  funext i
  change u i - ((u i % (e : ℤ)).toNat : ℤ) = e • (u i / (e : ℤ))
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ he'.ne'), nsmul_eq_mul]
  exact sub_eq_iff_eq_add'.mpr (Int.emod_add_mul_ediv (u i) (e : ℤ)).symm

theorem finite_mod_quotient {d : ℕ} (γ : (Fin d → ℤ) →+ G)
    (hγ : Function.Surjective γ) (e : ℕ) (he : 0 < e) :
    Finite (G ⧸ (nsmulAddMonoidHom (α := G) e).range) :=
  Finite.of_surjective _ (representatives_surjective γ hγ e he)

end Q472.Geometry.Torsion
