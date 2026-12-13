import Trim
import Blow
import Cert
import Limit
namespace Cz
open Filter Topology

theorem scale (m n t : ℕ) (hm : 0 < m) (_hn : 0 < n) (ht : 0 < t)
    (hnm : n ≤ t*m) : M n ≤ t*M m := by
  obtain ⟨A,hA,h⟩ := attains m
  obtain ⟨B,hB,hb⟩ := blow A m (m-M m) t hm ht hA (Nat.sub_le ..)
    (fun k hk hkm => by specialize h k hk hkm; omega)
  apply upper
  apply trim (m := t*m) _ hnm
  refine ⟨B,hB,?_⟩
  intro k hk hkm
  specialize hb k hk hkm
  rw [Nat.mul_sub] at hb
  omega

theorem upper14 : M 14 ≤ 9 := by
  obtain ⟨A,hA,h⟩ := cert14
  exact upper ⟨A,hA,fun k hk hkm => by specialize h k hk hkm; omega⟩

theorem upper22 : M 22 ≤ 14 := by
  obtain ⟨A,hA,h⟩ := cert22
  exact upper ⟨A,hA,fun k hk hkm => by specialize h k hk hkm; omega⟩

theorem counterexamples : M 42 ≤ 27 ∧ M 66 ≤ 42 ∧ 3*M 66 < 2*66 := by
  have := scale 14 42 3 (by decide) (by decide) (by decide) (by decide)
  have := scale 22 66 3 (by decide) (by decide) (by decide) (by decide)
  have := upper14
  have := upper22
  omega

theorem asymptotic :
    ∃ L : ℝ, Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 L) ∧
      IsGLB {x : ℝ | ∃ m : ℕ, 0 < m ∧ x = (M m : ℝ) / m} L ∧
      L ≤ 7/11 ∧ L < 2/3 := by
  obtain ⟨L,hL,g⟩ := limit M scale
  have hl : L ≤ (M 22 : ℝ) / (22 : ℕ) := g.1 ⟨22, by decide, rfl⟩
  have hu : (M 22 : ℝ) ≤ 14 := by exact_mod_cast upper22
  norm_num at hl
  exact ⟨L,hL,g,by linarith,by linarith⟩

theorem bound (n : ℕ) (hn : 0 < n) : M n ≤ 14 * ((n+21)/22) := by
  have h := scale 22 n ((n+21)/22) (by decide) hn (by omega) (by omega)
  rw [mul_comm 14]
  exact h.trans (Nat.mul_le_mul_left _ upper22)

#print axioms bound
#print axioms counterexamples
#print axioms asymptotic
end Cz
