import Book
import Lower
import Upper
namespace EES

theorem sharp (p q : ℕ) (hq : 0 < q) (hp : 2*q < p) (hc : p.Coprime q) :
    IsLeast {n : ℕ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = n ∧ Fails G ((p:ℝ)/q-1)} (p+2) := by
  refine ⟨upper p q hq hp, ?_⟩
  rintro n ⟨V, inst, G, rfl, hf⟩
  have hd : 1 < (p:ℝ)/q-1 := by
    have h : (2:ℝ) < p / (q:ℝ) :=
      (lt_div_iff₀ (by positivity : 0 < (q:ℝ))).mpr (by exact_mod_cast hp)
    linarith
  obtain ⟨a,b,hb,ha,_,he,hcard⟩ := lower G _ hd hf
  rw [sub_add_cancel] at he
  have he' : p*b = a*q := by
    exact_mod_cast (div_eq_div_iff (by positivity : (q:ℝ) ≠ 0) (by positivity : (b:ℝ) ≠ 0)).mp he
  have hp' : p ∣ a := hc.dvd_of_dvd_mul_right (show p ∣ a*q by rw [← he']; exact dvd_mul_right _ _)
  have := Nat.le_of_dvd (by omega : 0 < a) hp'
  omega

end EES
#print axioms EES.book_fails
#print axioms EES.sharp
#print axioms EES.lower
#print axioms EES.upper
