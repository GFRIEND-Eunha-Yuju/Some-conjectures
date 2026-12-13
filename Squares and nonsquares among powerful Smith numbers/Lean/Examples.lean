import Families
import Shift

namespace Smith

theorem square_digits : S 68644 = 28 ∧ F 68644 = 14 := by
  constructor
  · norm_num [show S 68644 = _ from S_rec 68644, S_rec 6864, S_rec 686, S_rec 68, S_rec 6]
  · rw [show 68644 = (2*131)^2 by decide, F_pow (by decide : 0 < 2*131),
        F_mul (by decide : 0 < 2) (by decide : 0 < 131),
        F_prime (by decide : Nat.Prime 2), F_prime (by decide : Nat.Prime 131)]
    norm_num [S_rec 2, S_rec 131, S_rec 13, S_rec 1]

theorem nonsquare_digits : S 275427 = 27 ∧ F 275427 = 13 := by
  constructor
  · norm_num [S_rec 275427, S_rec 27542, S_rec 2754, S_rec 275, S_rec 27, S_rec 2]
  · rw [show 275427 = 3^3*101^2 by decide, F_mul (by decide : 0 < 3^3) (by decide : 0 < 101^2),
        F_pow (by decide : 0 < 3), F_pow (by decide : 0 < 101),
        F_prime (by decide : Nat.Prime 3), F_101]
    norm_num [S_rec 3]

theorem examples :
    (SmithNumber 6864400 ∧ Powerful 6864400 ∧ IsSquare 6864400) ∧
    (SmithNumber 27542700 ∧ Powerful 27542700 ∧ ¬ IsSquare 27542700) := by
  have step (n : ℕ) (hn : 0<n) (h : S n = F n + 14) : F (n * 10^2) = S (n * 10^2) := by
    rw [F_mul hn (by decide), F_pow (by decide : 0 < 10), F_ten, S_ten, h]
  constructor
  · rw [show 6864400 = 2620^2 by decide]
    refine ⟨⟨by decide, (both_composite 2620 (by decide)).1, ?_⟩, square_powerful 2620,
           2620, sq 2620⟩
    exact step 68644 (by decide) (by rw [square_digits.1, square_digits.2])
  · rw [show 27542700 = 27*1010^2 by decide]
    refine ⟨⟨by decide, (both_composite 1010 (by decide)).2, ?_⟩, other_powerful 1010 (by decide)⟩
    exact step 275427 (by decide) (by rw [nonsquare_digits.1, nonsquare_digits.2])

theorem form_infinite {D : ℕ} (hd : D = 1 ∨ D = 27)
    (h : ∀ M : ℕ, ∃ x : ℕ, M < x ∧ F (D*x^2) = S (D*x^2)) :
    Set.Infinite {n : ℕ | SmithNumber n ∧ ∃ x : ℕ, 0 < x ∧ n = D*x^2} := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨x, hx, heq⟩ := h (M+1)
  have hx1 : 1 < x := by omega
  have hsq : x < x^2 := by nlinarith
  have hc : ¬ (D*x^2).Prime := by
    rcases hd with rfl|rfl
    · simpa using (both_composite x hx1).1
    · exact (both_composite x hx1).2
  have hxD : x^2 ≤ D*x^2 := Nat.le_mul_of_pos_left _ (by omega)
  exact (not_le.mpr (show M < D*x^2 by omega))
    (hM (a:=D*x^2) ⟨⟨by omega,hc,heq⟩,x,by omega,rfl⟩)

end Smith
#print axioms Smith.examples
