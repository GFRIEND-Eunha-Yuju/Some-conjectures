import Q472.Arithmetic.ExactField

/-!
# Finding an integer annihilator by certified enumeration

The search uses Horner evaluation in the represented field, integer lists
and equality in the field. The polynomial object serves only to justify
the output. The proof of algebraicity is erased by evaluation.
-/

namespace Q472.Arithmetic.Enumerate

open Polynomial

variable {K : Type*} [Field K]

def horner (x : K) : List ℤ → K
  | [] => 0
  | a :: l => x * horner x l + (a : K)

noncomputable def polynomial : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => X * polynomial l + C a

theorem eval_eq (x : K) (l : List ℤ) :
    (polynomial l).eval₂ (Int.castRingHom K) x = horner x l := by
  induction l with
  | nil => simp [polynomial, horner]
  | cons a l ih =>
    rw [polynomial, eval₂_add, eval₂_mul, eval₂_X, ih, eval₂_C, horner] <;> rfl

theorem list_of_polynomial (n : ℕ) (p : Polynomial ℤ) (hp : p.natDegree ≤ n) :
    ∃ l, polynomial l = p := by
  induction n generalizing p with
  | zero =>
    refine ⟨[p.coeff 0], ?_⟩
    simpa [polynomial] using (Polynomial.eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero hp)).symm
  | succ n ih =>
    have hd : p.divX.natDegree ≤ n := by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
      omega
    obtain ⟨l, hl⟩ := ih p.divX hd
    exact ⟨p.coeff 0 :: l, by rw [polynomial, hl, X_mul_divX_add]⟩

theorem coeff_mem (l : List ℤ) (k : ℕ) (hk : (polynomial l).coeff k ≠ 0) :
    (polynomial l).coeff k ∈ l := by
  induction l generalizing k with
  | nil => simp [polynomial] at hk
  | cons a l ih =>
    cases k with
    | zero => simp [polynomial]
    | succ k =>
      have h : (polynomial (a :: l)).coeff (k+1) = (polynomial l).coeff k := by
        rw [polynomial, coeff_add, coeff_X_mul, coeff_C]
        simp
      rw [h] at hk ⊢
      exact List.mem_cons_of_mem _ (ih k hk)

theorem poly_ne_zero (l : List ℤ) :
    polynomial l ≠ 0 ↔ ∃ a ∈ l, a ≠ 0 := by
  constructor
  · intro h
    have hlead : (polynomial l).coeff (polynomial l).natDegree ≠ 0 :=
      leadingCoeff_ne_zero.mpr h
    exact ⟨_, coeff_mem l _ hlead, hlead⟩
  · induction l with
    | nil => simp
    | cons a l ih =>
      rintro ⟨b, hb, hb0⟩ h
      have hzero : a = 0 := by
        have t := congrArg (fun f : Polynomial ℤ => f.coeff 0) h
        simpa [polynomial] using t
      rcases List.mem_cons.mp hb with hba | hm
      · exact hb0 (hba.trans hzero)
      · apply ih ⟨b, hm, hb0⟩
        simpa [polynomial, hzero] using h

def candidate (n : ℕ) : List ℤ := (Encodable.decode n).getD []

variable [DecidableEq K]

def hit (x : K) (n : ℕ) : Bool :=
  (candidate n).any (fun a => decide (a ≠ 0)) && decide (horner x (candidate n) = 0)

theorem hit_iff (x : K) (n : ℕ) : hit x n = true ↔
    polynomial (candidate n) ≠ 0 ∧
    (polynomial (candidate n)).eval₂ (Int.castRingHom K) x = 0 := by
  simp [hit, poly_ne_zero, eval_eq, List.any_eq_true]

theorem exists_hit (x : K) (hx : IsAlgebraic ℤ x) : ∃ n, hit x n = true := by
  obtain ⟨f, hf, he⟩ := hx
  obtain ⟨l, hl⟩ := list_of_polynomial f.natDegree f le_rfl
  refine ⟨Encodable.encode l, (hit_iff x _).mpr ?_⟩
  have hc : candidate (Encodable.encode l) = l := by simp [candidate]
  rw [hc, hl]
  exact ⟨hf, he⟩

def find (x : K) (hx : IsAlgebraic ℤ x) : List ℤ :=
  candidate (Nat.find (exists_hit x hx))

theorem certified (x : K) (hx : IsAlgebraic ℤ x) :
    ExactField.Certified (find x hx) x := by
  obtain ⟨hn, he⟩ := (hit_iff x _).mp (Nat.find_spec (exists_hit x hx))
  exact ⟨polynomial (find x hx), hn, he,
    fun k hk => coeff_mem _ _ (Polynomial.mem_support_iff.mp hk)⟩

end Q472.Arithmetic.Enumerate
