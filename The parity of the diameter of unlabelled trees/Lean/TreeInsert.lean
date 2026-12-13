import TreeTheta
import TreeDiag

open PowerSeries Finset
namespace Walsh

private def PosS (A : PowerSeries ℝ) := ∀ n, 0 ≤ coeff n A

private theorem PosS.add {A B : PowerSeries ℝ} (ha : PosS A) (hb : PosS B) : PosS (A+B) := by
  intro n
  rw [map_add]
  exact add_nonneg (ha n) (hb n)

private theorem PosS.mul {A B : PowerSeries ℝ} (ha : PosS A) (hb : PosS B) : PosS (A*B) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i.1) (hb i.2)

private theorem zero_prod (A B : PowerSeries ℝ) (ha : coeff 0 A = 0) :
    coeff 0 (A*B) = 0 := by
  simp [coeff_mul, ha]

private theorem one_prod (A B : PowerSeries ℝ) (ha : coeff 0 A = 0) (hb : coeff 0 B = 0) :
    coeff 1 (A*B) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  simp at hij
  change coeff i A * coeff j B = 0
  rcases show i = 0 ∨ j = 0 by omega with h|h
  · rw [h, ha, zero_mul]
  · rw [h, hb, mul_zero]

theorem treeInsertion (A F D P G Q : PowerSeries ℝ)
    (ha : ∀ n, 0 ≤ coeff n A) (hf : ∀ n, 0 ≤ coeff n F)
    (hd : ∀ n, coeff n D = 0 ∨ 1 ≤ coeff n D)
    (hg : ∀ n, 0 ≤ coeff n G)
    (hq : ∀ n : ℕ, coeff n Q = ∑ d ∈ n.divisors, (d : ℝ) * coeff d D)
    (hp : ∀ n : ℕ, coeff n P = (coeff n (D * D) + if Even n then coeff (n/2) D else 0)/2)
    (hA : ∀ n : ℕ, (n : ℝ) * coeff n A = coeff n A + coeff n (A*G))
    (hF : ∀ n : ℕ, (n : ℝ) * coeff n F = coeff n F + coeff n (F*(G+Q)))
    (a0 : coeff 0 A = 0) (a1 : coeff 1 A = 1)
    (f0 : coeff 0 F = 0) (f1 : coeff 1 F = 1)
    (d0 : coeff 0 D = 0) (g0 : coeff 0 G = 0) (n : ℕ) :
    coeff n (A*D) ≤ coeff n (F-A) ∧ coeff n (F-A) ≤ coeff n (F*D) ∧
    coeff n (A*P) ≤ coeff n (F-A-A*D) ∧ coeff n (F-A-A*D) ≤ coeff n (F*P) := by
  have posD : PosS D := by
    intro k
    rcases hd k with h|h <;> linarith
  have posP : PosS P := by
    intro k
    rw [hp]
    have hh := (posD.mul posD) k
    have := posD (k/2)
    split <;> linarith
  have p0 : coeff 0 P = 0 := by simp [hp, zero_prod D D d0, d0]
  have p2 : ∀ k, coeff k D ≤ coeff (2*k) P := by
    intro k
    have he : Even (2*k) := even_two_mul k
    rw [hp, if_pos he, Nat.mul_div_cancel_left _ (by decide : 0 < 2), coeff_mul]
    have hh := Finset.single_le_sum
      (f := fun i : ℕ × ℕ => coeff i.1 D * coeff i.2 D)
      (s := antidiagonal (2*k)) (fun i _ => mul_nonneg (posD i.1) (posD i.2))
      (a := (k,k)) (by simp [two_mul])
    change coeff k D * coeff k D ≤ _ at hh
    rcases hd k with h|h <;> nlinarith
  have ea : theta A = A + A*G := by
    ext k
    rw [coeff_theta, map_add, hA]
  have ef : theta F = F + F*(G+Q) := by
    ext k
    rw [coeff_theta, map_add, hF]
  let T := theta P - D * theta D
  have et (k : ℕ) : coeff k T = if Even k then ((k/2 : ℕ) : ℝ) * coeff (k/2) D else 0 := by
    have hh := congrArg (coeff k) (theta_mul D D)
    rw [coeff_theta, map_add, mul_comm (theta D) D] at hh
    unfold T
    rw [map_sub, coeff_theta, hp]
    split
    · next he =>
      have hh2 : (k : ℝ) = 2 * ((k/2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (even_iff_two_dvd.mp he)).symm
      rw [hh2] at hh ⊢
      linarith
    · linarith
  have posA : PosS A := ha
  have posF : PosS F := hf
  have posT : PosS T := by
    intro k
    rw [et]
    split
    · exact mul_nonneg (by positivity) (posD _)
    · exact le_rfl
  have posQ : PosS Q := by
    intro k
    rw [hq]
    exact Finset.sum_nonneg fun d _ => mul_nonneg (by positivity) (posD d)
  have dt : PosS (theta D) := by
    intro k
    rw [coeff_theta]
    exact mul_nonneg (by positivity) (posD k)
  have loQ : PosS (Q - theta D - T) := by
    intro k
    rw [map_sub, map_sub, coeff_theta, et]
    linarith [diag_lower D Q hd hq k]
  have hiQ : PosS (theta D + D*Q - Q) := by
    intro k
    rw [map_sub, map_add, coeff_theta]
    exact sub_nonneg.mpr (diag_one D Q hd hq k)
  have hiQ₂ : PosS (theta D + T + P*Q - Q) := by
    intro k
    rw [map_sub, map_add, map_add, coeff_theta, et]
    exact sub_nonneg.mpr (diag_two D Q P hd hq posP p2 k)
  have step (X : PowerSeries ℝ) (x0 : coeff 0 X = 0) (x1 : coeff 1 X = 0)
      (hh : PosS (theta X - X - X*G)) : PosS X :=
    theta_nonneg X G hg g0 x0.ge x1.ge hh
  have base : PosS (F-A) := by
    apply step
    · simp only [map_sub,sub_zero,f0,a0]
    · simp [f1,a1]
    · rw [theta_sub, ef, ea]
      convert posF.mul posQ using 1
      ring
  have lo : PosS (F-A-A*D) := by
    apply step
    · simp only [map_sub,sub_zero,f0,a0,zero_prod A D a0]
    · simp [f1,a1,one_prod A D a0 d0]
    · rw [theta_sub,theta_sub,theta_mul,ea,ef]
      convert (base.mul dt).add (posF.mul (loQ.add posT)) using 1
      ring
  have hi : PosS (F*D-(F-A)) := by
    apply step
    · simp only [map_sub,sub_zero,f0,a0,zero_prod F D f0]
    · simp [f1,a1,one_prod F D f0 d0]
    · rw [theta_sub,theta_sub,theta_mul,ea,ef]
      convert posF.mul hiQ using 1
      ring
  have lo₂ : PosS (F-A-A*D-A*P) := by
    apply step
    · simp only [map_sub,sub_zero,f0,a0,zero_prod A D a0,zero_prod A P a0]
    · simp [f1,a1,one_prod A D a0 d0,one_prod A P a0 p0]
    · simp only [theta_sub,theta_mul,ea,ef]
      convert ((lo.mul dt).add (base.mul posT)).add (posF.mul loQ) using 1
      unfold T
      ring
  have hi₂ : PosS (F*P-(F-A-A*D)) := by
    apply step
    · simp only [map_sub,sub_zero,f0,a0,zero_prod A D a0,zero_prod F P f0]
    · simp [f1,a1,one_prod A D a0 d0,one_prod F P f0 p0]
    · simp only [theta_sub,theta_mul,ea,ef]
      convert (hi.mul dt).add (posF.mul hiQ₂) using 1
      unfold T
      ring
  have comp {X Y : PowerSeries ℝ} (hh : PosS (X-Y)) : coeff n Y ≤ coeff n X := by
    have := hh n
    rwa [map_sub, sub_nonneg] at this
  exact ⟨comp lo, comp hi, comp lo₂, comp hi₂⟩

end Walsh
