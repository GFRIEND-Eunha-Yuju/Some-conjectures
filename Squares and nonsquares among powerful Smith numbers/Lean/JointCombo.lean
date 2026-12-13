import JointCarry
import JointBad

open Filter ComplexConjugate Finset
namespace Smith.J

noncomputable def phase (c : Fin 14 → ℕ) (a : Fin 14 → ZMod 14) (x : ℕ) : ℂ :=
  ZMod.stdAddChar (∑ i, a i * (S (c i * x) : ZMod 14))

def corr (f : ℕ → ℂ) (h r m : ℕ) : ℂ :=
  f m * conj (f (m+h)) * conj (f (m+r)) * f (m+h+r)

def cyc (f : ℕ → ℂ) (q x y z d : ℕ) : ℂ :=
  f x * conj (f ((x+y)%q)) * conj (f ((x+z)%q)) * f ((x+z+y+d)%q)

theorem pass (c : Fin 14 → ℕ) (a : Fin 14 → ZMod 14)
    (A B V K Q R h b J m j : ℕ)
    (hv : 0 < V) (hk : 0 < K) (hq : 0 < Q)
    (hKQ : K ∣ Q) (hr : K*V = R) (hqb : Q ∣ B) (hqr : Q ∣ R)
    (hy : 2*A*h*(Q+B*J) + A*h^2 < V)
    (hj : j < J)
    (pv : ∃ n : ℕ, V = 10^n) (pk : ∃ n : ℕ, K = 10^n)
    (pq : ∃ n : ℕ, Q = 10^n)
    (safe : ∀ i, Safe (c i) K Q (A*(m+B*j)^2/V%Q)
      (2*A*h*(m/Q)*Q/V) (2*A*b*K*m) (2*A*b*K*h)) :
    corr (fun n => phase c a (A*n^2)) h (b*R) (m+B*j) =
    cyc (phase c a) Q (A*(m+B*j)^2/V%Q)
      (2*A*h*(m/Q)*Q/V) (2*A*b*K*m) (2*A*b*K*h) := by
  let x := A*(m+B*j)^2
  let y := 2*A*h*(m+B*j)+A*h^2
  let z := 2*A*b*R*(m+B*j) + A*(b*R)^2
  let d := V*(2*A*b*K*h)
  let X := x/V%Q
  let Y := 2*A*h*(m/Q)*Q/V
  let Z := 2*A*b*K*m
  let D := 2*A*b*K*h
  have hy1 : Y*V ≤ y := by
    apply (Nat.div_mul_le_self _ V).trans
    have hm := Nat.div_mul_le_self m Q
    have := Nat.mul_le_mul_left (2*A*h) hm
    unfold y
    rw [mul_assoc (2*A*h) (m/Q) Q, mul_add (2*A*h) m]
    omega
  have hy2 : y < (Y+2)*V := by
    have hh := Nat.mod_add_div m Q
    have he : y = 2*A*h*(m/Q)*Q + (2*A*h*(m%Q+B*j)+A*h^2) := by
      unfold y
      calc
        _ = 2*A*h*((m%Q+Q*(m/Q))+B*j)+A*h^2 := by rw [hh]
        _ = _ := by ring
    have hsmall := Nat.mul_le_mul_left (2*A*h) (Nat.add_le_add (Nat.le_of_lt (Nat.mod_lt m hq)) (Nat.mul_le_mul_left B hj.le))
    have hdiv : 2*A*h*(m/Q)*Q < (Y+1)*V := (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self _)
    rw [he, show (Y+2)*V = (Y+1)*V+V by ring]
    omega
  have ez : z = V*(Z + (2*A*b*K*j)*B + (A*b^2*K)*R) := by
    unfold z Z
    rw [← hr]
    ring
  have hz : V*K ∣ z := by
    refine ⟨2*A*b*(m+B*j)+A*b^2*R, ?_⟩
    unfold z
    rw [← hr]
    ring
  have hZ : Z%Q = z/V%Q := by
    rw [ez, Nat.mul_div_cancel_left _ hv,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hqr _), add_zero, Nat.mod_mod,
      Nat.add_mod Z, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hqb _), add_zero, Nat.mod_mod]
  have hel (i : Fin 14) :
      S (c i*x) + S (c i*(x+y+z+d)) + S (c i*((X+Y)%Q)) + S (c i*((X+Z)%Q)) =
      S (c i*(x+y)) + S (c i*(x+z)) + S (c i*X) + S (c i*((X+Z+Y+D)%Q)) := by
    have si : Safe (c i) K Q X Y Z D := safe i
    unfold Safe at si
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := si
    have e₁ : (X+Z%Q)%Q = (X+Z)%Q := Nat.add_mod_mod _ _ _
    have e₂ : (c i*(X+Z%Q))%Q = (c i*(X+Z))%Q := by
      rw [Nat.mul_mod, e₁, ← Nat.mul_mod]
    have e₃ : (X+Y+Z%Q+D)%Q = (X+Z+Y+D)%Q := by
      rw [Nat.add_mod, Nat.add_mod_mod (X+Y) Z Q, ← Nat.add_mod, add_right_comm X Y Z]
    have u := joint_carry (c i) V K Q x y z d X Y (Z%Q) D hv hk hq hKQ hz rfl
      (show K ∣ 2*A*b*K*h by exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      rfl hy1 hy2 hZ (by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ⟨s1,s3⟩
        · rw [e₁,e₂]
          exact ⟨s2,s4⟩) (by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact s5
        · exact s6) pv pk pq
    rwa [e₁,e₃] at u
  have hx : A*(m+B*j+h)^2 = x+y := by unfold x y; ring
  have hxr : A*(m+B*j+b*R)^2 = x+z := by unfold x z; ring
  have hxyr : A*(m+B*j+h+b*R)^2 = x+y+z+d := by
    unfold x y z d
    rw [← hr]
    ring
  unfold corr cyc phase
  dsimp only
  rw [hx,hxr,hxyr]
  change ZMod.stdAddChar (∑ i, a i * (S (c i*x) : ZMod 14)) * _ * _ * _ = _
  have hs : (∑ i, a i * (S (c i*x) : ZMod 14)) -
      (∑ i, a i * (S (c i*(x+y)) : ZMod 14)) -
      (∑ i, a i * (S (c i*(x+z)) : ZMod 14)) +
      (∑ i, a i * (S (c i*(x+y+z+d)) : ZMod 14)) =
      (∑ i, a i * (S (c i*X) : ZMod 14)) -
      (∑ i, a i * (S (c i*((X+Y)%Q)) : ZMod 14)) -
      (∑ i, a i * (S (c i*((X+Z)%Q)) : ZMod 14)) +
      (∑ i, a i * (S (c i*((X+Z+Y+D)%Q)) : ZMod 14)) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have h := congrArg (fun n : ℕ => (n : ZMod 14)) (hel i)
    push_cast at h
    linear_combination a i * h
  have hh := congrArg ZMod.stdAddChar hs
  simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj] at hh
  exact hh
end Smith.J

