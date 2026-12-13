import Mathlib
namespace Israel
variable {G : Type} [AddCommGroup G]
def reach407 (n : ℕ) (F : ℕ → G) (r s : Fin n) (g : G) : Prop :=
  ∀ b : ℕ, ∃ c : ℕ, F (n*c+s.val) - F c = F (n*b+r.val) - F b + g

def src407 (n : ℕ) (e : Fin (10*n)) : Fin n := ⟨e.val / 10, by omega⟩
def dst407 (n : ℕ) (hn : 1 < n) (e : Fin (10*n)) : Fin n :=
  ⟨e.val % n, Nat.mod_lt _ (by omega)⟩

theorem conn407 (n : ℕ) (hn : 1 < n)
    (U : Set (Fin n)) (hU : (⟨0, by omega⟩ : Fin n) ∈ U)
    (h : ∀ e, src407 n e ∈ U → dst407 n hn e ∈ U) (v : Fin n) : v ∈ U := by
  suffices ∀ i : ℕ, ∀ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ U from this v.val v.isLt
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hz : i = 0
    · subst i; exact hU
    let e : Fin (10*n) := ⟨i, by omega⟩
    have he : dst407 n hn e = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [← he]
    exact h e (ih (i/10) (by omega) (by omega))

theorem forward407 (n : ℕ) (hn : 1 < n) (F : ℕ → G)
    (hd : ∀ x a : ℕ, a < 10 → F (10*x+a)=F x+F a)
    (e : Fin (10*n)) :
    reach407 n F (src407 n e) (dst407 n hn e) (F (e.val%10)-F (e.val/n)) := by
  intro b
  refine ⟨10*b+e.val/n, ?_⟩
  change F (n*(10*b+e.val/n)+e.val%n) - _ = F (n*b+e.val/10) - _ + _
  have hh : n*(10*b+e.val/n)+e.val%n = 10*(n*b+e.val/10)+e.val%10 := by
    rw [mul_add, add_assoc, Nat.div_add_mod, mul_add, add_assoc, Nat.div_add_mod]
    <;> ring
  have he := e.isLt
  rw [hh,hd _ _ (by omega),hd b _ ((Nat.div_lt_iff_lt_mul (by omega : 0<n)).mpr he)]
  abel

theorem reverse407 (n : ℕ) (hn : 1 < n) (F : ℕ → G)
    (hd : ∀ x a : ℕ, a < 10 → F (10*x+a)=F x+F a)
    (inv : ∀ e : Fin (10*n), reach407 n F (dst407 n hn e) (src407 n e)
       (-(F (e.val%10)-F (e.val/n)))) (x : ℕ) (b r : ℕ) (hr : r<n) (hx : x=n*b+r) :
    reach407 n F ⟨r,hr⟩ ⟨0,by omega⟩ (-(F x-F b)) := by
  induction x using Nat.strong_induction_on generalizing b r with
  | ind x ih =>
    by_cases hz : x=0
    · subst x
      have hb := Nat.mul_le_mul_right b (show 1≤n by omega)
      have hb0 : b=0 := by omega
      have hr0 : r=0 := by omega
      subst b; subst r
      intro c; exact ⟨c,by simp⟩
    let q := b/10
    let a := b%10
    let u := x/10
    let d := x%10
    have eqb : b=10*q+a := by unfold q a; omega
    have eqx : x=10*u+d := by unfold u d; omega
    have eq : 10*u+d=10*(n*q)+(n*a+r) := by
      rw [← eqx,hx,eqb]; ring
    have ha : a<10 := by unfold a; omega
    have hd' : d<10 := by unfold d; omega
    have small := Nat.mul_le_mul_left n (show a≤9 by omega)
    have sm : n*a+r<10*n := by omega
    let e : Fin (10*n) := ⟨n*a+r,sm⟩
    have hrem : e.val%n=r := by
      change (n*a+r)%n=r
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hquo : e.val/n=a := by
      change (n*a+r)/n=a
      rw [Nat.mul_add_div (by omega : 0<n), Nat.div_eq_of_lt hr, add_zero]
    have he : e.val%10=d := by dsimp [e]; omega
    have hu : u = n*q+(src407 n e).val := by dsimp [src407,e]; omega
    have hinv := inv e
    have heq : dst407 n hn e = ⟨r,hr⟩ := Fin.ext hrem
    rw [heq,he,hquo] at hinv
    have recu := ih u (by omega) q _ (src407 n e).isLt hu
    intro c
    obtain ⟨z,hz'⟩ := hinv c
    obtain ⟨w,hw⟩ := recu z
    refine ⟨w,?_⟩
    have fx : F x = F u + F d := (congrArg F eqx).trans (hd u d hd')
    have fb : F b = F q + F a := (congrArg F eqb).trans (hd q a ha)
    rw [hw,hz',fx,fb]
    abel
end Israel

