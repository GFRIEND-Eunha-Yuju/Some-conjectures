import Q476.GenericQuadratic

namespace Q476.GenericLeading
open GeomRankLimit GeomFaces GenericQuadratic Filter

theorem natural (U : ℕ → ℕ) (a : ℝ) (h : HasLeading U a) :
    ∃ S : ℕ, HasLeading U ((S : ℝ) / 2) := by
  have nonneg : 0 ≤ a :=
    HasLeading.mono (U := fun _ => 0) (u := 0)
      ⟨0,0,0,fun n _ => by simp⟩ h ⟨0,fun n _ => Nat.zero_le _⟩
  obtain ⟨u,v,N,hu⟩ := h
  have eq : (U (N+2) : ℝ) + U N = 2 * U (N+1) + 2*a := by
    rw [hu (N+2) (by omega), hu N le_rfl, hu (N+1) (by omega)]
    push_cast
    ring
  have le : 2 * U (N+1) ≤ U (N+2) + U N := by
    have cmp : 2 * (U (N+1) : ℝ) ≤ (U (N+2) : ℝ) + U N := by linarith
    exact_mod_cast cmp
  refine ⟨U (N+2) + U N - 2 * U (N+1), u,v,N,fun n hn => ?_⟩
  rw [Nat.cast_sub le, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, eq, hu n hn]
  ring

theorem base (U : ℕ → ℕ) (h : PolynomialLaw (fun i j => U (i+j))) :
    ∃ S : ℕ, HasLeading U ((S : ℝ) / 2) := by
  obtain ⟨a,b,c,u,v,w,N,h⟩ := h
  apply natural U a
  refine ⟨u + c*N - 2*a*N, a*(N:ℝ)^2 + b*(N:ℝ)^2 - c*N*N - u*N + v*N + w, N+N,?_⟩
  intro n hn
  have h' := h (n-N) N (by omega) le_rfl
  dsimp only at h'
  rw [Nat.sub_add_cancel (by omega : N ≤ n), Nat.cast_sub (by omega : N ≤ n)] at h'
  rw [h']
  ring

theorem diagonal (U : ℕ → ℕ) (H : ℕ → ℕ → ℕ) (S b D : ℕ)
    (base : HasLeading U ((S : ℝ)/2))
    (axes : FaceBounds U (fun t n => H n t) 1 ∧ FaceBounds U H b)
    (poly : PolynomialLaw H)
    (mixed : ∀ᶠ n : ℕ in atTop, H (n+1) (n+1) + H n n = H (n+1) n + H n (n+1) + D) :
    HasLeading (fun n => H n n) ((1 + (b : ℝ)) * S / 2 + D) := by
  obtain ⟨p,q,c,u,v,w,N,h⟩ := poly
  have hp : p = ((1 : ℕ) : ℝ) * ((S : ℝ)/2) := by
    refine axes.1.leading base N (fun t ht => ⟨c*t+u,q*(t:ℝ)^2 + v*t + w,N,?_⟩)
    intro i hi
    rw [h i t hi ht]
    ring
  have hq : q = (b : ℝ) * ((S : ℝ)/2) := by
    refine axes.2.leading base N (fun t ht => ⟨c*t+v,p*(t:ℝ)^2 + u*t + w,N,?_⟩)
    intro i hi
    rw [h t i ht hi]
    ring
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and mixed).exists
  have hd : (H (n+1) (n+1) : ℝ) + H n n = (H (n+1) n : ℝ) + H n (n+1) + D := by
    exact_mod_cast he
  have hn' : N ≤ n+1 := by omega
  rw [h _ _ hn' hn', h _ _ hn hn, h _ _ hn' hn, h _ _ hn hn'] at hd
  push_cast at hd
  have hc : c = D := by linarith only [hd]
  refine ⟨u+v,w,N,fun i hi => ?_⟩
  rw [h i i hi hi, hp,hq,hc, Nat.cast_one]
  ring

end Q476.GenericLeading

