import PositiveNoCancel
import PositiveWindCircle
open Q478.Cover OAI.NumberTheory.Transcendence.Betti
namespace Positive
set_option maxHeartbeats 1600000

theorem local_word_ne_one {G H : Type} [Group G] [Group H] {n : ℕ}
    (j : H →* G) (hj : Function.Injective j)
    (T : Fin n → H) (a : Fin n → ℕ)
    (χ : H →* Multiplicative ℤ)
    (hs : ∀ i, 0 ≤ (χ (T i)).toAdd)
    (hp : ∃ i, 0 < a i ∧ 0 < (χ (T i)).toAdd) :
    monodromyWord (fun i => j (T i)) a ≠ 1 := by
  have e : j (monodromyWord T a) = monodromyWord (fun i => j (T i)) a := by
    simp [monodromyWord, map_list_prod, List.map_ofFn, Function.comp_def]
  rw [← e, ← map_one j]
  exact hj.ne (no_cancel_of_character a χ hs hp)

theorem depth_of_local_loops {G H ι : Type} [Group G] [Group H] {k : ι → ℕ}
    {T : (c : ι) → Fin (k c) → G} {m : ℕ} {Q : FiniteImage G}
    (sep : SeparatesShortWords T m Q) (c : ι) (j : H →* G) (hj : Function.Injective j)
    (L : Fin (k c) → H) (ht : ∀ i, T c i = j (L i))
    (a : Fin (k c) → ℕ) (χ : H →* Multiplicative ℤ)
    (hs : ∀ i, 0 ≤ (χ (L i)).toAdd)
    (hp : ∃ i, 0 < a i ∧ 0 < (χ (L i)).toAdd)
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] {b : X}
    (γ : Path b b) (u : Fin (k c) → C(X,ℂˣ)) (z : Fin (k c) → ℂˣ)
    (q : ∀ i, Path (z i) (z i)) (r : ℂˣ)
    (he : ∀ i t, (q i t : ℂ) = (u i (γ t) : ℂ) * ((r : ℂ) * (genLoop t : ℂ)) ^ a i)
    (g : G) (x : Q.carrier)
    (hx : Q.map (g * monodromyWord (T c) (fun i => (wind (q i)).toNat) * g⁻¹) * x = x) :
    m ≤ ∑ i, a i := by
  have e : (fun i => (wind (q i)).toNat) = a := by
    funext i
    rw [wind_local_circle γ (u i) (q i) r (a i) (he i),Int.toNat_natCast]
  rw [e] at hx
  apply depth_of_fixed sep c a _ g x hx
  rw [funext ht]
  exact local_word_ne_one j hj L a χ hs hp

#print axioms depth_of_local_loops
end Positive
