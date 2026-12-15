import PositiveWind

open OAI.NumberTheory.Transcendence.Betti
namespace Positive
set_option maxHeartbeats 700000

variable {T : Type} [TopologicalSpace T] [SimplyConnectedSpace T]
    {b : T} (γ : Path b b) (u : C(T,ℂˣ)) {z : ℂˣ}
    (q : Path z z) (r : ℂˣ) (a : ℕ)

theorem wind_local_circle
    (he : ∀ t, (q t : ℂ) = (u (γ t) : ℂ) * ((r : ℂ) * (genLoop t : ℂ)) ^ a) :
    wind q = (a : ℤ) := by
  have hp : wind ((Path.refl r).mul genLoop) = 1 := by
    rw [wind_mul,wind_refl,wind_genLoop,zero_add]
  rw [wind_unit_pow γ u q ((Path.refl r).mul genLoop) a he,hp,mul_one]

theorem loopValue_local_circle
    (he : ∀ t, (q t : ℂ) = (u (γ t) : ℂ) * ((r : ℂ) * (genLoop t : ℂ)) ^ a)
    {A : Type} [AddCommGroup A] (c : cohom A ℂˣ 1) :
    loopValue q c = (a : ℤ) • loopValue genLoop c := by
  rw [loopValue_eq_wind q c,wind_local_circle γ u q r a he]

theorem multiplicity_ge_of_wind_dvd
    (he : ∀ t, (q t : ℂ) = (u (γ t) : ℂ) * ((r : ℂ) * (genLoop t : ℂ)) ^ a)
    {m : ℕ} (ha : 0 < a) (hd : (m : ℤ) ∣ wind q) : m ≤ a := by
  rw [wind_local_circle γ u q r a he] at hd
  exact Nat.le_of_dvd ha (by exact_mod_cast hd)

#print axioms wind_local_circle
#print axioms loopValue_local_circle
#print axioms multiplicity_ge_of_wind_dvd
end Positive
