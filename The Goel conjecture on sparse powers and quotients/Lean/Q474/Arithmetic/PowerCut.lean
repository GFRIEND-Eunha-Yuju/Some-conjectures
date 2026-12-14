import Q474.Arithmetic.PureLift
import Q474.Arithmetic.UnitGuard

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision
open scoped Classical NumberField
noncomputable section
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {n : ℕ}
local notation "Λ" => Multiplicative (ι → ℤ)
local notation "A" => AddMonoidAlgebra K (ι → ℤ)

def PowerCut (F : ℕ → K) (d B : ℕ) : Prop :=
  (∃ b : ℕ → K, SimpleRepresentation b ∧ ∀ m, b m ^ d = F m) ∨
    ∀ m, (∃ y : K, y ^ d = F m) → m ≤ B

def orbitPower (χ : Λ →* Kˣ) (x : A) (m : ℕ) :=
  orbitEval (RingHom.id K) ((Units.coeHom K).comp χ) m
    (AddMonoidAlgebra.toMultiplicative K (ι → ℤ) x)

set_option maxHeartbeats 1800000 in
theorem powerCut_of_torus (g : ι → K) (hg : ∀ i, g i ≠ 0)
    (χ : Λ →* Kˣ) (hχ : ∀ b, (χ b : K) = ∏ j, g j ^ b.toAdd j)
    (p : Fin n → A) (hp : ∀ i, Prime (p i))
    (d w : ℕ) (hdw : d ∣ w) (c u : K) (hc : c ≠ 0) (hu : u ≠ 0)
    (b : ι → ℤ) (hb : (χ (Multiplicative.ofAdd b) : K) = u ^ w)
    (x : A) (e : Fin n → ℕ)
    (hx : x = AddMonoidAlgebra.single b c * ∏ i, p i ^ e i)
    (H B : ℕ) (hH : UnitGuard [c,u] H)
    (hB : TorusPrimeCut g hg (fun i => pureLift (p i)) H B) :
    PowerCut (orbitPower χ x) d B := by
  let f := fun i => orbitPower χ (p i)
  have htail (m : ℕ) (hm : B + 1 ≤ m) (i : Fin n) :
      f i m ≠ 0 ∧ ∃ v : FiniteOrder K, v.ord c = 0 ∧ v.ord u = 0 ∧
        v.ord (f i m) = 1 ∧ ∀ j, j ≠ i → v.ord (f j m) = 0 := by
    have hv (j : Fin n) :
        torusEvaluation (orbitTuple g hg m) (pureLift (p j)) = f j m := by
      rw [pureLift_eq,torusEmbed_eval g hg ((Units.coeHom K).comp χ) hχ m (by omega),
        constant_eval]
      rfl
    obtain ⟨v,hv',_,h1,h0⟩ := hB m hm i (pureLift_support (hp i))
    simp only [hv] at h1
    refine ⟨?_,Counter.placeOrder v K,hH.2 v hv' c (by simp) hc,
      hH.2 v hv' u (by simp) hu,h1,fun j hj => ?_⟩
    · intro hz
      simp [Counter.placeOrder,hz] at h1
    · rw [← hv]
      exact h0 j hj
  have he (m) : orbitPower χ x m = pisotValue c u w f e m := by
    apply pisot_progression_of_factorization χ _ _ hb
      (fun i => AddMonoidAlgebra.toMultiplicative K (ι → ℤ) (p i)) e _ m
    rw [hx,map_mul,map_prod]
    simp
  rcases pisot_dichotomy hc hu hdw e (B+1) (f := f)
      (fun m hm i => (htail m hm i).1) (fun m hm i => (htail m hm i).2)
      with ⟨z,hz,hroot⟩ | h
  · exact Or.inl ⟨_,pisotRoot_simple z hu d w e (fun i => simple_of_orbit χ _),
      fun m => (hroot m).trans (he m).symm⟩
  · right
    intro m hm
    rw [he] at hm
    exact Nat.le_of_lt_succ (h m hm)

end
end Q474.Arithmetic

