import Q473.Variety.CM

/-! Clearing denominators in the division algebra of a geometric simple factor.
A field of full degree supplies commuting linearly independent integral
endomorphisms represented on the actual geometric points. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety
namespace Q473.ModelBridge

theorem integral_field_basis {E D O : Type} [Field E] [NumberField E]
    [DivisionRing D] [Ring O] (ι : O →+* D) (hι : Function.Injective ι)
    (den : ∀ x : D, ∃ n : ℕ, 0 < n ∧ ∃ r : O, ι r = (n : D) * x)
    (f : E →+* D) {r : ℕ} (degree : Module.finrank ℚ E = r) :
    ∃ x : Fin r → O, (∀ i j, Commute (x i) (x j)) ∧ LinearIndependent ℤ x := by
  classical
  let b := Module.finBasisOfFinrankEq ℚ E degree
  choose n hn x hx using fun i : Fin r => den (f (b i))
  have he (i : Fin r) : ι (x i) = f ((n i : E) * b i) := by
    rw [hx, map_mul, map_natCast]
  refine ⟨x, ?_, ?_⟩
  · intro i j
    change x i * x j = x j * x i
    apply hι
    rw [map_mul, map_mul, he, he, ← map_mul, ← map_mul, mul_comm]
  · rw [Fintype.linearIndependent_iff]
    intro z hz i
    have hsum : ∑ j, ((z j : ℚ) * (n j : ℚ)) • b j = 0 := by
      apply f.injective
      rw [map_zero]
      calc
        _ = ι (∑ j, z j • x j) := by
          rw [map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_smul, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul,
            map_zsmul, map_zsmul, he, nsmul_eq_mul]
        _ = 0 := by rw [hz, map_zero]
    have hi := (Fintype.linearIndependent_iff.mp b.linearIndependent)
      (fun j => (z j : ℚ) * (n j : ℚ)) hsum i
    have hn' : (n i : ℚ) ≠ 0 := by exact_mod_cast (hn i).ne'
    exact_mod_cast (mul_eq_zero.mp hi).resolve_right hn'

/-- The order acts on the geometric factor by morphisms of schemes. -/
theorem simpleCM_of_field {L D O E : Type} [Field L] [DivisionRing D] [Ring O]
    [Field E] [NumberField E] {B : AbelianVariety L} (simple : SimpleOverClosure B)
    (act : O →+* AddMonoid.End (B.sections (CMBasePoint L)))
    (faithful : Function.Injective act)
    (geom : ∀ r, RepresentedHom B B (𝟙 _) (act r))
    (ι : O →+* D) (hι : Function.Injective ι)
    (den : ∀ x : D, ∃ n : ℕ, 0 < n ∧ ∃ r : O, ι r = (n : D) * x)
    (f : E →+* D) (degree : Module.finrank ℚ E = 2 * B.dim) :
    SimpleCM B := by
  obtain ⟨x, hc, hi⟩ := integral_field_basis ι hι den f degree
  exact ⟨simple, fun i => act (x i), fun _ => geom _,
    fun i j => (hc i j).map act,
    hi.map' act.toAddMonoidHom.toIntLinearMap (LinearMap.ker_eq_bot.mpr faithful)⟩

end Q473.ModelBridge
