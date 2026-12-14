import Q474.Arithmetic.QuotientEnvelope
import Q474.Decision.TraceDigits
import Q474.Arithmetic.ListDivision
import OAI.NumberTheory.Transcendence.Effective.StandardCode

/-! A computable finite set of possible quotient bases. No embedding
of these candidates in the input exponent lattice is required. -/
namespace Q474.Arithmetic
open Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section
variable {K Γ : Type*} [Field K]

def trialBox (basis : List K) (D B : ℕ) : List K :=
  (box B basis.length).map fun js : List ℕ =>
    (((basis.zip js).map (fun p => ((p.2 : K) - (B : K)) * p.1)).sum) / (D : K)

theorem effective_box : Eff (fun p : ℕ × ℕ => box p.1 p.2) :=
  eff_iff_computable.mpr box_primrec.to_comp

theorem effective_trialBox :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (basis : List K) (D B : ℕ), getE (trialBox basis D B)) := by
  eff_intro' K basis D B
  eff_have : getE (box B basis.length)
  · eff_apply effective_box (B, basis.length)
    eff
  unfold trialBox
  eff

variable [NumberField K] [CommGroup Γ] [UniqueProds Γ]

theorem quotient_in_box (χ : Γ →* Kˣ) (F G H : MonoidAlgebra (Polynomial K) Γ)
    (he : F = G * H) (x : Γ) (hx : x ∈ G.coeff.support)
    (a : K) (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (A Y D : ℕ) (hA : 1 ≤ A) (hY : 1 ≤ Y) (hD : 0 < D)
    (ha : IsIntegral ℤ a) (haB : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ (A : ℝ))
    (hd : ∀ z ∈ F.coeff.support, IsIntegral ℤ ((D : K) * ((χ z : K) / (χ x : K))))
    (hy : ∀ z ∈ F.coeff.support, ∀ σ : K →+* ℂ, ‖σ ((χ z : K) / (χ x : K))‖ ≤ (Y : ℝ))
    (y : Γ) (h : y ∈ H.coeff.support) :
    (χ y : K) ∈ trialBox (List.ofFn (traceDualPower a hgen)) D
      ((minpoly ℚ a).natDegree * D * Y * A ^ (minpoly ℚ a).natDegree) := by
  obtain ⟨hi,hb⟩ := quotient_root_bounds χ F G H he x hx D Y hd hy y h
  obtain ⟨t,ht,ht'⟩ := trace_root_box a hgen A Y D hA hY hD ha (χ y : K)
    hi haB hb Nat.zero_lt_one (pow_one (χ y : K))
  obtain ⟨js,hjs,heq⟩ := trace_digits (traceDualPower a hgen) t ht
  unfold trialBox
  rw [List.length_ofFn]
  exact List.mem_map.mpr ⟨js,hjs,(congrArg (fun b : K => b / (D : K)) heq).trans ht'.symm⟩

end
end Q474.Arithmetic
