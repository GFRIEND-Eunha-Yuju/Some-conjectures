import Mathlib

/-! Relations over a generic point persist upon adjoining finitely many
rational expressions in its coordinates. Denominators are only required
to be nonzero at the generic point. -/

namespace Q476.GeomGenericFractions

open MvPolynomial

variable {L E R σ τ : Type*} [Field L] [Field E] [Algebra L E]
  [CommRing R] [IsDomain R] [Algebra L R]

def Represents (x : σ → R) (f : σ → E) (v : R) (w : E) : Prop :=
  ∃ p q : MvPolynomial σ L, aeval f q ≠ 0 ∧
    aeval x p = aeval x q * v ∧ aeval f p = aeval f q * w

theorem Represents.add {x : σ → R} {f : σ → E} {u v : R} {z w : E}
    (hu : Represents (L := L) x f u z) (hv : Represents (L := L) x f v w) :
    Represents (L := L) x f (u + v) (z + w) := by
  obtain ⟨a, b, hb, ha, ha'⟩ := hu
  obtain ⟨c, d, hd, hc, hc'⟩ := hv
  refine ⟨a*d + b*c, b*d, ?_, ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hb hd
  · simp only [map_add, map_mul, ha, hc]
    ring
  · simp only [map_add, map_mul, ha', hc']
    ring

theorem Represents.mul {x : σ → R} {f : σ → E} {u v : R} {z w : E}
    (hu : Represents (L := L) x f u z) (hv : Represents (L := L) x f v w) :
    Represents (L := L) x f (u * v) (z * w) := by
  obtain ⟨a, b, hb, ha, ha'⟩ := hu
  obtain ⟨c, d, hd, hc, hc'⟩ := hv
  refine ⟨a*c, b*d, ?_, ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hb hd
  · simp only [map_mul, ha, hc]
    ring
  · simp only [map_mul, ha', hc']
    ring

theorem extend (x : σ → R) (f : σ → E)
    (source : ∀ p : MvPolynomial σ L, aeval f p = 0 ↔ aeval x p = 0)
    (v : τ → R) (w : τ → E)
    (rep : ∀ i, Represents (L := L) x f (v i) (w i)) (p : MvPolynomial τ L) :
    aeval w p = 0 ↔ aeval v p = 0 := by
  have hp : Represents (L := L) x f (aeval v p) (aeval w p) := by
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨C a, 1, by simp, by simp, by simp⟩
    | add a b ha hb =>
      rw [map_add, map_add]
      exact ha.add hb
    | mul_X a i ha =>
      rw [map_mul, map_mul, aeval_X, aeval_X]
      exact ha.mul (rep i)
  obtain ⟨a, b, hb, hv, hw⟩ := hp
  have hb' := mt (source b).mpr hb
  have h := source a
  simpa only [hv, hw, mul_eq_zero, hb, hb', false_or] using h

end Q476.GeomGenericFractions
