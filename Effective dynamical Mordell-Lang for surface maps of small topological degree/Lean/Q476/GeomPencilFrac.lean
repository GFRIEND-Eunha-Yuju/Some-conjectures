import Mathlib

/-! Transport the pencil from a coordinate domain to its fraction field. -/

namespace Q476.GeomPencilFrac

variable {K R E : Type*} [Field K] [CommRing R] [Algebra K R] [Field E] [Algebra K E]

/-- The coefficient algebra moves with the two pencil coordinates. -/
theorem map_integral (f : R →ₐ[K] E) (b c a : R)
    (ha : IsIntegral (Algebra.adjoin K {b, c}) a) :
    IsIntegral (Algebra.adjoin K {f b, f c}) (f a) := by
  let B := Algebra.adjoin K {b, c}
  let C := Algebra.adjoin K {f b, f c}
  have image : B.map f = C := by
    dsimp only [B, C]
    rw [AlgHom.map_adjoin]
    simp
  let g : B →ₐ[K] C := (f.comp B.val).codRestrict C (by
    intro x
    rw [← image]
    exact Subalgebra.mem_map.mpr ⟨x.val, x.property, rfl⟩)
  have square : (algebraMap C E).comp g.toRingHom =
      f.toRingHom.comp (algebraMap B R) := RingHom.ext fun _ => rfl
  exact IsIntegral.map_of_comp_eq g.toRingHom f.toRingHom square ha

variable [IsDomain R]

/-- Integrality makes the two coordinates an algebraic generating family.
Their cardinality equals the transcendence degree, hence they are a basis. -/
theorem independent (b c : R) (htr : Algebra.trdeg K R = 2)
    (hint : ∀ a : R, IsIntegral (Algebra.adjoin K {b, c}) a) :
    AlgebraicIndependent K ![b, c] := by
  have hrange : Set.range (![b, c] : Fin 2 → R) = {b, c} := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hy
      rcases Set.mem_insert_iff.mp hy with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, (Set.mem_singleton_iff.mp h).symm⟩
  letI : Algebra.IsIntegral (Algebra.adjoin K (Set.range (![b, c] : Fin 2 → R))) R := by
    rw [hrange]
    exact Algebra.isIntegral_def.mpr hint
  have basis : IsTranscendenceBasis K ![b, c] := by
    apply Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K ![b, c]
    rw [htr]
    simp
  exact basis.1

/-- Any embedding into a field preserves the independence of the pair. -/
theorem map_independent (f : R →ₐ[K] E) (hf : Function.Injective f) (b c : R)
    (htr : Algebra.trdeg K R = 2)
    (hint : ∀ a : R, IsIntegral (Algebra.adjoin K {b, c}) a) :
    AlgebraicIndependent K ![f b, f c] := by
  have pair : (![f b, f c] : Fin 2 → E) = f ∘ ![b, c] := by
    funext i
    fin_cases i <;> rfl
  rw [pair]
  exact (f.algebraicIndependent_iff hf).mpr (independent b c htr hint)

/-- In particular, the base ring may be a prime quotient of a polynomial ring. -/
theorem fraction_pair [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    (b c : R) (htr : Algebra.trdeg K R = 2)
    (hint : ∀ a : R, IsIntegral (Algebra.adjoin K {b, c}) a) :
    AlgebraicIndependent K ![algebraMap R E b, algebraMap R E c] ∧
      ∀ a : R, IsIntegral (Algebra.adjoin K {algebraMap R E b, algebraMap R E c})
        (algebraMap R E a) := by
  let f := IsScalarTower.toAlgHom K R E
  exact ⟨map_independent f (IsFractionRing.injective R E) b c htr hint,
    fun a => map_integral f b c a (hint a)⟩

end Q476.GeomPencilFrac
