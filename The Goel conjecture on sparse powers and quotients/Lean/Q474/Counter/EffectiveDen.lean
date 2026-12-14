import Q474.Counter.BoundaryPrimes
import Q474.Arithmetic.EffectiveTrial
import OAI.NumberTheory.Transcendence.Eff.Search

/-! Uniform denominators of polynomial lists, computed in the base
field and valid at every embedding in a number field. -/

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Arithmetic
open scoped Classical NumberField
namespace Q474.Counter

variable {K ι : Type} [Field K]

def ClearsPolys (D : ℕ) (ps : List (MvPolynomial ι K)) : Prop :=
  0 < D ∧ ∀ (L : Type) [Field L] [NumberField L] (e : K →+* L) (v : FinPlace L),
    v.valuation L (D : L) = 1 → ∀ p ∈ ps, ∀ j, v.valuation L (e (p.coeff j)) ≤ 1

def CoversPolys (a : K) (ps : List (MvPolynomial ι K)) (qs : List (List Rational.Code)) : Prop :=
  ∀ p ∈ ps, ∀ j ∈ p.support, ∃ q ∈ qs, p.coeff j = Rational.eval a q

variable [NumberField K] {a : K} {rel : List Rational.Code}

theorem coversPolys_exists (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a rel) (ps : List (MvPolynomial ι K)) :
    ∃ qs, CoversPolys a ps qs := by
  obtain ⟨qs,hqs⟩ := coversValues_exists hgen hr
    (ps.flatMap fun p => p.support.toList.map p.coeff)
  refine ⟨qs,fun p hp j hj => hqs _ ?_⟩
  exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨j,Finset.mem_toList.mpr hj,rfl⟩⟩

theorem coversPolys_clears (ha : IsIntegral ℤ a)
    {ps : List (MvPolynomial ι K)} {qs : List (List Rational.Code)} (h : CoversPolys a ps qs) :
    ClearsPolys (Rational.bundleDen qs) ps := by
  refine ⟨Rational.bundleDen_pos _,?_⟩
  intro L _ _ e v hv p hp j
  by_cases hj : p.coeff j = 0
  · simp [hj]
  have hc : CoversValues a [p.coeff j] qs := by
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact h p hp j (MvPolynomial.mem_support_iff.mpr hj)
  have hi := cover_integral ha hc _ List.mem_cons_self
  have hf : (algebraMap ℤ L).comp (RingHom.id ℤ) = e.comp (algebraMap ℤ K) := by
    ext
    simp
  have he := IsIntegral.map_of_comp_eq (RingHom.id ℤ) e hf hi
  have hu := (FinPlace.isIntegral_iff _).mp he v
  rw [map_mul, map_natCast, map_mul, abv_eq_one_of_valuation v hv, one_mul] at hu
  exact (v.abv_le_one_iff _).mp hu

set_option maxHeartbeats 1400000 in
theorem effective_coverPolys :
    Can (ALL (ι K : Type) [Field K] [NumberField K] [ERep ι] [ERep K],
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (ps : List (MvPolynomial ι K)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel),
      FIND qs : List (List Rational.Code), CoversPolys a ps qs) := by
  eff_intro' ι K a rel ps hgen hr
  eff_search
  · exact coversPolys_exists hgen hr ps
  · eff
  · eff_intro qs
    eff_apply can_semi_of_decide
    eff_have : INPUT q : List Rational.Code, getE (Rational.eval a q)
    · eff_intro q
      eff_apply effective_rational_eval K a q <;> eff
    unfold CoversPolys
    eff

theorem effective_clearPolys :
    Can (ALL (ι K : Type) [Field K] [NumberField K] [ERep ι] [ERep K],
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (ps : List (MvPolynomial ι K)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel),
      FIND D : ℕ, ClearsPolys D ps) := by
  eff_intro' ι K a rel ps hgen ha hr
  eff_obtain qs hqs := effective_coverPolys ι K a rel ps hgen hr
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use Rational.bundleDen qs
  · eff_apply effective_bundleDen qs
    eff
  exact coversPolys_clears ha hqs

end Q474.Counter
