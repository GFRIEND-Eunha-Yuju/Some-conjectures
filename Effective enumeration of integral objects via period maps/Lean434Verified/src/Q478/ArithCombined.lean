import Q478.ArithReduction
import Q478.ArithGrowth
import Q478.ArithHilbert
import Q478.ArithField

namespace Q478.Arith

open Filter

/-- A model of the two section series in the common function field. -/
structure SectionSeries (F A : Type) [Field F] [CommRing A] [Algebra F A] where
  H : ℕ → Submodule F A
  K : ℕ → Submodule F A
  finite : ∀ j, Module.Finite F (K j)
  n : ℕ
  positive : 0 < n
  m : ℕ
  m_pos : 0 < m
  s : A
  nonzero : s ≠ 0
  mul : ∀ k, ∀ x ∈ H k, s ^ k * x ∈ K (k * m)
  hilbert : Polynomial ℝ
  deg : hilbert.degree = (n : WithBot ℕ)
  agrees : ∀ᶠ k : ℕ in atTop, hilbert.eval (k : ℝ) = (Module.finrank F (H k) : ℝ)

theorem SectionSeries.big {F A : Type} [Field F] [CommRing A] [IsDomain A]
    [Algebra F A] (S : SectionSeries F A) :
    BigGrowth (fun j => Module.finrank F (S.K j)) S.n := by
  letI := S.finite
  obtain ⟨c, k, hc, hk⟩ := hilbert_lower_bound (fun j => Module.finrank F (S.H j))
    S.hilbert S.deg S.agrees
  exact bigGrowth_of_section S.H S.K S.nonzero S.m_pos S.mul hc hk

/-- One computable preprocessing map produces both arguments of the partial
recursive solver. Its correctness is required only on valid input codes. The
output cut is interpreted as the complement of the basic open on the patch. -/
theorem effective_weak_lang_of_prepared_solver
    {Code Input Cut : Type} [Primcodable Code] [Primcodable Input] [Primcodable Cut]
    {P : Type*} (X : P → Type*) [∀ p, TopologicalSpace (X p)]
    (F A : P → Type) [∀ p, Field (F p)] [∀ p, NumberField (F p)]
    [∀ p, CommRing (A p)] [∀ p, IsDomain (A p)] [∀ p, Algebra (F p) (A p)]
    (S : ∀ p, SectionSeries (F p) (A p))
    (valid : P → Code → Prop) (encoded : P → Input → Prop)
    (prepare : Code → Input × ℤ) (hp : Computable prepare)
    (hprepare : ∀ p c, valid p c → encoded p (prepare c).1 ∧
      (prepare c).2 = prescribedConstant (NumberField.discr (F p)))
    (rational : ∀ p, Set (X p)) (exception : ∀ p, Cut → Set (X p))
    (height : ∀ p, X p → ℝ)
    (solver : ∃ f : Input × ℤ →. Cut, Partrec f ∧
      ∀ p u, encoded p u → 0 < (S p).n →
      BigGrowth (fun j => Module.finrank (F p) ((S p).K j)) (S p).n →
      ∀ C : ℤ, ∃ e ∈ f (u, C),
        IsClosed (exception p e) ∧ exception p e ≠ Set.univ ∧
        ∀ x ∈ rational p, x ∉ exception p e →
          height p x ≤ 0 + Real.log |(NumberField.discr (F p) : ℝ)| /
            Module.finrank ℚ (F p) + 1 * height p x + (C : ℝ)) :
    ∃ g : Code →. Cut, Partrec g ∧
      ∀ p c, valid p c → ∃ e ∈ g c,
        IsClosed (exception p e) ∧ exception p e ≠ Set.univ ∧
          rational p ⊆ exception p e := by
  obtain ⟨f, hf, h⟩ := solver
  refine ⟨fun c => f (prepare c), ?_, ?_⟩
  · exact hf.comp hp
  intro p c hc
  obtain ⟨hu, hC⟩ := hprepare p c hc
  obtain ⟨e, he, hclosed, hproper, hineq⟩ :=
    h p (prepare c).1 hu (S p).positive (S p).big (prepare c).2
  refine ⟨e, he, hclosed, hproper, ?_⟩
  rw [hC] at hineq
  exact rational_points_in_cut _ _ _ _ (NumberField.discr_ne_zero (F p))
    Module.finrank_pos (height p) hineq

end Q478.Arith
