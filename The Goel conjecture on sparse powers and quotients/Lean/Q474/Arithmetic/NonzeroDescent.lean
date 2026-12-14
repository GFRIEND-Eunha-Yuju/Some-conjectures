import Q474.Arithmetic.TorusNonzeroCut
import Q474.Geometry.PrimeDescent

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

def EffectivePrimeOpen : Prop :=
  Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
    finData ι ⟶ₑ enumField K ⟶ₑ
    INPUT (a : K) (rel : List Rational.Code) (g : ι → K),
    ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
      (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
      (hg : ∀ i, g i ≠ 0)
      (_ : ∀ b : ι → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m)),
    INPUT s, ALL (_ : nodeRadical (torusPresentation K (Option ι)) s ≠ ⊥)
      (_ : (nodeRadical (torusPresentation K (Option ι)) s).IsPrime),
    FIND t : MvPolynomial (Bool × Option ι) K × ℕ,
      torusPresentation K (Option ι) t.1 ∉ nodeRadical (torusPresentation K (Option ι)) s ∧
      ∀ m, nodeHit (torusPresentation K (Option ι))
        (fun n => torusEvaluation (orbitTuple g hg n)) s m →
        torusEvaluation (orbitTuple g hg m) (torusPresentation K (Option ι) t.1) ≠ 0 → m ≤ t.2)

set_option maxHeartbeats 2000000 in
theorem effective_torus_nonzero (hopen : EffectivePrimeOpen) : EffectiveTorusNonzero := by
  unfold EffectivePrimeOpen at hopen
  unfold EffectiveTorusNonzero
  eff_intro' ι K a rel g p hgen ha hr hg hind hp
  let z := fun n => torusEvaluation (orbitTuple g hg n)
  eff_obtain B hB := torus_descent_by_prime (Option ι) K z a rel hgen ha hr
    [torusPolynomial p] (torus_singleton_proper hp)
  · eff
  · eff
  · eff
  · eff
  · eff_intro s hn hs
    eff_apply hopen ι K a rel g hgen ha hr hg hind s hn hs <;> eff
  · eff [effective_torusPolynomial]
  eff_use B
  · eff
  exact fun m hm h => hm.not_ge (hB m ((torus_singleton_hit z p m).mpr h))

end
end Q474.Arithmetic
