import Q474.Geometry.DifferentialMatrix
import Mathlib.RingTheory.Localization.Integer
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors
namespace Q474.Geometry

theorem differential_clear_span {K F : Type} [Field K] [Field F] [Algebra K F]
    (R : Type) [CommRing R] [IsDomain R] [Algebra R F] [IsFractionRing R F]
    {n : ℕ} (f z : Fin n → F) (hspan : Submodule.span F (Set.range fun i => dlog K (f i)) = ⊤) :
    ∃ (d : R) (u : Fin n → Fin n → R), d ≠ 0 ∧
      ∀ j, algebraMap R F d • KaehlerDifferential.D K F (z j) =
        ∑ i, algebraMap R F (u i j) • dlog K (f i) := by
  have hm (j : Fin n) : KaehlerDifferential.D K F (z j) ∈
      Submodule.span F (Set.range fun i => dlog K (f i)) := by
    rw [hspan]
    trivial
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun F).mp (hm j)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰
    (fun x : Fin n × Fin n => c x.2 x.1)
  choose u hu using fun i j => show ∃ v : R, algebraMap R F v = d.val • c j i from hd (i,j)
  refine ⟨d.val,u,nonZeroDivisors.ne_zero d.property,?_⟩
  intro j
  rw [← hc j,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hu,Algebra.smul_def,mul_smul]

theorem differential_clear {K F : Type} [Field K] [Field F] [Algebra K F]
    (R : Type) [CommRing R] [IsDomain R] [Algebra R F] [IsFractionRing R F]
    {n : ℕ} (f z : Fin n → F) (hf : ∀ i, f i ≠ 0)
    (hgen : IntermediateField.adjoin K (Set.range f) = ⊤) :
    ∃ (d : R) (u : Fin n → Fin n → R), d ≠ 0 ∧
      ∀ j, algebraMap R F d • KaehlerDifferential.D K F (z j) =
        ∑ i, algebraMap R F (u i j) • dlog K (f i) :=
  differential_clear_span R f z (span_dlog f hf hgen)

end Q474.Geometry
