import Q474.TorusTest
import Q474.TorusNonzero
import Q474.Counter.TimeHeight

open AlgebraicGeometry CategoryTheory Filter AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith
namespace Q474.Geometry
open scoped NumberField Classical
variable {K α : Type} [Field K] [NumberField K] [Fintype α]
local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))

theorem torus_coordinates (g : α → K) (hg : ∀ i, g i ≠ 0) (m : ℕ) (hm : 0 < m) :
    (Sp.map singleZeroRingHom).pt (torusOrbit g hg m) = Sp.pt (RingHom.id K) ∧
      (torusOrbit g hg m).eval (stratumUnits (𝟙 T) none).val = m ∧
      ∀ i, (torusOrbit g hg m).eval (stratumUnits (𝟙 T) (some i)).val = g i ^ m := by
  simpa only [Category.id_comp] using
    stratum_orbit_values (𝟙 T) g hg m hm _ (Scheme.pt.pt_id _)

theorem torus_height (g : α → K) (hg : ∀ i, g i ≠ 0) (m : ℕ) (hm : 0 < m) :
    projectiveHeight (fun i : Option (Option α) =>
      i.elim 1 (fun j => (torusOrbit g hg m).eval (stratumUnits (𝟙 T) j).val)) ≤
      Real.log m + (m : ℝ) * ∑ i, height (g i) := by
  obtain ⟨_,ht,he⟩ := torus_coordinates g hg m hm
  refine (projectiveHeight_le_affineHeight _).trans ((affineHeight_le_sum _).trans_eq ?_)
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, height_one, zero_add]
  rw [Fintype.sum_option, ht, time_height m hm, Finset.mul_sum]
  simp only [he, height_pow]

theorem torus_evaluation (g : α → K) (hg : ∀ i, g i ≠ 0) (m : ℕ) (hm : 0 < m)
    (r : AddMonoidAlgebra K (Option α → ℤ)) :
    torusEvaluation (orbitTuple g hg m) r =
      ∑ u : ↥r.coeff.support, r.coeff u.val *
        ((m : K) ^ u.val none * (∏ i, g i ^ u.val (some i)) ^ m) := by
  obtain ⟨_,ht,he⟩ := torus_coordinates g hg m hm
  calc
    _ = torusEvaluation (orbitTuple g hg m) (r.coeff.sum single) := by rw [sum_coeff_single]
    _ = _ := by
      rw [Finsupp.sum, map_sum, ← Finset.sum_attach]
      refine Finset.sum_congr rfl ?_
      intro u _
      rw [torusEvaluation_single, ← Counter.orbit_monomial (stratumUnits (𝟙 T)) g m hm
        (torusOrbit g hg m) ht he, sectionCharacter_value]
      simp only [stratumUnits_eval, Scheme.pt.pt_id, torusOrbit, Sp.toRingHom_pt, torusEvaluation_basis]

end Q474.Geometry
