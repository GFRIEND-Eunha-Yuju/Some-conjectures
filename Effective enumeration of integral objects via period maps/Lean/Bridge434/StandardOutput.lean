import OutsideEval
import HomogenizeCode
import StandardPatch
import CanonicalProblem

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta

namespace Q478.External

theorem standard_exception_iff (d : CanonicalDatum) (α : d.k) (i : Fin d.embedding.n)
    (hchart : d.chart = d.embedding.patch i) (p : Poly) {F : Type} [Field F]
    (x : d.X.pt F) (u : Fin d.embedding.n → F) (hu : d.embedding.HasCoordinates x u) :
    x.support ∈ d.problem.exception α d.chart p ↔
      (homogenizeCode i.val p).eval ((d.π.pt x).toRingHom α) (List.ofFn u) = 0 := by
  change (¬ x.support ∈ d.chart.outside α p) ↔ _
  have hget : (List.ofFn u)[i.val]?.getD 0 = u i := by
    rw [List.getElem?_eq_getElem (by simp [i.isLt])]
    simp
  rw [hchart, outside_iff_eval_ne_zero, homogenizeCode_eval_zero_iff, hget]
  by_cases hx : x.support ∈ (d.embedding.patch i).U
  · have hi := (standard_mem_iff hu i).mp hx
    simp [hx, hi, standard_coord hu hx]
  · have hi : u i = 0 := not_not.mp (mt (standard_mem_iff hu i).mpr hx)
    simp [hx, hi]

end Q478.External
