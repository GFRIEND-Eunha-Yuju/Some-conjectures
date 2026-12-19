import DimMinorList
import JacDimension

open OAI.NumberTheory.EffectiveVojta Bridge434.Jac MvPolynomial

namespace Q478.External

set_option maxHeartbeats 1800000

theorem minorList_rank {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (α : K) {d : ℕ} (x : Fin d → F) (ps : List Poly) (r : ℕ) :
    (∀ p ∈ minorList d r ps, p.eval (algebraMap K F α) (List.ofFn x) = 0) ↔
      (gradientMatrix (fun i : Fin ps.length => (ps.get i).val α d) x).rank < r := by
  rw [← not_le, le_rank_iff_exists_minor]
  constructor
  · intro hz
    rintro ⟨a, b, hn⟩
    have ht := hz _ ((minorList_spec d r ps _).mpr
      ⟨fun j => ps.get (a j), fun j => List.get_mem _ _, b, rfl⟩)
    rw [Poly.eval_ofFn, minorCode_val, aeval_minorPoly] at ht
    exact hn ht
  · intro hn p hp
    obtain ⟨g, hg, b, rfl⟩ := (minorList_spec d r ps p).mp hp
    choose a ha using fun i => List.mem_iff_get.mp (hg i)
    have he : g = fun i => ps.get (a i) := (funext ha).symm
    rw [Poly.eval_ofFn, minorCode_val, aeval_minorPoly, he]
    by_contra h
    exact hn ⟨a, b, h⟩

#print axioms minorList_rank

end Q478.External
