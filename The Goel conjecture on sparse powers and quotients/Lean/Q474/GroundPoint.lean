import Q474.RationalTotal

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
namespace Q474
noncomputable section

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K}
    (x : X.pt K) (hx : π.pt x = Sp.pt (RingHom.id K))

def groundPoint (x : X.pt K) (hx : π.pt x = Sp.pt (RingHom.id K)) : Pt π (ground K) :=
  ⟨(x.map (algebraMap K (ground K))).hom, by
    rw [← Scheme.pt.hom_pt, Scheme.pt.pt_map, hx, Sp.pt_map, Sp.hom_pt]
    rfl⟩

theorem ground_support : supp (groundPoint x hx).val = x.support :=
  x.support_map (algebraMap K (ground K))

theorem ground_eval (s : X.Raw) :
    (Comparison.schemePoint (groundPoint x hx)).eval s =
      algebraMap K (ground K) (x.eval s) := by
  change (x.map (algebraMap K (ground K))).eval s = _
  rw [Scheme.pt.eval_map]

theorem ground_nonzero (s : X.Raw) :
    (Comparison.schemePoint (groundPoint x hx)).eval s ≠ 0 ↔ x.eval s ≠ 0 := by
  rw [ground_eval, map_ne_zero_iff _ (algebraMap K (ground K)).injective]

variable [NumberField K]
local instance groundNumberPoint : NumberField (ground K) := NumberField.of_module_finite K _

theorem ground_height {ι : Type} (t : ι → X.Raw) :
    projectiveHeight (fun i => (Comparison.schemePoint (groundPoint x hx)).eval (t i)) =
      projectiveHeight (fun i => x.eval (t i)) := by
  simp only [ground_eval]
  exact projectiveHeight_map (algebraMap K (ground K)) (fun i => x.eval (t i))

end
end Q474
