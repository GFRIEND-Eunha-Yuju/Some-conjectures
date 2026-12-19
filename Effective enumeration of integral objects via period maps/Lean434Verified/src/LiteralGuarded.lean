import LiteralRaw
import LiteralEval

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta Bridge434.Jac

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {L : X.Line} {m : ℕ} {v : Fin m → X.Raw}

/-- Each block uses one choice of normal rows. A block contributes all its
coordinates whenever one of them is nonzero. -/
theorem guarded_raw_realizes (h : L.Generates v) (P : Patch π) (α : K)
    (ps : List (Fin m → Poly))
    (he : ∀ {F : Type} [Field F] [Algebra K F] (y : X.pt F),
      π.pt y = Sp.pt (algebraMap K F) → y.support ∈ P.U →
      (∃ p ∈ ps, ∃ j, (p j).eval (algebraMap K F α) (P.coord y) ≠ 0) ∧
      ∀ p ∈ ps, (∃ j, (p j).eval (algebraMap K F α) (P.coord y) ≠ 0) →
        ∃ c : F, c ≠ 0 ∧ ∀ j, (p j).eval (algebraMap K F α) (P.coord y) = c * y.eval (v j)) :
    (rawGenerator h).Realizes (𝟙 X) P α (guardedRecipe (ps.map List.ofFn)) := by
  intro F _ _ y hy hu
  simp only [Scheme.pt.pt_id] at hy hu ⊢
  obtain ⟨⟨p, hp, j, hj⟩, hall⟩ := he y hy hu
  constructor
  · refine ⟨(List.ofFn p).map (fun q => q.eval (algebraMap K F α) (P.coord y)), ?_⟩
    exact (guardedRecipe_eval _ _ _ _).mpr
      ⟨List.ofFn p, List.mem_map.mpr ⟨p, hp, rfl⟩,
        ⟨p j, List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩, rfl⟩
  · intro ys hys
    obtain ⟨l, hl, ⟨q, hq, hn⟩, rfl⟩ := (guardedRecipe_eval _ _ _ _).mp hys
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
    exact raw_list_of_scale h y _ _ r (hall r hr ⟨k, hn⟩)

#print axioms guarded_raw_realizes

end Q478.External
