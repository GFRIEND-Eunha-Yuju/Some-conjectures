import Q474.TensorHeight

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta

namespace Q474
variable {X : Scheme.{0}} {ι κ : Type} {L M : X.Line}

/-- Appending the translated denominator coordinates leaves the original
numerator base-point-free. -/
theorem append_generates {r : ι → X.Raw} {s : κ → X.Raw} {z : X.Raw}
    (hr : (L * M).Generates r) (hs : M.Generates s) (hz : L.Reg z) :
    (L * M).Generates (Sum.elim r fun j => z * s j) := by
  refine ⟨?_,?_⟩
  · rintro (i|j)
    · exact hr.reg i
    · exact hz.mul (hs.reg j)
  · intro x
    obtain ⟨i,h⟩ := hr.exists_isUnit x
    exact ⟨Sum.inl i,h⟩

theorem append_height [Fintype ι] [Fintype κ] (r : ι → X.Raw) (s : κ → X.Raw)
    {F : Type} [Field F] [NumberField F] (x : X.pt F)
    (z : X.Raw) (hz : x.eval z ≠ 0) :
    projectiveHeight (fun j => x.eval (s j)) ≤
      projectiveHeight (fun i => x.eval (Sum.elim r (fun j => z * s j) i)) := by
  let t : ι ⊕ κ → F := fun i => x.eval (Sum.elim r (fun j => z * s j) i)
  have he : t ∘ Sum.inr = fun j => x.eval z * x.eval (s j) := by
    funext j
    exact map_mul x.eval _ _
  rw [← projectiveHeight_mul (Set.finite_range (fun j => x.eval (s j))) hz, ← he]
  rw [projectiveHeight_eq (Set.finite_range _),projectiveHeight_eq (Set.finite_range _)]
  exact div_le_div_of_nonneg_right (Height.logHeight_comp_le Sum.inr t) (by positivity)

theorem nonnegative_presentation [Fintype ι] [Fintype κ]
    {A : X.Modules} (rep : Represents L A)
    (r : ι → X.Raw) (s : κ → X.Raw) (z : X.Raw)
    (hr : (L * M).Generates r) (hs : M.Generates s) (hz : L.Reg z) :
    ∃ H : Presentation A, ∀ (F : Type) [Field F] [NumberField F]
      (x : X.pt F), x.eval z ≠ 0 → 0 ≤ H.height x := by
  obtain ⟨H,he⟩ := exact_presentation rep _ s (append_generates hr hs hz) hs
  refine ⟨H,?_⟩
  intro F _ _ x hx
  rw [he F x]
  exact sub_nonneg.mpr (append_height r s x z hx)

end Q474
