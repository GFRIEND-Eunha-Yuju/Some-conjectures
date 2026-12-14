import Q474.OrderedGenerator
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open scoped MonoidalCategory
namespace Q474

theorem ordered_presentation {X : Scheme.{0}} {n m : ℕ} {L M : X.Line}
    {A : X.Modules} (rep : Represents L A)
    (r : Fin n → X.Raw) (s : Fin m → X.Raw)
    (hr : (L * M).Generates r) (hs : M.Generates s) :
    ∃ (P Q : Generator X) (e : Nonempty (tensor A Q.L ≅ P.L)),
      (∀ (F : Type) [Field F] (y : X.pt F) (u v : Fˣ),
        List.ofFn (fun i => u.val * y.eval (r i)) ∈ P.valueLists y ∧
        List.ofFn (fun i => v.val * y.eval (s i)) ∈ Q.valueLists y) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : X.pt F),
        (Presentation.mk P Q e).height y = projectiveHeight (fun i => y.eval (r i)) -
          projectiveHeight (fun j => y.eval (s j)) := by
  obtain ⟨P,hP,hp,ep⟩ := ordered_generator r hr
  obtain ⟨Q,hQ,hq,eq⟩ := ordered_generator s hs
  obtain ⟨i⟩ := rep.mul hQ
  obtain ⟨j⟩ := hP
  exact ⟨P,Q,⟨i ≪≫ j.symm⟩,fun F _ y u v => ⟨hp F y u,hq F y v⟩,
    fun F _ _ y => congrArg₂ (· - ·) (ep F y) (eq F y)⟩

end Q474

