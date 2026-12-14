import Q474.Presentation

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
namespace Q474

variable {X : Scheme.{0}} {ι : Type} [Fintype ι] {L : X.Line}

theorem generator_with_coordinates (r : ι → X.Raw) (hr : L.Generates r) :
    ∃ (G : Generator X) (e : G.L ≅ sheaf L) (f : ι ≃ Fin G.n),
      (∀ i, raw e (G.s i) = r (f.symm i)) ∧
      ∀ (F : Type) [Field F] (x : X.pt F),
        List.ofFn (fun i => x.eval (r (f.symm i))) ∈ G.valueLists x := by
  let e := Iso.refl (sheaf L)
  choose s hs using fun i => lift_global e (hr.reg i)
  let f := Fintype.equivFin ι
  let G : Generator X := ⟨_, (represents_sheaf L).line, _, s ∘ f.symm, by
    intro x
    obtain ⟨i, hi⟩ := hr.exists_isUnit x
    refine ⟨f i, ?_⟩
    rw [Function.comp_apply,f.symm_apply_apply,raw_generates e (s i) x trivial,hs]
    exact hi⟩
  have h (i : Fin G.n) : raw e (G.s i) = r (f.symm i) := hs _
  refine ⟨G,e,f,h,?_⟩
  intro F _ x
  rw [G.valueLists_eq e]
  refine ⟨1,?_⟩
  simp only [h,Units.val_one,one_mul]

end Q474
