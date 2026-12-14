import Q474.Presentation

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
namespace Q474

variable {X : Scheme.{0}} {ι : Type} [Fintype ι] {L : X.Line}

theorem ordered_generator {n : ℕ} (r : Fin n → X.Raw) (hr : L.Generates r) :
    ∃ G : Generator X, Represents L G.L ∧
      (∀ (F : Type) [Field F] (y : X.pt F) (u : Fˣ),
        List.ofFn (fun i => u.val * y.eval (r i)) ∈ G.valueLists y) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : X.pt F),
        G.height y = projectiveHeight (fun i => y.eval (r i)) := by
  let e := Iso.refl (sheaf L)
  choose s hs using fun i => lift_global e (hr.reg i)
  let G : Generator X := ⟨_, (represents_sheaf L).line, n, s, by
    intro x
    obtain ⟨i, hi⟩ := hr.exists_isUnit x
    refine ⟨i, ?_⟩
    rw [raw_generates e (s i) x trivial, hs]
    exact hi⟩
  refine ⟨G, represents_sheaf L, ?_, ?_⟩
  · intro F _ y u
    rw [G.valueLists_eq e]
    refine ⟨u, ?_⟩
    exact congrArg List.ofFn (funext fun i => congrArg (fun t => u.val * y.eval t) (hs i).symm)
  · intro F _ _ y
    rw [G.height_raw e]
    change projectiveHeight (fun i => y.eval (raw e (s i))) = _
    simp_rw [hs]

end Q474
