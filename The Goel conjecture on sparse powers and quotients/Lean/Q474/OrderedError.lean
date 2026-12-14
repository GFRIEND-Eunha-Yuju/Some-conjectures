import Q474.OrderedRecipe
import Q474.TensorHeight

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
namespace Q474
variable {X : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}
    {L M N : X.Line} {n m l : ℕ}

theorem ordered_adapted_error (P : Patch π) (a : K)
    {A B : X.Modules} (ha : Represents L A) (d : ℕ) (hb : Represents (L^d / N) B)
    (r : Fin n → X.Raw) (s : Fin m → X.Raw) (t : Fin l → X.Raw)
    (hr : (L * M).Generates r) (hs : M.Generates s) (ht : N.Generates t)
    (pr ps pu pv : List Poly)
    (hpr : TupleLaws (𝟙 X) P a r pr) (hps : TupleLaws (𝟙 X) P a s ps)
    (hpu : TupleLaws (𝟙 X) P a (fun i => r i ^ d) pu)
    (hpv : TupleLaws (𝟙 X) P a (fun i : Fin (m*l) =>
      s (finProdFinEquiv.symm i).1 ^ d * t (finProdFinEquiv.symm i).2) pv) :
    ∃ (H : Presentation A) (G : Presentation B),
      H.Realizes (𝟙 X) P a (Recipe.literal [] pr, Recipe.literal [] ps) ∧
      G.Realizes (𝟙 X) P a (Recipe.literal [] pu, Recipe.literal [] pv) ∧
      ∀ (E : Type) [Field E] [NumberField E] (x : X.pt E),
        G.height x = (d : ℝ) * H.height x - projectiveHeight (fun j => x.eval (t j)) := by
  have eq : (L^d / N) * (M^d * N) = (L * M)^d := by
    rw [mul_pow, mul_comm (M^d) N, ← mul_assoc, div_mul_cancel]
  have hpos : ((L^d / N) * (M^d * N)).Generates (fun i => r i ^ d) := eq.symm ▸ hr.pow d
  let e : Fin (m*l) ≃ Fin m × Fin l := finProdFinEquiv.symm
  let v : Fin m × Fin l → X.Raw := fun i => s i.1 ^ d * t i.2
  have hv : (M^d * N).Generates v := (hs.pow d).mul ht
  have hneg : (M^d * N).Generates (v ∘ e) := by
    refine ⟨fun i => hv.reg (e i),?_⟩
    intro y
    obtain ⟨i,hi⟩ := hv.exists_isUnit y
    exact ⟨e.symm i,by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi⟩
  obtain ⟨H,hH,eh⟩ := ordered_recipe (𝟙 X) P a ha r s hr hs pr ps hpr hps
  obtain ⟨G,hG,eg⟩ := ordered_recipe (𝟙 X) P a hb _ _ hpos hneg pu pv hpu hpv
  refine ⟨H,G,hH,hG,?_⟩
  intro E _ _ x
  have ev : projectiveHeight (fun i => x.eval ((v ∘ e) i)) =
      projectiveHeight (fun i => x.eval (v i)) := by
    rw [projectiveHeight_eq (Set.finite_range _),projectiveHeight_eq (Set.finite_range _)]
    exact congrArg (fun u : ℝ => u / Module.finrank ℚ E)
      (Height.logHeight_comp_equiv e (fun i => x.eval (v i)))
  rw [eg E x,eh E x,ev]
  unfold v
  rw [tensor_height x _ _ (hs.pow d) ht,tensor_power_height,tensor_power_height]
  ring

end Q474
