import Q474.PairPresentation

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open Finset

namespace Q474
variable {X : Scheme.{0}} {ι : Type} {K : Type} [Field K] [NumberField K]

theorem product_tuple (M : ι → X.Line) (κ : ι → Type) [∀ i, Fintype (κ i)]
    (t : ∀ i, κ i → X.Raw) (ht : ∀ i, (M i).Generates (t i)) (S : Finset ι) :
    ∃ (τ : Type) (_ : Fintype τ) (u : τ → X.Raw), (∏ i ∈ S, M i).Generates u ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : X.pt F),
      projectiveHeight (fun j => x.eval (u j)) =
        ∑ i ∈ S, projectiveHeight (fun j => x.eval (t i j)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,fun _ => 1,?_,?_⟩
    · rw [prod_empty]
      exact ⟨fun _ => OAI.NumberTheory.Transcendence.LineBundle.reg_one _,
        fun _ => ⟨(), isUnit_one⟩⟩
    · intro F _ _ x
      rw [sum_empty]
      exact projectiveHeight_const _
  | @insert i S hi ih =>
    obtain ⟨τ,hτ,u,hu,he⟩ := ih
    rw [prod_insert hi]
    refine ⟨κ i × τ,inferInstance,_,(ht i).mul hu,?_⟩
    intro F _ _ x
    rw [tensor_height x _ _ (ht i) hu, he F x, sum_insert hi]

theorem generating_pair (π : X ⟶ sp K) [IsProjective π] (L : X.Line) :
    ∃ (A : X.Line) (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
      (r : ι → X.Raw) (s : κ → X.Raw), (L * A).Generates r ∧ A.Generates s := by
  obtain ⟨B,hB⟩ := IsProjective.exists_isAmple π
  have := hB.compactSpace
  obtain ⟨k,hk,hs⟩ := ((hB.eventually_globallyGenerated_mul L).and
    hB.eventually_globallyGenerated).exists
  rw [mul_comm] at hk
  obtain ⟨I,hI,r,hr⟩ := hk.exists_generates
  obtain ⟨J,hJ,s,hs⟩ := hs.exists_generates
  exact ⟨_,I,J,Fintype.ofFinite I,Fintype.ofFinite J,r,s,hr,hs⟩

theorem summed_presentation (π : X ⟶ sp K) [IsProjective π]
    {B D : X.Line} {U W : X.Modules} (hB : Represents B U) (hD : Represents D W)
    [Fintype ι] (M : ι → X.Line) (κ : ι → Type) [∀ i, Fintype (κ i)]
    (t : ∀ i, κ i → X.Raw) (ht : ∀ i, (M i).Generates (t i))
    (l : ℕ) (z : X.Raw) (hz : (B^l * D / ∏ i, M i).Reg z) :
    ∃ (H : Presentation U) (G : Presentation W),
      ∀ (F : Type) [Field F] [NumberField F] (x : X.pt F), x.eval z ≠ 0 →
        (∑ i, projectiveHeight (fun j => x.eval (t i j))) ≤
          (l : ℝ) * H.height x + G.height x := by
  obtain ⟨τ,hτ,u,hu,he⟩ := product_tuple M κ t ht univ
  obtain ⟨A,I,J,hI,hJ,r,s,hr,hs⟩ := generating_pair π B
  obtain ⟨N,P,Q,hP,hQ,v,w,hv,hw⟩ := generating_pair π (B^l * D / ∏ i, M i)
  obtain ⟨H,G,h⟩ := pair_presentation hB hD l z hz r s u v w hr hs hu hv hw
  exact ⟨H,G,fun F _ _ x hne => (he F x).symm.le.trans (h F x hne)⟩

end Q474
