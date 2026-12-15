import PositiveSignFamily
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem sign_decompose {U X : Scheme.{0}} {u : U ⟶ Sp ℂ} (M : Resolution.Model u)
    (p : M.Y ⟶ X) (D : X.IdealSheafData) (hd : D.IsCartier)
    (ht : D.comap (M.j ≫ p) = ⊤) :
    ∃ n : Fin M.n → ℕ, D.comap p = ∏ i, M.V i ^ n i := by
  have := LocallyOfFiniteType.isLocallyNoetherian M.π
  have hs : ((D.comap p).support : Set M.Y) ⊆ ⋃ i, ((M.V i).support : Set M.Y) := by
    intro x hx
    by_contra hn
    obtain ⟨z,rfl⟩ := (M.range x).mpr (fun i hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩))
    rw [comap_comp] at ht
    have hz : z ∈ ((D.comap p).comap M.j).support := by rw [support_comap]; exact hx
    rw [ht, (support_eq_bot_iff _).mpr rfl] at hz
    exact hz
  have hc : (D.comap p).IsCartier := by
    refine isCartier_of_support M.snc.isCartier hs ?_
    intro x
    obtain ⟨a,_,ha⟩ := hd.exists_stalk (p x)
    exact ⟨p.mapOs x a,by rw [stalk_comap,ha,Ideal.map_span,Set.image_singleton]⟩
  exact ⟨_,(M.snc.cartierLabels M.irreducible).decompose hc hs⟩

theorem sign_global [Resolution] {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Sp ℂ) [IsProjective f] [Smooth (j ≫ f)]
    {κ τ : Type} [Fintype κ] [Finite τ] (D : κ → X.IdealSheafData)
    (hd : ∀ k, (D k).IsCartier) (hD : ∀ k, (D k).comap j = ⊤) (w : τ → κ → ℤ) :
    ∃ (M : Resolution.Model (j ≫ f)) (p : M.Y ⟶ X) (n : κ → Fin M.n → ℕ),
      M.j ≫ p = j ∧ p ≫ f = M.π ∧ IsProjective M.π ∧
      (∀ k, (D k).comap p = ∏ i, M.V i ^ n k i) ∧
      ∀ (x : M.Y) (t : τ), (∀ i, x ∈ (M.V i).support → 0 ≤ ∑ k, w t k * (n k i : ℤ)) ∨
        (∀ i, x ∈ (M.V i).support → (∑ k, w t k * (n k i : ℤ)) ≤ 0) := by
  obtain ⟨M,p,hj,hf,hp,hs⟩ := sign_family j f D hD w
  choose n hn using fun k => sign_decompose M p (D k) (hd k) (by rw [hj,hD])
  refine ⟨M,p,n,hj,hf,hp,hn,?_⟩
  intro x
  choose a ha using fun i => (M.snc.isCartier i).exists_stalk x
  refine hs x a n (fun i => (ha i).2) ?_
  intro k
  rw [hn,stalk_prod]
  classical
  suffices ∀ s : Finset (Fin M.n), (∏ i ∈ s, (M.V i ^ n k i).stalk x) =
      Ideal.span {∏ i ∈ s, a i ^ n k i} from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,ih,stalk_pow,(ha i).2,
      Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]

end Positive
