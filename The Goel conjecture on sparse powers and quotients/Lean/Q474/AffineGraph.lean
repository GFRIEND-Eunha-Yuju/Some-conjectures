import Q474.GraphHeight
import Q474.Counter.AffinePair
import Q474.ProjectiveContact
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry (SNC Eff logCanonical)
namespace Q474
open scoped NumberField Classical
variable {K ι : Type} [Field K] [NumberField K] {T X : Scheme.{0}}
local instance groundNumberAffine : NumberField (ground K) := NumberField.of_module_finite K _
attribute [local instance] IsProjective.isProper

set_option maxHeartbeats 2300000 in
theorem affine_graph_bound [Fintype ι] [IsIntegral X] [IsAffine T] {π : X ⟶ Sp K} [IsProjective π] {e : T ⟶ X} [IsOpenImmersion e] {U : T.Opens}
    {u : U.toScheme ⟶ Sp K} {M : Resolution.Model u}
    [IsIntegral M.Y] {p : M.Y ⟶ X} [IsSeparated p] [IsProjective (p ≫ π)] [Smooth (p ≫ π)]
    (hr : M.Resolves (U.ι ≫ e) π p)
    {β : ι → Type} [∀ i, Fintype (β i)] {φ : ∀ i, T ⟶ PSpace (β i)}
    {Φ : ∀ i, M.Y ⟶ PSpace (β i)} (hφ : ∀ i, M.j ≫ Φ i = U.ι ≫ φ i)
    {a : ∀ i, β i → T.Raw} (ha : ∀ i, PSpace.HasCoords (φ i) (a i))
    {B D : Set M.Y} (hB : SNC (p ≫ π) B) (hD : SNC (p ≫ π) D)
    (l : ℕ) (eff : Eff (logCanonical (p ≫ π) B ^ l * logCanonical (p ≫ π) D /
      ∏ i, (Φ i).lineMap (PSpace.O1 (β i))))
    (bir : OAI.NumberTheory.Vojta.Geometry.Birat p)
    {κ : Type} [Fintype κ] (L : X.Line) (hb : OAI.NumberTheory.Vojta.Geometry.Big L)
    (t : κ → X.Raw) (ht : L.Generates t)
    (ε : ℚ) (he : 0 < ε) 
    {n : ℕ} (E : Fin n → Set T) (f : Fin n → Γ(T, ⊤))
    (h₁ : B ⊆ p ⁻¹' (Set.range e)ᶜ)
    (h₂ : D ⊆ p ⁻¹' ((Set.range e)ᶜ ∪ ⋃ i, e '' E i))
    (hz : ∀ (F : Type) [Field F] (z : T.pt F) (i : Fin n), z.support ∈ E i →
      (T.isoSpec.hom.pt z).toRingHom (f i) = 0)
    (test : FinPlace (ground K) → T.pt (ground K) → Prop)
    (hlocal : ∀ b : Γ(T, ⊤), ∀ᶠ v in cofinite, ∀ z, test v z →
      v.valuation (ground K) ((T.isoSpec.hom.pt z).toRingHom b) ≤ 1) :
    ∃ (C : ℤ) (Z : Set T) (V₀ : Finset (FinPlace (ground K))),
      0 < C ∧ IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ x : T.pt K, (e ≫ π).pt x = Sp.pt (RingHom.id K) → x.support ∉ Z →
      ∀ (V : Finset (FinPlace (ground K))), V₀ ⊆ V → ∀ (m : ℕ), 0 < m →
        let z := x.map (algebraMap K (ground K))
        let v := fun i => (T.isoSpec.hom.pt z).toRingHom (f i)
        ∀ hv : ∀ i, v i ≠ 0,
        (∀ w : FinPlace (ground K), w ∉ V → w.valuation (ground K) (m : ground K) = 1 →
          test w z) →
        (∑ i, projectiveHeight (fun j => x.eval (a i j))) ≤
          radical (Counter.radicalPlaces V m v hv) v +
          (((l : ℝ) + 1) * (Real.log m + (∑ w ∈ V, primeWeight w) +
            (normalizedLogDiscriminant (ground K) + (ε : ℝ) *
              projectiveHeight (fun i => x.eval (e.rawMap (t i))))) + C) := by
  obtain ⟨first,second,C,Z,_,_,_,hC,hZ,hn,h⟩ :=
    graph_height_bound hr hφ ha hB hD l eff bir L hb t ht ε he ∅
  obtain ⟨V₀,hv₀⟩ := Counter.affine_pair π p e first second E f h₁ h₂ hz test hlocal
  refine ⟨C,Z,V₀,hC,hZ,hn,?_⟩
  intro x hx hxZ V hV m hm z v hv htst
  obtain ⟨y,hp,_,_,_,bound⟩ := h x hx hxZ
  have heq : p.pt (y.map (algebraMap K (ground K))) = e.pt z := by
    dsimp [z]
    rw [Scheme.pt.pt_map, Scheme.pt.pt_map, hp]
  refine bound V m hm v hv ?_ ?_
  · intro w hw hu
    exact (hv₀ w (fun a => hw (hV a)) _ _ heq (htst w hw hu)).1
  · intro w hw hu
    exact (hv₀ w (fun a => hw (hV a)) _ _ heq (htst w hw hu)).2

end Q474
