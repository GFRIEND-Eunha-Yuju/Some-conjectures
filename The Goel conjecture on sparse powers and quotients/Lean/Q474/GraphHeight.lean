import Q474.PullError
import Q474.ProjectiveContact
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry (SNC Eff logCanonical)
namespace Q474
open scoped NumberField Classical
variable {K ι : Type} [Field K] [NumberField K] {T X : Scheme.{0}}
local instance groundNumberGraphHeight : NumberField (ground K) := NumberField.of_module_finite K _
attribute [local instance] IsProjective.isProper

set_option maxHeartbeats 2300000 in
theorem graph_height_bound [Fintype ι] [IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] {e : T ⟶ X} {U : T.Opens}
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
    (ε : ℚ) (he : 0 < ε) (S : Finset (FinPlace K)) :
    ∃ (first : Solvers.Homogeneous (p ≫ π) B) (second : Solvers.Homogeneous (p ≫ π) D)
      (C : ℤ) (Z : Set T), first.embedding = second.embedding ∧ first.S = S ∧
      second.S = S ∧ 0 < C ∧ IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ x : T.pt K, (e ≫ π).pt x = Sp.pt (RingHom.id K) → x.support ∉ Z →
        ∃ y : M.Y.pt K, p.pt y = e.pt x ∧ (p ≫ π).pt y = Sp.pt (RingHom.id K) ∧
        y.support ∉ B ∧ y.support ∉ D ∧
        ∀ (V : Finset (FinPlace (ground K))) (m : ℕ), 0 < m →
        ∀ {n : ℕ} (v : Fin n → ground K) (hv : ∀ i, v i ≠ 0),
        (∀ w : FinPlace (ground K), w ∉ V → w.valuation (ground K) (m : ground K) = 1 →
          ¬ first.hit (y.map (algebraMap K (ground K))) w) →
        (∀ w : FinPlace (ground K), w ∉ V → w.valuation (ground K) (m : ground K) = 1 →
          second.hit (y.map (algebraMap K (ground K))) w →
            w.valuation (ground K) (∏ i, v i) < 1) →
        (∑ i, projectiveHeight (fun j => x.eval (a i j))) ≤
          radical (Counter.radicalPlaces V m v hv) v +
          (((l : ℝ) + 1) * (Real.log m + (∑ w ∈ V, primeWeight w) +
            (normalizedLogDiscriminant (ground K) + (ε : ℝ) * projectiveHeight (fun i => x.eval (e.rawMap (t i))))) + C) := by
  obtain ⟨A,G,line,big,hG⟩ := pull_error π p bir L hb t ht
  obtain ⟨first,second,C,Z,hs,hf,hg,hC,hZ,hn,h⟩ :=
    graph_bound hr hφ ha hB hD l eff A line big G ε he S
  refine ⟨first,second,C,Z,hs,hf,hg,hC,hZ,hn,?_⟩
  intro x hx hxZ
  obtain ⟨y,hp,hy,h₁,h₂,h₃⟩ := h x hx hxZ
  refine ⟨y,hp,hy,h₁,h₂,?_⟩
  rw [hG y, hp] at h₃
  simp only [Scheme.pt.eval_pt] at h₃
  exact h₃

end Q474
