import Q474.SNCBound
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
local instance groundNumberGraph : NumberField (ground K) := NumberField.of_module_finite K _
attribute [local instance] IsProjective.isProper

set_option maxHeartbeats 2300000 in
theorem graph_bound [Fintype ι] {π : X ⟶ Sp K} {e : T ⟶ X} {U : T.Opens}
    {u : U.toScheme ⟶ Sp K} {M : Resolution.Model u}
    [IsIntegral M.Y] {p : M.Y ⟶ X} [IsProjective (p ≫ π)] [Smooth (p ≫ π)]
    (hr : M.Resolves (U.ι ≫ e) π p)
    {β : ι → Type} [∀ i, Fintype (β i)] {φ : ∀ i, T ⟶ PSpace (β i)}
    {Φ : ∀ i, M.Y ⟶ PSpace (β i)} (hφ : ∀ i, M.j ≫ Φ i = U.ι ≫ φ i)
    {a : ∀ i, β i → T.Raw} (ha : ∀ i, PSpace.HasCoords (φ i) (a i))
    {B D : Set M.Y} (hB : SNC (p ≫ π) B) (hD : SNC (p ≫ π) D)
    (l : ℕ) (eff : Eff (logCanonical (p ≫ π) B ^ l * logCanonical (p ≫ π) D /
      ∏ i, (Φ i).lineMap (PSpace.O1 (β i))))
    (A : M.Y.Modules) (line : IsLine A) (big : Big (p ≫ π) A) (G : Presentation A)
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
            (normalizedLogDiscriminant (ground K) + (ε : ℝ) * G.height y)) + C) := by
  obtain ⟨first,second,hs,hf,hg⟩ := homogeneous_pair (p ≫ π) B D hB.isClosed hD.isClosed S
  obtain ⟨s,hreg,y₀,hy₀⟩ := eff
  have hne := (hreg y₀).atGen_ne_zero hy₀
  obtain ⟨C,Z,W,hC,hZ,hz,hW,hw,bound⟩ := snc_bound (p ≫ π) B D hB hD A line big G
    first second ε he (fun i => (Φ i).lineMap (PSpace.O1 (β i))) β
    (fun i j => (Φ i).rawMap (PSpace.X j)) (fun i => PSpace.generates_pull_X (Φ i)) l s hreg
  obtain ⟨F,hF,hn,lift⟩ := Geometry.graph_point_lift hr hφ ha hB hD hZ hz hW hw hreg hne
  refine ⟨first,second,C,F,hs,hf,hg,hC,hF,hn,?_⟩
  intro x hx h
  obtain ⟨y,hp,hy,h₁,h₂,hb,hd,hu,coord⟩ := lift x h
  have hk := hy.trans hx
  refine ⟨y,hp,hk,hb,hd,?_⟩
  intro V m hm n v hv h₃ h₄
  have hbnd := bound (groundPoint y hk) (by rwa [ground_support]) (by rwa [ground_support])
    (by rwa [ground_support]) (by rwa [ground_support]) ((ground_nonzero y hk s).mpr hu)
    V m hm v hv h₃ h₄
  have heq (i : ι) : projectiveHeight (fun j => (Comparison.schemePoint
      (groundPoint y hk)).eval ((Φ i).rawMap (PSpace.X j))) =
      projectiveHeight (fun j => x.eval (a i j)) := by
    rw [ground_height y hk (fun j => (Φ i).rawMap (PSpace.X j))]
    obtain ⟨c,hc,hc'⟩ := coord i
    simp_rw [← hc']
    exact (projectiveHeight_mul (Set.finite_range _) hc).symm
  have hG : G.height (Comparison.schemePoint (groundPoint y hk)) = G.height y :=
    G.height_map y (algebraMap K (ground K))
  simp_rw [heq,hG] at hbnd
  exact hbnd

end Q474
