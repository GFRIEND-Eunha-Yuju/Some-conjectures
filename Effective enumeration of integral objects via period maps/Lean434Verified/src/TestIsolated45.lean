import TestIsolatedTotal45
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Frame44
open NodeCharts FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp} {period : J.obj.ratPt → Set (D.Domain b)}
    (E : A.Arrows)

section Zero
open CategoryTheory.Limits
variable (S : Split I)

theorem zero_sat : B.s ⁻¹' range S.zeroInc.hom = B.t ⁻¹' range S.zeroInc.hom := by
  change B.s ⁻¹' range S.zero.ι = B.t ⁻¹' range S.zero.ι
  rw [S.zero.range_ι]
  exact congrArg (fun U : B.R.Opens ↦ (U : Set B.R)) S.satZero

local instance zero_op : IsOpenImmersion S.zeroInc.hom := inferInstanceAs (IsOpenImmersion S.zero.ι)

abbrev zeroAtlas := RestrictedAtlas.atlas I S.zeroInc (zero_sat S)
abbrev zeroArrow := RestrictedAtlas.map I S.zeroInc (zero_sat S)

theorem zero_squares : zeroArrow S ≫ B.s = (zeroAtlas S).s ≫ S.zeroInc.hom ∧
    zeroArrow S ≫ B.t = (zeroAtlas S).t ≫ S.zeroInc.hom :=
  ⟨(RestrictedAtlas.source_isPullback I S.zeroInc (zero_sat S)).w,
    (RestrictedAtlas.target I S.zeroInc (zero_sat S)).w⟩

/-- `A.q` on the positive summand, the original inclusion on the zero
summand. Both arrow legs commute over the *original* node. -/
theorem total_squares {A : Part S.complex J (S.inc ≫ f) hp} (E : A.Arrows) :
    let q := coprod.desc (A.q ≫ S.inc.hom) S.zeroInc.hom
    let d := coprod.desc (E.d ≫ S.arrow) (zeroArrow S)
    coprod.map E.u (zeroAtlas S).s ≫ q = d ≫ B.s ∧
    coprod.map E.v (zeroAtlas S).t ≫ q = d ≫ B.t := by
  intro q d
  have us : S.arrow ≫ B.s = S.atlas.s ≫ S.inc.hom := (RestrictedAtlas.source_isPullback I S.e S.sat).w
  have ut : S.arrow ≫ B.t = S.atlas.t ≫ S.inc.hom := (RestrictedAtlas.target I S.e S.sat).w
  constructor
  · apply coprod.hom_ext
    · simp [q,d,us,← Category.assoc E.u A.q,E.left]
    · simp [q,d,(zero_squares S).1]
  · apply coprod.hom_ext
    · simp [q,d,ut,← Category.assoc E.v A.q,E.right]
    · simp [q,d,(zero_squares S).2]
end Zero

section Total
variable {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace (M ≃ₗ[ℝ] M)]
    {L : Type} {U : L → Set (model A.N.π).ratPt}
    {tr : L → L → (model A.N.π).ratPt → (M ≃ₗ[ℝ] M)}
    {c : L → L → (model E.T.π).ratPt → (M ≃ₗ[ℝ] M)} (F : Frames (nerve E) U tr c)

/-- The same algebraic model gives the comparison on the coproduct and
transport of continuous sections on the full fibres of the modification. -/
def TotalReductions (Q : PairResolution E) (Z : Atlas (Sp ℂ)) : Prop :=
  ∀ {K : Type} [Finite K] {k : K → ℕ} (T : (a : K) → Fin (k a) → F.H) (m : ℕ)
    (S : Set F.H), S.Finite → ∃ φ : FiniteImage F.H, BoundaryReduction T m S φ ∧
      letI : TopologicalSpace φ.carrier := ⊥
      ∃ B : Algebraic F φ, SumCover B.iso Z.s Z.t ∧ SchemeLaws Q B.iso B.fst ∧
        TotalLaws Q B.iso Z ∧
        Nonempty (FibreAction E B.q (modelArrow B.Z (source E).pt (target E).pt
          (fun i j r ↦ φ.map (F.C.ar i j r)) B.d))

theorem total_reductions (Q : PairResolution E) (Z : Atlas (Sp ℂ)) (h : Reductions F) :
    TotalReductions E F Q Z := by
  intro K _ k T m S hS
  obtain ⟨φ,hφ,hB⟩ := h T m S hS
  refine ⟨φ,hφ,?_⟩
  let : TopologicalSpace φ.carrier := ⊥
  obtain ⟨B⟩ := hB
  have := B.finite
  have := B.etale
  have := B.onto
  have laws := scheme_laws Q B.iso B.fst B.laws B.snd
  exact ⟨B,sum_cover B.iso B.fst Z.s Z.t,laws,total_laws Z laws,
    fibre_action E B.laws B.inv⟩
end Total

/-- Work on the entire modification with the identity cover on `Z`. `A.W`
appears only in the rank statements, never in the base of the finite étale model. -/
def Whole45 (E : A.Arrows) (D : Data W) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)
    (Γ : Subgroup (W ≃ₗ[ℝ] W)) (hΓ : Γ ≤ realIsometries D.Q)
    (period : J.obj.ratPt → Set (D.Domain b)) (Z : Atlas (Sp ℂ)) : Prop :=
  ∃ H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x, E.Transitions H ∧
    (∀ i (g : Γ), ChartHorizontal (patch H i) (branch H i g) ∧
      ChartImmersion (patch H i) (branch H i g) ∧
      ChartImmersion (patch H i ∩ A.W) (branch H i g)) ∧
    ∃ Q : PairResolution E, ∀ n : ℕ,
      letI : TopologicalSpace (Block W n ≃ₗ[ℝ] Block W n) := ⊥
      ∃ F : AtlasFrames E n H, TotalReductions E F Q Z

/-- No new linear, rank, finiteness-of-orbits or groupoid input. -/
theorem whole45 [IsAffine R.U] [Countable Γ] [IsFinite f.hom] (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (global : E.Global D b Γ hΓ period) (Z : Atlas (Sp ℂ)) : Whole45 E D b Γ hΓ period Z := by
  obtain ⟨H,_,_,tr,_⟩ := global
  have : IsAffine B.U := isAffine_of_isAffineHom f.hom
  obtain ⟨Q⟩ := resolve_pairs E
  refine ⟨H,tr,NodeEnd.branch_charts A hf H,Q,?_⟩
  intro n
  let : TopologicalSpace (Block W n ≃ₗ[ℝ] Block W n) := ⊥
  have : DiscreteTopology (Block W n ≃ₗ[ℝ] Block W n) := ⟨rfl⟩
  have : Smooth (model A.N.π).π := inferInstanceAs (Smooth A.N.π)
  have := finiteDimensional_real b
  obtain ⟨F⟩ := construct E n tr
  exact ⟨F,total_reductions E F Q Z F.reductions⟩

/-- Starting with the resolution over the smooth locus: construct the actual
modification, resolved arrows, and the common family of finite frame covers. -/
theorem isolated_frames45 [IsAffine R.U] [Countable Γ]
    (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over))
    (I : ComplexAtlas B) [AlgebraicGeometry.IsReduced I.obj.X]
    (f : I.obj ⟶ J.obj) [IsFinite f.hom] (l : B.R ⟶ R.R)
    (hu : l ≫ R.s = B.s ≫ f.hom) (hv : l ≫ R.t = B.t ≫ f.hom) :
    ∃ S : Split I, Pure.AfterResolution D b Γ hΓ (period ∘ (S.zeroInc ≫ f).pt) ∧
      ∃ (A : Part S.complex J (S.inc ≫ f) hp) (E : A.Arrows),
        S.atlas.s ⁻¹ᵁ A.U = S.atlas.t ⁻¹ᵁ A.U ∧ IsOpen A.W ∧ Dense A.W ∧
        Dense (interior {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y}) ∧
        Whole45 E D b Γ hΓ period (zeroAtlas S) := by
  obtain ⟨S,hzero,A,E,sat,_,rank,_,_,g⟩ :=
    isolated_nodes_on_smooth_locus hp dim hf ha hl I f l hu hv
  have : IsFinite (S.inc ≫ f).hom := inferInstanceAs (IsFinite (S.e.hom ≫ f.hom))
  exact ⟨S,hzero,A,E,sat,(A.fibres hf).1,(A.fibres hf).2.1,rank,whole45 E hf g (zeroAtlas S)⟩

/-- One comparison, uniform in the finite reduced nodes. The datum over the
original dense open need not extend to the entire smooth locus a priori. -/
theorem frames_of_modification {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X}
    [IsOpenImmersion i] {L : Resolution.Model (i ≫ J.reduced.obj.π)}
    {r : L.Y ⟶ J.reduced.obj.X} [IsAffine R.U] [Countable Γ]
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ∃ C : Comparison J hr, ∀ {B : Atlas (Sp ℂ)} (I : ComplexAtlas B)
      [AlgebraicGeometry.IsReduced I.obj.X] (f : I.obj ⟶ J.obj) [IsFinite f.hom]
      (l : B.R ⟶ R.R), l ≫ R.s = B.s ≫ f.hom → l ≫ R.t = B.t ≫ f.hom →
      ∃ S : Split I, Pure.AfterResolution D b Γ hΓ (period ∘ (S.zeroInc ≫ f).pt) ∧
        ∃ (A : Part S.complex J (S.inc ≫ f) C.hp) (E : A.Arrows),
          S.atlas.s ⁻¹ᵁ A.U = S.atlas.t ⁻¹ᵁ A.U ∧ IsOpen A.W ∧ Dense A.W ∧
          (∀ d, (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d}).Finite ∧
            _root_.IsDiscrete (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d})) ∧
          Dense (interior {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y}) ∧
          (0 < topologicalKrullDim B.U →
            ∃ y ∈ A.W, FullAt D b Γ hΓ (period ∘ A.toAtlas) y) ∧
          Dense (interior {z | E.Matched D b Γ hΓ period z}) ∧ Whole45 E D b Γ hΓ period (zeroAtlas S) := by
  obtain ⟨C,nodes⟩ := isolated_nodes_global_of_modification hr hi dim hf ha hl
  refine ⟨C,?_⟩
  intro B I _ f _ l hu hv
  obtain ⟨S,hzero,A,E,sat,fin,rank,pos,matched,g⟩ := nodes I f l hu hv
  have : IsFinite (S.inc ≫ f).hom := inferInstanceAs (IsFinite (S.e.hom ≫ f.hom))
  exact ⟨S,hzero,A,E,sat,(A.fibres hf).1,(A.fibres hf).2.1,fin,rank,pos,matched,whole45 E hf g (zeroAtlas S)⟩

#print axioms resolve_pairs
#print axioms PairResolution.triangles
#print axioms unit_endpoint
#print axioms scheme_laws
#print axioms total_laws
#print axioms Acts.unique
#print axioms total_squares
#print axioms total_reductions
#print axioms fibre_action
#print axioms sum_cover
#print axioms frames_of_modification
#print axioms isolated_frames45
#print axioms iso_on_tests
#print axioms ArrowLaws44.lift_comp
#print axioms Leg.active
end Positive.TheoremSix.Isolated.Frame44
