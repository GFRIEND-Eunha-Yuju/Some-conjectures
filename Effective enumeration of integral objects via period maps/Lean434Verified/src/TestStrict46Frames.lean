import TestStrict46NoCover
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
namespace Positive.TheoremSix.Isolated.Strict46
open CategoryTheory.Limits Frame44 Whole Part.Arrows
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

section Double
variable {Y : SchFT ℂ} {q : Y ⟶ model A.N.π}
    (e : pullback (source E) q ≅ pullback (target E) q)
    (C : AtlasAction B A.q A.N.π)

/-- On the actual double pullbacks, over the arrow coordinate, compatible
with the modification isomorphism. The inverse restricts to the *given*
algebraic identification; no replacement of the frame cover is allowed. -/
def Double : Prop :=
  ∃ (D : AtlasAction B (q.hom ≫ A.q) Y.π)
      (ι : pullback B.t (q.hom ≫ A.q) ≅ pullback B.s (q.hom ≫ A.q)),
    D.Equivariant C q.hom ∧ Extends E e D ∧
    ι.hom ≫ pullback.fst B.s (q.hom ≫ A.q) = pullback.fst B.t (q.hom ≫ A.q) ∧
    ι.hom ≫ pullback.snd B.s (q.hom ≫ A.q) = D.act ∧
    ι.hom ≫ down B.s A.q q.hom = down B.t A.q q.hom ≫ (modificationIso C).hom ∧
    leftFrame E q ≫ ι.inv = e.hom.hom ≫ (toFrame E q).hom ∧
    (toFrame E q).hom ≫ ι.hom = e.inv.hom ≫ leftFrame E q

theorem double [Etale q.hom] [IsFinite q.hom]
    (he : e.hom ≫ pullback.fst (target E) q = pullback.fst (source E) q)
    (Q : PairResolution E) (laws : SchemeLaws Q e he) : Double E e C := by
  obtain ⟨D,eq,ex,hb⟩ := strict_over E e he Q laws C
  have := cover_iso E e he C D eq hb
  have r := recovered E e he D hb
  refine ⟨D,asIso (coverMap D),eq,ex,pullback.lift_fst ..,pullback.lift_snd ..,
    cover_square C D eq,?_,?_⟩
  · rw [← r,Category.assoc,Category.assoc,asIso_inv,IsIso.hom_inv_id,Category.comp_id]
  · rw [← r,← Category.assoc e.inv.hom,← SFT.comp_hom,e.inv_hom_id]
    exact (Category.id_comp _).symm
end Double

section Total
variable {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace (M ≃ₗ[ℝ] M)]
    {L : Type} {U : L → Set (model A.N.π).ratPt}
    {tr : L → L → (model A.N.π).ratPt → (M ≃ₗ[ℝ] M)}
    {c : L → L → (model E.T.π).ratPt → (M ≃ₗ[ℝ] M)} (F : Frames (nerve E) U tr c)

/-- The same reductions, now with strict isomorphisms on the two atlas
pullbacks in addition to the resolved tests and the zero summand. -/
def StrictReductions (C : AtlasAction B A.q A.N.π) (Q : PairResolution E) (Z : Atlas (Sp ℂ)) : Prop :=
  ∀ {K : Type} [Finite K] {k : K → ℕ} (T : (a : K) → Fin (k a) → F.H) (m : ℕ)
    (S : Set F.H), S.Finite → ∃ φ : FiniteImage F.H, BoundaryReduction T m S φ ∧
      letI : TopologicalSpace φ.carrier := ⊥
      ∃ B : Algebraic F φ, Double E B.iso C ∧ SumCover B.iso Z.s Z.t ∧ SchemeLaws Q B.iso B.fst ∧
        TotalLaws Q B.iso Z ∧
        Nonempty (FibreAction E B.q (modelArrow B.Z (source E).pt (target E).pt
          (fun i j r ↦ φ.map (F.C.ar i j r)) B.d))

theorem strict_reductions (C : AtlasAction B A.q A.N.π) (Q : PairResolution E)
    (Z : Atlas (Sp ℂ)) (h : TotalReductions E F Q Z) : StrictReductions E F C Q Z := by
  intro K _ k T m S hS
  obtain ⟨φ,hφ,hB⟩ := h T m S hS
  refine ⟨φ,hφ,?_⟩
  let : TopologicalSpace φ.carrier := ⊥
  obtain ⟨G,sum,laws,tot,fib⟩ := hB
  have := G.finite
  have := G.etale
  exact ⟨G,double E G.iso C G.fst Q laws,sum,laws,tot,fib⟩
end Total

/-- One modification action for all ranks, words and finite quotients. -/
def StrictWhole (E : A.Arrows) (D : Data W) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)
    (Γ : Subgroup (W ≃ₗ[ℝ] W)) (hΓ : Γ ≤ realIsometries D.Q)
    (period : J.obj.ratPt → Set (D.Domain b)) (Z : Atlas (Sp ℂ)) : Prop :=
  ∃ C : AtlasAction B A.q A.N.π, comparison E ≫ C.act = E.u ∧
    leftComparison E = comparison E ≫ (modificationIso C).hom ∧
  ∃ H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x, E.Transitions H ∧
    (∀ i (g : Γ), ChartHorizontal (patch H i) (branch H i g) ∧
      ChartImmersion (patch H i) (branch H i g) ∧
      ChartImmersion (patch H i ∩ A.W) (branch H i g)) ∧
    ∃ Q : PairResolution E, ∀ n : ℕ,
      letI : TopologicalSpace (Block W n ≃ₗ[ℝ] Block W n) := ⊥
      ∃ F : AtlasFrames E n H, StrictReductions E F C Q Z

/-- The alternative is independent of the finite quotients. Even the
source map on *any* finite étale surjective cover would be impossible. -/
def Failure : Prop :=
  Obstruction E ∧ 1 < topologicalKrullDim B.U ∧
    ∀ {Y : SchFT ℂ} (q : Y ⟶ model A.N.π) [Etale q.hom] [IsFinite q.hom] [Surjective q.hom],
      ¬ ∃ b : pullback B.t (q.hom ≫ A.q) ⟶ Y.X,
        b ≫ q.hom ≫ A.q = pullback.fst B.t (q.hom ≫ A.q) ≫ B.s

theorem from_whole45 {Z : Atlas (Sp ℂ)} (h : Whole45 E D b Γ hΓ period Z) :
    StrictWhole E D b Γ hΓ period Z ∨ Failure E := by
  obtain ⟨H,tr,ch,Q,k⟩ := h
  rcases strict_or_obstruction E Q with ⟨C,hC⟩ | bad
  · refine .inl ⟨C,hC,left_eq E C,H,tr,ch,Q,?_⟩
    intro n
    let : TopologicalSpace (Block W n ≃ₗ[ℝ] Block W n) := ⊥
    obtain ⟨F,r⟩ := k n
    exact ⟨F,strict_reductions E F C Q Z r⟩
  · exact .inr ⟨bad,obstruction_dim E bad,fun q _ _ _ ↦ no_cover E (q := q) bad⟩

theorem strict_curve {Z : Atlas (Sp ℂ)} (h : Whole45 E D b Γ hΓ period Z)
    (dim : topologicalKrullDim B.U ≤ 1) : StrictWhole E D b Γ hΓ period Z :=
  (from_whole45 E h).resolve_right (fun bad ↦ (not_lt_of_ge dim) bad.2.1)
end Positive.TheoremSix.Isolated.Strict46
