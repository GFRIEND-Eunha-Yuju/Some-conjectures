import ChartStep
import HiggsCoordinates
import AmpleRatios

/-! # Pointwise tests on the models used in §4.3

The positive exponent and the base line are fixed before any finite cover is
chosen. The point, grading and determinant test are allowed to vary with the
model. Existence of such a grading is a geometric hypothesis. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive

/-- On a smooth projective model, mixed ratio sections are equivalent to
bigness together with positive dimension. -/
theorem MixedSections.nonempty_iff {Y : SchFT ℂ} [Smooth Y.π] [IsProjective Y.π]
    [IsIntegral Y.X] (H : Y.X.Line) :
    Nonempty (MixedSections Y H) ↔ Big H ∧ 0 < dim Y.X := by
  have : IsProper Y.π := IsProjective.isProper Y.π
  constructor
  · rintro ⟨s⟩
    exact ⟨s.big,s.dim_pos⟩
  · rintro ⟨hb,hd⟩
    obtain ⟨A,ha⟩ := IsProjective.exists_isAmple Y.π
    obtain ⟨m,hm,he⟩ := hb.exists_eff_div A
    exact MixedSections.of_ample_twist hd hm ha he

namespace Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection
namespace Higgs
variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp ℂ} {D : Set X}
    {H : X.Line} {l n : ℕ}

/-- A full minor after adding rows, or immersion at a single point with
line tests for the kernel. For the last alternative, the exterior tests
are required only for a cofinal set of powers. -/
def ModelTest (π : X ⟶ Sp ℂ) (D : Set X) (H : X.Line) (l n : ℕ) : Prop :=
  ∃ (E : ModSh.{0,0,0} X.𝒪) (C : Grading (logCotangent π D) E),
    Approximable (C.weight ^ l / H) ∧
    ((∃ (r : ℕ) (B : ModSh.{0,0,0} X.𝒪) (g : C.source.Hom B),
      B.VBOfRank r ∧ C.rank = n+r ∧ Approximable B.detLine⁻¹ ∧
      ∃ (x : X) (v : Fin (n+r) → C.source x),
        LinearIndependent (X.Os x) (C.contraction.prod g x ∘ v)) ∨
     ((∃ x : X.pt ℂ, C.DetectsAt x) ∧
       (C.rank ≤ n ∨ LineSeparated C.contraction.ker.mod ∨
         ∀ A : X.Line, Big A → ∀ s : ℕ, 0 < s → ∃ t : ℕ, s ≤ t ∧
           ∃ L : X.Line, QEff (A / L ^ t) ∧
             ∃ f : (C.contraction.ker.mod.exterior (C.rank-n)).Hom L.toMod, f ≠ 0)))

theorem ModelTest.graded (h : ModelTest π D H l n) (hn : SNCN π D n) :
    GradedCriterion π D H l n := by
  obtain ⟨E,C,hw,hm⟩ := h
  rcases hm with ⟨r,B,g,hB,hr,hb,x,v,hi⟩ | ⟨⟨x,hi⟩,hk⟩
  · obtain ⟨hs,hk⟩ := KernelBound.of_augmented_minor C.contraction g C.vb hn.logCot hB hr hb v hi
    exact ⟨E,C,C.separates_of_stalk hn.logCot hs,hk,hw⟩
  · have hs := C.separates_of_point hn.logCot x hi
    refine ⟨E,C,hs,?_,hw⟩
    rcases hk with hr | hd | he
    · exact .of_coordinateWeak (.of_rank_le _ C.vb hn.logCot (C.surjective hs) hr)
    · exact .of_coordinateWeak (.of_surjection _ C.vb hn.logCot (C.surjective hs) hd)
    · exact .of_cofinal_exterior_tests he
end Higgs

variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R} {O : SchFT ℂ}
  {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}
  {B : Window J.source J.target X O.ratPt}

/-- Compactification-wise tests for an actual system of frames. -/
def ModelTests (B : Window J.source J.target X O.ratPt) (hf : IsCoveringMap f)
    (h : J.Laws f L) : Prop :=
  ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
    (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
  ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData), Y.π.SNC I →
    (∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) →
    ∃ (H : Y.X.Line) (l : ℕ), Big H ∧ 0 < l ∧
      ∀ (A : SchFT ℂ) [IrreducibleSpace A.X] (ρ : A ⟶ O) [IsFinite ρ.hom] [Etale ρ.hom]
        (Z : SchFT ℂ) [IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π]
        (w : A ⟶ Z) [IsOpenImmersion w.hom] (μ : Z ⟶ Y) [IsProjective μ.hom],
        DenseRange w.hom → w ≫ μ = ρ ≫ j → IsPullback ρ.hom w.hom j.hom μ.hom →
        ∀ P : Split μ (Set.range j.hom)ᶜ (AtlasArc B hf h j),
          Higgs.ModelTest (μ.hom ≫ Y.π) P.divisor (μ.hom.lineMap H) l (dim Z.X)

theorem ModelTests.graded [IrreducibleSpace O.X] (hd : 0 < topologicalKrullDim O.X)
    {hf : IsCoveringMap f} {h : J.Laws f L} (m : ModelTests B hf h) : GradedBound B hf h := by
  intro Y hsm hp hi j hj hdense ι hι I hs he
  obtain ⟨H,l,hH,hl,tests⟩ := m Y j hdense ι I hs he
  have hy : 0 < topologicalKrullDim Y.X := hd.trans_eq (etale_dim j)
  have : IsProper Y.π := IsProjective.isProper Y.π
  rw [← coe_dim Y.π] at hy
  have hpos : 0 < dim Y.X := by exact_mod_cast hy
  obtain ⟨sec⟩ := (MixedSections.nonempty_iff H).mpr ⟨hH,hpos⟩
  refine ⟨H,sec,l,hl,?_⟩
  intro A hA ρ hfin het Z hZ hsm' hp' w hw μ hμ hr hc pb P
  exact (tests A ρ Z w μ hr hc pb P).graded (Higgs.sncn_of_dim P.crossings)
end Active
end Positive
#print axioms Positive.MixedSections.nonempty_iff
#print axioms Positive.Active.Higgs.ModelTest.graded
#print axioms Positive.Active.ModelTests.graded
end
