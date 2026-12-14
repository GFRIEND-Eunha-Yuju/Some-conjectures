import Q473.ModelBridge.CMField
import Q473.ModelBridge.Geometry

/-! The factor in the decomposition maps nontrivially to the given variety.
The integral order acts by represented endomorphisms of the simple factor.
No restriction on CM occurs in the decomposition input. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety
namespace Q473.ModelBridge

variable {K : Type} [Field K]

/-- The simple isogeny factor and its division algebra of quasi-endomorphisms. -/
inductive FactorWitness (A : AbelianVariety K) (g t s d : ℕ) : Prop where
  | mk (B : AbelianVariety (AlgebraicClosure K)) (simple : SimpleOverClosure B)
      (hdim : B.dim = g)
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+
        A.sections (Over.mk (Spec.map (CommRingCat.ofHom
          (algebraMap K (AlgebraicClosure K))))))
      (rep : RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f) (nonzero : f ≠ 0)
      (F D O V : Type) [Field F] [NumberField F] [DivisionRing D] [CharZero D]
      [Algebra F D] [FiniteDimensional F D] [Ring O]
      (act : O →+* AddMonoid.End (B.sections (CMBasePoint (AlgebraicClosure K))))
      (faithful : Function.Injective act)
      (geom : ∀ r, RepresentedHom B B (𝟙 _) (act r))
      (ι : O →+* D) (hι : Function.Injective ι)
      (den : ∀ x : D, ∃ n : ℕ, 0 < n ∧ ∃ r : O, ι r = (n : D) * x)
      [AddCommGroup V] [Module ℚ V] [Module D V] [IsScalarTower ℚ D V]
      [FiniteDimensional D V]
      (hc : Module.finrank ℚ F = d) (hs : Module.finrank F D = s ^ 2)
      (hv : Module.finrank ℚ V = 2 * g) (ht : Module.finrank D V = t)

theorem FactorWitness.noCM {A : AbelianVariety K} {g t s d : ℕ}
    (w : FactorWitness A g t s d) (h : NoGeometricCMFactor A) :
    SimpleHomology g t s d := by
  cases w with
  | mk B simple hdim f rep nonzero F D O V act faithful geom ι hι den hc hs hv ht =>
    refine SimpleHomology.mk F D V (hdim ▸ simple.1) hc hs hv
      ((Module.finBasisOfFinrankEq D V ht).equivFun.restrictScalars ℚ) ?_
    intro E _ _ degree j _
    have hdeg : Module.finrank ℚ E = 2 * B.dim := by rw [hdim, degree]
    exact nonzero (h B (simpleCM_of_field simple act faithful geom ι hι den j hdeg) f rep)

/-- Poincare decomposition with the split action on each power.
The rows in a block correspond to the factors of that power. -/
def SplitHomology (A : AbelianVariety K) {N σ : Type} [Fintype N]
    (M : σ → Matrix N N ℤ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L],
    ∃ (B : Type) (_ : Fintype B) (g t s d m : B → ℕ)
      (e : (N → L) ≃ₗ[L]
        (∀ b, Fin (t b) → Fin (m b) → Matrix (Fin (s b)) (Fin (s b)) L))
      (D : σ → ∀ b, Matrix (Fin (m b)) (Fin (m b)) (Matrix (Fin (s b)) (Fin (s b)) L)),
      (∀ b, FactorWitness A (g b) (t b) (s b) (d b)) ∧
      ∀ a (v : N → L) b u i,
        e (((M a).map (fun z => (z : L))).mulVec v) b u i =
          ∑ j, D a b i j * e v b u j

/-- This is the interface to both the prime and the depth argument. -/
theorem SplitHomology.regular {A : AbelianVariety K} {N σ : Type} [Fintype N]
    {M : σ → Matrix N N ℤ} (hs : SplitHomology A M)
    (h : NoGeometricCMFactor A) : RegularGenerators M := by
  apply GeometricFactors.regular
  intro L _ _ _
  obtain ⟨B, finB, g, t, s, d, m, e, D, hw, hact⟩ := hs L
  exact ⟨B, finB, g, t, s, d, m, e, D, fun b => (hw b).noCM h, hact⟩

end Q473.ModelBridge
