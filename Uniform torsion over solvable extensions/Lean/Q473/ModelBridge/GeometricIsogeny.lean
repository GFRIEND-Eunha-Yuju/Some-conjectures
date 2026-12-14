import Q473.ModelBridge.GeometricBlocks
import Q473.ModelBridge.SimpleIntegral
import Q473.ModelBridge.OrderDivision
import Q473.ModelBridge.DivisionSplit
import Q473.ModelBridge.UniversalTori
import Q473.Main.GeometricInputs

/-! Passage from a geometric isogeny decomposition to the rational
simple factors used in the Betti comparison. -/

noncomputable section
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge Q473.Division

/-- The integral matrices on the torus extend to the division algebra of
quasi-endomorphisms. Splitting that algebra supplies the centre and the
matrix size of every simple component. -/
theorem simpleCoordinates_of_tori {L : Type} [Field L] [IsAlgClosed L]
    {ι : L →+* ℂ} (T : GroundTori ι) (B : AbelianVariety L) (hs : SimpleOverClosure B)
    (simple : SimpleQuasiInverse L) : Nonempty (SimpleCoordinates B) := by
  have inv := simpleOrder_inverse B simple hs
  obtain ⟨hne, hfree, hfin, ⟨ρ⟩⟩ :=
    simpleIntegral T B hs.1 (simpleOrder B) (fun r => r.property) inv
  obtain ⟨D, division, zeroChar, finite, embed, hinj, den⟩ :=
    orderDivision ↥(simpleOrder B) ⟨hfree, hfin⟩ inv
  obtain ⟨φ, _⟩ := extend_order_action embed hinj den (simpleMatrixAction ρ)
  obtain ⟨F, field, number, algebra, finiteF, s, square, splits⟩ := divisionSplit D
  exact ⟨{
    D := D
    embed := embed
    injective := hinj
    den := den
    action := φ
    F := F
    s := s
    square := square
    splits := splits }⟩

variable {K : Type} [Field K] {A : AbelianVariety K}
    {P : AbelianVariety (AlgebraicClosure K)}

theorem isogenyFactors_of_geometric (s : GeometricIsogenyFactors A P)
    (simple : SimpleQuasiInverse (AlgebraicClosure K))
    {ι : AlgebraicClosure K →+* ℂ} (T : GroundTori ι) :
    Nonempty (IsogenyFactors A P) := by
  exact ⟨s.toIsogenyFactors fun b => Classical.choice
    (simpleCoordinates_of_tori T (s.X b).B (s.X b).simple simple)⟩

theorem isogenyDecomposition_of_geometric (uniform : GeometricUniformisation)
    (simple : ∀ (K : Type) [Field K] [NumberField K], SimpleQuasiInverse (AlgebraicClosure K))
    (h : GeometricIsogenyDecomposition) : Q473.Main.IsogenyDecomposition := by
  intro K _ _ A P
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let ι : AlgebraicClosure K →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨T⟩ := uniform.tori ι
  obtain ⟨s⟩ := h A P
  exact isogenyFactors_of_geometric s (simple K) T

end Q473.ModelBridge
