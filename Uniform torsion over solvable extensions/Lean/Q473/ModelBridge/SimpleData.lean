import Q473.ModelBridge.GeometricFactors

/-! Simple rational factors before any choice of splitting field. The
division algebra acting on homology is the one containing the represented
integral endomorphisms. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety
open scoped TensorProduct
namespace Q473.ModelBridge

variable {K : Type} [Field K] {A : AbelianVariety K}

structure SimpleData (A : AbelianVariety K) where
  B : AbelianVariety (AlgebraicClosure K)
  simple : SimpleOverClosure B
  f : B.sections (CMBasePoint (AlgebraicClosure K)) →+
    A.sections (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))
  rep : RepresentedHom B A (Spec.map (CommRingCat.ofHom
    (algebraMap K (AlgebraicClosure K)))) f
  nonzero : f ≠ 0
  F : Type
  [field : Field F]
  [number : NumberField F]
  D : Type
  [division : DivisionRing D]
  [zeroChar : CharZero D]
  [algebra : Algebra F D]
  [finite : FiniteDimensional F D]
  s : ℕ
  square : Module.finrank F D = s ^ 2
  O : Type
  [orderRing : Ring O]
  act : O →+* AddMonoid.End (B.sections (CMBasePoint (AlgebraicClosure K)))
  faithful : Function.Injective act
  represented : ∀ r, RepresentedHom B B (𝟙 _) (act r)
  ι : O →+* D
  injective : Function.Injective ι
  den : ∀ x : D, ∃ n : ℕ, 0 < n ∧ ∃ r : O, ι r = (n : D) * x
  V : Type
  [additive : AddCommGroup V]
  [rational : Module ℚ V]
  [action : Module D V]
  [tower : IsScalarTower ℚ D V]
  [finiteV : FiniteDimensional D V]
  homology : Module.finrank ℚ V = 2 * B.dim

attribute [instance] SimpleData.field SimpleData.number SimpleData.division
  SimpleData.zeroChar SimpleData.algebra SimpleData.finite SimpleData.orderRing
  SimpleData.additive SimpleData.rational SimpleData.action SimpleData.tower
  SimpleData.finiteV

abbrev SimpleData.t (X : SimpleData A) := Module.finrank X.D X.V
abbrev SimpleData.d (X : SimpleData A) := Module.finrank ℚ X.F

theorem SimpleData.witness (X : SimpleData A) :
    FactorWitness A X.B.dim X.t X.s X.d :=
  FactorWitness.mk X.B X.simple rfl X.f X.rep X.nonzero X.F X.D X.O X.V
    X.act X.faithful X.represented X.ι X.injective X.den rfl X.square X.homology rfl

/-- Splitting over the embeddings of the centre, with one simple matrix
algebra for each embedding. No homology module occurs in this statement. -/
def SimpleData.AlgebraSplits (X : SimpleData A) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L],
    Nonempty ((L ⊗[ℚ] X.D) ≃ₐ[L] (Fin X.d → Matrix (Fin X.s) (Fin X.s) L))

/-- Rational homology of the isogeny decomposition. The action here is
over the original division algebras, before any field extension. -/
def RationalDecomposition (A : AbelianVariety K) {N σ : Type} [Fintype N]
    (M : σ → Matrix N N ℤ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (X : B → SimpleData A) (m : B → ℕ)
    (E : (N → ℚ) ≃ₗ[ℚ] (∀ b, Fin (m b) → (X b).V))
    (P : σ → ∀ b, Matrix (Fin (m b)) (Fin (m b)) (X b).D),
    (∀ b, (X b).AlgebraSplits) ∧
    ∀ a (v : N → ℚ) b i,
      E (((M a).map (fun z => (z : ℚ))).mulVec v) b i =
        ∑ j, P a b i j • E v b j

end Q473.ModelBridge
