import Q474.Counter.SupportComplete
import Q474.Geometry.GraphTupleSemi
import Q474.Geometry.PrimeSearch
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data
set_option synthInstance.maxSize 6000
variable {K α : Type} [Field K] [Fintype α] {k m n : ℕ}

abbrev ChartColumns (K : Type) (s : Shape) [Field K] :=
  Σ a : ℕ, Fin a → MvPolynomial (Fin s.n) K

abbrev AtlasCode (U Y : SchFT K) (r : (Bool × Option α) ≃ Fin k)
    (b : Option (Option α) ≃ Fin m) :=
  Σ s : Shape, Σ o : Fin s.n,
    (Y ⟶ target (orbitShape b) (base (Sp K))) × (U ⟶ (orbitAP K r).obj) ×
    (Y ⟶ target s (base (Sp K))) × (U ⟶ (standardAP K s o).obj) ×
    Y.X.IdealSheafData × Y.X.IdealSheafData × ℕ ×
    ChartColumns K s × ChartColumns K s × ChartColumns K s × ChartColumns K s

def atlasPass [NumberField K] {U Y : SchFT K} (r : (Bool × Option α) ≃ Fin k)
    (b : Option (Option α) ≃ Fin m)
    (e : Sp (AddMonoidAlgebra K (Option α → ℤ)) ⟶ (target (orbitShape b) (base (Sp K))).X)
    (he : e ≫ (target (orbitShape b) (base (Sp K))).π = Sp.map singleZeroRingHom)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (j : U ⟶ Y)
    (z : AtlasCode U Y r b) : Prop :=
  let ⟨s,o,q,t,g,f,I,J,l,R,S,V,W⟩ := z
  Nonempty U.X ∧ IsOpenImmersion t.hom ∧ IsOpenImmersion j.hom ∧
  j ≫ q = t ≫ orbitInclusion r e he ∧ j ≫ g = f ≫ standardMap K s o ∧
  graphTuple q g o I J R.2 S.2 V.2 W.2 ∧
  (LabelSupport e q I.support 1 ∧ LabelSupport e q J.support (∏ i, p i)) ∧
  columnAC (orbitAP K r) (standardAP K s o) t f l R.2 S.2 V.2 W.2 (supportColumns r p)

set_option maxHeartbeats 3000000 in
theorem enumerate_atlas :
    Can (ALL (α K : Type) [Fintype α] [Field K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ ESCH K U Y,
      INPUT (k m : ℕ), ALL (r : (Bool × Option α) ≃ Fin k) (b : Option (Option α) ≃ Fin m),
      getE (fun i => r i) ⟶ₑ getE (fun i => r.symm i) ⟶ₑ getE (fun i => b.symm i) ⟶ₑ
      enumerate (AtlasCode U Y r b)) := by
  eff_intro' α K U Y k m r b
  eff_have : getE (orbitShape b)
  · eff_apply orbitShape_data α m b <;> eff
  eff_have : getE (orbitAP K r)
  · eff_apply orbitAP_data K α k r <;> eff
  eff_have : INPUT s : Shape, enumerate (MvPolynomial (Fin s.n) K)
  · eff_intro s
    eff_change enumerate (AddMonoidAlgebra K (Fin s.n →₀ ℕ))
    eff
  unfold AtlasCode ChartColumns
  eff

end
end Q474.Counter
