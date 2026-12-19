import TestComponent51Arithmetic

/-! # An arithmetic certificate from an old cover, a sheet and a refinement

No comparison action is required on the old resolution or on its entire
cover. The index of the arithmetic blowup and the morphism to the comparison
are inputs; existence of such a morphism is a separate question. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated.Normal51 HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.AtlasAction.ArithmeticStage
variable {S Z V W : Scheme.{0}} {D : Atlas S} {K : IntermediateField ℚ ℂ}
  {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z]
  [GroupoidLaws D] [AlgebraicGeometry.IsReduced Z] [IsAffine Z]
  [NumberField K] [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p]
  [IsAffineHom z] {b : Sp K ⟶ S} (A : AtlasAction D a z) (σ : K →+* ℂ) (n : ℕ)
local notation "π₀" => pullback.snd z (Sp.map σ)
local notation "u₀" => pullback.fst z (Sp.map σ)
local notation "A₀" => A.baseChange (IsPullback.of_hasPullback z (Sp.map σ))
local notation "O₀" => Scheme.Hom.smoothLocus π₀
local notation "M₀" => tower A n

theorem certificate_of_sheet (e : z ≫ b = a ≫ D.p)
    {P : Resolution.Model ((O₀).ι ≫ π₀)} {p : P.Y ⟶ pullback z (Sp.map σ)}
    (F : Direct A₀ O₀ p P.j)
    {f : pullback (M₀).p u₀ ⟶ F.N} (comm : f ≫ F.q = pullback.snd (M₀).p u₀)
    (q : V ⟶ P.Y) [IsFinite q] [Etale q] (d : W ⟶ V) [IsOpenImmersion d]
    (w : W ⟶ (O₀).toScheme) (eq : d ≫ q = w ≫ P.j)
    {c : W ⟶ D.U} {ρ : W ⟶ Sp ℂ} (C : AtlasAction D c ρ)
    (hc : C.Equivariant A₀ (w ≫ (O₀).ι)) (ec : w ≫ (O₀).ι ≫ π₀ = ρ)
    {H : W.Opens} (hH : C.Saturated H) {Y : SchFT ℂ} (g : H.toScheme ⟶ Y.X)
    [IsDominant g] (hi : C.Invariant H g) (eg : g ≫ Y.π = H.ι ≫ ρ) (target : OpenTarget Y) :
    HasAtlasCertificate D a z := by
  have : IsSFT π₀ := {}
  have := tower_reduced A n
  have sz := IsPullback.of_hasPullback z (Sp.map σ)
  have sn := IsPullback.of_hasPullback (M₀).p u₀
  exact certificate_of_refinement (M₀) e sz (A.baseChange_equivariant sz) sn F comm
    (F.window q d w eq C hc ec hH g hi eg target)

#print axioms certificate_of_sheet
end Positive.Whole.AtlasAction.ArithmeticStage
end
