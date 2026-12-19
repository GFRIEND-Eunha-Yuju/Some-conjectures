import TestKltGeometry44SNC
import TestDiscrepancy56Evaluation
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose

/-! A prime above the centre on the very same modification that resolves its fibre. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Positive.TheoremSix.KltDescent
open private resolve_point_fibre from TestKltGeometry44SNC
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1000000
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X Z I : Scheme.{0}}

/-- Each point of the fibre specializes from a codimension-one point of the
same fibre. No assumption about the irreducibility of the labels, or the
scheme-theoretic multiplicities of the fibre, is needed. -/
theorem prime_through_snc_fibre (f : Z ⟶ X) (x : X) {ρ : Z ⟶ Sp ℂ}
    {J : Type} {D : J → Z.IdealSheafData} (snc : ρ.SNC D)
    (cover : ∀ z : Z, f z = x ↔ ∃ k, z ∈ (D k).support) (z : Z) (hz : f z = x) :
    ∃ E : PrimeDivisor Z, z ≤ E.1 ∧ f E.1 = x := by
  have := snc.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  obtain ⟨k, hk⟩ := (cover z).mp hz
  obtain ⟨y, hzy, hy⟩ := Scheme.IdealSheafData.exists_maximal_ge hk
  exact ⟨⟨y, (snc.isCartier k).coheight hy⟩, hzy, (cover y).mpr ⟨k, hy.1⟩⟩

/-- The `hd` input to `klt_evaluation` for a surjective map with an SNC fibre. -/
theorem prime_of_snc_fibre (f : Z ⟶ X) [Surjective f] (x : X) {ρ : Z ⟶ Sp ℂ}
    {J : Type} {D : J → Z.IdealSheafData} (snc : ρ.SNC D)
    (cover : ∀ z : Z, f z = x ↔ ∃ k, z ∈ (D k).support) :
    ∃ E : PrimeDivisor Z, f E.1 = x := by
  obtain ⟨z, hz⟩ := f.surjective x
  obtain ⟨E, _, hE⟩ := prime_through_snc_fibre f x snc cover z hz
  exact ⟨E, hE⟩

/-- Preserve the full refinement data. Before any dominance hypothesis on the
original chart, the exact criterion is that the centre is in the image of `p`. -/
theorem resolve_point_fibre_prime {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π] {i : I ⟶ X}
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X} (hp : P.Resolves i π p)
    (x : π.An s₀) (hx : x.val.support ∉ range i) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ P.Y), IsProjective q ∧ Surjective q ∧ Birat q ∧
      (∃ (n : ℕ) (D : Fin n → Z.IdealSheafData), (q ≫ P.π).SNC D ∧
        ∀ z : Z, p (q z) = x.val.support ↔ ∃ k, z ∈ (D k).support) ∧
      ((∃ E : PrimeDivisor Z, (q ≫ p) E.1 = x.val.support) ↔ x.val.support ∈ range p) := by
  obtain ⟨Z, q, proj, sur, bq, n, D, snc, cover⟩ := resolve_point_fibre hp x hx
  refine ⟨Z, q, proj, sur, bq, ⟨n, D, snc, cover⟩, ?_, ?_⟩
  · rintro ⟨E, hE⟩
    exact ⟨q E.1, hE⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := q.surjective y
    obtain ⟨E, _, hE⟩ := prime_through_snc_fibre (q ≫ p) x.val.support snc cover z hy
    exact ⟨E, hE⟩

#print axioms prime_through_snc_fibre
#print axioms prime_of_snc_fibre
#print axioms resolve_point_fibre_prime
end Q478.Discrepancy56
