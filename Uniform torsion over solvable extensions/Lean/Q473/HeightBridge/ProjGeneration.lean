import Q473.HeightBridge.AwayTransition
import Q473.HeightBridge.HyperplaneClearing

/-! Global generation at each chart by clearing powers of its defining form. -/

noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace Q473.Height

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {k S A : Type} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedRing 𝒜] [IsIntegral (Proj 𝒜)]
    [Algebra k (Proj 𝒜).functionField] [Finite A]

/-- The coefficient Q(a)/X(b)^d(a) is a unit for b=a. On chart b,
its d(b)-th power is Q(a)^d(b)/Q(b)^d(a) times a regular factor.
Thus the same coefficient both clears denominators and supplies the
correct transition law for a section of the hyperplane bundle. -/
theorem pointwise_generation_on_proj
    (Q : A → S) (d : A → ℕ) (hq : ∀ a, Q a ∈ 𝒜 (d a)) (hd : ∀ a, 0 < d a)
    (g : A → S) (hg : ∀ a, g a ∈ 𝒜 1)
    [∀ a, Nonempty (Proj.basicOpen 𝒜 (Q a))] [∀ a, Nonempty (Proj.basicOpen 𝒜 (g a))]
    (sub : ∀ a, Proj.basicOpen 𝒜 (Q a) ≤ Proj.basicOpen 𝒜 (g a))
    (L : LineAtlas k (Proj 𝒜).functionField A) (σ : ↥L.Hyper)
    (chart : ∀ a w, w ∈ L.chart a ↔ ∀ x ∈ Proj.basicOpen 𝒜 (Q a),
      w ∈ ChartRings.stalkRing (Proj 𝒜) x)
    (overlap : ∀ a b w, w ∈ L.overlap a b ↔
      ∀ x ∈ Proj.basicOpen 𝒜 (Q a) ⊓ Proj.basicOpen 𝒜 (Q b),
        w ∈ ChartRings.stalkRing (Proj 𝒜) x)
    (ratio : ∀ b c, genericElem 𝒜 (hg c) (hg b) = L.H b / L.H c) :
    L.PointwiseGeneration σ := by
  apply L.pointwise_of_clearing
  intro a
  let r (b : A) := genericElem 𝒜 (hg b) (hq a)
  have hr (b : A) : r b ∈ L.chart b :=
    (chart b _).mpr fun x hx => genericElem_mem 𝒜 (hg b) (hq a) x (sub b hx)
  refine ⟨d a, r, hr, ?_, ?_, ?_⟩
  · have hi : genericElem 𝒜 (hq a) (hg a) ∈ L.chart a :=
      (chart a _).mpr (genericElem_mem 𝒜 (hq a) (hg a))
    have e := genericElem_transfer 𝒜 (hg a) (hq a) (hg a)
    rw [pow_one, pow_one, genericElem_self, one_pow] at e
    let v : ↥(L.chart a) := ⟨r a, hr a⟩
    let u : ↥(L.chart a) := ⟨_, hi⟩
    have he : u * v = 1 := Subtype.ext e
    exact ⟨⟨v, u, (mul_comm v u).trans he, he⟩, rfl⟩
  · intro b c
    have e := genericElem_transfer 𝒜 (hg c) (hg b) (hq a)
    rw [pow_one, pow_one, ratio] at e
    exact e.symm
  · intro b
    have reg : ∀ x ∈ Proj.basicOpen 𝒜 (Q b), x ∈ Proj.basicOpen 𝒜 (Q a) →
        L.J b / L.J a ∈ ChartRings.stalkRing (Proj 𝒜) x :=
      fun x hb ha => (overlap b a _).mp (L.J_unit b a).1 x ⟨hb, ha⟩
    obtain ⟨m, hm⟩ := away_clearing 𝒜 (hq b) (hq a) (hd b) (hd a) _ reg
    have e := genericElem_transfer 𝒜 (hg b) (hq b) (hq a)
    rw [pow_one] at e
    refine ⟨d b * m, ?_⟩
    change L.J b / L.J a * genericElem 𝒜 (hg b) (hq a) ^ (d b * m) ∈ L.chart b
    rw [pow_mul, ← e, mul_pow, ← mul_assoc]
    exact (L.chart b).mul_mem ((chart b _).mpr hm)
      ((L.chart b).pow_mem ((L.chart b).pow_mem
        ((chart b _).mpr fun x hx => genericElem_mem 𝒜 (hg b) (hq b) x (sub b hx)) _) _)

end Q473.Height
