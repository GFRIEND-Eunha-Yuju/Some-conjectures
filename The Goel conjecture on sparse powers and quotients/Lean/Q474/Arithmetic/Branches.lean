import Q474.Arithmetic.Pisot
import Q474.Arithmetic.Quotient
import Q474.Concrete

/-! Passing from geometric branches to base-field factors.
Orders keep their normalization in the extension. -/
namespace Q474.Arithmetic
open scoped BigOperators
open IsDedekindDomain
variable {K E ι κ : Type*} [Field K] [Field E]

def FiniteOrder.restrict (v : FiniteOrder E) (σ : K →+* E) : FiniteOrder K where
  ord x := v.ord (σ x)
  mul := by
    intro x y hx hy
    have hn (z : K) (hz : z ≠ 0) : σ z ≠ 0 :=
      fun he => hz (σ.injective (he.trans (map_zero σ).symm))
    rw [map_mul]
    exact v.mul (hn x hx) (hn y hy)

variable [Fintype κ] [DecidableEq ι]

/-- The ownership map encodes the partition into disjoint squarefree products. -/
def BranchExpansion (p : ι → E) (u : ι → E) (z : κ → E) (owner : κ → ι) : Prop :=
  (∀ i, u i ≠ 0) ∧ (∀ j, z j ≠ 0) ∧
    ∀ i, p i = u i * ∏ j, z j ^ (if owner j = i then 1 else 0 : ℕ)

variable {p u : ι → E} {z : κ → E} {owner : κ → ι}

theorem BranchExpansion.ne_zero (h : BranchExpansion p u z owner) (i : ι) : p i ≠ 0 := by
  rw [h.2.2 i]
  exact mul_ne_zero (h.1 i) (Finset.prod_ne_zero_iff.mpr fun j _ =>
    pow_ne_zero _ (h.2.1 j))

theorem BranchExpansion.isolate (h : BranchExpansion p u z owner)
    (v : FiniteOrder E) (k : κ)
    (hu : ∀ i, v.ord (u i) = 0) (hk : v.ord (z k) = 1)
    (hrest : ∀ j, j ≠ k → v.ord (z j) = 0) :
    v.ord (p (owner k)) = 1 ∧ ∀ i, i ≠ owner k → v.ord (p i) = 0 := by
  have he (i : ι) : v.ord (p i) = ((if owner k = i then 1 else 0 : ℕ) : ℤ) := by
    rw [h.2.2 i]
    exact v.at_isolated (h.1 i) (hu i) z (fun j => if owner j = i then 1 else 0)
      h.2.1 k hk hrest
  refine ⟨by simp [he], fun i hi => ?_⟩
  simp [he, Ne.symm hi]

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E]
  {V : Finset (HeightOneSpectrum A)}

def IsolatedBranches (V : Finset (HeightOneSpectrum A)) (z : κ → E) : Prop :=
  ∀ k, ∃ v ∈ V, (Counter.placeOrder v E).ord (z k) = 1 ∧
    ∀ j, j ≠ k → (Counter.placeOrder v E).ord (z j) = 0

theorem isolatedBranches_of_count [DecidableEq κ]
    (weight : HeightOneSpectrum A → ℝ)
    (hw : ∀ v ∈ V, 0 ≤ weight v)
    (hint : ∀ v ∈ V, ∀ j, v.valuation E (z j) ≤ 1)
    (remainder totalHeight cost losses : ℝ) (height : κ → ℝ)
    (hr : 0 ≤ remainder)
    (hpart : ∀ i, height i ≤ (∑ v ∈ V, (((Counter.placeOrder v E).ord (z i)).toNat : ℝ)
      * weight v) + remainder)
    (hfull : (∑ v ∈ V, ((∑ j, ((Counter.placeOrder v E).ord (z j)).toNat : ℕ) : ℝ)
      * weight v) + remainder ≤ totalHeight + cost)
    (hglobal : totalHeight ≤
      (∑ v ∈ V, if 0 < ∑ j, ((Counter.placeOrder v E).ord (z j)).toNat
        then weight v else 0) + losses)
    (hgap : ∀ i, 2 * (losses + cost) < height i) : IsolatedBranches V z :=
  fun i => Q474.place_isolation V z weight i hw hint remainder totalHeight
    (height i) cost losses hr (hpart i) hfull hglobal (hgap i)

theorem branch_isolation_pisot (σ : K →+* E) (c a : K) (f : ι → ℕ → K) (m : ℕ)
    (h : BranchExpansion (fun i => σ (f i m)) u z owner) (ho : Function.Surjective owner)
    (hi : IsolatedBranches V z)
    (hu : ∀ v ∈ V, (Counter.placeOrder v E).ord (σ c) = 0 ∧
      (Counter.placeOrder v E).ord (σ a) = 0 ∧ ∀ i, (Counter.placeOrder v E).ord (u i) = 0) :
    (∀ i, f i m ≠ 0) ∧ PisotIsolated c a f m := by
  constructor
  · intro i he
    exact h.ne_zero i (by rw [he, map_zero])
  intro i
  obtain ⟨k, rfl⟩ := ho i
  obtain ⟨v, hv, hk, hr⟩ := hi k
  obtain ⟨hc, ha, hun⟩ := hu v hv
  exact ⟨(Counter.placeOrder v E).restrict σ, hc, ha,
    h.isolate (Counter.placeOrder v E) k hun hk hr⟩

theorem branch_isolation_quotient {R : Type*} [CommRing R]
    (ev : R →+* E) (outside : FiniteOrder E → Prop) (a b : R) (F : ι → R)
    (ha : ev a ≠ 0) (hb : ev b ≠ 0)
    (h : BranchExpansion (fun i => ev (F i)) u z owner) (ho : Function.Surjective owner)
    (hi : IsolatedBranches V z)
    (hu : ∀ v ∈ V, outside (Counter.placeOrder v E) ∧
      (Counter.placeOrder v E).ord (ev a) = 0 ∧ (Counter.placeOrder v E).ord (ev b) = 0 ∧
      ∀ i, (Counter.placeOrder v E).ord (u i) = 0) :
    QuotientIsolated outside ev a b F := by
  refine ⟨ha, hb, h.ne_zero, ?_⟩
  intro i
  obtain ⟨k, rfl⟩ := ho i
  obtain ⟨v, hv, hk, hr⟩ := hi k
  obtain ⟨hout, hua, hub, hun⟩ := hu v hv
  exact ⟨Counter.placeOrder v E, hout, hua, hub,
    h.isolate (Counter.placeOrder v E) k hun hk hr⟩

end Q474.Arithmetic
