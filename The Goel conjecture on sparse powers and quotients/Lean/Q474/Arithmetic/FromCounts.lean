import Q474.Arithmetic.Branches
import Q474.Arithmetic.PisotProgression
import Q474.Decision.PowerClasses

/-! Finite output from height inequalities for geometric factors.
The threshold and all height data enter before any isolated prime is selected. -/
namespace Q474.Arithmetic
open IsDedekindDomain Q474.Decision

variable {K E A ι : Type*} [Field K] [Field E] [CommRing A]
  [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E]

structure BranchCounts (A E : Type*) [CommRing A] [IsDedekindDomain A] [Field E]
    [Algebra A E] [IsFractionRing A E] (n : ℕ) where
  V : Finset (HeightOneSpectrum A)
  z : Fin n → E
  weight : HeightOneSpectrum A → ℝ
  height : Fin n → ℝ
  remainder : ℝ
  total : ℝ
  cost : ℝ
  loss : ℝ
  hw : ∀ v ∈ V, 0 ≤ weight v
  hint : ∀ v ∈ V, ∀ j, v.valuation E (z j) ≤ 1
  hr : 0 ≤ remainder
  hpart : ∀ i, height i ≤ (∑ v ∈ V, (((Counter.placeOrder v E).ord (z i)).toNat : ℝ)
    * weight v) + remainder
  hfull : (∑ v ∈ V, ((∑ j, ((Counter.placeOrder v E).ord (z j)).toNat : ℕ) : ℝ)
    * weight v) + remainder ≤ total + cost
  hglobal : total ≤
    (∑ v ∈ V, if 0 < ∑ j, ((Counter.placeOrder v E).ord (z j)).toNat
      then weight v else 0) + loss
  hgap : ∀ i, 2 * (loss + cost) < height i

theorem BranchCounts.isolated {n : ℕ} (B : BranchCounts A E n) :
    IsolatedBranches B.V B.z :=
  isolatedBranches_of_count B.weight B.hw B.hint B.remainder B.total B.cost B.loss
    B.height B.hr B.hpart B.hfull B.hglobal B.hgap

variable {Γ : Type*} [CommGroup Γ]

/-- The finite classes and a list of all full progression residues. -/
theorem powerCode_from_counts
    (s : Finset ι) (a : ι → K) (b : ι → Kˣ) (w d : ℕ) (hw : 0 < w)
    (hd : d ≠ 0) (hdw : d ∣ w)
    (χ : Γ →* Kˣ) (g : ι → Γ) (hg : ∀ i ∈ s, χ (g i) = b i ^ w)
    (σ : K →+* E) (M : ℕ → ℕ) (test : ℕ → Bool)
    (ht : ∀ n, test n = true ↔ ∃ y : K, y ^ d = ∑ i ∈ s, a i * (b i : K) ^ n)
    (hc : ∀ r, r < w →
      (∑ i ∈ s, MonoidAlgebra.single (g i) (a i * (b i : K) ^ r)) = 0 ∨
      ∃ (l n : ℕ) (c u : K) (x : Γ) (F : Fin l → MonoidAlgebra K Γ)
        (e : Fin l → ℕ) (owner : Fin n → Fin l),
        c ≠ 0 ∧ u ≠ 0 ∧ (χ x : K) = u ^ w ∧ Function.Surjective owner ∧
        (∑ i ∈ s, MonoidAlgebra.single (g i) (a i * (b i : K) ^ r)) =
          MonoidAlgebra.single x c * ∏ i, F i ^ e i ∧
        ∀ m ≥ M r, ∃ (B : BranchCounts A E n) (t : Fin l → E),
          BranchExpansion (fun i => σ (orbitEval (RingHom.id K) ((Units.coeHom K).comp χ)
            m (F i))) t B.z owner ∧
          ∀ v ∈ B.V, (Counter.placeOrder v E).ord (σ c) = 0 ∧
            (Counter.placeOrder v E).ord (σ u) = 0 ∧ ∀ i, (Counter.placeOrder v E).ord (t i) = 0)
    (N : ℕ) :
    (N ∈ (powerCode w M test).1 ∨
      ∃ r ∈ (powerCode w M test).2, ∃ m : ℕ, N = r + w * m) ↔
      ∃ y : K, y ^ d = ∑ i ∈ s, a i * (b i : K) ^ N := by
  refine powerCode_correct (a := fun n => ∑ i ∈ s, a i * (b i : K) ^ n)
    hw ht ?_ N
  intro r hr
  rcases hc r hr with hz | ⟨l, n, c, u, x, F, e, owner, hcn, hun, hx, ho, hF, hcount⟩
  · exact Or.inl ⟨fun _ => 0, pisot_zero_progression s a b w r χ g hg hz hd⟩
  let f : Fin l → ℕ → K :=
    fun i m => orbitEval (RingHom.id K) ((Units.coeHom K).comp χ) m (F i)
  have hbranch (m : ℕ) (hm : m ≥ M r) :
      (∀ i, f i m ≠ 0) ∧ PisotIsolated c u f m := by
    obtain ⟨B, t, hB, hu⟩ := hcount m hm
    exact branch_isolation_pisot σ c u f m hB ho B.isolated hu
  exact pisot_power_sum_dichotomy s a b r χ g hg hcn hun hdw x hx F e hF (M r)
    (fun m hm => (hbranch m hm).1) (fun m hm => (hbranch m hm).2)

end Q474.Arithmetic
