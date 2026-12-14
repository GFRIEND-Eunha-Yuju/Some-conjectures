import Mathlib
import Q473.Limit.StableImage
import Q473.Limit.Invariance
import Q473.Limit.PadicReduction
import Q473.Rank.IntegralAction

/-! A fixed integral model cannot preserve an extension-field line on a
finite-index subgroup of a stabilized limit. -/

namespace Q473.Limit

open Filter Q473.Rank

/-- The uniform bound is needed only for subgroups of bounded relative
index. Its exponent is independent of the depth of the thickening. -/
theorem no_line_of_stable_padic_lattices
    {p : ℕ} [Fact p.Prime] {I N σ : Type} [Fintype I] [Fintype N] [Fintype σ]
    [DecidableEq N] {E : Type} [Field E] [Algebra ℚ_[p] E] [CharZero E]
    {O : Type} [CommRing O] [TopologicalSpace O] [CompactSpace O]
    (A : σ → Matrix N N ℤ)
    (hsplit : ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (y : σ → F),
      HasRepeatedBlocks (linComb A y))
    (φ : O →+* ℚ_[p]) (hφ : Continuous φ)
    (β : Module.Basis I ℚ_[p] E) (v : N → E) (hv : v ≠ 0)
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [SMul G ↥(padicLattice p (I × N))]
    {D : ℕ → Type*} [∀ k, Group (D k)] [∀ k, Finite (D k)]
    [∀ k, SMul (D k) (I × N → ZMod (p ^ k))]
    (ρ : ∀ k, G →* D k)
    (hanti : Antitone fun k => (ρ k).ker)
    (hker : ∀ k, IsClosed ((ρ k).ker : Set G))
    (hsep : ∀ g : G, (∀ k, ρ k g = 1) → g = 1)
    (heqv : ∀ k g x, padicReduction p (I × N) k (g • x) =
      ρ k g • padicReduction p (I × N) k x)
    (H : ℕ → Subgroup G) (L : Subgroup G) (hL : IsClosed (L : Set G))
    (hstab : ∀ k, ∀ᶠ i in atTop, (H i).map (ρ k) = L.map (ρ k))
    (J : Subgroup L) [J.FiniteIndex] (hJ : IsClosed (J : Set L))
    (M : G → N → N → ℚ_[p])
    (hact : ∀ (g : G) (x : ↥(padicLattice p (I × N))) (i : I) (a : N),
      ((g • x : ↥(padicLattice p (I × N))) : I × N → ℚ_[p]) (i,a) =
        ∑ b, M g a b * (x : I × N → ℚ_[p]) (i,b))
    (hT : ∀ c : I → I → σ → O, Set.MapsTo (integralBlockAction A φ c)
      (padicLattice p (I × N)) (padicLattice p (I × N)))
    (hbound : ∀ B : ℕ, ∃ b : ℕ, ∀ (i : ℕ) (U : Subgroup G), U ≤ H i →
      0 < U.relIndex (H i) → U.relIndex (H i) ≤ B → ∀ k : ℕ,
      let S := thickening (padicLattice p (I × N)) (restrictedLine β v) (p : ℚ_[p]) k
      (∀ g ∈ U, Set.MapsTo (g • ·) S S) →
      ∃ c, (∀ x ∈ S, ∃ y, (latticeBlockAction A φ _ hT c y : I × N → ℚ_[p]) =
        (p : ℚ_[p]) ^ b • (x : I × N → ℚ_[p])) ∧
        Set.range (latticeBlockAction A φ _ hT c) ⊆ S) :
    ¬ (∀ g ∈ J.map L.subtype, ∃ d : E, ∀ a,
      (∑ b, algebraMap ℚ_[p] E (M g a b) * v b) = d * v a) := by
  intro hline
  obtain ⟨hc, ho, hw, hs, hn, ht⟩ :=
    padicLattice_conditions p (I × N) (restrictedLine β v)
  have hW := mapsTo_restrictedLine (J.map L.subtype) β v (padicLattice p (I × N)) M hact hline
  obtain ⟨c, hrange⟩ := exists_image_of_stabilized_reductions
    (padicLattice p (I × N)) (restrictedLine β v) (p : ℚ_[p]) hc ho hw hs hn ht
    ρ (padicReduction p (I × N)) hanti hker hsep heqv
    (padicReduction_eq_iff p (I × N)) H L hL hstab J hJ hW
    (integralBlockAction A φ) (latticeBlockAction A φ _ hT)
    (continuous_latticeBlockAction A φ hφ _ hT) (fun _ _ => rfl) hbound
  exact range_ne_restrictedLine_of_split_model A hsplit β
    (fun i j a b => linComb A (φ ∘ c i j) a b)
    (fun i j => ⟨φ ∘ c i j, fun _ _ => rfl⟩)
    (integralBlockAction A φ c) (fun _ _ _ => rfl) v hv hrange

end Q473.Limit
