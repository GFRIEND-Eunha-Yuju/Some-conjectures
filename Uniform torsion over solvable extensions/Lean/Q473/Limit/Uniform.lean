import Mathlib
import Q473.Limit.LimitLine
import Q473.Limit.Contradiction

/-! The uniform depth theorem for a single prime and a fixed integral model. -/

namespace Q473.Limit

open Filter Q473.Rank

/-- The only bound on lattice images is for the original groups in the
family. The common exponent may depend on the number of blocks, on the
subspace being thickened, and on the relative-index bound. -/
theorem uniform_depth_of_integral_model
    {p : ℕ} [Fact p.Prime] {N σ : Type} [Fintype N] [Fintype σ] [DecidableEq N]
    {L : Type} [Field L] [Algebra ℚ_[p] L] [CharZero L]
    [IsAlgClosed L] [Algebra.IsAlgebraic ℚ_[p] L]
    [TopologicalSpace L] [T2Space L] [ContinuousMul L]
    {O : Type} [CommRing O] [TopologicalSpace O] [CompactSpace O]
    (A : σ → Matrix N N ℤ)
    (hsplit : ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (y : σ → F),
      HasRepeatedBlocks (linComb A y))
    (φ : O →+* ℚ_[p]) (hφ : Continuous φ)
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction G X]
    {D V : ℕ → Type*} [∀ j, Group (D j)] [∀ j, Finite (D j)]
    [∀ j, Finite (V j)] [∀ j, MulAction (D j) (V j)]
    (ρ : ∀ j, G →* D j) (π : ∀ j, X → V j)
    (hg : ∀ j y, IsClosed {x | ρ j x = y})
    (hx : ∀ j y, IsClosed {x | π j x = y})
    (sep : ∀ x y, (∀ j, π j x = π j y) → x = y)
    (eqv : ∀ j g x, π j (g • x) = ρ j g • π j x)
    (compat : ∀ ⦃j n : ℕ⦄, j ≤ n → ∀ ⦃x y : X⦄, π n x = π n y → π j x = π j y)
    (hanti : Antitone fun k => (ρ k).ker)
    (hsep : ∀ g : G, (∀ k, ρ k g = 1) → g = 1)
    (τ : G →* ((N → L) ≃ₗ[L] (N → L))) (M : G → N → N → ℚ_[p])
    (hM : ∀ g x a, τ g x a = ∑ b, algebraMap ℚ_[p] L (M g a b) * x b)
    (hcont : ∀ x, Continuous fun g => τ g x)
    (zero : X) (e : X → N → L) (he : ∀ g x, e (g • x) = τ g (e x))
    (he0 : ∀ x, x ≠ zero → e x ≠ 0)
    (block : ∀ r : ℕ, SMul G ↥(padicLattice p (Fin r × N)))
    (res : ∀ r k : ℕ, SMul (D k) (Fin r × N → ZMod (p ^ k)))
    (heqv : ∀ r : ℕ, letI := block r; letI := res r;
      ∀ k g x, padicReduction p (Fin r × N) k (g • x) =
        ρ k g • padicReduction p (Fin r × N) k x)
    (hact : ∀ r : ℕ, letI := block r;
      ∀ (g : G) (x : ↥(padicLattice p (Fin r × N))) (i : Fin r) (a : N),
        ((g • x : ↥(padicLattice p (Fin r × N))) : Fin r × N → ℚ_[p]) (i,a) =
          ∑ b, M g a b * (x : Fin r × N → ℚ_[p]) (i,b))
    (hT : ∀ (r : ℕ) (c : Fin r → Fin r → σ → O), Set.MapsTo (integralBlockAction A φ c)
      (padicLattice p (Fin r × N)) (padicLattice p (Fin r × N)))
    (family : Set (Subgroup G))
    (hbound : ∀ (r : ℕ) (W : Submodule ℚ_[p] (Fin r × N → ℚ_[p])) (B : ℕ),
      letI := block r;
      ∃ b : ℕ, ∀ H ∈ family, ∀ U : Subgroup G, U ≤ H →
      0 < U.relIndex H → U.relIndex H ≤ B → ∀ k : ℕ,
      let S := thickening (padicLattice p (Fin r × N)) W (p : ℚ_[p]) k
      (∀ g ∈ U, Set.MapsTo (g • ·) S S) →
      ∃ c, (∀ x ∈ S, ∃ y, (latticeBlockAction A φ _ (hT r) c y : Fin r × N → ℚ_[p]) =
        (p : ℚ_[p]) ^ b • (x : Fin r × N → ℚ_[p])) ∧
        Set.range (latticeBlockAction A φ _ (hT r) c) ⊆ S)
    (h : ℕ) :
    ∃ B : ℕ, ∀ H ∈ family, ∀ x : X, π 1 x ≠ π 1 zero →
      ∀ n : ℕ, (∀ g ∈ Subgroup.derivedSeries H h, π n ((g : G) • x) = π n x) →
      n ≤ B := by
  by_contra! hfail
  choose H hH x hx' n hfix hn using hfail
  have hlim : Tendsto n atTop atTop := tendsto_atTop_mono (fun i => (hn i).le) tendsto_id
  obtain ⟨ψ, P, _, hP, hstab, J, hindex, hJ, E, hE, w, hw, hline⟩ :=
    exists_stabilized_eigenline ρ π hg hx sep eqv compat H x zero h hx' n hlim hfix
      τ M hM hcont e he he0
  letI : J.FiniteIndex := hindex
  letI : FiniteDimensional ℚ_[p] E := hE
  let r := Module.finrank ℚ_[p] E
  let β := Module.finBasis ℚ_[p] E
  letI := block r
  letI := res r
  refine no_line_of_stable_padic_lattices A hsplit φ hφ β w hw
    ρ hanti (fun k => hg k 1) hsep (heqv r) (fun i => H (ψ i)) P hP hstab
    J hJ M (hact r) (hT r) ?_ hline
  intro B
  obtain ⟨b, hb⟩ := hbound r (restrictedLine β w) B
  exact ⟨b, fun i => hb (H (ψ i)) (hH (ψ i))⟩

end Q473.Limit
