import Q473.DepthBridge.TateInjection
import Q473.DepthBridge.TateCoordinates
import Q473.DepthBridge.KernelCard
import Q473.Rank.Corner

namespace Q473.DepthBridge

open Q473.Rank

/-- The Tate cokernel is a finite p-group whose order divides the size of
the geometric kernel on the source summand. Only the torsion layer selected
by the cokernel injection is used. -/
theorem tate_cokernel_card_dvd_kernel {p : ℕ} [Fact p.Prime] {J T Z : Type}
    [Fintype J] [Ring T] [AddCommGroup Z] [Module T Z] {e x y : T} {n : ℕ}
    (hn : 0 < n) (hxy : CornerPair e x y n)
    (F D : Module.End ℤ_[p] (J → ℤ_[p]))
    (hDF : ∀ u, D (F u) = n • u) (hFD : ∀ u, F (D u) = n • u)
    (hfinite : ∀ m : ℕ, 0 < m → {z : Z | e • z = z ∧ m • z = 0}.Finite)
    (j : ∀ a : ℕ, ((J → ℤ_[p]) ⧸ multipleLattice ℤ_[p] (J → ℤ_[p]) (p ^ a)) →+ Z)
    (hj : ∀ a, Function.Injective (j a))
    (he : ∀ a v, e • j a v = j a v)
    (hx : ∀ a v, torsionReduction (p ^ a) F v = 0 → x • j a v = 0) :
    ∃ a : ℕ, Nat.card ((J → ℤ_[p]) ⧸ LinearMap.range F) = p ^ a ∧
      p ^ a ∣ {z : Z | e • z = z ∧ x • z = 0}.ncard := by
  obtain ⟨a, f, hf, hker⟩ := exists_cokernel_injection (p := p) F D n hn hDF hFD
    (tateCoordinates_injective p J)
  exact exists_card_pow_dvd_fixed_kernel (Fact.out : p.Prime) (tateCoordinates_card p J a)
    f hf (j a) (hj a) e x n (hfinite n hn)
    (fun _ hz => hxy.annihilates_kernel hz.1 hz.2)
    (fun u => ⟨he a (f u), hx a (f u) (hker u)⟩)

end Q473.DepthBridge
