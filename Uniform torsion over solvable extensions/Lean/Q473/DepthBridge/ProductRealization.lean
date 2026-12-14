import Q473.DepthBridge.ProductTate
import Q473.DepthBridge.TateKernel
import Q473.DepthBridge.Quotient

/-! Product Tate action and the geometric kernel of a quotient. -/

namespace Q473.DepthBridge

open Q473.Limit Q473.Rank Q473.ModelBridge

variable {p : ℕ} [Fact p.Prime] {J T Z : Type}
    [Fintype J] [Ring T] [AddCommGroup Z] [Module T Z]

/-- The coordinate module at a finite level of the Tate tower. -/
abbrev TateLevel (p : ℕ) [Fact p.Prime] (J : Type) (a : ℕ) :=
  (J → ℤ_[p]) ⧸ multipleLattice ℤ_[p] (J → ℤ_[p]) (p ^ a)

noncomputable def levelMap (p : ℕ) [Fact p.Prime] (J : Type) (a : ℕ) :
    (J → ℤ_[p]) →ₗ[ℤ_[p]] TateLevel p J a :=
  (multipleLattice ℤ_[p] (J → ℤ_[p]) (p ^ a)).mkQ

/-- The action on the product lattice and equivariant embeddings of its
finite levels into geometric points. -/
structure ProductRealization (p : ℕ) [Fact p.Prime] (J T Z : Type)
    [Ring T] [AddCommGroup Z] [Module T Z] (e : T) where
  act : T →+* Module.End ℤ_[p] ((J → ℤ_[p]) × (J → ℤ_[p]))
  proj : ∀ u v, act e (u,v) = (u,0)
  points : ∀ a, (TateLevel p J a × TateLevel p J a) →+ Z
  inj : ∀ a, Function.Injective (points a)
  compat : ∀ a t u v,
    t • points a (levelMap p J a u, levelMap p J a v) =
      points a (levelMap p J a (act t (u,v)).1, levelMap p J a (act t (u,v)).2)

namespace ProductRealization

variable {e : T} (P : ProductRealization p J T Z e)

noncomputable def first (a : ℕ) : TateLevel p J a →+ Z where
  toFun v := P.points a (v,0)
  map_zero' := map_zero (P.points a)
  map_add' v w := by
    rw [← map_add]
    change P.points a (v+w, 0) = P.points a (v+w, (0 : TateLevel p J a) + 0)
    rw [add_zero]

theorem first_injective (a : ℕ) : Function.Injective (P.first a) := by
  intro u v huv
  exact congrArg Prod.fst (P.inj a huv)

theorem first_project (a : ℕ) (v : TateLevel p J a) : e • P.first a v = P.first a v := by
  obtain ⟨u, rfl⟩ := (multipleLattice ℤ_[p] (J → ℤ_[p]) (p ^ a)).mkQ_surjective v
  have hc := P.compat a e u 0
  simp only [P.proj, map_zero] at hc
  exact hc

theorem forward_kernel_iff {x y : T} {n : ℕ} (h : CornerPair e x y n)
    (a : ℕ) (v : TateLevel p J a) :
    x • P.first a v = 0 ↔ torsionReduction (p ^ a) (tateForward P.act x) v = 0 := by
  obtain ⟨u, rfl⟩ := (multipleLattice ℤ_[p] (J → ℤ_[p]) (p ^ a)).mkQ_surjective v
  have hc := P.compat a x u 0
  simp only [tate_forward_apply P.act P.proj h u, map_zero] at hc
  rw [torsionReduction_mk]
  change x • P.points a (levelMap p J a u, 0) = 0 ↔
    levelMap p J a (tateForward P.act x u) = 0
  rw [hc]
  constructor
  · intro hz
    exact congrArg Prod.snd (P.inj a (hz.trans (map_zero (P.points a)).symm))
  · intro hz
    rw [hz]
    exact map_zero _

theorem cokernel_card {x y : T} {n : ℕ} (hn : 0 < n) (h : CornerPair e x y n)
    (hfinite : ∀ m : ℕ, 0 < m → {z : Z | e • z = z ∧ m • z = 0}.Finite) :
    ∃ a : ℕ, Nat.card ((J → ℤ_[p]) ⧸ LinearMap.range (tateForward P.act x)) = p ^ a ∧
      p ^ a ∣ {z : Z | e • z = z ∧ x • z = 0}.ncard := by
  obtain ⟨hl, hr⟩ := tate_comp P.act e P.proj n x y h
  exact tate_cokernel_card_dvd_kernel hn h (tateForward P.act x) (tateBackward P.act y)
    hl hr hfinite P.first P.first_injective P.first_project
    (fun a v => (P.forward_kernel_iff h a v).mpr)

end ProductRealization

end Q473.DepthBridge
