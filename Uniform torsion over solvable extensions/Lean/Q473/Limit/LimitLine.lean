import Mathlib
import Q473.Limit.Assembly
import Q473.Limit.Depth
import Q473.Limit.Descent
import Q473.Limit.LineClosure
import Q473.Group.OrbitLine

/-! From variable torsion depths to an invariant line over a finite extension. -/

namespace Q473.Limit

open Filter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N k L : Type} [Fintype N] [Field k] [Field L] [Algebra k L]
    [IsAlgClosed L] [Algebra.IsAlgebraic k L]
    [TopologicalSpace L] [T2Space L] [ContinuousMul L]

/-- The derived subgroup fixes the original vector, so the action on its orbit
span has solvable image. The subgroup preserving the resulting line may be
closed up before descending the coordinates to a finite extension. -/
theorem closed_eigenline_of_derived_fix
    (σ : G →* ((N → L) ≃ₗ[L] (N → L))) (A : G → N → N → k)
    (hA : ∀ g x a, σ g x a = ∑ b, algebraMap k L (A g a b) * x b)
    (hcont : ∀ x, Continuous fun g => σ g x)
    (v : N → L) (hv : v ≠ 0) (h : ℕ)
    (hfix : ∀ g ∈ Subgroup.derivedSeries G h, σ g v = v) :
    ∃ J : Subgroup G, J.FiniteIndex ∧ IsClosed (J : Set G) ∧
      ∃ E : IntermediateField k L, FiniteDimensional k E ∧
        ∃ w : N → E, w ≠ 0 ∧ ∀ g ∈ J, ∃ c : E, ∀ a,
          (∑ b, algebraMap k E (A g a b) * w b) = c * w a := by
  obtain ⟨H, hi, x, hx, _, hs⟩ :=
    Q473.GroupTheory.finiteIndex_eigenline_of_derived_fix σ v hv h hfix
  letI : H.FiniteIndex := hi
  let τ : G →* Module.End L (N → L) := {
    toFun := fun g => (σ g).toLinearMap
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g g' => by rw [map_mul]; rfl
  }
  obtain ⟨hf, hc, hl⟩ := topologicalClosure_preserves_coord_line H τ x (hcont x) hs
  refine ⟨H.topologicalClosure, hf, hc, descend_eigenline _ A x hx ?_⟩
  intro g hg
  obtain ⟨c, he⟩ := hl g hg
  refine ⟨c, fun a => ?_⟩
  rw [← hA]
  exact congrFun he a

/-- All reductions stabilize on one subsequence. Its limit group has a closed
finite-index subgroup preserving an eigenline over a finite extension. -/
theorem exists_stabilized_eigenline [CompactSpace G]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction G X]
    {D V : ℕ → Type*} [∀ j, Group (D j)] [∀ j, Finite (D j)]
    [∀ j, Finite (V j)] [∀ j, MulAction (D j) (V j)]
    (ρ : ∀ j, G →* D j) (π : ∀ j, X → V j)
    (hg : ∀ j y, IsClosed {x | ρ j x = y})
    (hx : ∀ j y, IsClosed {x | π j x = y})
    (sep : ∀ x y, (∀ j, π j x = π j y) → x = y)
    (eqv : ∀ j g x, π j (g • x) = ρ j g • π j x)
    (compat : ∀ ⦃j n : ℕ⦄, j ≤ n → ∀ ⦃x y : X⦄, π n x = π n y → π j x = π j y)
    (H : ℕ → Subgroup G) (v : ℕ → X) (zero : X) (h : ℕ)
    (hprim : ∀ i, π 1 (v i) ≠ π 1 zero)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hfix : ∀ i, ∀ g ∈ Subgroup.derivedSeries (H i) h,
      π (n i) ((g : G) • v i) = π (n i) (v i))
    (σ : G →* ((N → L) ≃ₗ[L] (N → L))) (A : G → N → N → k)
    (hA : ∀ g x a, σ g x a = ∑ b, algebraMap k L (A g a b) * x b)
    (hcont : ∀ x, Continuous fun g => σ g x)
    (e : X → N → L) (he : ∀ g x, e (g • x) = σ g (e x))
    (he0 : ∀ x, x ≠ zero → e x ≠ 0) :
    ∃ (φ : ℕ → ℕ) (P : Subgroup G), StrictMono φ ∧ IsClosed (P : Set G) ∧
      (∀ j, ∀ᶠ i in atTop, (H (φ i)).map (ρ j) = P.map (ρ j)) ∧
      ∃ J : Subgroup P, J.FiniteIndex ∧ IsClosed (J : Set P) ∧
        ∃ E : IntermediateField k L, FiniteDimensional k E ∧
          ∃ w : N → E, w ≠ 0 ∧ ∀ g ∈ J.map P.subtype, ∃ c : E, ∀ a,
            (∑ b, algebraMap k E (A g a b) * w b) = c * w a := by
  obtain ⟨φ, P, x, hφ, hP, _, hx0, _, hgroups, _, hd⟩ :=
    exists_stabilized_action ρ π hg hx sep eqv H v zero h hprim
      (derived_fixes_eventually_of_depth ρ π eqv compat H v h n hn hfix)
  have hd' : ∀ g ∈ Subgroup.derivedSeries P h,
      (σ.comp P.subtype) g (e x) = e x := by
    intro g hmem
    change σ (g : G) (e x) = e x
    rw [← he, hd g hmem]
  obtain ⟨J, hi, hc, E, hf, w, hw, hl⟩ := closed_eigenline_of_derived_fix
    (σ.comp P.subtype) (fun g => A (g : G)) (fun g => hA (g : G))
    (fun z => (hcont z).comp continuous_subtype_val) (e x) (he0 x hx0) h hd'
  refine ⟨φ, P, hφ, hP, hgroups, J, hi, hc, E, hf, w, hw, ?_⟩
  rintro _ ⟨g, hg', rfl⟩
  exact hl g hg'

end Q473.Limit
