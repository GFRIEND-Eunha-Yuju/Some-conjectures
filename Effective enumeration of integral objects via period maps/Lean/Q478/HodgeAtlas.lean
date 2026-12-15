import Mathlib.Topology.Maps.Basic
import Mathlib.Algebra.Group.Action.Defs

namespace Q478.Hodge

variable {X Y R D G : Type*}

variable [Group G] [MulAction G D]

def chartFixers (G : Type*) [Group G] [MulAction G D] (f : X → D) : Set G :=
  {g | ∀ x, g • f x = f x}

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace R]

/-- Analytic continuation on the source chart is supplied separately. -/
def chartContinuation (G : Type*) [Group G] [MulAction G D] (f : X → D) : Prop :=
  ∀ (g : G) (s : Set X), IsOpen s → s.Nonempty →
    (∀ x ∈ s, g • f x = f x) → g ∈ chartFixers G f

theorem fixes_of_open_projection [Nonempty R] {f : X → D}
    (hf : chartContinuation G f) {p : R → X} (hp : IsOpenMap p)
    {k : G} (hk : ∀ r, k • f (p r) = f (p r)) : k ∈ chartFixers G f := by
  apply hf k (p '' Set.univ) (hp _ isOpen_univ) (Set.univ_nonempty.image p)
  rintro _ ⟨r, _, rfl⟩
  exact hk r

theorem chartFixers_conjugate [Nonempty R] {f : X → D} {t : Y → D}
    (hf : chartContinuation G f) (ht : chartContinuation G t)
    {p : R → X} {q : R → Y} (hp : IsOpenMap p) (hq : IsOpenMap q)
    {g : G} (hg : ∀ r, g • f (p r) = t (q r)) (k : G) :
    g⁻¹ * k * g ∈ chartFixers G f ↔ k ∈ chartFixers G t := by
  constructor
  · intro h
    apply fixes_of_open_projection ht hq
    intro r
    have hx := congrArg (fun z : D => g • z) (h (p r))
    simp only [mul_smul, smul_inv_smul, hg] at hx
    exact hx
  · intro h
    apply fixes_of_open_projection hf hp
    intro r
    rw [mul_smul, mul_smul, hg r, h (q r), ← hg r, inv_smul_smul]

theorem change_ratio_fixes [Nonempty R] {f : X → D}
    (hf : chartContinuation G f) {p : R → X} (hp : IsOpenMap p)
    {g b : G} (h : ∀ r, g • f (p r) = b • f (p r)) :
    b⁻¹ * g ∈ chartFixers G f := by
  apply fixes_of_open_projection hf hp
  intro r
  rw [mul_smul, h r, inv_smul_smul]

end Q478.Hodge
