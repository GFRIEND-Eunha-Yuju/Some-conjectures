import Mathlib

/-! Transfer of a uniform derived-length bound from equivariant reductions. -/

namespace Q473.Limit

section Actions

variable {G X : Type*} [Group G] [MulAction G X]
variable {ι : Type*} {K V : ι → Type*}
variable [∀ i, Group (K i)] [∀ i, MulAction (K i) (V i)]

/-- No surjectivity assumption is needed when the hypothesis uses the image at each level. -/
theorem derived_fixes_of_levels (ρ : ∀ i, G →* K i) (π : ∀ i, X → V i)
    (sep : ∀ x y, (∀ i, π i x = π i y) → x = y)
    (eqv : ∀ i g x, π i (g • x) = ρ i g • π i x) {h : ℕ} {v : X}
    (fixed : ∀ i (g : (ρ i).range), g ∈ Subgroup.derivedSeries (ρ i).range h →
      (g : K i) • π i v = π i v) :
    ∀ g ∈ Subgroup.derivedSeries G h, g • v = v := by
  intro g hg
  apply sep
  intro i
  rw [eqv]
  exact fixed i ((ρ i).rangeRestrict g)
    (Subgroup.map_derivedSeries_le_derivedSeries (ρ i).rangeRestrict h ⟨g, hg, rfl⟩)

/-- Subgroup form, with the image written as the map of the ambient subgroup. -/
theorem derived_fixes_of_subgroup_levels (H : Subgroup G)
    (ρ : ∀ i, G →* K i) (π : ∀ i, X → V i)
    (sep : ∀ x y, (∀ i, π i x = π i y) → x = y)
    (eqv : ∀ i g x, π i (g • x) = ρ i g • π i x) {h : ℕ} {v : X}
    (fixed : ∀ i (g : H.map (ρ i)), g ∈ Subgroup.derivedSeries (H.map (ρ i)) h →
      (g : K i) • π i v = π i v) :
    ∀ g ∈ Subgroup.derivedSeries H h, (g : G) • v = v := by
  intro g hg
  apply sep
  intro i
  rw [eqv]
  let f : H →* H.map (ρ i) := ((ρ i).comp H.subtype).codRestrict (H.map (ρ i))
    (fun a => ⟨a.val, a.property, rfl⟩)
  exact fixed i (f g) (Subgroup.map_derivedSeries_le_derivedSeries f h ⟨g, hg, rfl⟩)

/-- The stages at which the three properties hold may depend on the level.
No common stage for all levels is required. -/
theorem derived_fixes_of_stabilized_levels (H : Subgroup G)
    (ρ : ∀ i, G →* K i) (π : ∀ i, X → V i)
    (sep : ∀ x y, (∀ i, π i x = π i y) → x = y)
    (eqv : ∀ i g x, π i (g • x) = ρ i g • π i x) {h : ℕ} {v : X}
    {Hn : ℕ → Subgroup G} {vn : ℕ → X}
    (groups : ∀ i, ∀ᶠ n in Filter.atTop, (Hn n).map (ρ i) = H.map (ρ i))
    (vectors : ∀ i, ∀ᶠ n in Filter.atTop, π i (vn n) = π i v)
    (fixed : ∀ i, ∀ᶠ n in Filter.atTop, ∀ g : (Hn n).map (ρ i),
      g ∈ Subgroup.derivedSeries ((Hn n).map (ρ i)) h →
      (g : K i) • π i (vn n) = π i (vn n)) :
    ∀ g ∈ Subgroup.derivedSeries H h, (g : G) • v = v := by
  apply derived_fixes_of_subgroup_levels H ρ π sep eqv
  intro i
  obtain ⟨n, hG, hv, hf⟩ := ((groups i).and ((vectors i).and (fixed i))).exists
  rw [← hG, ← hv]
  exact hf

/-- In particular one can pass from an integral lattice to its rational representation. -/
theorem derived_fixes_equivariant_image {Y : Type*} [MulAction G Y] (f : X → Y)
    (eqv : ∀ (g : G) (x : X), f (g • x) = g • f x) {h : ℕ} {v : X}
    (fixed : ∀ g ∈ Subgroup.derivedSeries G h, g • v = v) :
    ∀ g ∈ Subgroup.derivedSeries G h, g • f v = f v := by
  intro g hg
  rw [← eqv, fixed g hg]

/-- Continuity extends pointwise fixation to the closure of the derived subgroup. -/
theorem derived_closure_fixes [TopologicalSpace G] [TopologicalSpace X] [T2Space X]
    [ContinuousSMul G X] {h : ℕ} {v : X}
    (fixed : ∀ g ∈ Subgroup.derivedSeries G h, g • v = v) :
    ∀ g ∈ closure (Subgroup.derivedSeries G h : Set G), g • v = v := by
  have hclosed : IsClosed {g : G | g • v = v} :=
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  exact fun _ hg => closure_minimal (fun g hg' => fixed g hg') hclosed hg

/-- Normality gives simultaneous fixation of every conjugate of the original vector. -/
theorem derived_fixes_orbit {h : ℕ} {v : X}
    (fixed : ∀ g ∈ Subgroup.derivedSeries G h, g • v = v) :
    ∀ g ∈ Subgroup.derivedSeries G h, ∀ x ∈ MulAction.orbit G v, g • x = x := by
  intro g hg x hx
  obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hx
  have hconj := fixed _ ((Subgroup.derivedSeries_normal G h).conj_mem g hg a⁻¹)
  rw [inv_inv, mul_smul, mul_smul] at hconj
  exact (inv_smul_eq_iff.mp hconj)

end Actions

section ClosedDerived

open scoped commutatorElement

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Closing both inputs of a commutator subgroup does not change its closure. -/
theorem closed_commutator_eq (A B : Subgroup G) :
    (⁅A.topologicalClosure, B.topologicalClosure⁆ : Subgroup G).topologicalClosure =
      (⁅A, B⁆ : Subgroup G).topologicalClosure := by
  apply le_antisymm
  · have hc := (⁅A, B⁆ : Subgroup G).isClosed_topologicalClosure
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.mpr ?_) hc
    intro x hx y hy
    have hleft : IsClosed {a : G | ⁅a, y⁆ ∈ (⁅A, B⁆ : Subgroup G).topologicalClosure} :=
      hc.preimage (show Continuous (fun a : G => ⁅a, y⁆) by
        simp only [commutatorElement_def]
        fun_prop)
    refine closure_minimal (s := (A : Set G)) ?_ hleft hx
    intro a ha
    have hright : IsClosed {b : G | ⁅a, b⁆ ∈ (⁅A, B⁆ : Subgroup G).topologicalClosure} :=
      hc.preimage (show Continuous (fun b : G => ⁅a, b⁆) by
        simp only [commutatorElement_def]
        fun_prop)
    refine closure_minimal (s := (B : Set G)) ?_ hright hy
    intro b hb
    exact (⁅A, B⁆ : Subgroup G).le_topologicalClosure
      (Subgroup.commutator_mem_commutator ha hb)
  · exact Subgroup.topologicalClosure_mono
      (Subgroup.commutator_mono A.le_topologicalClosure B.le_topologicalClosure)

/-- Thus taking the closure at every derived step gives the closure of the
abstract derived series at the same index. -/
theorem derived_closure_succ (h : ℕ) :
    (Subgroup.derivedSeries G (h + 1)).topologicalClosure =
      (⁅(Subgroup.derivedSeries G h).topologicalClosure,
        (Subgroup.derivedSeries G h).topologicalClosure⁆ : Subgroup G).topologicalClosure := by
  rw [Subgroup.derivedSeries_succ, closed_commutator_eq]

end ClosedDerived

end Q473.Limit
