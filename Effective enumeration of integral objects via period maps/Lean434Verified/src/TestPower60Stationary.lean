import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
import OAI.NumberTheory.Transcendence.Geo.QC.Cohom

/-! A uniform bound on scalar-power torsion of a coherent sheaf.
The kernel sheaf, not just the ambient sheaf, is generated on each affine
by its sections. This allows zero divisors and nonreduced schemes. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry Topology OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Z : Scheme.{0}}

/-- On an affine, containment of kernels on sections implies containment
on stalks, by quasi-coherence and generation of the first kernel. -/
private lemma ker_at (M : ModSh.{0,0,0} Z.𝒪) (hm : M.QC) {U : Z.Opens}
    (hu : IsAffineOpen U) (f g : M.Hom M)
    (h : LinearMap.ker (f.sec U) ≤ LinearMap.ker (g.sec U))
    (x : Z) (hx : x ∈ U) (a : M x) (ha : f x a = 0) : g x a = 0 := by
  have hK := (QC.ker f hm hm).secModels hu
  have hall : ⊤ ≤ LinearMap.ker ((g x).comp (f.ker.subtype x)) := by
    rw [← (hK.bc x ⟨hx⟩).span_range, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    have ht : f.ker.subtype.sec U t ∈ LinearMap.ker (f.sec U) := by
      apply LinearMap.mem_ker.mpr
      apply Sheets.Hom.ext
      funext y hy
      exact (t y hy).property
    exact congrArg (fun b : M.Sec U ↦ b x ⟨hx⟩) (LinearMap.mem_ker.mp (h ht))
  exact hall (Submodule.mem_top : (⟨a, ha⟩ : f.ker.mod x) ∈ ⊤)

private lemma affine_bound [IsLocallyNoetherian Z] (M : ModSh.{0,0,0} Z.𝒪)
    (hm : M.FP) (s : Z.𝒪.Sections) {U : Z.Opens} (hu : IsAffineOpen U) :
    ∃ k : ℕ, ∀ i ≥ k, ∀ n : ℕ, ∀ x ∈ U, ∀ a : M x,
      M.smulEnd (s ^ (n+i)) x a = 0 → M.smulEnd (s ^ i) x a = 0 := by
  have := hu.noetherian_sec
  have := hm.finite_sec hu
  let K : ℕ →o Submodule (Z.𝒪.Sec U) (M.Sec U) :=
    { toFun := fun j ↦ LinearMap.ker ((M.smulEnd (s ^ j)).sec U)
      monotone' := by
        intro i j hij t ht
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
        apply LinearMap.mem_ker.mpr
        apply Sheets.Hom.ext
        funext x hx
        have he : (s ^ i) x () • t x hx = 0 :=
          congrArg (fun b : M.Sec U ↦ b x hx) (LinearMap.mem_ker.mp ht)
        rw [Nat.add_comm, pow_add]
        change ((s ^ r) x () * (s ^ i) x ()) • t x hx = 0
        rw [mul_smul, he, smul_zero] }
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance K
  refine ⟨k, fun i hi n ↦ ker_at M hm.qc hu _ _ ?_⟩
  exact ((hk (n+i) (hi.trans (Nat.le_add_left i n))).symm.trans (hk i hi)).le

/-- One exponent works for all stalks and all further powers. -/
lemma stationary [IsNoetherian Z] (M : ModSh.{0,0,0} Z.𝒪) (hm : M.FP)
    (s : Z.𝒪.Sections) :
    ∃ k : ℕ, ∀ n : ℕ, ∀ x : Z, ∀ a : M x,
      (M.smulEnd (s ^ (n+k))) x a = 0 → (M.smulEnd (s ^ k)) x a = 0 := by
  classical
  let I := {U : Z.Opens // IsAffineOpen U}
  choose k hk using fun U : I ↦ affine_bound M hm s U.property
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : I ↦ (U.val : Set Z)) (fun U ↦ U.val.isOpen) (by
      intro x _
      obtain ⟨U, hu, hx, _⟩ := ModSh.exists_affine (Filter.univ_mem (f := 𝓝 x))
      exact Set.mem_iUnion.mpr ⟨⟨U, hu⟩, hx⟩)
  refine ⟨t.sup k, fun n x a ha ↦ ?_⟩
  obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact hk U _ (Finset.le_sup hU) n x hx a ha

#print axioms stationary
end Q478.Power60
