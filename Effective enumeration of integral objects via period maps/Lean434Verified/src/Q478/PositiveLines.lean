import Q478.PolarizedAction

/-! # Intrinsic description of the weight-one period domain -/
open UpperHalfPlane Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
noncomputable section
namespace Q478.Twelve.WeightOne
set_option maxHeartbeats 1000000

/-- A polarized Hodge line, specified independently of a half-plane coordinate. -/
def Polarized (L : Submodule ℂ V) : Prop :=
  Module.finrank ℂ L = 1 ∧ (∀ v ∈ L, ∀ w ∈ L, form v w = 0) ∧
    ∀ v ∈ L, v ≠ 0 → 0 < (Complex.I * form v (bar v)).re

theorem polarized (z : ℍ) : Polarized (line z) := by
  have hn : vector z ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg Prod.snd h : (1 : ℂ) = 0)
  exact ⟨finrank_span_singleton hn, fun _ hv _ hw ↦ isotropic hv hw, fun _ hv ↦ positive hv⟩

/-- Positivity excludes the point at infinity. The second coordinate then gives
an intrinsic affine normalization, and isotropy determines the full line. -/
theorem exists_unique_coordinate {L : Submodule ℂ V} (h : Polarized L) :
    ∃! z : ℍ, line z = L := by
  obtain ⟨hd,hi,hp⟩ := h
  have ht : Nontrivial L := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℂ L)
  obtain ⟨v,hv⟩ := exists_ne (0 : L)
  have hn : v.val ≠ 0 := fun e ↦ hv (Subtype.ext e)
  have hu : v.val.2 ≠ 0 := by
    intro he
    have := hp v.val v.property hn
    simp [form,bar,he] at this
  let t : ℂ := v.val.1 / v.val.2
  have he : (t,(1 : ℂ)) ∈ L := by
    have e : (t, (1 : ℂ)) = (v.val.2)⁻¹ • v.val := by
      apply Prod.ext <;> simp [t,div_eq_mul_inv,hu,mul_comm]
    rw [e]
    exact L.smul_mem _ v.property
  have hpos : 0 < t.im := by
    have ha := hp _ he (by simp)
    simp [form,bar,Complex.mul_re] at ha
    linarith
  let z : ℍ := ⟨t,hpos⟩
  have heq : line z = L := by
    apply le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he))
    intro w hw
    have eq := hi w hw _ he
    change w.2 * t - w.1 * 1 = 0 at eq
    rw [mul_one, sub_eq_zero] at eq
    change w ∈ line z
    rw [mem_line]
    change w.1 = w.2 * t
    exact eq.symm
  exact ⟨z, heq, fun _ e ↦ line_injective (e.trans heq.symm)⟩

def coordinates : ℍ ≃ {L : Submodule ℂ V // Polarized L} :=
  Equiv.ofBijective (fun z ↦ ⟨line z, polarized z⟩) (by
    refine ⟨fun _ _ h ↦ line_injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨L,h⟩
    obtain ⟨z,hz,_⟩ := exists_unique_coordinate h
    exact ⟨z,Subtype.ext hz⟩)

theorem real_form (v w : V) : form (bar v) (bar w) = conj (form v w) := by
  simp [bar,form]

theorem alternating (v : V) : form v v = 0 := by simp [form,mul_comm]

theorem nondegenerate (v : V) (h : ∀ w, form v w = 0) : v = 0 := by
  apply Prod.ext
  · simpa [form] using h (0,1)
  · simpa [form] using h (1,0)

/-- A bilinear polarization on the complexification. -/
def bilinear : LinearMap.BilinForm ℂ V where
  toFun v :=
    { toFun := form v
      map_add' := by intro x y; simp [form]; ring
      map_smul' := by intro a x; simp [form]; ring }
  map_add' := by intro x y; apply LinearMap.ext; intro v; simp [form]; ring
  map_smul' := by intro a x; apply LinearMap.ext; intro v; simp [form]; ring

#print axioms polarized
#print axioms exists_unique_coordinate
#print axioms coordinates
#print axioms nondegenerate
#print axioms bilinear
end Q478.Twelve.WeightOne
