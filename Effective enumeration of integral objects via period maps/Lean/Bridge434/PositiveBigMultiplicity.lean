import PositiveBigRam
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence Scheme.IdealSheafData
namespace Positive
set_option maxHeartbeats 1800000

variable {k : Type} [Field k] {X Y : Scheme.{0}} {π : Y ⟶ Sp k} {D : Set Y}

theorem boundary_multiplicities [CompactSpace X] (μ : X ⟶ Y)
    (h : NC π D) (h' : SNC (μ ≫ π) (μ ⁻¹' D)) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData) (a : Fin n → ℕ),
      (μ ≫ π).SNC E ∧ (∀ i, IsIrreducible ((E i).support : Set X)) ∧
      (∀ x, μ x ∈ D ↔ ∃ i, x ∈ (E i).support) ∧
      (∀ i, 0 < a i) ∧ (boundaryIdeal D).comap μ = ∏ i, E i ^ a i := by
  obtain ⟨ι,I,hs,hd⟩ := h'
  obtain ⟨n,E,p,he,ir,sp⟩ := hs.split
  have hsupp (x : X) : μ x ∈ D ↔ ∃ i, x ∈ (E i).support := by
    change x ∈ μ ⁻¹' D ↔ _
    rw [hd x]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,_,hj⟩ := (sp.mem_iff i x).mp hi
      exact ⟨j,hj⟩
    · rintro ⟨j,hj⟩
      exact ⟨p j,(sp.mem_iff (p j) x).mpr ⟨j,rfl,hj⟩⟩
  have hu : (((boundaryIdeal D).comap μ).support : Set X) =
      ⋃ i, ((E i).support : Set X) := by
    ext x
    rw [Set.mem_iUnion]
    exact (mem_support_comap _ _ _).trans
      ((mem_support_boundaryIdeal h.isClosed).trans (hsupp x))
  obtain ⟨a,ha,eq⟩ := he.exists_decomposition ir ((boundaryIdeal D).comap μ)
    (fun x => ⟨_,((cuts_boundary h.isCartier).comap μ).stalk x⟩) hu
  exact ⟨n,E,a,he,ir,hsupp,ha,eq⟩

theorem ram_ideal_of_multiplicity (μ : X ⟶ Y) {n m : ℕ}
    {E : Fin n → X.IdealSheafData} {a : Fin n → ℕ}
    (he : (μ ≫ π).SNC E) (hs : ∀ x, μ x ∈ D ↔ ∃ i, x ∈ (E i).support)
    (eq : (boundaryIdeal D).comap μ = ∏ i, E i ^ a i) (hm : ∀ i, m ≤ a i) :
    (boundaryIdeal D).comap μ ≤ boundaryIdeal (μ ⁻¹' D) ^ m := by
  have hd : boundaryIdeal (μ ⁻¹' D) = ∏ i, E i := boundaryIdeal_eq_prod he hs
  have hf : (∏ i, E i ^ a i) = (∏ i, E i) ^ m * ∏ i, E i ^ (a i - m) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_add, Nat.add_sub_of_le (hm i)]
  rw [eq,hd,hf,le_iff_stalk]
  intro x
  rw [stalk_mul]
  first | exact Ideal.mul_le_right | exact Ideal.mul_le_left

theorem eff_ram_of_multiplicity (μ : X ⟶ Y) {n m : ℕ} (h : NC π D)
    (hx : ∃ x, μ x ∉ D) {E : Fin n → X.IdealSheafData} {a : Fin n → ℕ}
    (he : (μ ≫ π).SNC E) (hs : ∀ x, μ x ∈ D ↔ ∃ i, x ∈ (E i).support)
    (eq : (boundaryIdeal D).comap μ = ∏ i, E i ^ a i) (hm : ∀ i, m ≤ a i) :
    Eff (μ.lineMap (boundaryLine D) / boundaryLine (μ ⁻¹' D) ^ m) :=
  eff_ram_of_ideal μ h ⟨Fin n,E,he,hs⟩ hx (ram_ideal_of_multiplicity μ he hs eq hm)

#print axioms boundary_multiplicities
#print axioms ram_ideal_of_multiplicity
#print axioms eff_ram_of_multiplicity
end Positive
