import Q474.ProductPresentation

open AlgebraicGeometry CategoryTheory Finset
open OAI.NumberTheory.Transcendence LineBundle
namespace Q474.Geometry
variable {X : Scheme.{0}} {ι : Type}

theorem product_picks (M : ι → X.Line) (κ : ι → Type) [∀ i, Fintype (κ i)]
    (t : ∀ i, κ i → X.Raw) (ht : ∀ i, (M i).Generates (t i)) (S : Finset ι) :
    ∃ (τ : Type) (_ : Fintype τ) (u : τ → X.Raw) (pick : (∀ i, κ i) → τ),
      (∏ i ∈ S, M i).Generates u ∧ ∀ a, u (pick a) = ∏ i ∈ S, t i (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => (),?_,fun _ => by simp⟩
    rw [prod_empty]
    exact ⟨fun _ => LineBundle.reg_one _, fun _ => ⟨(),isUnit_one⟩⟩
  | @insert i S hi ih =>
    obtain ⟨τ,hτ,u,pick,hu,he⟩ := ih
    rw [prod_insert hi]
    refine ⟨κ i × τ,inferInstance,_,fun a => (a i,pick a),(ht i).mul hu,?_⟩
    intro a
    change t i (a i) * u (pick a) = _
    rw [he,prod_insert hi]

variable {B D M A N : X.Line} {κ τ μ ν : Type}

theorem comparison_columns (l : ℕ) (z : X.Raw) (hz : (B^l * D / M).Reg z)
    (r : ι → X.Raw) (s : κ → X.Raw) (t : τ → X.Raw)
    (v : μ → X.Raw) (w : ν → X.Raw)
    (hr : (B * A).Generates r) (hs : A.Generates s) (ht : M.Generates t)
    (hv : (B^l * D / M * N).Generates v) (hw : N.Generates w) :
    (D * ((B * A)^l * N)).Generates
      (fun j : (κ × τ) × (μ ⊕ ν) => s j.1.1 ^ l * t j.1.2 *
        Sum.elim v (fun b => z * w b) j.2) ∧
    ((B * A)^l * N).Generates (fun j : ι × ν => r j.1 ^ l * w j.2) := by
  have eq : D * ((B * A)^l * N) = A^l * M * (B^l * D / M * N) := by
    rw [mul_pow, ← mul_assoc (A^l * M), mul_assoc (A^l) M, mul_comm M (_ / M), div_mul_cancel]
    ac_rfl
  rw [eq]
  exact ⟨((hs.pow l).mul ht).mul (append_generates hv hw hz),(hr.pow l).mul hw⟩

end Q474.Geometry
