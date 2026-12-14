import Q474.Presentation
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
namespace Q474
variable {X : Scheme.{0}} {F : Type} [Field F] [NumberField F]
    {ι κ τ : Type} {L M N : X.Line}

omit [NumberField F] in
theorem nonzero_values (x : X.pt F) {r : ι → X.Raw} (h : L.Generates r) :
    (fun i => x.eval (r i)) ≠ 0 := by
  obtain ⟨i,hi⟩ := h.exists_isUnit x.support
  intro hz
  exact (hi.map x.evalOs).ne_zero (congrFun hz i)

theorem tensor_height [Fintype ι] [Fintype κ] (x : X.pt F)
    (s : ι → X.Raw) (t : κ → X.Raw) (hs : L.Generates s) (ht : M.Generates t) :
    projectiveHeight (fun i : ι × κ => x.eval (s i.1 * t i.2)) =
      projectiveHeight (fun i => x.eval (s i)) + projectiveHeight (fun j => x.eval (t j)) := by
  simp only [map_mul]
  rw [projectiveHeight_eq (Set.finite_range _), projectiveHeight_eq (Set.finite_range _),
    projectiveHeight_eq (Set.finite_range _), Height.logHeight_fun_mul_eq
      (nonzero_values x hs) (nonzero_values x ht), add_div]

theorem tensor_power_height [Fintype ι] (x : X.pt F) (r : ι → X.Raw) (a : ℕ) :
    projectiveHeight (fun i => x.eval (r i ^ a)) =
      (a : ℝ) * projectiveHeight (fun i => x.eval (r i)) := by
  simp only [map_pow]
  rw [projectiveHeight_eq (Set.finite_range _), projectiveHeight_eq (Set.finite_range _)]
  change Height.logHeight ((fun i => x.eval (r i)) ^ a) / _ = _
  rw [Height.logHeight_pow, mul_div_assoc]

/-- If A = L^a / N, the error height is exactly a times the first
height minus the projective coordinate height. -/
theorem adapted_error [Fintype ι] [Fintype κ] [Fintype τ]
    {A B : X.Modules} (ha : Represents L A) (a : ℕ) (hb : Represents (L^a / N) B)
    (r : ι → X.Raw) (s : κ → X.Raw) (t : τ → X.Raw)
    (hr : (L * M).Generates r) (hs : M.Generates s) (ht : N.Generates t) :
    ∃ (H : Presentation A) (G : Presentation B),
      ∀ (E : Type) [Field E] [NumberField E] (x : X.pt E),
        G.height x = (a : ℝ) * H.height x - projectiveHeight (fun j => x.eval (t j)) := by
  have eq : (L^a / N) * (M^a * N) = (L * M)^a := by
    rw [mul_pow, mul_comm (M^a) N, ← mul_assoc, div_mul_cancel]
  have hpos : ((L^a / N) * (M^a * N)).Generates (fun i => r i ^ a) := eq.symm ▸ hr.pow a
  obtain ⟨H,hH⟩ := exact_presentation ha r s hr hs
  obtain ⟨G,hG⟩ := exact_presentation hb _ _ hpos ((hs.pow a).mul ht)
  refine ⟨H,G,?_⟩
  intro E _ _ x
  rw [hG E x,hH E x,tensor_height x _ _ (hs.pow a) ht,
    tensor_power_height,tensor_power_height]
  ring

end Q474
