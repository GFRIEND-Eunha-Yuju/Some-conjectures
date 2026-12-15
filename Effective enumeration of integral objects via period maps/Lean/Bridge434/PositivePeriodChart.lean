import Q478.HodgeGlue
import Mathlib

open Q478.Hodge
namespace Positive

variable {X Y R D : Type*} (G : Type*) [Group G] [MulAction G D]

def periodFixers (f : X → D) : Subgroup G where
  carrier := chartFixers G f
  one_mem' := fun _ => one_smul G _
  mul_mem' := by
    intro g h hg hh x
    rw [mul_smul,hh x,hg x]
  inv_mem' := by
    intro g hg x
    exact (congrArg (fun d : D => g⁻¹ • d) (hg x).symm).trans (inv_smul_smul g _)

variable {G} [TopologicalSpace X] {f : X → D}

theorem periodFixers_restrict (hf : chartContinuation G f)
    {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) :
    periodFixers G (fun x : U => f x.val) = periodFixers G f := by
  apply Subgroup.ext
  intro g
  exact ⟨fun h => hf g U ho hne (fun x hx => h ⟨x,hx⟩),
    fun h x => h x.val⟩

variable [TopologicalSpace R] [Nonempty R] {p : R → X} {q : R → Y} {t : Y → D}

theorem period_change_iff (hf : chartContinuation G f) (hp : IsOpenMap p)
    {g : G} (hg : ∀ r, g • f (p r) = t (q r)) (b : G) :
    (∀ r, b • f (p r) = t (q r)) ↔ g⁻¹ * b ∈ periodFixers G f := by
  constructor
  · exact fun hb => change_ratio_fixes hf hp (fun r => (hb r).trans (hg r).symm)
  · intro h r
    have e := congrArg (fun d : D => g • d) (h (p r))
    simp only [mul_smul,smul_inv_smul] at e
    exact e.trans (hg r)

theorem period_chart_change [Countable G] [BaireSpace R] [TopologicalSpace Y]
    [TopologicalSpace D] [T2Space D] [ContinuousConstSMul G D]
    (hf : chartContinuation G f) (ht : chartContinuation G t)
    (hp : IsOpenMap p) (hq : IsOpenMap q)
    (hsrc : Continuous (f ∘ p)) (htgt : Continuous (t ∘ q))
    (orbit : ∀ r, ∃ g : G, g • f (p r) = t (q r))
    (extend : ∀ (g : G) (U : Set R), IsOpen U → U.Nonempty →
      Set.EqOn (fun r => g • f (p r)) (t ∘ q) U →
      (fun r => g • f (p r)) = t ∘ q) :
    ∃ g : G, (∀ r, g • f (p r) = t (q r)) ∧
      (∀ k : G, g⁻¹ * k * g ∈ periodFixers G f ↔ k ∈ periodFixers G t) ∧
      ∀ b : G, (∀ r, b • f (p r) = t (q r)) ↔ g⁻¹ * b ∈ periodFixers G f := by
  obtain ⟨g,hg⟩ := exists_global_change
    (source := fun g : G => fun r => g • f (p r)) (target := t ∘ q)
    (fun g => hsrc.const_smul g) htgt orbit extend
  have he : ∀ r, g • f (p r) = t (q r) := congrFun hg
  exact ⟨g,he,chartFixers_conjugate hf ht hp hq he,period_change_iff hf hp he⟩

#print axioms periodFixers_restrict
#print axioms period_chart_change
end Positive
