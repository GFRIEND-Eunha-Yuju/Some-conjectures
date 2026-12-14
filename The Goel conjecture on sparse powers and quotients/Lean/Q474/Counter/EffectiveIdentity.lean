import Q474.Counter.UniformReduction
import Q474.Counter.EffectiveDen

/-! Search for a radical identity. The witness is a list of products
whose second factors belong to the input list of equations. -/

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open Q474.Decision
open scoped Classical NumberField
namespace Q474.Counter

variable {K ι : Type} [Field K]

def VanishesOn (ps : List (MvPolynomial ι K)) (f : MvPolynomial ι K) : Prop :=
  ∀ (F : Type) [Field F] (e : K →+* F) (u : ι → F),
    (∀ p ∈ ps, p.eval₂ e u = 0) → f.eval₂ e u = 0

def PowerIdentity {R : Type} [CommRing R] (ps : List R) (f : R)
    (w : ℕ × List (R × R)) : Prop :=
  (∀ z ∈ w.2, z.2 ∈ ps) ∧ (w.2.map (fun z => z.1 * z.2)).sum = f ^ w.1

theorem powerIdentity_exists {ps : List (MvPolynomial ι K)} {f : MvPolynomial ι K}
    (h : VanishesOn ps f) : ∃ w, PowerIdentity ps f w := by
  obtain ⟨d,a,he⟩ := poly_identity_of_fields ps.get f (by
    intro F _ e u hp
    apply h F e u
    intro p hm
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    exact hp i)
  refine ⟨(d,List.ofFn fun i => (a i,ps.get i)),?_,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hz
    exact List.get_mem _ i
  · simp only [List.map_ofFn, Function.comp_apply,Fin.sum_ofFn]
    exact he

set_option maxHeartbeats 1500000 in
theorem effective_powerIdentity :
    Can (ALL (ι K : Type) [Field K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (ps : List (MvPolynomial ι K)) (f : MvPolynomial ι K),
      ALL (_ : VanishesOn ps f),
      FIND w : ℕ × List (MvPolynomial ι K × MvPolynomial ι K), PowerIdentity ps f w) := by
  eff_intro' ι K ps f h
  eff_search
  · exact powerIdentity_exists h
  · eff_change enumerate (ℕ × List (AddMonoidAlgebra K (ι →₀ ℕ) × AddMonoidAlgebra K (ι →₀ ℕ)))
    eff
  · eff_intro w
    eff_apply can_semi_of_decide
    unfold PowerIdentity
    eff

def ControlsReduction (D : ℕ) (ps : List (MvPolynomial ι K)) (f : MvPolynomial ι K) : Prop :=
  0 < D ∧ ∀ (L : Type) [Field L] [NumberField L] (e : K →+* L) (v : FinPlace L),
    v.valuation L (D : L) = 1 → ∀ u : ι → L, (∀ j, v.valuation L (u j) ≤ 1) →
    (∀ p ∈ ps, v.valuation L (p.eval₂ e u) < 1) → v.valuation L (f.eval₂ e u) < 1

theorem controlsReduction_of_identity {ps : List (MvPolynomial ι K)} {f : MvPolynomial ι K}
    {w : ℕ × List (MvPolynomial ι K × MvPolynomial ι K)} (hw : PowerIdentity ps f w)
    {D : ℕ} (hc : ClearsPolys D (w.2.map Prod.fst)) : ControlsReduction D ps f := by
  refine ⟨hc.1,?_⟩
  intro L _ _ e v hv u hu hp
  refine reduction_of_power_identity v e u hu (fun i => (w.2.get i).2)
    (fun i => (w.2.get i).1) f w.1 ?_ ?_ ?_
  · have h := Fin.sum_ofFn (fun i => (w.2.get i).1 * (w.2.get i).2)
    rw [← h]
    have hh := congrArg (List.map (fun z => z.1 * z.2)) (List.ofFn_get w.2)
    rw [List.map_ofFn] at hh
    exact (congrArg List.sum hh).trans hw.2
  · intro i
    exact hc.2 L e v hv _ (List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩)
  · intro i
    exact hp _ (hw.1 _ (List.get_mem _ i))

set_option maxHeartbeats 1500000 in
theorem effective_reduction :
    Can (ALL (ι K : Type) [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (ps : List (MvPolynomial ι K))
        (f : MvPolynomial ι K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : VanishesOn ps f),
      FIND D : ℕ, ControlsReduction D ps f) := by
  eff_intro' ι K a rel ps f hgen ha hr h
  eff_obtain w hw := effective_powerIdentity ι K ps f h
  · eff
  · eff
  · eff
  · eff
  eff_obtain D hD := effective_clearPolys ι K a rel (w.2.map Prod.fst) hgen ha hr
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use D
  · eff
  exact controlsReduction_of_identity hw hD

end Q474.Counter
