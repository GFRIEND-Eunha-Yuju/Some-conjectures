import PMNested42

/-!
# Fixed frames over the nested Runge atlas

Take a single regular frame on the outer chart. The same frame is used on
all overlaps at all levels. Scalar evaluation against *any* stalk-linear
functional reduces to a finite sum in the residue field. No norm or
topology on spaces of stalks is used.
-/
noncomputable section
open Filter Function Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open HolRing Positive.CartanPerturbation
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Positive.Nested42.Patch
variable {X : Type} [TopologicalSpace X] [Plots X] {M : ModSh.{0,0,0} (HolSheaf X)}
  (P : Patch M)

instance fintypeJ : Fintype P.J := @Fintype.ofFinite _ P.finite

def basis := P.free.choose

theorem basis_reg : ((HolSheaf X).free P.J).HomRegOn M P.e.source P.basis :=
  P.free.choose_spec.1

theorem basis_inv : ∃ g : ∀ x, M x →ₗ[HolSheaf X x] (P.J →₀ HolSheaf X x),
    M.HomRegOn ((HolSheaf X).free P.J) P.e.source g ∧
    ∀ x ∈ P.e.source, LeftInverse (g x) (P.basis x) ∧ RightInverse (g x) (P.basis x) :=
  P.basis_reg.exists_inverse P.e.open_source P.free.choose_spec.2

/-- The algebraic coordinate map on stalks; not assumed to be an isomorphism
outside the given chart. -/
def synth (x : X) : (P.J → HolSheaf X x) →ₗ[HolSheaf X x] M x :=
  (P.basis x).comp (Finsupp.linearEquivFunOnFinite _ _ _).symm.toLinearMap

lemma synth_reg {x : X} (hx : x ∈ P.e.source) (s : P.J → (HolSheaf X).Raw)
    (hs : ∀ k, (HolSheaf X).RegAt x (s k)) :
    M.RegAt x (fun y => P.synth y (fun k => s k y)) := by
  apply P.basis_reg hx
  apply RingSh.free_regAt_iff_of_finite.mpr
  intro k
  exact hs k

lemma synth_value (x : X) (l : M x →ₗ[HolSheaf X x] HolSheaf X x)
    (s : P.J → HolSheaf X x) :
    value (l (P.synth x s)) = ∑ k, value (s k) * value (l (P.basis x (Finsupp.single k 1))) := by
  let v := (Finsupp.linearEquivFunOnFinite (HolSheaf X x) (HolSheaf X x) P.J).symm s
  have ev : v = ∑ k, s k • Finsupp.single k (1 : HolSheaf X x) := by
    simp only [Finsupp.smul_single_one]
    exact v.sum_single.symm.trans (v.sum_fintype Finsupp.single fun k => Finsupp.single_zero k)
  change value (l (P.basis x v)) = _
  rw [ev, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, smul_eq_mul, map_mul]

/-- Each regular section can be expressed in this frame on the *whole*
open subset, not just separately at each point. -/
lemma coordinates {V : Opens X} (hV : (V : Set X) ⊆ P.e.source) (s : M.Raw)
    (hs : ∀ x ∈ V, M.RegAt x s) :
    ∃ f : P.J → (HolSheaf X).Raw, (∀ k, ∀ x ∈ V, (HolSheaf X).RegAt x (f k)) ∧
    ∀ x ∈ V, P.synth x (fun k => f k x) = s x := by
  obtain ⟨g,hg,hi⟩ := P.basis_inv
  refine ⟨fun k x => g x (s x) k, fun k x hx => ?_, fun x hx => ?_⟩
  · exact RingSh.free_regAt_iff_of_finite.mp (hg (hV hx) (hs x hx)) k
  · let e := Finsupp.linearEquivFunOnFinite (HolSheaf X x) (HolSheaf X x) P.J
    change P.basis x (e.symm (e (g x (s x)))) = s x
    rw [e.symm_apply_apply]
    exact (hi x (hV hx)).2 _
end Positive.Nested42.Patch
