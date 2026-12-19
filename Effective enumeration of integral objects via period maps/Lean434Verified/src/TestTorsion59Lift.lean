import TestTorsion59Uniform

/-! A single square-zero thickening detects every positive degree when the
endomorphism kills positive cohomology. The map on cohomology in degree 0 is
not the quotient map on ambient sections unless extension is proved. -/
noncomputable section
namespace Q478.Torsion59
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
variable {Z : Scheme.{0}} {M : ModSh.{0,0,0} Z.𝒪} (u : M.Hom M)

lemma exact_quotient (reg : ∀ z, Function.Injective (u z)) :
    ShortExact u u.range.mkQ where
  inj := reg
  exact z := by
    intro s
    rw [ModSh.Sub.mkQ_stalk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  surj := u.range.mkQ_surjective

/-- Reduction from the second neighbourhood to the first. -/
def reduce : (u.comp u).range.quotient.Hom u.range.quotient :=
  (u.comp u).range.liftQ u.range.mkQ (by
    rw [ModSh.Sub.ker_mkQ]
    intro z a ha
    obtain ⟨b,rfl⟩ := ha
    exact ⟨u z b,rfl⟩)

lemma reduce_comm : (reduce u).comp (u.comp u).range.mkQ = u.range.mkQ := by
  unfold reduce
  rw [ModSh.Sub.liftQ_comp_mkQ]

lemma reduction_obstruction (reg : ∀ z, Function.Injective (u z))
    (i : ℕ) (kill : ∀ a, u.H ((i : ℤ)+1) a = 0) :
    ∀ b : u.range.quotient.H i,
      (∃ c, (reduce u).H i c = b) ↔ (exact_quotient u reg).conn (i := (i : ℤ)) rfl b = 0 := by
  let e := exact_quotient u reg
  let e₂ := exact_quotient (u.comp u) (fun z ↦ (reg z).comp (reg z))
  intro b
  constructor
  · rintro ⟨c,rfl⟩
    have k : u.comp u = (ModSh.Hom.id M).comp (u.comp u) := by rw [ModSh.Hom.id_comp]
    have l : u.range.mkQ.comp (ModSh.Hom.id M) = (reduce u).comp (u.comp u).range.mkQ := by
      rw [reduce_comm,ModSh.Hom.comp_id]
    exact (e₂.conn_natural e u (ModSh.Hom.id M) (reduce u) k l (i := (i : ℤ)) rfl c).trans (kill _)
  · intro h
    obtain ⟨a,rfl⟩ := (e.les.right (i := (i : ℤ)) rfl b).mp h
    refine ⟨(u.comp u).range.mkQ.H i a,?_⟩
    rw [← AddMonoidHom.comp_apply, ← ModSh.Hom.comp_H, reduce_comm]

/-- The quotient of the reduction map has exactly the missing higher
cohomology as its cokernel. In particular this detects non-lifts, not merely
nonzero classes on the divisor. -/
theorem reduction_exact (reg : ∀ z, Function.Injective (u z))
    (i : ℕ) (kill : ∀ a, u.H ((i : ℤ)+1) a = 0) :
    let δ := (exact_quotient u reg).conn (i := (i : ℤ)) rfl
    Function.Exact ((reduce u).H i) δ ∧ Function.Surjective δ := by
  refine ⟨fun b ↦ (reduction_obstruction u reg i kill b).symm,fun a ↦ ?_⟩
  exact ((exact_quotient u reg).les.left (i := (i : ℤ)) rfl a).mp (kill a)

theorem reduction_iff (reg : ∀ z, Function.Injective (u z))
    (i : ℕ) (kill : ∀ a, u.H ((i : ℤ)+1) a = 0) :
    Function.Surjective ((reduce u).H i) ↔ Subsingleton (M.H ((i : ℤ)+1)) := by
  obtain ⟨e,s⟩ := reduction_exact u reg i kill
  constructor
  · intro surj
    have h (a : M.H ((i : ℤ)+1)) : a = 0 := by
      obtain ⟨b,rfl⟩ := s a
      exact (e b).mpr (surj b)
    exact ⟨fun a b ↦ (h a).trans (h b).symm⟩
  · exact fun ss b ↦ (e b).mp (ss.elim _ _)

#print axioms reduce_comm
#print axioms reduction_obstruction
#print axioms reduction_exact
#print axioms reduction_iff
end Q478.Torsion59
