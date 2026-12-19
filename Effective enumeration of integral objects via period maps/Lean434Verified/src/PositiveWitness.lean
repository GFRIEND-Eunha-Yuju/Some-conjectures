import PositiveOrthogonal
import PositiveOrthogonalBound
import PositiveGraph
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2200
set_option backward.isDefEq.respectTransparency false
variable {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E]
  {s : List (𝓞 K)} {V W : Scheme.{0}} {D : Atlas (placeOpen K s).toScheme}
  [GroupoidLaws D] {a : V ⟶ (placeOpen K s).toScheme} [Etale a] [Surjective a]
  {δ : Datum D a} {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  (F : δ.Frame (jointBase K ≫ b))

variable {n : ℕ} {X : Type*}
structure Witness (X : Type*) (n : ℕ) where
  holds : X → (Fin n → qbar) → (Fin n → qbar) → Prop
  diag : ∀ w u v, holds w u v → ∑ i, u i * v i = 1
  orth : ∀ w u v w' u' v', holds w u v → holds w' u' v' → w ≠ w' → ∑ i, u i * v' i = 0

theorem Witness.bound (H : Witness X n) (S : Set X)
    (h : ∀ w ∈ S, ∃ u v, H.holds w u v) : S.Finite ∧ Nat.card S ≤ n := by
  choose u v hv using fun w : S => h w.val w.property
  obtain ⟨ht,hn⟩ := positive_orthogonal_card u v (fun w => H.diag _ _ _ (hv w))
    (fun w z he => H.orth _ _ _ _ _ _ (hv w) (hv z) (fun eq => he (Subtype.ext eq)))
  exact ⟨Set.finite_coe_iff.mp ht,hn⟩

theorem Witness.fixed (H : Witness X n) {p : Nat.Primes} (ι : qbar →+* Qpbar p)
    (g : GQp p) (hg : g ∈ inertia p) (w w' : X) (u v : Fin n → qbar)
    (hu : ∀ i, ‖ι (u i)‖ ≤ 1) (hv : ∀ i, ‖ι (v i)‖ ≤ 1)
    (hw : H.holds w u v)
    (hw' : H.holds w' (fun i => resQ ι g (u i)) (fun i => resQ ι g (v i))) :
    w' = w := by
  by_contra h
  have he := congrArg ι (H.orth _ _ _ _ _ _ hw hw' (Ne.symm h))
  simp only [map_zero, map_sum, map_mul, resQ_apply] at he
  exact positive_orthogonal ι u v hu hv (H.diag _ _ _ hw) g hg he

#print axioms Witness.bound
#print axioms Witness.fixed
end
end Positive
