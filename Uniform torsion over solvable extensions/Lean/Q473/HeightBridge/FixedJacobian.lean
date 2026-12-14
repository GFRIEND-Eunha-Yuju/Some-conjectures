import Q473.HeightBridge.ActualPlaces
import Q473.HeightBridge.GeneratedHeight
import Q473.HeightBridge.Normalization

/-! The fixed-field relative Jacobian proposition of Section 2.
The target is a single number field. The selection of a tuple is made
after the index of evaluation and can vary from place to place. -/

open Filter Module

namespace Q473.Height

/-- Lines 128–170 of the manuscript, at one fixed target. The ultrafilter
omits every singleton. All heights and penalties use the canonical places. -/
def FixedRelativeJacobianAt (k : Type) [Field k] [NumberField k] : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.EssFiniteType ℚ F]
    (u : Ultrafilter ℕ), (∀ n : ℕ, ∀ᶠ i in (u : Filter ℕ), i ≠ n) →
    ∀ (ev : F → ℕ → k), IsEval (u : Filter ℕ) ev →
    ∀ H : ℕ → ℝ, Tendsto H (u : Filter ℕ) atTop →
    (∀ x : F, ∃ C : ℝ, ∀ᶠ i in (u : Filter ℕ),
      (canonicalPlaces k).scalarHeight (ev x i) ≤ C * H i) →
    ∀ {I : Type} [Fintype I] [DecidableEq I] (b : Basis I F Ω[F⁄ℚ])
      {A : Type} [Fintype A] [Nonempty A] (f : A → I → F), (∀ a j, f a j ≠ 0) →
    ∀ J : A → F, (∀ a, J a = b.det
      (fun j => (f a j)⁻¹ • KaehlerDifferential.D ℚ F (f a j))) →
    (∀ a, J a ≠ 0) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in (u : Filter ℕ), ∀ sel : (canonicalPlaces k).Place → A,
        (∑ᶠ v, (canonicalPlaces k).weight v *
          (Real.log ((canonicalPlaces k).abv v (ev (J (sel v)) i)) -
            unitPenalty ((canonicalPlaces k).abv v) ((canonicalPlaces k).step v)
              (fun j => ev (f (sel v) j) i))) ≤ ε * H i

def FixedRelativeJacobian : Prop :=
  ∀ (k : Type) [Field k] [NumberField k], FixedRelativeJacobianAt k

/-- The identity extension has degree one and charge zero. For a fixed
field the constant rate one supplies the entire cost hypothesis. -/
theorem fixedRelativeJacobian_of_varying
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData)) :
    FixedRelativeJacobian := by
  intro k _ _ F _ _ _ u _ ev heval H hlim growth I _ _ b A _ _ f hf J hJ hJ0 ε hε
  have h := relative_bound_of_generated canonicalPlaces generated canonicalPlaces_localSum
    external (ι := ℕ) (K := F) (F := fun _ => k) (E := fun _ => k)
    (u := u) (eval := ev) ⟨heval.zero, heval.one, heval.add, heval.mul⟩
    ⟨1, fun _ => fixed_field_degree k⟩ (H := H) hlim
    (fixed_field_cost hlim (canonicalPlaces k).cost) growth b f hf J hJ hJ0 hε
  filter_upwards [h] with i hi
  intro sel
  have hs := hi sel
  rw [Atlas.relativeCharge_self, fixed_field_charge_zero, zero_add] at hs
  exact hs

/-- A height sequence tending to infinity forces the ultrafilter to
omit every singleton, even when the atlas interface omits this premise. -/
theorem Atlas.relativeInput_of_fixed {P F k A I D : Type} [Field F] [CharZero F]
    [Algebra.EssFiniteType ℚ F] [Field k] [NumberField k]
    [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (atlas : Atlas P F k (canonicalPlaces k).Place A I D)
    (habv : atlas.abv = (canonicalPlaces k).jacobianData.abv)
    (hweight : atlas.weight = (canonicalPlaces k).weight)
    (hpenalty : atlas.penalty = (canonicalPlaces k).jacobianData.penalty (I := I))
    (hheight : atlas.scalarHeight = (canonicalPlaces k).scalarHeight)
    (external : FixedRelativeJacobianAt k) : atlas.RelativeInput := by
  intro u ev heval _ H hlim _ growth b f hf J hJ hJ0 ε hε
  have free (n : ℕ) : ∀ᶠ i in (u : Filter ℕ), i ≠ n := by
    filter_upwards [hlim.eventually (eventually_gt_atTop (H n))] with i hi
    exact fun e => hi.ne (congrArg H e.symm)
  rw [hheight] at growth
  rw [habv, hweight, hpenalty]
  filter_upwards [external F u free ev heval H hlim growth b f hf J hJ hJ0 ε hε] with i hi
  intro sel
  rw [fixed_field_charge_zero, zero_add]
  exact hi sel

end Q473.Height
