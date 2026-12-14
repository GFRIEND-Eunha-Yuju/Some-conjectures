import Q473.Height.Transfer

/-!
# Specializing the varying-field relative Jacobian bound

The external proposition follows OAI commit
`0a7d702ba75db81ba09de7600adeefcd637588c1`, files
`Vojta/Unbounded/Transfer/JacobianInequalities.lean`,
`Vojta/Geometry/ArithmeticJacobian/HeightCriterion.lean` and
`Vojta/Unbounded/FieldTerms.lean`. The arithmetic data form one fixed
family over all number fields. The bound for that family is a hypothesis.
-/

open Filter Module NumberField IsDedekindDomain

namespace Q473.Height.Atlas

structure JacobianData (k : Type) [Field k] [NumberField k] where
  Place : Type
  abv : Place → k →*₀ ℝ
  weight : Place → ℝ
  penalty : {I : Type} → Place → (I → k) → ℝ
  scalarHeight : k → ℝ
  cost : ℝ → ℝ

noncomputable def relativeCharge (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

theorem relativeCharge_self (k : Type) [Field k] [NumberField k] :
    relativeCharge k k = fixedFieldCharge k := rfl

structure VaryingIsEval {ι K : Type} {E : ι → Type} [Field K] [∀ i, Field (E i)]
    (u : Ultrafilter ι) (eval : K → ∀ i, E i) : Prop where
  zero : ∀ᶠ i in u, eval 0 i = 0
  one : ∀ᶠ i in u, eval 1 i = 1
  add (x y : K) : ∀ᶠ i in u, eval (x + y) i = eval x i + eval y i
  mul (x y : K) : ∀ᶠ i in u, eval (x * y) i = eval x i * eval y i

variable (data : ∀ k : Type, [Field k] → [NumberField k] → JacobianData k)

def NegligibleFieldCost {ι : Type} (u : Ultrafilter ι) (H : ι → ℝ) (F : ι → Type)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] : Prop :=
  ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
    ∀ C : ℝ → ℝ, ∀ᶠ i in u, C (r i) * (data (F i)).cost (r i) ≤ H i

def RelativeJacobianBound : Prop :=
  ∀ {ι K : Type} {F E : ι → Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra (F i) (E i)]
    {u : Ultrafilter ι} {eval : K → ∀ i, E i} (_heval : VaryingIsEval u eval)
    (_hdeg : ∃ r, ∀ i, finrank (F i) (E i) ≤ r)
    {H : ι → ℝ} (_hlim : Tendsto H u atTop) (_cheap : NegligibleFieldCost data u H F)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, (data (E i)).scalarHeight (eval x i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det
      (fun j => (f a j)⁻¹ • KaehlerDifferential.D ℚ K (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0) {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : (data (E i)).Place → A,
    (∑ᶠ v : (data (E i)).Place, (data (E i)).weight v *
      (Real.log ((data (E i)).abv v (eval (J (sel v)) i)) -
        (data (E i)).penalty v (fun j => eval (f (sel v) j) i))) ≤
      relativeCharge (F i) (E i) + ε * H i

/-- Both towers are the constant field with the identity algebra structure. -/
theorem relativeInput_of_varying {P F k A I D : Type} [Field F] [CharZero F]
    [Algebra.EssFiniteType ℚ F] [Field k] [NumberField k]
    [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (atlas : Atlas P F k (data k).Place A I D)
    (habv : atlas.abv = (data k).abv)
    (hweight : atlas.weight = (data k).weight)
    (hpenalty : atlas.penalty = (data k).penalty (I := I))
    (hheight : atlas.scalarHeight = (data k).scalarHeight)
    (hcost : atlas.cost = (data k).cost)
    (external : RelativeJacobianBound data) : atlas.RelativeInput := by
  intro u ev heval hdeg H hlim cheap growth b f hf J hJ hJ0 ε hε
  rw [hcost] at cheap
  rw [hheight] at growth
  rw [habv, hweight, hpenalty, ← relativeCharge_self k]
  exact external (ι := ℕ) (K := F) (F := fun _ => k) (E := fun _ => k)
    (u := u) (eval := ev) ⟨heval.zero, heval.one, heval.add, heval.mul⟩ hdeg
    (H := H) hlim cheap growth b f hf J hJ hJ0 hε

end Q473.Height.Atlas
