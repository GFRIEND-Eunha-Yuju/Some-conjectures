import TestPower60General

/-! Iterated Bertini with all labels kept, including the original ones. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {Z : Scheme.{0}} {K : Type} [Field K] {f : Z ⟶ Sp K}
    {ι : Type} {D : ι → Z.IdealSheafData}

private theorem snc_add_left {κ : Type} {J : κ → Z.IdealSheafData} {I : Z.IdealSheafData}
    (h : f.SNC (Option.elim · I (Sum.elim J D))) :
    f.SNC (Sum.elim (Option.elim · I J) D) := by
  let e : Option κ ⊕ ι → Option (κ ⊕ ι)
    | .inl none => none
    | .inl (some i) => some (.inl i)
    | .inr j => some (.inr j)
  have he : Function.Injective e := by
    rintro ((_ | i) | j) ((_ | i') | j') <;> simp [e]
  have eq : Sum.elim (Option.elim · I J) D = (Option.elim · I (Sum.elim J D)) ∘ e := by
    funext i; rcases i with ((_ | i) | j) <;> rfl
  rw [eq]
  exact h.restrict he

variable [Infinite K] [IsProjective f]

/-- Successively cut by a finite family of possibly different very ample lines.
At each step Bertini is applied to the pair including every earlier cut. -/
theorem general_sections (hD : f.SNC D) {κ : Type} [Finite κ] {B : κ → Z.Line}
    (hB : ∀ i, (B i).IsVeryAmple f) :
    ∃ (a : κ → Z.Raw) (J : κ → Z.IdealSheafData),
      (∀ i, (B i).Reg (a i) ∧ (∀ x, (J i).stalk x = Ideal.span {a i x}) ∧
        IsAffineOpen (J i).support.compl) ∧ f.SNC (Sum.elim J D) := by
  induction κ using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    obtain ⟨a, J, ha, snc⟩ := ih (B := B ∘ e) (fun i => hB (e i))
    refine ⟨a ∘ e.symm, J ∘ e.symm, fun i => ?_, ?_⟩
    · simpa only [Function.comp_apply, e.apply_symm_apply] using ha (e.symm i)
    · let u := e.symm.sumCongr (Equiv.refl ι)
      have eq : Sum.elim (J ∘ e.symm) D = Sum.elim J D ∘ u := by
        funext i; cases i <;> rfl
      rw [eq]
      exact snc.restrict u.injective
  | h_empty =>
    refine ⟨PEmpty.elim, PEmpty.elim, fun i => i.elim, ?_⟩
    let e := Equiv.emptySum PEmpty ι
    have eq : Sum.elim PEmpty.elim D = D ∘ e := by
      funext i; cases i with
      | inl i => exact i.elim
      | inr _ => rfl
    rw [eq]
    exact hD.restrict e.injective
  | h_option ih =>
    obtain ⟨a, J, ha, snc⟩ := ih (B := B ∘ some) (fun i => hB (some i))
    obtain ⟨b, I, hb, hI, hs, aff⟩ := general_section snc (hB none)
    refine ⟨(Option.elim · b a), (Option.elim · I J), ?_, snc_add_left hs⟩
    rintro (_ | i)
    · exact ⟨hb, hI, aff⟩
    · exact ha i

/-- The threshold is uniform in the number of transverse cuts. -/
theorem general_powers (hD : f.SNC D) {A : Z.Line} (hA : A.IsAmple) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      ∃ (a : Fin m → Z.Raw) (J : Fin m → Z.IdealSheafData),
        (∀ i, (A ^ n).Reg (a i) ∧ (∀ x, (J i).stalk x = Ideal.span {a i x}) ∧
          IsAffineOpen (J i).support.compl) ∧ f.SNC (Sum.elim J D) := by
  have := hD.smooth
  filter_upwards [hA.eventually_isVeryAmple f] with n hn m
  exact general_sections hD (B := fun _ : Fin m => A ^ n) (fun _ => hn)

#print axioms general_sections
#print axioms general_powers
end Q478.Power60
