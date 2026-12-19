import TestPower60Single
import TestPower60RamifyRootCorrection
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Cotangent

/-! The top exterior differential of a single cyclic extraction. Its ramification
factor is the specified section `t ^ (m - 1)` of the pulled-back root line to
power `m - 1`. The comparison is global even if the line has no global frame. -/
noncomputable section
namespace Q478.Power60.Cyclic
open AlgebraicGeometry CategoryTheory Limits Scheme AffineSpace Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Ramify Function
open private comap_span from TestPower60Single
open private axis factor forms_zero pull_zero from TestPower60RamifyRootCorrection
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6500

variable {X Y : Scheme.{0}} {ι : Type*} {M : X.Line} {m d : ℕ} {s : X.Raw}
    {p : Y ⟶ X} {t : Y.Raw} {f : X ⟶ base} {u : X.Rawˣ}
    {I : X.IdealSheafData} {T : Y.IdealSheafData} {D : ι → X.IdealSheafData}

private lemma framed_adapted (H : Represents M m s p t) (hm : 0 < m)
    (hu : M.Reg u.val) (hs : (M ^ m).Reg s) (hI : ∀ x, I.stalk x = Ideal.span {s x})
    (hT : ∀ y, T.stalk y = Ideal.span {t y}) (h : f.SNC (fun _ : Unit ↦ I)) (y : Y) :
    Adapted f p y m (T.stalk y) := by
  let a : Unit → Γ(X, ⊤) := fun _ ↦ Scheme.RegOn.sectionOf (U := ⊤) (coefficient hu hs)
  let q := homOfRaw (p ≫ f) (fun _ : Unit ↦ p.rawMap (↑(u⁻¹)) * t)
    (fun _ ↦ in_frame hu p H.root.reg)
  have sq : IsPullback p q (homOfVector f a) (diagonal (fun _ ↦ m)) := H.framed_square f hu hs
  have gen (j : Unit) : I.HasGenerator (a j) := by
    intro x
    dsimp only [a]
    rw [hI, Scheme.RegOn.germOs_sectionOf, Pi.mul_apply, Pi.pow_apply,
      Ideal.span_singleton_mul_left_unit ((Pi.isUnit_iff.mp (u⁻¹).isUnit x).pow m)]
  have ad := adapted_vec hm gen h sq y
  have hv := Pi.isUnit_iff.mp ((u⁻¹).isUnit.map p.rawMap) y
  rw [Fintype.prod_unique, divisors, stalk_comap_coordIdeal, show q.rawMap (raw base default) =
    p.rawMap (↑(u⁻¹)) * t from rawMap_homOfRaw .., Pi.mul_apply,
    Ideal.span_singleton_mul_left_unit hv, ← hT] at ad
  exact ad

/-- Adapted coordinates for the actual projection, including away from the
branch divisor. Only the chosen label contributes to the reduced product. -/
theorem Represents.single_adapted (H : Represents M m s p t) (hm : 0 < m) (hs : (M ^ m).Reg s)
    (h : f.SNC D) (k : ι) (hk : ∀ x, (D k).stalk x = Ideal.span {s x})
    (hT : ∀ y, T.stalk y = Ideal.span {t y}) (y : Y) : Adapted f p y m (T.stalk y) := by
  obtain ⟨U, hy, _, u, hu⟩ := exists_frame_open M (TopologicalSpace.Opens.mem_top (p y))
  have sq := isPullback_morphismRestrict p U
  have h₁ : f.SNC (fun _ : Unit ↦ D k) :=
    h.restrict (e := fun _ : Unit ↦ k) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hs' := hs.pull U.ι
  rw [map_pow] at hs'
  have hu' : (U.ι.lineMap M).Reg (Units.map U.ι.rawMap.toMonoidHom u).val := hu.pull_ι
  apply Adapted.of_open (U := U) hy
  exact framed_adapted (H.baseChange sq.flip) hm hu' hs' (comap_span hk U.ι)
    (comap_span hT (p ⁻¹ᵁ U).ι) (h₁.precomp U.ι) _

/-- The relative rank propagates pointwise without an extra dimension assumption. -/
theorem Represents.single_rdim (H : Represents M m s p t) (hm : 0 < m) (hs : (M ^ m).Reg s)
    (h : f.SNC D) (k : ι) (hk : ∀ x, (D k).stalk x = Ideal.span {s x}) (y : Y) :
    (p ≫ f).rdim y = f.rdim (p y) := by
  obtain ⟨T, hT⟩ := exists_ideal_line H.root.reg
  exact (H.single_adapted hm hs h k hk hT y).rdim

/-- Removing the Cartier factor of the Jacobian gives a sheaf equivalence.
This version also handles smaller-dimensional components, where both wedges vanish. -/
theorem Represents.single_correction_spec (H : Represents M m s p t) (hm : 0 < m)
    (hs : (M ^ m).Reg s) (h : f.SNC D) (k : ι) (hk : ∀ x, (D k).stalk x = Ideal.span {s x})
    (hd : ∀ x, f.rdim x ≤ d) :
    ∃ e : ((pullForms p f d).twist (p.lineMap M ^ (m-1))).Equiv (forms (p ≫ f) d),
      e.toHom.comp ((pullForms p f d).smulMap (t ^ (m-1)) (H.root.reg.pow (m-1))) =
        jacobian p f d := by
  obtain ⟨T, hT, _, hq⟩ := H.single hm hs h k hk
  have hc : T.IsCartier := by simpa only [update_self] using hq.isCartier k
  refine factor (jacobian p f d) (H.root.reg.pow (m-1)) fun y ↦ ?_
  have ad := H.single_adapted hm hs h k hk hT y
  rcases (hd (p y)).eq_or_lt with eq | lt
  · obtain ⟨v,w,r,hv,hw,e,hr⟩ := ad.determinant hm eq
    have pc := (hc.pow (m-1)).principal y
    have cut : (T ^ (m-1)).stalk y = Ideal.span {(t ^ (m-1)) y} := by
      rw [stalk_pow, hT, Ideal.span_singleton_pow, Pi.pow_apply]
    rw [← stalk_pow] at hr
    exact axis (jacobian p f d y) hv hw e (pc.of_le_span hr.le) (pc.of_le_span cut.le)
      (hr.symm.trans cut)
  · have hp := pull_zero (p := p) (forms_zero (h.sncAt (p y)).smoothAt lt)
    have ht := forms_zero (hq.sncAt y).smoothAt (ad.rdim.trans_lt lt)
    exact ⟨injective_of_subsingleton _, injective_of_subsingleton _, fun _ ↦
      iff_of_true ⟨0, Subsingleton.elim _ _⟩ ⟨0, Subsingleton.elim _ _⟩⟩

/-- The single-step top wedge formula in ordinary cotangent notation. -/
theorem Represents.single_correction (H : Represents M m s p t) (hm : 0 < m)
    (hs : (M ^ m).Reg s) (h : f.SNC D) (k : ι) (hk : ∀ x, (D k).stalk x = Ideal.span {s x})
    (hd : ∀ x, f.rdim x = d) :
    Nonempty (((p.map𝒪.pullMod ((cotangent.family f).diff.omega.exterior d)).twist
      (p.lineMap M ^ (m-1))).Equiv ((cotangent.family (p ≫ f)).diff.omega.exterior d)) := by
  obtain ⟨e, _⟩ := H.single_correction_spec hm hs h k hk (fun x ↦ (hd x).le)
  exact ⟨e⟩

#check Represents.single_correction
#check Represents.single_correction_spec
#check Represents.single_rdim
#print axioms Represents.single_adapted
#print axioms Represents.single_rdim
#print axioms Represents.single_correction_spec
#print axioms Represents.single_correction
end Q478.Power60.Cyclic
