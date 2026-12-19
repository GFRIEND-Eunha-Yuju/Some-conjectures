import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
import OAI.NumberTheory.Transcendence.Geo.QC.Push

/-! Projection formula for actual pushforwards on topological sites, without
an embedding assumption. This lets the cover use the downstairs polarization. -/
noncomputable section
namespace Q478.Kodaira60
open TopologicalSpace Function
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
  {M : ModSh R} {N : ModSh S} {f : C(X, Y)} {φ : RingSh.Map (TopSite.map f) S R}

private def frameSec (M : ModSh R) {L : LineBundle R} {U : Opens X}
    {v : R.Rawˣ} (hv : L.RegOn U v.val) : M.Sec U ≃ (M.twist L).Sec U where
  toFun s := (hv.smul_twist s.regOn_extend).sec
  invFun t := (hv.twist_iff.mp t.regOn_extend).sec
  left_inv s := by
    ext x hx
    change (v⁻¹).val x • ((hv.smul_twist s.regOn_extend).sec.extend x) = s x hx
    rw [Sheets.Hom.extend_of_mem _ hx.down]
    change (v⁻¹).val x • (v.val x • s.extend x) = s x hx
    rw [← mul_smul, ← Pi.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Pi.one_apply, one_smul, s.extend_of_mem hx.down]
  right_inv t := by
    ext x hx
    change v.val x • ((hv.twist_iff.mp t.regOn_extend).sec.extend x) = t x hx
    rw [Sheets.Hom.extend_of_mem _ hx.down]
    change v.val x • ((v⁻¹).val x • t.extend x) = t x hx
    rw [← mul_smul, ← Pi.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Pi.one_apply, one_smul, t.extend_of_mem hx.down]

lemma push_twist {u : ModSh.Map φ N M} (hu : u.IsPush) (L : LineBundle S) :
    (u.twist L).IsPush := by
  apply ModSh.Map.isPush_of_basis
  intro y U hy
  obtain ⟨v,hv⟩ := L.exists_frame y
  obtain ⟨W,hyW,hW⟩ := hv.exists_regOn
  let V := U ⊓ W
  have h : L.RegOn V v.val := fun _ hz ↦ hW hz.2
  let w := Units.map φ.rawMap.toMonoidHom v
  have k : (φ.lineMap L).RegOn (Opens.comap f V) w.val := fun _ hz ↦ φ.regAt_lineMap (h hz)
  refine ⟨V,inf_le_left,⟨hy,hyW⟩,?_⟩
  have eq : (u.twist L).app V ∘ frameSec N h = frameSec M k ∘ u.app V := by
    funext s
    ext x hx
    change u x (v.val (f x) • s.extend (f x)) = w.val x • (u.app V s).extend x
    rw [s.extend_of_mem hx.down, (u.app V s).extend_of_mem hx.down, LinearMap.map_smulₛₗ]
    rfl
  rw [← (frameSec N h).bijective.of_comp_iff, eq]
  exact (frameSec M k).bijective.comp (hu.bijective_app V)

#print axioms push_twist
end Q478.Kodaira60
