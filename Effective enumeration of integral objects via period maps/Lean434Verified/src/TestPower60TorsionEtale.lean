import TestPower60TorsionCover
import TestPower60Single
import TestPower60RamifyRootLocal

/-! Étaleness of the given unit-root representative over a complex scheme.
Use the actual Cartesian power chart in each frame. No smoothness or
integrality of the parameter scheme is needed. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Limits Scheme AffineSpace Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Cyclic.Represents
open Ramify
variable {X Y : Scheme.{0}} {M : X.Line} {m : ℕ} {u e : X.Rawˣ} {q : Y ⟶ X} {v : Y.Raw}

/-- In a frame the root coordinate is a unit. Thus the derivative of the
power map is invertible at every point met by the representing scheme. -/
private lemma framed_etale (rep : Represents M m u.val q v) (hu : (M ^ m).Reg u.val)
    (hm : 0 < m) (f : X ⟶ Sp ℂ) (he : M.Reg e.val) : Etale q := by
  let c := homOfRaw (q ≫ f) (fun _ : Unit ↦ q.rawMap (↑(e⁻¹)) * v)
    (fun _ ↦ in_frame he q rep.root.reg)
  have hv : IsUnit v := (isUnit_pow_iff hm.ne').mp (by rw [rep.root.pow]; exact u.isUnit.map q.rawMap)
  apply Scheme.Hom.etale_iff_forall_etaleAt.mpr
  intro y
  have hd : (diagonal (fun _ : Unit ↦ m)).EtaleAt (c y) := by
    apply diagonal_etale
    intro i
    refine (cast_unit (g := π Unit) hm _).mul (IsUnit.pow _ ?_)
    apply (isUnit_map_iff (c.mapOs y) _).mp
    change IsUnit (c.rawMap (raw base i) y)
    rw [show c.rawMap (raw base i) = q.rawMap (↑(e⁻¹)) * v from rawMap_homOfRaw ..]
    exact Pi.isUnit_iff.mp (((e⁻¹).isUnit.map q.rawMap).mul hv) y
  exact Scheme.Hom.EtaleAt.baseChange (x' := y) (rep.framed_square f he hu).flip hd

/-- Any representative of a positive-degree root of a unit is étale over ℂ. -/
theorem etale_of_unit (rep : Represents M m u.val q v) (hu : (M ^ m).Reg u.val)
    (hm : 0 < m) (f : X ⟶ Sp ℂ) : Etale q := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @Etale) (frameCover M)
  intro i
  let j := (frameCover M).f i
  obtain ⟨e, he⟩ := frame_on M i
  have hr := hu.pull j
  rw [map_pow] at hr
  exact framed_etale (u := Units.map j.rawMap.toMonoidHom u)
    (rep.baseChange (IsPullback.of_hasPullback q j)) hr hm (j ≫ f) he

end Cyclic.Represents

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {m : ℕ} {a : X.Raw} {U : X.Line}
    {ι : Type} [Fintype ι] {f : X ⟶ Sp ℂ} {b : ι → ℕ} {D : ι → X.IdealSheafData}
    {E : ι → Y.IdealSheafData} {L : ι → Y.Line} {t : ι → Y.Raw}

/-- The very same torsion-killing cover is étale, and preserves the
labelled SNC family with its scheme-theoretic inverse images. -/
theorem Branch.torsion_cover_etale (h : Branch f U m D b a) (snc : (p ≫ f).SNC E)
    (mult : ∀ i, (D i).comap p = E i ^ m)
    (st : ∀ i y, (E i).stalk y = Ideal.span {t i y}) (reg : ∀ i, (L i).Reg (t i)) :
    ∃ u : Y.Rawˣ, ((p.lineMap U / ∏ i, L i ^ b i) ^ m).Reg u.val ∧
      u.val * (∏ i, t i ^ b i) ^ m = p.rawMap a ∧
      ∃ (Z : Scheme.{0}) (q : Z ⟶ Y) (w : Z.Rawˣ), IsFinite q ∧ Flat q ∧ Surjective q ∧
        Cyclic.Represents (p.lineMap U / ∏ i, L i ^ b i) m u.val q w.val ∧
        Z.principalLine w * q.lineMap (∏ i, L i ^ b i) = (q ≫ p).lineMap U ∧
        Cyclic.Root U m a (q ≫ p) (w.val * q.rawMap (∏ i, t i ^ b i)) ∧
        Weighted (fun i ↦ (E i).comap q) b (w.val * q.rawMap (∏ i, t i ^ b i)) ∧
        Etale q ∧ (q ≫ p ≫ f).SNC (fun i ↦ (E i).comap q) := by
  obtain ⟨u, hu, eq, Z, q, w, fin, flat, surj, rep, iso, root, weighted⟩ :=
    h.torsion_cover snc mult st reg
  have et : Etale q := rep.etale_of_unit hu (Nat.zero_lt_of_lt h.order) (p ≫ f)
  exact ⟨u, hu, eq, Z, q, w, fin, flat, surj, rep, iso, root, weighted, et, snc.precomp q⟩

#check Cyclic.Represents.etale_of_unit
#check Branch.torsion_cover_etale
#print axioms Cyclic.Represents.framed_etale
#print axioms Cyclic.Represents.etale_of_unit
#print axioms Branch.torsion_cover_etale
end Q478.Power60
