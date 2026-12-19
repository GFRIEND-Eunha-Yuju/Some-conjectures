import MixedSections
import BigRaw
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! # Mixed sections from a section of an ample twist

On the unit open of `w : L^m / A`, the sections `w^k * aᵢ` retain the
projective coordinates of every very ample power `A^k`. On a smooth complex
chart their ratios recover the chart parameter itself.
-/

open AlgebraicGeometry CategoryTheory Limits Filter Topology
open OAI.NumberTheory.Transcendence LineBundle OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume

namespace Positive
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

/-- Global products with a section of the difference bundle separate field
points over the same base point on every common projective coordinate patch. -/
theorem exists_separating_products {X S : Scheme.{0}} (π : X ⟶ S)
    {L A : X.Line} {m : ℕ} {w : X.Raw} (hA : A.IsVeryAmple π)
    (hw : (L ^ m / A).Reg w) :
    ∃ (ι : Type) (_ : Finite ι) (a : ι → X.Raw), A.Generates a ∧
      (∀ i, (L ^ m).Reg (w * a i)) ∧
      ∀ {K : Type} [Field K] (x y : X.pt K), π.pt x = π.pt y →
        ∀ i, x.eval (w * a i) ≠ 0 → y.eval (w * a i) ≠ 0 →
          (∀ j, x.eval (w * a j) / x.eval (w * a i) =
            y.eval (w * a j) / y.eval (w * a i)) → x = y := by
  obtain ⟨ι, hι, a, ha, himm⟩ := isVeryAmple_iff.mp hA
  refine ⟨ι, hι, a, ha, fun i => ?_, ?_⟩
  · simpa only [div_mul_cancel] using hw.mul (ha.reg i)
  intro K _ x y hbase i hx hy heq
  have patch (p : X.pt K) (hp : p.eval (w * a i) ≠ 0) :
      PSpace.InChart (ha.hom.pt p) i ∧ ∀ j,
        PSpace.normVec i (ha.hom.pt p) j = p.eval (w * a j) / p.eval (w * a i) := by
    rw [map_mul] at hp
    have hi := (ha.hasCoords.inChart_iff p i).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hp))
    refine ⟨hi, fun j => ?_⟩
    rw [map_mul, map_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul hp),
      eq_div_iff (right_ne_zero_of_mul hp), mul_comm]
    exact (ha.hasCoords.rep p).mul_normVec hi j
  obtain ⟨hxi, ex⟩ := patch x hx
  obtain ⟨hyi, ey⟩ := patch y hy
  have ep := hxi.ext hyi fun j => (ex j).trans ((heq j).trans (ey j).symm)
  apply Scheme.pt.ext
  rw [← cancel_mono (prod.lift π ha.hom), prod.comp_lift, prod.comp_lift]
  exact congrArg₂ prod.lift (congrArg Scheme.pt.hom hbase) (congrArg Scheme.pt.hom ep)

namespace MixedSections
variable {X : SchFT ℂ} [Smooth X.π]

/-- Choose an injective, full-dimensional holomorphic parameterization inside
any nonempty Zariski open of a smooth connected complex variety. -/
theorem exists_open_chart [PreconnectedSpace X.X] (U : X.X.Opens)
    (hne : (U : Set X.X).Nonempty) :
    ∃ (u : Cn (dim X.X) → X.X.pt ℂ) (V : Set (Cn (dim X.X))),
      IsOpen V ∧ V.Nonempty ∧ HolOn u V ∧ Set.InjOn u V ∧
      ∀ z ∈ V, X.π.pt (u z) = Sp.pt (.id ℂ) ∧ (u z).support ∈ U := by
  obtain ⟨x, hx⟩ := X.π.exists_geom_of_locallyClosed (Sp.pt (.id ℂ)) hne U.isOpen.isLocallyClosed
  have hd : X.π.rdim x.val.support = dim X.X := by
    unfold dim
    rw [← X.π.rdim_eq_dim x.val.support]
    simp
  have hc := X.π.hasDim_an (y := Sp.pt (.id ℂ)) x
  rw [hd] at hc
  obtain ⟨e, he⟩ := hc
  let u (t : Cn (dim X.X)) := (e.symm t).val
  have hol : HolOn u e.target := fun {_} ht => regAt_subtype_val.comp (e.symm_regAt ht)
  have ht := e.map_source he
  have hu : (u (e x)).support ∈ U := by
    unfold u
    rw [e.left_inv he]
    exact hx
  have near : ∀ᶠ z in 𝓝 (e x), (u z).support ∈ U :=
    (Scheme.pt.continuous_support.continuousAt.tendsto.comp
      (hol ht).continuousAt.tendsto).eventually (U.isOpen.eventually_mem hu)
  obtain ⟨V, hV, ho, hz⟩ := mem_nhds_iff.mp ((e.open_target.eventually_mem ht).and near)
  refine ⟨u, V, ho, ⟨_, hz⟩, fun {_} h => hol (hV h).1, ?_,
    fun z h => ⟨(e.symm z).property, (hV h).2⟩⟩
  intro z h z' h' heq
  exact e.symm.injOn (hV h).1 (hV h').1 (Subtype.ext heq)

/-- All positive very ample powers of `A` contribute their own pairs of
coordinates. The identity lift with the trivial group works because the
ratios of just one such system already recover the parameter. -/
theorem of_ample_twist [PreconnectedSpace X.X] (hpos : 0 < dim X.X)
    {L A : X.X.Line} {m : ℕ} (hm : 0 < m) (hA : A.IsAmple)
    (heff : Eff (L ^ m / A)) : Nonempty (MixedSections X L) := by
  obtain ⟨w, hw, p, hp⟩ := heff
  obtain ⟨u, V, ho, hn, hol, hinj, hu⟩ := exists_open_chart (X := X) (X.X.unitOpen w)
    ⟨p, hw.mem_unitOpen.mpr hp⟩
  let N := {k : ℕ // 0 < k ∧ (A ^ k).IsVeryAmple X.π}
  have systems (k : N) := exists_separating_products (L := L) (m := m * k.val)
    (w := w ^ k.val) X.π k.property.2 (by rw [pow_mul, ← div_pow]; exact hw.pow _)
  choose ι _hfin a ha using systems
  let I := Σ k : N, ι k × ι k
  let b (k : N) (i : ι k) := w ^ k.val * a k i
  refine ⟨{ I := I
            d := fun r => m * r.1.val
            pos := fun r => Nat.mul_pos hm r.1.property.1
            s := fun r => b r.1 r.2.1
            t := fun r => b r.1 r.2.2
            den := fun r => (ha r.1).2.1 r.2.1
            num := fun r => (ha r.1).2.1 r.2.2
            chart := u
            V := V
            op := ho
            ne := hn
            dim_pos := hpos
            base := fun z hz => (hu z hz).1
            hol := hol
            P := Cn (dim X.X)
            G := Unit
            lift := id
            cont := continuousOn_id
            discrete := fun _ _ => Eventually.of_forall fun _ h => h
            comparison := ?_ }⟩
  intro x hx y hy hz hr
  obtain ⟨k, hk, hv⟩ := hA.exists_isVeryAmple X.π
  let n : N := ⟨k, hk, hv⟩
  obtain ⟨i, hi⟩ := (ha n).1.exists_isUnit (u x).support
  have hxw := ((u x).eval_ne_zero_iff w).mpr (hw.mem_unitOpen.mp (hu x hx).2)
  have hxi : (u x).eval (b n i) ≠ 0 := by
    unfold b
    rw [map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hxw) (((u x).eval_ne_zero_iff _).mpr hi)
  have hyi : (u y).eval (b n i) ≠ 0 := mt (hz ⟨n, i, i⟩).mp hxi
  have hxy := (ha n).2.2 (u y) (u x) ((hu y hy).1.trans (hu x hx).1.symm) i hyi hxi
    (fun j => hr ⟨n, i, j⟩ hxi)
  exact ⟨1, (one_smul Unit x).trans (hinj hy hx hxy).symm⟩

/-- Entry point for a nonzero sheaf section of a positive power minus an
ample bundle, in the same sheaf model as the algebraic certificate. -/
theorem of_ample_section [IsIntegral X.X] [IsProper X.π] (hpos : 0 < dim X.X)
    {L A : X.X.Line} {m : ℕ} (hm : 0 < m) (hA : A.IsAmple)
    (w : Γ(Bridge.sheaf (L ^ m / A), ⊤)) (hw : w ≠ 0) : Nonempty (MixedSections X L) :=
  of_ample_twist hpos hm hA (Q478.External.eff_of_nonzero_section X.π _ w hw)

end MixedSections

#print axioms exists_separating_products
#print axioms MixedSections.exists_open_chart
#print axioms MixedSections.of_ample_twist
#print axioms MixedSections.of_ample_section

end
end Positive
