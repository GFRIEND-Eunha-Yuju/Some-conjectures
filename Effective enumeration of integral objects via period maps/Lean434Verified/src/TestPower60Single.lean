import TestPower60CyclicLocal
import TestPower60RamifyCover
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-! Extract one root of a labelled SNC divisor in a fixed line bundle.  A frame
identifies the given representing morphism itself with a Cartesian power chart;
only the distinguished label is replaced by the ideal of the universal root. -/
noncomputable section
namespace Q478.Power60.Cyclic
open AlgebraicGeometry CategoryTheory Limits Scheme AffineSpace Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence Ramify
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X Y : Scheme.{0}} {ι : Type*} {M : X.Line} {m : ℕ} {s : X.Raw}
    {p : Y ⟶ X} {t : Y.Raw} {f : X ⟶ base} {u : X.Rawˣ}
    {I : X.IdealSheafData} {T : Y.IdealSheafData} {D : ι → X.IdealSheafData}

private lemma comap_span (hI : ∀ x, I.stalk x = Ideal.span {s x}) (p : Y ⟶ X) (y : Y) :
    (I.comap p).stalk y = Ideal.span {p.rawMap s y} := by
  rw [stalk_comap, hI, Ideal.map_span, Set.image_singleton, p.rawMap_apply]

/-- Multiplicity uses only the equation of a root, not representability or SNC. -/
lemma Root.comap_eq_pow (H : Root M m s p t) (hI : ∀ x, I.stalk x = Ideal.span {s x})
    (hT : ∀ y, T.stalk y = Ideal.span {t y}) : I.comap p = T ^ m := by
  apply ext_stalk
  intro y
  rw [comap_span hI, ← H.pow, Pi.pow_apply, stalk_pow, hT, Ideal.span_singleton_pow]

private lemma diagonal_raw (m : ℕ) :
    (diagonal (fun _ : Unit ↦ m)).rawMap (raw base ()) = raw base () ^ m := by
  funext x
  rw [AffineSpace.rawMap_apply, diagonal_coord, map_pow, Pi.pow_apply, AffineSpace.raw_apply]

/-- In a frame the representing scheme is the affine power pullback over the actual
complex base. The comparison works on all test schemes, not only on points. -/
theorem Represents.framed_square (H : Represents M m s p t) (f : X ⟶ base)
    (hu : M.Reg u.val) (hs : (M ^ m).Reg s) :
    IsPullback p
      (homOfRaw (p ≫ f) (fun _ : Unit ↦ p.rawMap (↑(u⁻¹)) * t)
        (fun _ ↦ in_frame hu p H.root.reg))
      (homOfRaw f (fun _ : Unit ↦ (↑(u⁻¹) : X.Raw) ^ m * s) (fun _ ↦ coefficient hu hs))
      (diagonal (fun _ : Unit ↦ m)) := by
  let a := homOfRaw f (fun _ : Unit ↦ (↑(u⁻¹) : X.Raw) ^ m * s) (fun _ ↦ coefficient hu hs)
  let q := homOfRaw (p ≫ f) (fun _ : Unit ↦ p.rawMap (↑(u⁻¹)) * t)
    (fun _ ↦ in_frame hu p H.root.reg)
  have ha₀ : a ≫ π Unit = f := homOfRaw_over ..
  have hq₀ : q ≫ π Unit = p ≫ f := homOfRaw_over ..
  have ha : a.rawMap (raw base ()) = (↑(u⁻¹) : X.Raw) ^ m * s := rawMap_homOfRaw ..
  have hq : q.rawMap (raw base ()) = p.rawMap (↑(u⁻¹)) * t := rawMap_homOfRaw ..
  have et : q.rawMap (raw base ()) * p.rawMap u.val = t := by
    rw [hq, mul_comm _ (p.rawMap u.val), ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  change IsPullback p q a _
  apply IsPullback.mk'
  · apply AffineSpace.hom_ext_raw
    · rw [Category.assoc, ha₀, Category.assoc, diagonal_over, hq₀]
    · rintro ⟨⟩
      rw [Scheme.Hom.comp_rawMap, Scheme.Hom.comp_rawMap, RingHom.comp_apply,
        RingHom.comp_apply, ha, diagonal_raw, map_pow, hq, mul_pow, H.root.pow, map_mul, map_pow]
  · intro Z g l hp he
    apply H.hom_ext hp
    rw [← et, map_mul, map_mul]
    exact congrArg₂ (· * ·)
      (by rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, he, Scheme.Hom.comp_rawMap,
        RingHom.comp_apply])
      (by rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, hp, Scheme.Hom.comp_rawMap,
        RingHom.comp_apply])
  · intro Z r b w
    have e := congrArg (fun v : Z ⟶ vec Unit ↦ v.rawMap (raw base ())) w
    simp only [Scheme.Hom.comp_rawMap, RingHom.comp_apply, ha, diagonal_raw, map_pow] at e
    have hr : Root M m s r (b.rawMap (raw base ()) * r.rawMap u.val) := by
      refine ⟨(hu.pull r).left_mul' (fun x ↦ (regAt_raw () _).map b x), ?_⟩
      rw [mul_pow, ← e, ← map_pow, ← map_mul, mul_comm _ (u.val ^ m), ← mul_assoc,
        ← mul_pow, Units.mul_inv, one_pow, one_mul]
    obtain ⟨g, ⟨hg, eg⟩, _⟩ := H.lift r _ hr
    refine ⟨g, hg, ?_⟩
    apply AffineSpace.hom_ext_raw
    · rw [Category.assoc, hq₀, ← Category.assoc, hg]
      simpa only [Category.assoc, ha₀, diagonal_over] using
        congrArg (fun v : Z ⟶ vec Unit ↦ v ≫ π Unit) w
    · rintro ⟨⟩
      rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, hq, map_mul, eg,
        ← RingHom.comp_apply g.rawMap p.rawMap, ← Scheme.Hom.comp_rawMap, hg,
        mul_comm (b.rawMap _) _, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

private lemma framed_snc (H : Represents M m s p t) (hm : 0 < m)
    (hu : M.Reg u.val) (hs : (M ^ m).Reg s) (hI : ∀ x, I.stalk x = Ideal.span {s x})
    (hT : ∀ y, T.stalk y = Ideal.span {t y}) (h : f.SNC (Sum.elim (fun _ : Unit ↦ I) D)) :
    (p ≫ f).SNC (Sum.elim (fun _ : Unit ↦ T) (fun i ↦ (D i).comap p)) := by
  let a : Unit → Γ(X, ⊤) := fun _ ↦ Scheme.RegOn.sectionOf (U := ⊤) (coefficient hu hs)
  let q := homOfRaw (p ≫ f) (fun _ : Unit ↦ p.rawMap (↑(u⁻¹)) * t)
    (fun _ ↦ in_frame hu p H.root.reg)
  have sq : IsPullback p q (homOfVector f a) (diagonal (fun _ ↦ m)) := H.framed_square f hu hs
  have gen (j : Unit) : I.HasGenerator (a j) := by
    intro x
    dsimp only [a]
    rw [hI, Scheme.RegOn.germOs_sectionOf, Pi.mul_apply, Pi.pow_apply,
      Ideal.span_singleton_mul_left_unit ((Pi.isUnit_iff.mp (u⁻¹).isUnit x).pow m)]
  have eq : divisors q = fun _ : Unit ↦ T := by
    funext j
    apply ext_stalk
    intro y
    have hv := Pi.isUnit_iff.mp ((u⁻¹).isUnit.map p.rawMap) y
    rw [divisors, stalk_comap_coordIdeal, hT, show q.rawMap (raw base j) =
      p.rawMap (↑(u⁻¹)) * t from rawMap_homOfRaw .., Pi.mul_apply,
      Ideal.span_singleton_mul_left_unit hv]
  have hc := (simultaneous (fun _ ↦ hm) gen h sq).snc
  rw [eq] at hc
  exact hc

private lemma comap_sum (I : X.IdealSheafData) (D : ι → X.IdealSheafData) (p : Y ⟶ X) :
    (fun j ↦ (Sum.elim (fun _ : Unit ↦ I) D j).comap p) =
      Sum.elim (fun _ : Unit ↦ I.comap p) (fun i ↦ (D i).comap p) := by
  funext j; cases j <;> rfl

/-- Local-to-global SNC for one distinguished equation and any remaining labels. -/
theorem Represents.snc_sum (H : Represents M m s p t) (hm : 0 < m) (hs : (M ^ m).Reg s)
    (hI : ∀ x, I.stalk x = Ideal.span {s x}) (hT : ∀ y, T.stalk y = Ideal.span {t y})
    (h : f.SNC (Sum.elim (fun _ : Unit ↦ I) D)) :
    (p ≫ f).SNC (Sum.elim (fun _ : Unit ↦ T) (fun i ↦ (D i).comap p)) := by
  have := h.finite
  apply Scheme.Hom.snc_iff.mpr
  intro y
  obtain ⟨U, hy, _, u, hu⟩ := exists_frame_open M (TopologicalSpace.Opens.mem_top (p y))
  have sq := isPullback_morphismRestrict p U
  have h' := h.precomp U.ι
  rw [comap_sum] at h'
  have hs' := hs.pull U.ι
  rw [map_pow] at hs'
  have hu' : (U.ι.lineMap M).Reg (Units.map U.ι.rawMap.toMonoidHom u).val := hu.pull_ι
  have hc := framed_snc (H.baseChange sq.flip) hm hu' hs' (comap_span hI U.ι)
    (comap_span hT (p ⁻¹ᵁ U).ι) h'
  refine (Scheme.Hom.snc_iff_on (p ⁻¹ᵁ U)).mp ?_ y hy
  rw [comap_sum, ← Category.assoc, ← sq.w, Category.assoc]
  simpa only [← comap_comp, sq.w] using hc

open scoped Classical

/-- Replace the single label `k` by the ideal of the root. The other labels are
pulled back without any reduction or choice of equations. -/
theorem Represents.snc_update (H : Represents M m s p t) (hm : 0 < m) (hs : (M ^ m).Reg s)
    (h : f.SNC D) (k : ι) (hk : ∀ x, (D k).stalk x = Ideal.span {s x})
    (hT : ∀ y, T.stalk y = Ideal.span {t y}) :
    (p ≫ f).SNC (Function.update (fun i ↦ (D i).comap p) k T) := by
  let j : Unit ⊕ {i : ι // i ≠ k} → ι := Sum.elim (fun _ ↦ k) Subtype.val
  have hj : Function.Bijective j := by
    refine ⟨Sum.elim_injective.mpr ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
      Subtype.val_injective, fun _ i ↦ Ne.symm i.property⟩, ?_⟩
    intro i
    by_cases hi : i = k
    · exact ⟨.inl (), hi.symm⟩
    · exact ⟨.inr ⟨i, hi⟩, rfl⟩
  let e := Equiv.ofBijective j hj
  have h₁ := h.restrict e.injective
  have he : D ∘ e = Sum.elim (fun _ : Unit ↦ D k) (fun i : {i : ι // i ≠ k} ↦ D i) := by
    funext i; cases i <;> rfl
  rw [he] at h₁
  have h₂ := (H.snc_sum hm hs hk hT h₁).restrict e.symm.injective
  convert h₂ using 1
  funext i
  obtain ⟨a, rfl⟩ := e.surjective i
  rw [Function.comp_apply, e.symm_apply_apply]
  cases a with
  | inl => exact Function.update_self ..
  | inr i => exact Function.update_of_ne i.property ..

/-- Single-step interface, constructing the ideal from the actual universal section. -/
theorem Represents.single (H : Represents M m s p t) (hm : 0 < m) (hs : (M ^ m).Reg s)
    (h : f.SNC D) (k : ι) (hk : ∀ x, (D k).stalk x = Ideal.span {s x}) :
    ∃ T : Y.IdealSheafData, (∀ y, T.stalk y = Ideal.span {t y}) ∧
      (D k).comap p = T ^ m ∧ (p ≫ f).SNC (Function.update (fun i ↦ (D i).comap p) k T) := by
  obtain ⟨T, hT⟩ := exists_ideal_line H.root.reg
  exact ⟨T, hT, H.root.comap_eq_pow hk hT, H.snc_update hm hs h k hk hT⟩

#check Represents.single
#check Represents.snc_update
#check Root.comap_eq_pow
#print axioms Root.comap_eq_pow
#print axioms Represents.framed_square
#print axioms Represents.snc_sum
#print axioms Represents.snc_update
#print axioms Represents.single
end Q478.Power60.Cyclic
