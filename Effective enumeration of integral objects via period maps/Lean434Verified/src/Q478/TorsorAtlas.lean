import Q478.DyadicTorsor

/-!
# Čech descent for the Kummer equations of Example 5.2

A unit root on a cover `S/R` gives charts on every affine test scheme over the
cover. Their transition on the double intersection is translation by the ratio
of the two roots. We compare the charts on scheme fibre products and check the
cocycle there. Faithfully flat descent of units detects when two sets of arrows
are related by a change of frame.

`Cocycle.effective` recovers a Kummer equation from any μ₂-valued cocycle on a
faithfully flat finite free cover of a PID. Contraction in the third tensor factor
produces sections of the twisted equalizer. Their products descend to the base,
so a generator of a pairing ideal gives a unit section. On the common rank-four
cover, `atlasAffineEquiv` compares the quotient by commuting squares on the
double overlap with the eligible rational affine classes. `twelve_atlas` gives
the enumeration and its compatibility with the original list.
-/

namespace Q478.Twelve.TorsorAtlas

noncomputable section

open KummerCover
open scoped TensorProduct

universe u

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U] {a b : R}

/-- A section of `z² = a` on the cover, with invertible coordinate. -/
@[ext] structure Frame (S : Type u) [CommRing S] [Algebra R S] (a : R) where
  unit : Sˣ
  sq : (unit : S) ^ 2 = algebraMap R S a

/-- Map the coordinate of a section along a map of test algebras. -/
def image (i : S →ₐ[R] T) : Sˣ →* Tˣ := Units.map i.toMonoidHom

theorem image_val (i : S →ₐ[R] T) (x : Sˣ) : (image i x : T) = i (x : S) := rfl

def Frame.pull (x : Frame S a) (i : S →ₐ[R] T) : Frame T a where
  unit := image i x.unit
  sq := by rw [image_val, ← map_pow, x.sq, AlgHom.commutes]

/-- Transition from chart `i` to chart `j`, in multiplicative coordinates. -/
def ratio (x : Sˣ) (i j : S →ₐ[R] T) : Tˣ := image i x / image j x

theorem ratio_sq (x : Frame S a) (i j : S →ₐ[R] T) : ratio x.unit i j ^ 2 = 1 := by
  have h : (image i x.unit) ^ 2 = (image j x.unit) ^ 2 := by
    apply Units.ext
    exact (x.pull i).sq.trans (x.pull j).sq.symm
  rw [ratio, div_pow, h, div_self']

theorem ratio_refl (x : Sˣ) (i : S →ₐ[R] T) : ratio x i i = 1 := div_self' _

theorem ratio_cocycle (x : Sˣ) (i j k : S →ₐ[R] T) :
    ratio x i j * ratio x j k = ratio x i k := div_mul_div_cancel _ _ _

theorem ratio_natural (x : Sˣ) (i j : S →ₐ[R] T) (f : T →ₐ[R] U) :
    image f (ratio x i j) = ratio x (f.comp i) (f.comp j) := by
  rw [ratio, map_div]
  rfl

/-- The universal ratio on the actual coordinate algebra of the double overlap. -/
def overlap (R : Type u) [CommRing R] [Algebra R S] : Sˣ →* (S ⊗[R] S)ˣ where
  toFun x := ratio x Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
  map_one' := by simp [ratio]
  map_mul' x y := by simp only [ratio, map_mul, div_mul_div_comm]

theorem overlap_sq (x : Frame S a) : overlap R x.unit ^ 2 = 1 :=
  ratio_sq (T := S ⊗[R] S) x Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight

/-- Evaluate the universal ratio along the pair `(i,j)`. -/
def pairMap (i j : S →ₐ[R] T) : S ⊗[R] S →ₐ[R] T :=
  Algebra.TensorProduct.lift i j (fun _ _ ↦ Commute.all _ _)

theorem overlap_pull (x : Sˣ) (i j : S →ₐ[R] T) :
    image (pairMap i j) (overlap R x) = ratio x i j := by
  change image (pairMap i j) (ratio x Algebra.TensorProduct.includeLeft
    Algebra.TensorProduct.includeRight) = _
  rw [ratio_natural, pairMap, Algebra.TensorProduct.lift_comp_includeLeft,
    Algebra.TensorProduct.lift_comp_includeRight']

/-- On every triple of maps, including the three projections of the triple overlap. -/
theorem overlap_cocycle (x : Sˣ) (i j k : S →ₐ[R] T) :
    image (pairMap i j) (overlap R x) * image (pairMap j k) (overlap R x) =
      image (pairMap i k) (overlap R x) := by
  simp only [overlap_pull, ratio_cocycle]

/-! ## Equivariant changes of charts -/

/-- The chart of a section, on coordinate rings. -/
def Frame.chart (x : Frame S a) := translation x.unit x.sq

theorem Frame.chart_equivariant (x : Frame S a) : Equivariant x.chart :=
  translation_equivariant x.unit x.sq

theorem Frame.chart_root (x : Frame S a) :
    x.chart (root S a) = algebraMap S _ (x.unit : S) * root S (1 : R) :=
  translation_root x.unit x.sq

/-- The ratio is itself a section of μ₂. -/
def Frame.change (x : Frame S a) (i j : S →ₐ[R] T) : Frame T (1 : R) where
  unit := ratio x.unit i j
  sq := by rw [map_one]; exact congrArg Units.val (ratio_sq x i j)

private theorem chart_ext {e e' : S ⊗[R] KummerAlg a ≃ₐ[S] S ⊗[R] KummerAlg b}
    (h : e (root S a) = e' (root S a)) : e = e' := by
  have he : e.toAlgHom = e'.toAlgHom := by
    apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    exact QuadraticAlgebra.algHom_ext h
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun he x

private theorem chart_mul (x y : Frame S a) (v : Frame S (1 : R))
    (h : y.unit * v.unit = x.unit) : y.chart.trans v.chart = x.chart := by
  apply chart_ext
  rw [AlgEquiv.trans_apply, Frame.chart_root, map_mul, AlgEquiv.commutes, Frame.chart_root,
    Frame.chart_root, ← mul_assoc, ← map_mul, ← Units.val_mul, h]

theorem chart_descent (x : Frame S a) (i j : S →ₐ[R] T) :
    (x.pull j).chart.trans (x.change i j).chart = (x.pull i).chart :=
  chart_mul _ _ _ (mul_div_cancel _ _)

theorem chart_cocycle (x : Frame S a) (i j k : S →ₐ[R] T) :
    (x.change j k).chart.trans (x.change i j).chart = (x.change i k).chart :=
  chart_mul _ _ _ ((mul_comm _ _).trans (ratio_cocycle x.unit i j k))

/-! ## Transition isomorphisms of fibre products of schemes -/

section Schemes

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

private theorem pullbackIso_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] (e : S ⊗[R] A ≃ₐ[S] S ⊗[R] B)
    (f : S ⊗[R] B ≃ₐ[S] S ⊗[R] C) :
    (pullbackIso f).hom ≫ (pullbackIso e).hom = (pullbackIso (e.trans f)).hom := by
  simp only [pullbackIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  change (pullbackSpecIso R S C).hom ≫ Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫ (pullbackSpecIso R S A).inv = _
  rw [← Spec.map_comp_assoc]
  rfl

/-- The chart `μ₂ × Spec S → (z² = a) × Spec S`, with the base factor written first. -/
def Frame.trivialization (x : Frame S a) := pullbackIso x.chart

/-- The actual scheme arrow from the `i`-coordinates to the `j`-coordinates. -/
def transition (x : Frame S a) (i j : S →ₐ[R] T) := (x.change i j).trivialization

theorem transition_over (x : Frame S a) (i j : S →ₐ[R] T) :
    (transition x i j).hom ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullbackIso_fst (x.change i j).chart

theorem transition_descent (x : Frame S a) (i j : S →ₐ[R] T) :
    (transition x i j).hom ≫ (x.pull j).trivialization.hom = (x.pull i).trivialization.hom := by
  unfold transition Frame.trivialization
  rw [pullbackIso_comp, chart_descent]

theorem transition_cocycle (x : Frame S a) (i j k : S →ₐ[R] T) :
    (transition x i j).hom ≫ (transition x j k).hom = (transition x i k).hom := by
  unfold transition Frame.trivialization
  rw [pullbackIso_comp, chart_cocycle]

theorem transition_refl (x : Frame S a) (i : S →ₐ[R] T) :
    (transition x i i).hom = 𝟙 _ := by
  rw [← cancel_mono (x.pull i).trivialization.hom, transition_descent, Category.id_comp]

/-- The map on coordinate rings induced by base change on the first factor. -/
def forward (i : S →ₐ[R] T) (a : R) : S ⊗[R] KummerAlg a →ₐ[R] T ⊗[R] KummerAlg a :=
  Algebra.TensorProduct.map i (AlgHom.id R _)

theorem forward_scalar (i : S →ₐ[R] T) (a : R) (s : S) :
    forward i a (algebraMap S _ s) = algebraMap T _ (i s) := by
  change forward i a (s ⊗ₜ[R] 1) = i s ⊗ₜ[R] 1
  rw [forward, Algebra.TensorProduct.map_tmul, map_one]

theorem forward_root (i : S →ₐ[R] T) (a : R) : forward i a (root S a) = root T a := by
  rw [forward, root, Algebra.TensorProduct.map_tmul, map_one]
  rfl

theorem Frame.chart_natural (x : Frame S a) (i : S →ₐ[R] T) :
    (forward i (1 : R)).comp (x.chart.toAlgHom.restrictScalars R) =
      ((x.pull i).chart.toAlgHom.restrictScalars R).comp (forward i a) := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro s
    change forward i (1 : R) (x.chart (algebraMap S _ s)) =
      (x.pull i).chart (forward i a (algebraMap S _ s))
    rw [AlgEquiv.commutes, forward_scalar, forward_scalar, AlgEquiv.commutes]
  · apply QuadraticAlgebra.algHom_ext
    change forward i (1 : R) (x.chart (root S a)) = (x.pull i).chart (forward i a (root S a))
    rw [Frame.chart_root, map_mul, forward_scalar, forward_root, forward_root, Frame.chart_root]
    rfl

/-- The morphism on fibre products over the base map `Spec T → Spec S`. -/
def along (i : S →ₐ[R] T) (a : R) :
    pullback (projection R T) (projection R (KummerAlg a)) ⟶
      pullback (projection R S) (projection R (KummerAlg a)) :=
  (pullbackSpecIso R T (KummerAlg a)).hom ≫ Spec.map (CommRingCat.ofHom (forward i a).toRingHom) ≫
    (pullbackSpecIso R S (KummerAlg a)).inv

theorem along_fst (i : S →ₐ[R] T) (a : R) :
    along i a ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom i.toRingHom) := by
  have h : (forward i a).toRingHom.comp (algebraMap S _) =
      (algebraMap T (T ⊗[R] KummerAlg a)).comp i.toRingHom := RingHom.ext (forward_scalar i a)
  simp only [along, projection, Category.assoc, pullbackSpecIso_inv_fst']
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h, CommRingCat.ofHom_comp, Spec.map_comp,
    pullbackSpecIso_hom_fst'_assoc]

theorem along_snd (i : S →ₐ[R] T) (a : R) :
    along i a ≫ pullback.snd _ _ = pullback.snd _ _ := by
  have h : (forward i a).comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight := by
    rw [forward, Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]
  simp only [along, projection, Category.assoc, pullbackSpecIso_inv_snd]
  rw [← Spec.map_comp]
  change (pullbackSpecIso R T (KummerAlg a)).hom ≫ Spec.map (CommRingCat.ofHom
    ((forward i a).comp Algebra.TensorProduct.includeRight).toRingHom) = _
  rw [h]
  exact pullbackSpecIso_hom_snd R T (KummerAlg a)

/-- These are cartesian change-of-base squares, including those for the two
projections of the double overlap. -/
theorem along_isPullback (i : S →ₐ[R] T) (a : R) :
    IsPullback (along i a) (pullback.fst _ _) (pullback.fst _ _)
      (Spec.map (CommRingCat.ofHom i.toRingHom)) := by
  refine IsPullback.of_right ?_ (along_fst i a)
    (IsPullback.of_hasPullback (projection R S) (projection R (KummerAlg a))).flip
  have h : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ projection R S = projection R T := by
    rw [projection, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have he : i.toRingHom.comp (algebraMap R S) = algebraMap R T := RingHom.ext i.commutes
    rw [he]
  rw [along_snd, h]
  exact (IsPullback.of_hasPullback _ _).flip

/-- The chart attached to the pulled section is the pullback of the original chart. -/
theorem Frame.trivialization_natural (x : Frame S a) (i : S →ₐ[R] T) :
    along i (1 : R) ≫ x.trivialization.hom = (x.pull i).trivialization.hom ≫ along i a := by
  simp only [along, Frame.trivialization, pullbackIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono]
  change Spec.map (CommRingCat.ofHom (forward i (1 : R)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom x.chart.toAlgHom.toRingHom) =
    Spec.map (CommRingCat.ofHom (x.pull i).chart.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (forward i a).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f : S ⊗[R] KummerAlg a →ₐ[R] T ⊗[R] KummerAlg (1 : R) ↦
    Spec.map (CommRingCat.ofHom f.toRingHom)) (x.chart_natural i)

/-- The universal change of coordinates lives on `Spec (S ⊗[R] S)`. -/
def Frame.double (x : Frame S a) : Frame (S ⊗[R] S) (1 : R) where
  unit := overlap R x.unit
  sq := by rw [map_one]; exact congrArg Units.val (overlap_sq x)

theorem Frame.double_pull (x : Frame S a) (i j : S →ₐ[R] T) :
    x.double.pull (pairMap i j) = x.change i j := Frame.ext (overlap_pull x.unit i j)

/-- Each of the arrows in `transition_cocycle` is obtained from one universal
arrow on the double overlap by the corresponding pair of projections. -/
theorem transition_pullback (x : Frame S a) (i j : S →ₐ[R] T) :
    along (pairMap i j) (1 : R) ≫ x.double.trivialization.hom =
      (transition x i j).hom ≫ along (pairMap i j) (1 : R) := by
  rw [Frame.trivialization_natural, Frame.double_pull]
  rfl

end Schemes

/-! ## Descent of a change of frame -/

/-- Extension of scalars on the units of the base. -/
def scalar (S : Type u) [CommRing S] [Algebra R S] : Rˣ →* Sˣ :=
  Units.map (algebraMap R S).toMonoidHom

theorem scalar_val (q : Rˣ) : (scalar S q : S) = algebraMap R S (q : R) := rfl

/-- A unit coming from the base has trivial boundary. -/
theorem overlap_scalar (q : Rˣ) : overlap R (scalar S q) = 1 := by
  let l : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
  let r : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  change image l (scalar S q) / image r (scalar S q) = 1
  apply div_eq_one.mpr
  apply Units.ext
  rw [image_val, image_val, scalar_val, AlgHom.commutes, AlgHom.commutes]

/-- An invariant unit descends, by the faithfully flat equalizer for `S/R`. -/
theorem overlap_one_iff [Module.FaithfullyFlat R S] (z : Sˣ) :
    overlap R z = 1 ↔ ∃ q : Rˣ, z = scalar S q := by
  constructor
  · intro h
    let l : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
    let r : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
    change image l z / image r z = 1 at h
    have he : l z = r z := congrArg Units.val (div_eq_one.mp h)
    have hd : ∃ q : R, algebraMap R S q = z := by
      apply (Algebra.IsEffective.of_faithfullyFlat R S (z : S)).mp
      change l z - r z = 0
      exact sub_eq_zero.mpr he
    obtain ⟨q, hq⟩ := hd
    have hu : IsUnit q := (isUnit_map_iff (algebraMap R S) q).mp (hq.symm ▸ z.isUnit)
    exact ⟨hu.unit, Units.ext hq.symm⟩
  · rintro ⟨q, rfl⟩
    exact overlap_scalar q

/-- Changing a trivialization by a μ₂-valued function on the cover changes its
transition function by the corresponding Čech coboundary. -/
def GaugeEquivalent (R : Type u) [CommRing R] [Algebra R S] (d e : (S ⊗[R] S)ˣ) : Prop :=
  ∃ w : Sˣ, w ^ 2 = 1 ∧ d = e * overlap R w

/-- On any faithfully flat splitting cover, the transition functions agree up to
coboundary exactly when the original equations are equivariantly isomorphic. -/
theorem gauge_iff_kummerIso [Module.FaithfullyFlat R S] (x : Frame S a) (y : Frame S b) :
    GaugeEquivalent R (overlap R x.unit) (overlap R y.unit) ↔ KummerIso a b := by
  rw [kummerIso_iff_unit]
  constructor
  · rintro ⟨w, hw, h⟩
    have hd : overlap R (x.unit / (y.unit * w)) = 1 := by
      rw [map_div, map_mul, h, div_self']
    obtain ⟨q, hq⟩ := (overlap_one_iff _).mp hd
    have h' : x.unit = y.unit * w * scalar S q := div_eq_iff_eq_mul'.mp hq
    have hw' : (w : S) ^ 2 = 1 := congrArg Units.val hw
    refine ⟨q, FaithfulSMul.algebraMap_injective R S ?_⟩
    rw [← x.sq, h', Units.val_mul, Units.val_mul, mul_pow, mul_pow, hw', mul_one,
      y.sq, scalar_val, map_mul, map_pow]
  · rintro ⟨q, hq⟩
    refine ⟨x.unit / (y.unit * scalar S q), ?_, ?_⟩
    · rw [div_pow, div_eq_one]
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow, scalar_val, x.sq, y.sq,
        hq, map_mul, map_pow]
    · rw [map_div, map_mul, overlap_scalar, mul_one, mul_div_cancel]

/-! ## Isomorphism of descent data as a commuting square of schemes -/

section SchemeGauge

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- Evaluation at the identity of μ₂, after base change to `S`. -/
private def identityPoint (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    S ⊗[R] KummerAlg (1 : R) →ₐ[S] S :=
  Algebra.TensorProduct.liftEquivRight R S (KummerAlg (1 : R)) S
    (QuadraticAlgebra.lift ⟨1, by simp⟩)

private theorem chart_val (x : Frame S a) :
    identityPoint R S (x.chart (root S a)) = (x.unit : S) := by
  have h : identityPoint R S (root S (1 : R)) = 1 := by simp [identityPoint, root]
  rw [Frame.chart_root, map_mul, AlgHom.commutes, h, mul_one, Algebra.algebraMap_self_apply]

/-- The scheme chart determines the section, even for a disconnected base. -/
theorem Frame.trivialization_injective (x y : Frame S a) :
    x.trivialization.hom = y.trivialization.hom ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  simp only [Frame.trivialization, pullbackIso, Iso.trans_hom, Iso.symm_hom] at h
  rw [cancel_epi, cancel_mono] at h
  change Spec.map (CommRingCat.ofHom x.chart.toAlgHom.toRingHom) =
    Spec.map (CommRingCat.ofHom y.chart.toAlgHom.toRingHom) at h
  rw [Spec.map_inj] at h
  have he : x.chart (root S a) = y.chart (root S a) := congrArg
    (fun f : CommRingCat.of (S ⊗[R] KummerAlg a) ⟶ CommRingCat.of (S ⊗[R] KummerAlg (1 : R)) ↦
      f (root S a)) h
  apply Frame.ext
  apply Units.ext
  rw [← chart_val x, ← chart_val y, he]

private def product (x y : Frame S (1 : R)) : Frame S (1 : R) where
  unit := x.unit * y.unit
  sq := by rw [Units.val_mul, mul_pow, x.sq, y.sq, map_one, one_mul]

private theorem trivialization_mul (x y : Frame S (1 : R)) :
    x.trivialization.hom ≫ y.trivialization.hom = (product x y).trivialization.hom := by
  unfold Frame.trivialization
  rw [pullbackIso_comp, chart_mul (product x y) y x (mul_comm _ _)]

/-- One change of the trivialization over the cover makes the square of the
universal descent arrows commute on the double overlap. -/
def ChangeSquare (d e : Frame (S ⊗[R] S) (1 : R)) (w : Frame S (1 : R)) : Prop :=
  d.trivialization.hom ≫ (w.pull (T := S ⊗[R] S)
    Algebra.TensorProduct.includeRight).trivialization.hom =
    (w.pull (T := S ⊗[R] S) Algebra.TensorProduct.includeLeft).trivialization.hom ≫
      e.trivialization.hom

/-- Compatibility for the descent data coming from two Kummer equations. -/
def Compatible (x : Frame S a) (y : Frame S b) (w : Frame S (1 : R)) : Prop :=
  ChangeSquare x.double y.double w

theorem compatible_iff (x : Frame S a) (y : Frame S b) (w : Frame S (1 : R)) :
    Compatible x y w ↔ overlap R x.unit = overlap R y.unit * overlap R w.unit := by
  rw [Compatible, ChangeSquare, trivialization_mul, trivialization_mul, Frame.trivialization_injective]
  let l : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
  let r : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  rw [Frame.ext_iff]
  change overlap R x.unit * image r w.unit = image l w.unit * overlap R y.unit ↔
    overlap R x.unit = overlap R y.unit * (image l w.unit / image r w.unit)
  rw [← mul_div_assoc, eq_div_iff_mul_eq', mul_comm (overlap R y.unit)]

/-- The scheme-theoretic compatibility square detects precisely isomorphism
of the original μ₂-torsors, with no chosen rescaling over the base. -/
theorem compatible_iff_kummerIso [Module.FaithfullyFlat R S] (x : Frame S a) (y : Frame S b) :
    (∃ w : Frame S (1 : R), Compatible x y w) ↔ KummerIso a b := by
  rw [← gauge_iff_kummerIso x y]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.unit, Units.ext (w.sq.trans (map_one _)), (compatible_iff x y w).mp hw⟩
  · rintro ⟨w, hw, h⟩
    let v : Frame S (1 : R) := ⟨w, by rw [map_one]; exact congrArg Units.val hw⟩
    exact ⟨v, (compatible_iff x y v).mpr h⟩

end SchemeGauge

/-! ## Effectivity of arbitrary μ₂ descent data over a PID -/

/-- A μ₂-valued Čech 1-cocycle on the specified cover. The only compatibility
required is the cocycle equation tested on triples of points over the base. -/
@[ext] structure Cocycle (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] where
  arrow : Frame (S ⊗[R] S) (1 : R)
  law : ∀ (T : Type u) [CommRing T] [Algebra R T] (i j k : S →ₐ[R] T),
    pairMap i j arrow.unit * pairMap j k arrow.unit = pairMap i k arrow.unit

/-- The descent datum of a trivialized equation. -/
def Frame.cocycle (x : Frame S a) : Cocycle R S where
  arrow := x.double
  law := fun _ _ _ i j k ↦ congrArg Units.val (overlap_cocycle x.unit i j k)

namespace Cocycle

/-- Contract the last tensor factor with a linear functional. -/
private def slice (T : Type u) [CommRing T] [Algebra R T] (f : S →ₗ[R] R) :
    T ⊗[R] S →ₗ[R] T :=
  (TensorProduct.rid R T).toLinearMap.comp (TensorProduct.map LinearMap.id f)

private theorem slice_tmul (f : S →ₗ[R] R) (t : T) (s : S) :
    slice T f (t ⊗ₜ[R] s) = f s • t := by simp [slice]

private theorem slice_pair (f : S →ₗ[R] R) (i : S →ₐ[R] T) (d : S ⊗[R] S) :
    slice T f (pairMap (Algebra.TensorProduct.includeLeft.comp i)
      Algebra.TensorProduct.includeRight d) = i (slice S f d) := by
  induction d using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x y =>
    simp only [pairMap, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, slice_tmul, map_smul]

private theorem slice_mul (f : S →ₗ[R] R) (t : T) (d : T ⊗[R] S) :
    slice T f (Algebra.TensorProduct.includeLeft (R := R) (S := R) t * d) = t * slice T f d := by
  induction d using TensorProduct.inductionOn with
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | tmul x y =>
    simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, slice_tmul, mul_smul_comm]

private theorem expand {ι : Type*} [Fintype ι] (B : Module.Basis ι R S) (d : S ⊗[R] S) :
    Algebra.TensorProduct.lmul' R d = ∑ i, slice S (B.coord i) d * B i := by
  induction d using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, add_mul, Finset.sum_add_distrib]
  | tmul x y =>
    simp only [Algebra.TensorProduct.lmul'_apply_tmul, slice_tmul, Module.Basis.coord_apply,
      smul_mul_assoc, ← mul_smul_comm, ← Finset.mul_sum, B.sum_repr]

variable (c : Cocycle R S)

/-- The module cut out by the twisted equalizer. -/
def Section (x : S) : Prop :=
  (Algebra.TensorProduct.includeLeft (R := R) (S := R) x : S ⊗[R] S) =
    (c.arrow.unit : S ⊗[R] S) * Algebra.TensorProduct.includeRight x

/-- Contracting `d₁₃ = d₁₂ d₂₃` in the third factor supplies sections. -/
private theorem slice_section (f : S →ₗ[R] R) : c.Section (slice S f c.arrow.unit) := by
  let l : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
  let r : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  let i : S ⊗[R] S →ₐ[R] (S ⊗[R] S) ⊗[R] S := Algebra.TensorProduct.includeLeft
  let k : S →ₐ[R] (S ⊗[R] S) ⊗[R] S := Algebra.TensorProduct.includeRight
  have h : pairMap (i.comp l) (i.comp r) = i := by
    apply Algebra.TensorProduct.ext
    · exact Algebra.TensorProduct.lift_comp_includeLeft _ _ (fun _ _ ↦ Commute.all _ _)
    · exact Algebra.TensorProduct.lift_comp_includeRight' _ _ (fun _ _ ↦ Commute.all _ _)
  have he := c.law _ (i.comp l) (i.comp r) k
  rw [h] at he
  have ht := congrArg (slice (S ⊗[R] S) f) he
  rw [slice_mul, slice_pair, slice_pair] at ht
  exact ht.symm

/-- The slices generate the unit ideal because the diagonal value of the
cocycle is invertible. This also works for a disconnected splitting algebra. -/
private theorem span_section [Module.Finite R S] [Module.Free R S] :
    Ideal.span {x | c.Section x} = ⊤ := by
  let B := Module.Free.chooseBasis R S
  have hu := c.arrow.unit.isUnit.map (Algebra.TensorProduct.lmul' R)
  refine Ideal.eq_top_of_isUnit_mem _ ?_ hu
  rw [expand B]
  apply Ideal.sum_mem
  intro i _
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (c.slice_section (B.coord i)))

/-- The product of two sections belongs to the base since the multiplier
has square one. -/
private theorem section_mul [Module.FaithfullyFlat R S] {x y : S}
    (hx : c.Section x) (hy : c.Section y) : ∃ b : R, algebraMap R S b = x * y := by
  apply (Algebra.IsEffective.of_faithfullyFlat R S (x * y)).mp
  change (Algebra.TensorProduct.includeLeft (R := R) (S := R) (x * y) : S ⊗[R] S) -
    Algebra.TensorProduct.includeRight (x * y) = 0
  rw [map_mul, hx, hy, mul_mul_mul_comm, ← sq, c.arrow.sq, map_one, one_mul, map_mul, sub_self]

private def pairing (x : S) : Ideal R where
  carrier := {r | ∃ y : S, c.Section y ∧ algebraMap R S r = x * y}
  zero_mem' := ⟨0, by simp [Section], by simp⟩
  add_mem' := by
    rintro r s ⟨y, hy, hr⟩ ⟨z, hz, hs⟩
    refine ⟨y + z, ?_, by rw [map_add, hr, hs, mul_add]⟩
    unfold Section
    rw [map_add, hy, hz, map_add, mul_add]
  smul_mem' := by
    rintro r s ⟨y, hy, hs⟩
    refine ⟨algebraMap R S r * y, ?_, by rw [smul_eq_mul, map_mul, hs, mul_left_comm]⟩
    unfold Section
    rw [map_mul, map_mul, hy, AlgHom.commutes, AlgHom.commutes, mul_left_comm]

variable [Module.Free R S] [Module.Finite R S]

private theorem nonzero_pair (x : S) (hx : x ≠ 0) : ∃ y : S, c.Section y ∧ x * y ≠ 0 := by
  by_contra! h
  have ha : x ∈ (Ideal.span {y | c.Section y}).annihilator :=
    (Submodule.mem_annihilator_span _ _).mpr fun y ↦ h y y.property
  rw [c.span_section] at ha
  exact hx (by simpa using (Submodule.mem_annihilator.mp ha 1 Submodule.mem_top))

variable [Module.FaithfullyFlat R S] [IsDomain R] [IsPrincipalIdealRing R]

/-- Pair with a nonzero section and take a generator of the resulting ideal.
All sections are its scalar multiples, so it is a unit on the cover. -/
private theorem unit_section : ∃ z : Sˣ, c.Section z := by
  have : Nontrivial S := (FaithfulSMul.algebraMap_injective R S).nontrivial
  obtain ⟨x, hx, hx0⟩ := c.nonzero_pair 1 one_ne_zero
  obtain ⟨w, hw, hxw⟩ := c.nonzero_pair x (by simpa using hx0)
  obtain ⟨b, hb⟩ := c.section_mul hw hx
  have hb0 : b ≠ 0 := fun he ↦ hxw (by rw [mul_comm, ← hb, he, map_zero])
  let I := c.pairing x
  obtain ⟨z, hz, hd⟩ : ∃ z : S, c.Section z ∧
      algebraMap R S (Submodule.IsPrincipal.generator I) = x * z :=
    Submodule.IsPrincipal.generator_mem I
  have hu : IsUnit z := by
    apply Ideal.span_singleton_eq_top.mp
    apply top_unique
    rw [← c.span_section, Ideal.span_le]
    intro y hy
    obtain ⟨a, ha⟩ := c.section_mul hx hy
    have hm : a ∈ I := ⟨y, hy, ha⟩
    obtain ⟨r, hr⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hm
    have he : x * y = x * (algebraMap R S r * z) := by
      rw [← ha, hr, map_mul, hd, mul_assoc, mul_comm z]
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap R S r, Eq.symm ((smul_right_inj hb0).mp ?_)⟩
    rw [Algebra.smul_def, Algebra.smul_def, hb, mul_assoc, he, ← mul_assoc]
  exact ⟨hu.unit, by rw [hu.unit_spec]; exact hz⟩

/-- Every μ₂-cocycle on a faithfully flat finite free cover of a PID is the
actual descent arrow of a Kummer equation with unit coefficient. -/
theorem effective : ∃ a : Rˣ, ∃ x : Frame S (a : R), c.arrow = x.double := by
  obtain ⟨z, hz⟩ := c.unit_section
  have he : overlap R z = c.arrow.unit := by
    let l : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
    let r : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
    change image l z / image r z = c.arrow.unit
    exact div_eq_iff_eq_mul.mpr (Units.ext hz)
  have hd : overlap R (z ^ 2) = 1 := by
    rw [map_pow, he]
    exact Units.ext (c.arrow.sq.trans (map_one _))
  obtain ⟨a, ha⟩ := (overlap_one_iff _).mp hd
  exact ⟨a, ⟨z, congrArg Units.val ha⟩, Frame.ext he.symm⟩

end Cocycle

section Descent

open CategoryTheory

/-- The cocycle equation for an arbitrary descent datum on scheme fibre products. -/
theorem Cocycle.scheme_cocycle (c : Cocycle R S) (i j k : S →ₐ[R] T) :
    (c.arrow.pull (pairMap i j)).trivialization.hom ≫
      (c.arrow.pull (pairMap j k)).trivialization.hom =
        (c.arrow.pull (pairMap i k)).trivialization.hom := by
  rw [trivialization_mul, Frame.trivialization_injective]
  exact Frame.ext (Units.ext (c.law T i j k))

/-- Isomorphism of descent data by an equivariant translation on the cover.
Only the two scheme arrows and the change of frame enter the square. -/
def Cocycle.IsIso (c d : Cocycle R S) : Prop :=
  ∃ w : Frame S (1 : R), ChangeSquare c.arrow d.arrow w

theorem Cocycle.isIso_iff [Module.FaithfullyFlat R S] {c d : Cocycle R S}
    {x : Frame S a} {y : Frame S b} (hx : c.arrow = x.double) (hy : d.arrow = y.double) :
    c.IsIso d ↔ KummerIso a b := by
  rw [Cocycle.IsIso, hx, hy]
  exact compatible_iff_kummerIso x y

end Descent

/-! ## Descent classes for the common rank-four cover of Example 5.2 -/

abbrev DyadicCocycle := Cocycle DyadicInt Splitting

/-- The integral cover has all the hypotheses of the effectivity theorem. -/
theorem dyadic_effective (c : DyadicCocycle) :
    ∃ a : DyadicIntˣ, ∃ x : Frame Splitting (a : DyadicInt), c.arrow = x.double := by
  let : Module.Free DyadicInt Splitting := splitting_free
  let : Module.Finite DyadicInt Splitting := splitting_algebra.1
  let : Module.FaithfullyFlat DyadicInt Splitting := splitting_algebra.2.2
  let : IsPrincipalIdealRing DyadicInt := dyadicSubalgebra_pid
  exact c.effective

/-- A frame on the same cover for every dyadic unit. -/
def integralFrame (a : DyadicIntˣ) : Frame Splitting (a : DyadicInt) :=
  ⟨(unit_root a).choose, (unit_root a).choose_spec⟩

def coefficient (c : DyadicCocycle) : DyadicIntˣ := (dyadic_effective c).choose

theorem coefficient_spec (c : DyadicCocycle) :
    ∃ x : Frame Splitting (coefficient c : DyadicInt), c.arrow = x.double :=
  (dyadic_effective c).choose_spec

private theorem integral_iso_iff (a b : DyadicIntˣ) :
    KummerIso (a : DyadicInt) b ↔ (a : UnitSquareClasses) = (b : UnitSquareClasses) := by
  rw [kummerIso_iff_unit, unitSquareClasses_eq_iff]
  apply exists_congr
  intro w
  rw [← Subtype.val_inj, Subalgebra.coe_mul, Subalgebra.coe_pow]

/-- The recovered class is independent of the choices in descent. -/
theorem coefficient_eq_iff (c d : DyadicCocycle) :
    (coefficient c : UnitSquareClasses) = (coefficient d : UnitSquareClasses) ↔ c.IsIso d := by
  let : Module.FaithfullyFlat DyadicInt Splitting := splitting_algebra.2.2
  obtain ⟨x, hx⟩ := coefficient_spec c
  obtain ⟨y, hy⟩ := coefficient_spec d
  exact (integral_iso_iff _ _).symm.trans (Cocycle.isIso_iff hx hy).symm

theorem coefficient_frame (a : DyadicIntˣ) (x : Frame Splitting (a : DyadicInt)) :
    (coefficient x.cocycle : UnitSquareClasses) = (a : UnitSquareClasses) := by
  let : Module.FaithfullyFlat DyadicInt Splitting := splitting_algebra.2.2
  obtain ⟨y, hy⟩ := coefficient_spec x.cocycle
  apply (integral_iso_iff _ _).mp
  apply (compatible_iff_kummerIso y x).mp
  refine ⟨⟨1, by simp⟩, (compatible_iff _ _ _).mpr ?_⟩
  change overlap DyadicInt y.unit = overlap DyadicInt x.unit * overlap DyadicInt 1
  rw [map_one, mul_one]
  exact congrArg Frame.unit hy.symm

/-- The quotient of the μ₂-cocycles alone, by changes of frame on the cover. -/
def cocycleSetoid : Setoid DyadicCocycle where
  r := Cocycle.IsIso
  iseqv := ⟨fun c ↦ (coefficient_eq_iff c c).mp rfl,
    fun {c d} h ↦ (coefficient_eq_iff d c).mp ((coefficient_eq_iff c d).mpr h).symm,
    fun {c d e} h k ↦ (coefficient_eq_iff c e).mp
      (((coefficient_eq_iff c d).mpr h).trans ((coefficient_eq_iff d e).mpr k))⟩

abbrev CocycleClasses := Quotient cocycleSetoid

def cocycleClassOf (c : DyadicCocycle) : CocycleClasses := Quotient.mk cocycleSetoid c

/-- Čech classification on the dyadic cover by the actual group of units modulo squares. -/
def cocycleClassesEquiv : CocycleClasses ≃ UnitSquareClasses := by
  refine Equiv.ofBijective (Quotient.lift (fun c ↦ (coefficient c : UnitSquareClasses))
    (fun c d h ↦ (coefficient_eq_iff c d).mpr h)) ⟨?_, ?_⟩
  · intro c d
    refine Quotient.inductionOn₂ c d ?_
    exact fun x y h ↦ (@Quotient.eq _ cocycleSetoid x y).mpr ((coefficient_eq_iff x y).mp h)
  · intro a
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨cocycleClassOf (integralFrame u).cocycle, coefficient_frame u _⟩

theorem cocycleClassesEquiv_frame (a : DyadicIntˣ) (x : Frame Splitting (a : DyadicInt)) :
    cocycleClassesEquiv (cocycleClassOf x.cocycle) = (a : UnitSquareClasses) :=
  coefficient_frame a x

private theorem point_card : Nat.card (LegendreRing →ₐ[DyadicInt] DyadicInt) = 3 := by
  let P : Finset ℚ := {-1, 1 / 2, 2}
  have hP (t : ℚ) : t ∈ P ↔ IntegralParameter t := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton, integral_parameters]
  let f : (LegendreRing →ₐ[DyadicInt] DyadicInt) → ↥P :=
    fun g ↦ ⟨g legendreCoord, (hP _).mpr ⟨g, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ legendre_point_ext (Subtype.ext (congrArg (fun t : ↥P ↦ (t : ℚ)) h)), ?_⟩
    intro t
    obtain ⟨g, hg⟩ := (hP _).mp t.property
    exact ⟨g, Subtype.ext hg⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]
  norm_num [P, Finset.card_insert_of_notMem]

/-- There are four isomorphism classes before adjoining the Legendre coordinate. -/
theorem cocycleClasses_card : Nat.card CocycleClasses = 4 := by
  have h : Nat.card ((LegendreRing →ₐ[DyadicInt] DyadicInt) × UnitSquareClasses) = 12 :=
    integralClasses_card
  rw [Nat.card_prod, point_card] at h
  rw [Nat.card_congr cocycleClassesEquiv]
  omega

/-- No coefficient or root is part of the input. -/
abbrev AtlasPair := (LegendreRing →ₐ[DyadicInt] DyadicInt) × DyadicCocycle

/-- The Legendre point is fixed and the two descent diagrams are isomorphic. -/
def AtlasIso (X Y : AtlasPair) : Prop := X.1 = Y.1 ∧ X.2.IsIso Y.2

def classify (X : AtlasPair) : IntegralClasses := (X.1, (coefficient X.2 : UnitSquareClasses))

theorem classify_eq_iff (X Y : AtlasPair) : classify X = classify Y ↔ AtlasIso X Y := by
  rw [classify, classify, Prod.mk.injEq, coefficient_eq_iff, AtlasIso]

def atlasSetoid : Setoid AtlasPair where
  r := AtlasIso
  iseqv := ⟨fun X ↦ (classify_eq_iff X X).mp rfl,
    fun {X Y} h ↦ (classify_eq_iff Y X).mp ((classify_eq_iff X Y).mpr h).symm,
    fun {X Y Z} h k ↦ (classify_eq_iff X Z).mp
      (((classify_eq_iff X Y).mpr h).trans ((classify_eq_iff Y Z).mpr k))⟩

abbrev AtlasClasses := Quotient atlasSetoid

def atlasClassOf (X : AtlasPair) : AtlasClasses := Quotient.mk atlasSetoid X

theorem atlasClassOf_eq_iff (X Y : AtlasPair) : atlasClassOf X = atlasClassOf Y ↔ AtlasIso X Y :=
  @Quotient.eq _ atlasSetoid X Y

/-- The descent quotient identifies with the integral chart times unit square classes. -/
def atlasIntegralEquiv : AtlasClasses ≃ IntegralClasses := by
  refine Equiv.ofBijective (Quotient.lift classify (fun X Y h ↦ (classify_eq_iff X Y).mpr h))
    ⟨?_, ?_⟩
  · intro c d
    refine Quotient.inductionOn₂ c d ?_
    exact fun X Y h ↦ (atlasClassOf_eq_iff X Y).mpr ((classify_eq_iff X Y).mp h)
  · rintro ⟨g, a⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨atlasClassOf (g, (integralFrame u).cocycle), Prod.ext rfl (coefficient_frame u _)⟩

/-- Comparison with the eligible rational affine torsors, including the chart point. -/
def atlasAffineEquiv : AtlasClasses ≃ AffineClasses :=
  atlasIntegralEquiv.trans integralToAffineClasses

theorem atlasClasses_card : Nat.card AtlasClasses = 12 :=
  (Nat.card_congr atlasAffineEquiv).trans affineClasses_card

open CategoryTheory in
/-- The recovered equation is finite étale, with a chart whose changes of
coordinates are exactly the given scheme arrows on every affine overlap. -/
theorem dyadic_descent (c : DyadicCocycle) :
    ∃ a : DyadicIntˣ, ∃ x : Frame Splitting (a : DyadicInt),
      FiniteEtaleCover DyadicInt (KummerAlg (a : DyadicInt)) ∧ Equivariant x.chart ∧
      c.arrow = x.double ∧ ∀ (T : Type) [CommRing T] [Algebra DyadicInt T]
        (i j : Splitting →ₐ[DyadicInt] T),
        (c.arrow.pull (pairMap i j)).trivialization.hom ≫ (x.pull j).trivialization.hom =
          (x.pull i).trivialization.hom := by
  obtain ⟨a, x, hx⟩ := dyadic_effective c
  refine ⟨a, x, finiteEtaleCover dyadic_two_isUnit a.isUnit, x.chart_equivariant, hx, ?_⟩
  intro T _ _ i j
  rw [hx, Frame.double_pull]
  exact transition_descent x i j

/-- The comparison with affine classes means precisely that the integral model
induces the rational pair and has the specified transition function. -/
theorem atlasAffineEquiv_eq_iff (X : AtlasPair) (Y : EligibleAffinePair) :
    atlasAffineEquiv (atlasClassOf X) = affineClassOf Y ↔
      ∃ a : DyadicIntˣ, IntegralModel Y.val X.1 a ∧
        ∃ x : Frame Splitting (a : DyadicInt), X.2.arrow = x.double := by
  change integralToAffineClasses (X.1, (coefficient X.2 : UnitSquareClasses)) = affineClassOf Y ↔ _
  constructor
  · intro h
    exact ⟨coefficient X.2, (integralModel_class_iff Y X.1 _).mpr h, coefficient_spec X.2⟩
  · rintro ⟨a, ha, x, hx⟩
    have hc : X.2 = x.cocycle := Cocycle.ext hx
    rw [hc, coefficient_frame a x]
    exact (integralModel_class_iff Y X.1 a).mp ha

/-- Put the actual equation in a list entry on the common cover. -/
def listedAtlasPair (p : AffineEntry) : AtlasPair :=
  let h := integral_listed_valid p.val.1 p.val.2 p.property
  (h.1.choose, (integralFrame h.2.1.choose).cocycle)

def listedAtlasClass (p : AffineEntry) : AtlasClasses := atlasClassOf (listedAtlasPair p)

theorem atlasIntegralEquiv_listed (p : AffineEntry) :
    atlasIntegralEquiv (listedAtlasClass p) = listedClass p := by
  let h := integral_listed_valid p.val.1 p.val.2 p.property
  exact Prod.ext rfl (coefficient_frame h.2.1.choose (integralFrame _))

theorem atlasAffineEquiv_listed (p : AffineEntry) :
    atlasAffineEquiv (listedAtlasClass p) = listedAffineClass p := by
  change integralToAffineClasses (atlasIntegralEquiv (listedAtlasClass p)) = _
  rw [atlasIntegralEquiv_listed]
  change affineClassesEquiv (integralClassesEquiv.symm (integralClassesEquiv p)) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem listedAtlasClass_bijective : Function.Bijective listedAtlasClass := by
  constructor
  · intro p q h
    apply listedAffineClass_bijective.1
    rw [← atlasAffineEquiv_listed, ← atlasAffineEquiv_listed, h]
  · intro C
    obtain ⟨p, hp⟩ := listedAffineClass_bijective.2 (atlasAffineEquiv C)
    exact ⟨p, atlasAffineEquiv.injective ((atlasAffineEquiv_listed p).trans hp)⟩

theorem atlas_exactly_once (X : AtlasPair) : ∃! p : AffineEntry, AtlasIso (listedAtlasPair p) X :=
  (existsUnique_congr fun p ↦ atlasClassOf_eq_iff (listedAtlasPair p) X).mp
    (((Function.bijective_iff_existsUnique _).mp listedAtlasClass_bijective) (atlasClassOf X))

/-- An enumeration of all descent classes on this single cover, in the order of
`representatives`, with the same rational affine class at each index. -/
theorem twelve_atlas :
    Module.finrank DyadicInt Splitting = 4 ∧ FiniteEtaleCover DyadicInt Splitting ∧
    Nat.card CocycleClasses = 4 ∧ Nat.card AtlasClasses = 12 ∧ Function.Bijective listedAtlasClass ∧
    (∀ p : AffineEntry, atlasAffineEquiv (listedAtlasClass p) = listedAffineClass p) ∧
    ∀ X : AtlasPair, ∃! p : AffineEntry, AtlasIso (listedAtlasPair p) X :=
  ⟨splitting_rank, splitting_cover, cocycleClasses_card, atlasClasses_card, listedAtlasClass_bijective,
    atlasAffineEquiv_listed, atlas_exactly_once⟩

end

end Q478.Twelve.TorsorAtlas
