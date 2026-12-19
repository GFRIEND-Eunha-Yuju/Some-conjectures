import PathAction

/-!
# Restriction of a complex atlas to a saturated open subscheme

Take the arrow scheme by pulling back the target. Saturation gives the source
map and identifies its square with the corresponding source pullback.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence
namespace Positive.PathGeneration.RestrictedAtlas
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} (J : ComplexAtlas D)
  {X : SchFT ℂ} (e : X ⟶ J.obj)

/-- The original arrows whose target lies in the chosen open. -/
abbrev R := pullback D.t e.hom
abbrev ι : R J e ⟶ D.R := pullback.fst D.t e.hom
abbrev t : R J e ⟶ X.X := pullback.snd D.t e.hom

@[reassoc] theorem t_fac : t J e ≫ e.hom = ι J e ≫ D.t := pullback.condition.symm

variable [IsOpenImmersion e.hom]
  (h : D.s ⁻¹' Set.range e.hom = D.t ⁻¹' Set.range e.hom)

omit [IsOpenImmersion e.hom] in
include h in
theorem source_range : Set.range (ι J e ≫ D.s) ⊆ Set.range e.hom := by
  rintro _ ⟨r, rfl⟩
  rw [Scheme.Hom.comp_apply]
  change ι J e r ∈ D.s ⁻¹' Set.range e.hom
  rw [h, ← Scheme.Pullback.range_fst]
  exact Set.mem_range_self r

def s : R J e ⟶ X.X := IsOpenImmersion.lift e.hom (ι J e ≫ D.s) (source_range J e h)

@[reassoc] theorem s_fac : s J e h ≫ e.hom = ι J e ≫ D.s := IsOpenImmersion.lift_fac ..

/-- Both endpoint pullbacks define the same open subscheme of the arrow scheme. -/
theorem source_square : IsPullback (ι J e) (s J e h) D.s e.hom := by
  have hr : Set.range (ι J e) = Set.range (pullback.fst D.s e.hom) := by
    rw [ι, Scheme.Pullback.range_fst, Scheme.Pullback.range_fst, h]
  let i := IsOpenImmersion.isoOfRangeEq (ι J e) (pullback.fst D.s e.hom) hr
  have hi : i.hom ≫ pullback.fst D.s e.hom = ι J e :=
    IsOpenImmersion.isoOfRangeEq_hom_fac ..
  refine IsPullback.of_iso_pullback ⟨(s_fac J e h).symm⟩ i hi ?_
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, hi, s_fac]

@[reassoc] theorem base_eq : s J e h ≫ e.hom ≫ D.p = t J e ≫ e.hom ≫ D.p := by
  rw [s_fac_assoc, t_fac_assoc, D.over]

/-- Comparison of pairs of objects over the original base. -/
abbrev endpoints := pullback.lift
  (pullback.fst (e.hom ≫ D.p) (e.hom ≫ D.p) ≫ e.hom)
  (pullback.snd (e.hom ≫ D.p) (e.hom ≫ D.p) ≫ e.hom)
  (show _ ≫ D.p = _ ≫ D.p by rw [Category.assoc, Category.assoc, pullback.condition])

/-- The relation of the restriction is the pullback of the original finite
relation. This also retains inertia along the chosen open. -/
theorem relation_square : IsPullback (ι J e) (pullback.lift _ _ (base_eq J e h))
    (pullback.lift D.s D.t D.over) (endpoints J e) := by
  refine IsPullback.mk' ?_ (fun _ _ _ he _ ↦ (cancel_mono (ι J e)).mp he) ?_
  · apply pullback.hom_ext
    · simp only [endpoints, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, s_fac]
    · simp only [endpoints, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, t_fac]
  intro T a b hab
  have hs := congrArg (· ≫ pullback.fst D.p D.p) hab
  have ht := congrArg (· ≫ pullback.snd D.p D.p) hab
  simp only [endpoints, Category.assoc, pullback.lift_fst, pullback.lift_snd] at hs ht
  let l := pullback.lift a (b ≫ pullback.snd (e.hom ≫ D.p) (e.hom ≫ D.p))
    (by rw [Category.assoc]; exact ht)
  have hl : l ≫ ι J e = a := pullback.lift_fst ..
  refine ⟨l, hl, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, s_fac, ← Category.assoc, hl, hs, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd]
    exact pullback.lift_snd ..

omit [IsOpenImmersion e.hom] in
def unit : X.X ⟶ R J e :=
  pullback.lift (e.hom ≫ D.unit) (𝟙 X.X) (by simp)

def inv : R J e ⟶ R J e :=
  pullback.lift (ι J e ≫ D.inv) (s J e h) (by rw [Category.assoc, D.inv_t, s_fac])

abbrev first := pullback.fst (t J e) (s J e h)
abbrev second := pullback.snd (t J e) (s J e h)

theorem composable : (first J e h ≫ ι J e) ≫ D.t = (second J e h ≫ ι J e) ≫ D.s := by
  rw [Category.assoc, Category.assoc, ← t_fac, ← s_fac, ← Category.assoc,
    ← Category.assoc, first, second, pullback.condition]

def mul : pullback (t J e) (s J e h) ⟶ R J e :=
  pullback.lift (D.join _ _ (composable J e h)) (second J e h ≫ t J e)
    (by rw [D.join_t, Category.assoc, Category.assoc, t_fac])

@[reassoc] theorem inv_ι : inv J e h ≫ ι J e = ι J e ≫ D.inv := pullback.lift_fst ..

@[reassoc] theorem mul_ι : mul J e h ≫ ι J e = D.join _ _ (composable J e h) :=
  pullback.lift_fst ..

/-- Restrict all five maps of the input atlas over exactly the same base. -/
def atlas : Atlas S where
  U := X.X
  R := R J e
  p := e.hom ≫ D.p
  s := s J e h
  t := t J e
  «over» := base_eq J e h
  finite := MorphismProperty.of_isPullback (P := @IsFinite) (relation_square J e h) D.finite
  sourceEtale := MorphismProperty.of_isPullback (P := @Etale) (source_square J e h) D.sourceEtale
  targetEtale := by unfold t; infer_instance
  unit := unit J e
  inv := inv J e h
  unit_s := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, s_fac, ← Category.assoc, unit, ι, pullback.lift_fst]
    simp
  unit_t := pullback.lift_snd ..
  inv_s := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, s_fac, ← Category.assoc, inv_ι,
      Category.assoc, D.inv_s, t_fac]
  inv_t := pullback.lift_snd ..
  mul := mul J e h
  mul_s := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, s_fac, ← Category.assoc, mul_ι,
      D.join_s, Category.assoc, Category.assoc, s_fac]
  mul_t := pullback.lift_snd ..

@[simp] theorem atlas_U : (atlas J e h).U = X.X := rfl

abbrev map : (atlas J e h).R ⟶ D.R := ι J e

theorem target : IsPullback (map J e h) (atlas J e h).t D.t e.hom :=
  IsPullback.of_hasPullback D.t e.hom

theorem source : (atlas J e h).s ≫ e.hom = map J e h ≫ D.s := s_fac J e h

theorem source_isPullback : IsPullback (map J e h) (atlas J e h).s D.s e.hom :=
  source_square J e h

@[reassoc] theorem source_base : (atlas J e h).s ≫ X.π = map J e h ≫ D.s ≫ J.base := by
  have he : e.hom ≫ J.base = X.π := e.over
  rw [← he, ← Category.assoc, source, Category.assoc]

@[reassoc] theorem target_base : (atlas J e h).t ≫ X.π = map J e h ≫ D.t ≫ J.base := by
  have he : e.hom ≫ J.base = X.π := e.over
  rw [← he, ← Category.assoc, ← (target J e h).w, Category.assoc]

/-- Keep the original complex structure on `X`. -/
def complex : ComplexAtlas (atlas J e h) where
  base := X.π
  compat := by rw [source_base, target_base, J.compat]
  objFT := by infer_instance
  arrFT := by
    rw [source_base]
    have : IsSFT (D.s ≫ J.base) := J.arrFT
    have : IsSFT (map J e h) := by unfold map ι; infer_instance
    infer_instance

@[simp] theorem complex_obj : (complex J e h).obj = X := rfl

/-- The given inclusion is definitionally the comparison on complex objects. -/
abbrev objMap : (complex J e h).obj ⟶ J.obj := e

/-- The target projection, with the complex structures on both arrow schemes. -/
def arrMap : (complex J e h).arr ⟶ J.arr :=
  ⟨map J e h, (source_base J e h).symm⟩

@[reassoc] theorem arrMap_src : arrMap J e h ≫ J.src = (complex J e h).src ≫ objMap J e h :=
  SFT.Hom.ext (source J e h).symm

@[reassoc] theorem arrMap_tgt : arrMap J e h ≫ J.tgt = (complex J e h).tgt ≫ objMap J e h :=
  SFT.Hom.ext (target J e h).w

theorem map_open : IsOpenImmersion (map J e h) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (target J e h).flip inferInstance

theorem map_closed [IsClosedImmersion e.hom] : IsClosedImmersion (map J e h) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (target J e h).flip inferInstance

@[reassoc] theorem unit_map : (atlas J e h).unit ≫ map J e h = e.hom ≫ D.unit :=
  pullback.lift_fst ..

@[reassoc] theorem inv_map : (atlas J e h).inv ≫ map J e h = map J e h ≫ D.inv :=
  inv_ι J e h

/-- Multiplication is the restriction of the supplied multiplication. -/
theorem join_map {T : Scheme.{0}} (a b : T ⟶ (atlas J e h).R)
    (hab : a ≫ (atlas J e h).t = b ≫ (atlas J e h).s) :
    (atlas J e h).join a b hab ≫ map J e h =
      D.join (a ≫ map J e h) (b ≫ map J e h) (by
        rw [Category.assoc, Category.assoc, (target J e h).w, ← source,
          ← Category.assoc, ← Category.assoc, hab]) := by
  change (pullback.lift a b hab ≫ mul J e h) ≫ ι J e = _
  rw [Category.assoc, mul_ι, D.pre_join]
  apply Datum.join_congr (D := D)
  · exact pullback.lift_fst_assoc ..
  · exact pullback.lift_snd_assoc ..

/-- Both original comparison conditions in one statement. -/
theorem comparison : (atlas J e h).U = X.X ∧ (complex J e h).obj = X ∧
    IsPullback (map J e h) (atlas J e h).t D.t e.hom ∧
    (atlas J e h).s ≫ e.hom = map J e h ≫ D.s :=
  ⟨rfl, rfl, target J e h, source J e h⟩


end Positive.PathGeneration.RestrictedAtlas
end
