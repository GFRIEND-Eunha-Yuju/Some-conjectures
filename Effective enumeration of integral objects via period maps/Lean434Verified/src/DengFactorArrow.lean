import DengGradeWindow

/-! # Factoring a holomorphic arrow through a smaller sheaf

The local test is on the image of each generator in the *stalk*, not
in the fibre. In particular it detects divisibility and not just the
rank of the symbol. No compatible local lift is required. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 6500
set_option maxHeartbeats 900000
namespace Positive.Active.Deng.AlgebraicBlocks.LocalArrow
variable {Y : SchFT ℂ} {F B C : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- A map of sheaves, viewed as a single chart. -/
def globalChart (f : F.Hom B) : LocalArrow F B where
  Index := Unit
  U _ := Set.univ
  isOpen _ := isOpen_univ
  cover _ := ⟨(),Set.mem_univ _⟩
  map _ := f.stalk
  hol _ _ _ _ hs := f.regAt hs
  overlap _ _ _ _ _ := rfl

theorem globalChart_glue (f : F.Hom B) : (globalChart f).glue = f := rfl

variable (t : LocalArrow F C) (ι : B.Hom C) (hi : ∀ x, Injective (ι x))

/-- Test every basis element, but permit different frames at different points. -/
theorem range_of_basis (h : ∀ x, ∃ (n : ℕ) (b : Basis (Fin n) ((HolSheaf Y.ratPt) x) (F x)),
    ∀ j, t.glue x (b j) ∈ LinearMap.range (ι x)) : t.glue.range ≤ ι.range := by
  apply (t.glue.range_le_iff _).mpr
  intro x u
  obtain ⟨n,b,hb⟩ := h x
  rw [← b.sum_repr u,map_sum]
  exact Submodule.sum_mem _ fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hb j)

include hi in
theorem factor_unique (hr : t.glue.range ≤ ι.range) :
    ∃! f : F.Hom B, ι.comp f = t.glue := by
  let e := ι.codRestrict ι.range ((ι.range_le_iff _).mp le_rfl)
  have he : ∀ x, Bijective (e x) := by
    intro x
    constructor
    · exact fun _ _ h => hi x (congrArg Subtype.val h)
    · rintro ⟨z,y,hy⟩
      exact ⟨y,Subtype.ext hy⟩
  let u := ModSh.Equiv.ofBijective e he
  let v := t.glue.codRestrict ι.range ((t.glue.range_le_iff _).mp hr)
  let g := u.symm.toHom.comp v
  have hg : ι.comp g = t.glue := by
    refine ModSh.Hom.ext (funext fun x => LinearMap.ext fun y => ?_)
    exact congrArg Subtype.val ((u x).apply_symm_apply (v x y))
  refine ⟨g,hg,fun f hf => ModSh.Hom.ext (funext fun x => LinearMap.ext fun y => hi x ?_)⟩
  exact congrArg (fun w => w.stalk x y) (hf.trans hg.symm)

def factor (hi : ∀ x, Injective (ι x)) (hr : t.glue.range ≤ ι.range) : LocalArrow F B :=
  globalChart (t.factor_unique ι hi hr).choose

theorem factor_glue (hr : t.glue.range ≤ ι.range) : ι.comp (t.factor ι hi hr).glue = t.glue :=
  (t.factor_unique ι hi hr).choose_spec.1

theorem factor_iff (hr : t.glue.range ≤ ι.range) (f : F.Hom B) :
    ι.comp f = t.glue ↔ f = (t.factor ι hi hr).glue := by
  refine ⟨(t.factor_unique ι hi hr).choose_spec.2 f,fun h => ?_⟩
  rw [h,t.factor_glue]

/-- Change a target by an actual equality of sheaves. -/
def retarget (e : B = C) (t : LocalArrow F C) : LocalArrow F B := e.symm ▸ t

theorem retarget_glue (e : B = C) : HEq (t.retarget e).glue t.glue := by
  subst B
  rfl

#print axioms range_of_basis
#print axioms factor_unique
#print axioms factor_glue
#print axioms factor_iff
#print axioms retarget_glue
end Positive.Active.Deng.AlgebraicBlocks.LocalArrow
end
