import DengTensorLowering
import DeepRegularCover
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-! # Tensor monodromy and the regular covers of §4.3

`slots` and `representation` act on Mathlib's indexed tensor product. The
ordered boundary words below do not require pairwise commuting operators.
Finite generation descends to the tensor image, even when the tensor power
is not faithful. `short_quotient` reduces that image and pulls the quotient
back to the source group.

For a selected frame the fibre is the complexification of its real
commutant. `frameTensor` restricts the action of the whole route group
to loops in the window. `frame_quotient` detects tensor triviality exactly for bounded
powers of all the normal-slice words. `frame_deep` retains separation for
prescribed words on a finer cover with torsion-free kernel, where the
converse implication is not asserted.
-/

noncomputable section
open PiTensorProduct Q478.Cover Q478.Cover.BoundaryInertia
open scoped TensorProduct
namespace Positive.Active.Deng.TensorMonodromy

set_option autoImplicit false

section Tensor
variable {ι X V W : Type*} [Group X] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

/-- The indexed complex tensor power; take `ι = Fin n` for ordered slots. -/
abbrev Power (ι V : Type*) [AddCommGroup V] [Module ℂ V] :=
  PiTensorProduct ℂ (fun _ : ι => V)

/-- Independent changes of frame in all slots, as a homomorphism of groups. -/
def slots {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] :
    ((i : ι) → E i ≃ₗ[ℂ] E i) →* (PiTensorProduct ℂ E ≃ₗ[ℂ] PiTensorProduct ℂ E) where
  toFun := PiTensorProduct.congr
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    exact PiTensorProduct.map_one
  map_mul' g h := by
    apply LinearEquiv.toLinearMap_injective
    exact PiTensorProduct.map_mul (fun i => (g i).toLinearMap) (fun i => (h i).toLinearMap)

theorem slots_tprod {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    (g : (i : ι) → E i ≃ₗ[ℂ] E i) (v : (i : ι) → E i) :
    slots g (tprod ℂ v) = tprod ℂ (fun i => g i (v i)) :=
  PiTensorProduct.congr_tprod g v

/-- The diagonal tensor power of the general linear group. -/
def tensorGL (ι : Type*) : (V ≃ₗ[ℂ] V) →* (Power ι V ≃ₗ[ℂ] Power ι V) :=
  slots.comp (MonoidHom.pi fun _ : ι => MonoidHom.id _)

/-- Apply the same group element in every slot. -/
def representation (ι : Type*) (ρ : X →* (V ≃ₗ[ℂ] V)) : X →* (Power ι V ≃ₗ[ℂ] Power ι V) :=
  (tensorGL ι).comp ρ

theorem representation_tprod (ρ : X →* (V ≃ₗ[ℂ] V)) (g : X) (v : ι → V) :
    representation ι ρ g (tprod ℂ v) = tprod ℂ (fun i => ρ g (v i)) :=
  PiTensorProduct.congr_tprod (fun _ : ι => ρ g) v

theorem representation_linear (ι : Type*) (ρ : X →* (V ≃ₗ[ℂ] V)) (g : X) :
    (representation ι ρ g).toLinearMap = PiTensorProduct.map (fun _ : ι => (ρ g).toLinearMap) := rfl

theorem representation_eq_one_iff (ι : Type*) (ρ : X →* (V ≃ₗ[ℂ] V)) (g : X) :
    representation ι ρ g = 1 ↔
      ∀ v : ι → V, tprod ℂ (fun i => ρ g (v i)) = tprod ℂ v := by
  constructor
  · intro hg v
    rw [← representation_tprod, hg]
    rfl
  · intro h
    apply LinearEquiv.toLinearMap_injective
    apply PiTensorProduct.ext
    exact MultilinearMap.ext fun v => (representation_tprod ρ g v).trans (h v)

/-- Relabelling slots intertwines the two representations. -/
theorem representation_reindex {κ : Type*} (e : ι ≃ κ) (ρ : X →* (V ≃ₗ[ℂ] V))
    (g : X) (z : Power ι V) :
    PiTensorProduct.reindex ℂ (fun _ : ι => V) e (representation ι ρ g z) =
      representation κ ρ g (PiTensorProduct.reindex ℂ (fun _ : ι => V) e z) :=
  (PiTensorProduct.map_reindex (fun _ : ι => (ρ g).toLinearMap) e z).symm

theorem representation_natural {ρ : X →* (V ≃ₗ[ℂ] V)} {σ : X →* (W ≃ₗ[ℂ] W)}
    (f : ι → V →ₗ[ℂ] W) (g : X)
    (h : ∀ i, f i ∘ₗ (ρ g).toLinearMap = (σ g).toLinearMap ∘ₗ f i) (z : Power ι V) :
    PiTensorProduct.map f (representation ι ρ g z) =
      representation ι σ g (PiTensorProduct.map f z) := by
  have hh := congrArg (fun u : ι → V →ₗ[ℂ] W => PiTensorProduct.map u) (funext h)
  rw [PiTensorProduct.map_comp, PiTensorProduct.map_comp] at hh
  exact LinearMap.congr_fun hh z

open LinearMap.GeneralLinearGroup in
/-- Change the model vector space using the standard GL isomorphism. -/
def change (e : V ≃ₗ[ℂ] W) : (V ≃ₗ[ℂ] V) ≃* (W ≃ₗ[ℂ] W) :=
  (generalLinearEquiv ℂ V).symm.trans ((congrLinearEquiv e).trans (generalLinearEquiv ℂ W))

theorem change_apply (e : V ≃ₗ[ℂ] W) (g : V ≃ₗ[ℂ] V) (w : W) :
    change e g w = e (g (e.symm w)) := rfl

theorem tensorGL_change (ι : Type*) (e : V ≃ₗ[ℂ] W) (g : V ≃ₗ[ℂ] V) :
    tensorGL ι (change e g) = change (PiTensorProduct.congr (fun _ : ι => e)) (tensorGL ι g) := by
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  refine MultilinearMap.ext fun v => ?_
  change PiTensorProduct.congr (fun _ : ι => change e g) (tprod ℂ v) =
    change (PiTensorProduct.congr (fun _ : ι => e))
      (PiTensorProduct.congr (fun _ : ι => g)) (tprod ℂ v)
  simp only [change_apply, PiTensorProduct.congr_tprod, PiTensorProduct.congr_symm_tprod]

theorem representation_change (ι : Type*) (e : V ≃ₗ[ℂ] W) (ρ : X →* (V ≃ₗ[ℂ] V)) :
    representation ι ((change e).toMonoidHom.comp ρ) =
      (change (PiTensorProduct.congr (fun _ : ι => e))).toMonoidHom.comp (representation ι ρ) :=
  MonoidHom.ext fun g => tensorGL_change ι e (ρ g)

theorem representation_conj (ι : Type*) (ρ : X →* (V ≃ₗ[ℂ] V)) (g h : X) :
    representation ι ρ (g * h * g⁻¹) =
      representation ι ρ g * representation ι ρ h * (representation ι ρ g)⁻¹ := by
  rw [map_mul, map_mul, map_inv]

theorem representation_list_prod (ρ : X →* (V ≃ₗ[ℂ] V)) (l : List X) (v : ι → V) :
    (l.map (representation ι ρ)).prod (tprod ℂ v) =
      tprod ℂ (fun i => (l.map ρ).prod (v i)) := by
  rw [← map_list_prod, ← map_list_prod, representation_tprod]

theorem representation_word (ρ : X →* (V ≃ₗ[ℂ] V)) {n : ℕ} (T : Fin n → X)
    (a : Fin n → ℕ) (v : ι → V) :
    word (fun j => representation ι ρ (T j)) a (tprod ℂ v) =
      tprod ℂ (fun i => word (fun j => ρ (T j)) a (v i)) := by
  rw [← map_word, ← map_word, representation_tprod]

/-- The §4.3 exponent box, with the original order of the factors. -/
theorem representation_boundaryWord (ρ : X →* (V ≃ₗ[ℂ] V)) {n m : ℕ} (T : Fin n → X)
    (a : Fin n → Fin m) (v : ι → V) :
    boundaryWord (fun j => representation ι ρ (T j)) a (tprod ℂ v) =
      tprod ℂ (fun i => boundaryWord (fun j => ρ (T j)) a (v i)) :=
  representation_word ρ T (fun j => (a j).val) v

theorem representation_boundaryWord_pow (ρ : X →* (V ≃ₗ[ℂ] V)) {n m : ℕ} (T : Fin n → X)
    (a : Fin n → Fin m) (e : ℕ) (v : ι → V) :
    (boundaryWord (fun j => representation ι ρ (T j)) a ^ e) (tprod ℂ v) =
      tprod ℂ (fun i => (boundaryWord (fun j => ρ (T j)) a ^ e) (v i)) := by
  simp only [← word_fin, ← map_word, ← map_pow, representation_tprod]

theorem representation_range (ι : Type*) (ρ : X →* (V ≃ₗ[ℂ] V)) :
    (representation ι ρ).range = ρ.range.map (tensorGL ι) := MonoidHom.range_comp _ _

theorem representation_range_fg (ι : Type*) (ρ : X →* (V ≃ₗ[ℂ] V)) (h : ρ.range.FG) :
    (representation ι ρ).range.FG := by
  obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff _).mp h
  rw [representation_range, ← hS, MonoidHom.map_closure]
  exact (Subgroup.fg_iff _).mpr ⟨_, rfl, hfin.image _⟩

theorem representation_range_fg_of_fg (ι : Type*) [Group.FG X] (ρ : X →* (V ≃ₗ[ℂ] V)) :
    (representation ι ρ).range.FG :=
  (Group.fg_iff_subgroup_fg _).mp inferInstance

theorem representation_ker_le (ι : Type*) (ρ : X →* (V ≃ₗ[ℂ] V)) :
    ρ.ker ≤ (representation ι ρ).ker := by
  intro g hg
  exact (congrArg (tensorGL ι) (MonoidHom.mem_ker.mp hg)).trans (map_one _)

open TensorGrading in
/-- If the original group preserves each grade, the tensor action maps every
total grade onto itself. The reverse inclusion uses the inverse group element. -/
theorem representation_grade (ι : Type*) [Fintype ι] (ρ : X →* (V ≃ₗ[ℂ] V))
    (F : ℤ → Submodule ℂ V) (h : ∀ g p, ∀ x ∈ F p, ρ g x ∈ F p) (g : X) (P : ℤ) :
    (grade ι F P).map (representation ι ρ g).toLinearMap = grade ι F P := by
  have incl (a : X) : (grade ι F P).map (representation ι ρ a).toLinearMap ≤ grade ι F P :=
    map_grade_le (V := F) (W := F) (fun _ : ι => (ρ a).toLinearMap) (fun _ => h a) P
  refine le_antisymm (incl g) ?_
  intro z hz
  refine ⟨representation ι ρ g⁻¹ z, incl g⁻¹ ⟨z, hz, rfl⟩, ?_⟩
  change representation ι ρ g (representation ι ρ g⁻¹ z) = z
  rw [map_inv]
  exact LinearEquiv.apply_symm_apply _ _

open TensorGrading in
/-- Intertwining the original contractions suffices for intertwining the
sum of the slot operators from `DengTensorLowering`. -/
theorem representation_tensorHiggs [Fintype ι] [DecidableEq ι] (ρ : X →* (V ≃ₗ[ℂ] V))
    (g : X) {θ ψ : Module.End ℂ V}
    (h : (ρ g).toLinearMap ∘ₗ θ = ψ ∘ₗ (ρ g).toLinearMap) (z : Power ι V) :
    representation ι ρ g (tensorHiggs ι θ z) = tensorHiggs ι ψ (representation ι ρ g z) :=
  LinearMap.congr_fun (tensorHiggs_natural (fun _ : ι => (ρ g).toLinearMap) (fun _ => h)) z

end Tensor

open PathGeneration PathGeneration.LocalSystem

section Reduction
variable {X V : Type} [Group X] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ι : Type) [Finite ι] (ρ : X →* (V ≃ₗ[ℂ] V))

/-- Apply the project's matrix reduction to the *image*, not the source of a
possibly nonfaithful tensor representation. -/
theorem reduce_representation (h : ρ.range.FG) {C : Type} [Finite C] {k : C → ℕ}
    (T : (c : C) → Fin (k c) → (representation ι ρ).range) (m : ℕ)
    (S : Set (representation ι ρ).range) (hS : S.Finite) :
    ∃ q : FiniteImage (representation ι ρ).range, BoundaryReduction T m S q := by
  let e := ((Matrix.GeneralLinearGroup.toLin' (Module.finBasis ℂ (Power ι V))).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Power ι V))).symm
  exact reduce_image _ (representation_range_fg ι ρ h) e.toMonoidHom e.injective T m S hS

/-- Residual finiteness of the tensor image, not of the source group. -/
theorem representation_residual (h : ρ.range.FG) :
    ResiduallyFiniteByMaps (representation ι ρ).range := by
  intro x hx
  obtain ⟨q, hq⟩ := reduce_representation ι ρ h (k := fun _ : Unit => 1)
    (fun _ _ => x) 2 ∅ Set.finite_empty
  have hw : boundaryWord (fun _ : Fin 1 => x) (fun _ => (1 : Fin 2)) = x := by
    simp [boundaryWord, List.ofFn_succ]
  have hs := hq.separates () (fun _ => 1) (hw ▸ hx) 1 1
  exact ⟨q, by simpa only [hw, one_mul, inv_one, mul_one] using hs⟩

end Reduction

section Complexification
variable (N : Type*) [AddCommGroup N] [Module ℝ N]

/-- Extend a real representation to the complexified fibre. -/
def complexGL : (N ≃ₗ[ℝ] N) →* ((ℂ ⊗[ℝ] N) ≃ₗ[ℂ] (ℂ ⊗[ℝ] N)) where
  toFun := LinearEquiv.baseChange ℝ ℂ N N
  map_one' := LinearEquiv.baseChange_one ℝ ℂ N
  map_mul' := LinearEquiv.baseChange_mul ℝ ℂ N

theorem complexGL_tmul (g : N ≃ₗ[ℝ] N) (c : ℂ) (v : N) :
    complexGL N g (c ⊗ₜ[ℝ] v) = c ⊗ₜ[ℝ] g v := rfl

end Complexification

section Detection
variable {X V : Type} [Group X] [AddCommGroup V] [Module ℂ V]
    (ι : Type) (ρ : X →* (V ≃ₗ[ℂ] V)) [FiniteDimensional ℂ V] [Finite ι]

/-- One finite quotient detects all powers `e ≤ m` in the exponent box.
The index set of tuples need not be finite: only the classes of their
bounded products must be finite. Restrict scalars injectively to use the
project's real-linear `reduce_classes`. -/
theorem short_quotient (fg : ρ.range.FG) {C : Type} {k : C → ℕ}
    (T : (c : C) → Fin (k c) → X) (m : ℕ) (hc : (classes T m).Finite) :
    ∃ q : FiniteImage X, (representation ι ρ).ker ≤ q.map.ker ∧
      ∀ c (a : Fin (k c) → ℕ), (∀ i, a i < m) → ∀ e ≤ m,
        q.map (word (T c) a ^ e) = 1 ↔ representation ι ρ (word (T c) a ^ e) = 1 := by
  let W := Power ι V
  let : FiniteDimensional ℝ W := Module.Finite.trans ℂ W
  let f : (W ≃ₗ[ℂ] W) →* (W ≃ₗ[ℝ] W) :=
    { toFun := LinearEquiv.restrictScalars ℝ, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hf : Function.Injective f := LinearEquiv.restrictScalars_injective ℝ
  let σ := f.comp (representation ι ρ)
  let χ := σ.rangeRestrict
  have hχ (g : X) : χ g = 1 ↔ representation ι ρ g = 1 := by
    rw [Subtype.ext_iff]
    change f (representation ι ρ g) = 1 ↔ _
    rw [← map_one f, hf.eq_iff]
  have hfg : σ.range.FG := by
    let : Group.FG (representation ι ρ).range := (Group.fg_iff_subgroup_fg _).mpr
      (representation_range_fg ι ρ fg)
    rw [show σ.range = (representation ι ρ).range.map f from MonoidHom.range_comp _ _]
    exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective (f.subgroupMap_surjective _))
  obtain ⟨b, hb⟩ := reduce_classes σ.range hfg _ m (classes_map χ hc) ∅ Set.finite_empty
  refine ⟨⟨b.carrier, b.map.comp χ, b.onto.comp σ.rangeRestrict_surjective⟩, ?_, ?_⟩
  · intro g hg
    exact (congrArg b.map ((hχ g).mpr hg)).trans (map_one _)
  · intro c a ha e he
    change b.map (χ (word (T c) a ^ e)) = 1 ↔ _
    rw [← hχ, map_pow, map_word]
    simpa only [one_mul, inv_one, mul_one] using (hb.inertia c a ha).fixed_iff (Or.inl he) 1 1

end Detection

open OAI.NumberTheory.Transcendence.Curves

section LocalSystem
variable {B : Type} [TopologicalSpace B] {x : B} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ι : Type) (ρ : FundamentalGroup B x →* (V ≃ₗ[ℂ] V))

/-- Path transport determined by the based tensor representation. -/
def tensorPaths : PathAction (fun _ : B => Power ι V) :=
  PathAction.ofLoops ((MulAction.toPermHom _ _).comp (representation ι ρ))

theorem tensorPaths_loop (γ : FundamentalGroup B x) (z : Power ι V) :
    (tensorPaths ι ρ).act γ.toPath z = representation ι ρ γ z := by
  unfold tensorPaths
  rw [PathAction.ofLoops_loop]
  rfl

theorem tensor_covering [StronglyLocallyContractibleSpace B] :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → B) (hp : IsCoveringMap p)
      (e : Power ι V ≃ (p ⁻¹' {x})), ∀ (γ : FundamentalGroup B x) (z : Power ι V),
        hp.monodromyPerm x γ (e z) = e (representation ι ρ γ z) := by
  obtain ⟨E, tE, p, hp, ⟨i⟩⟩ := (tensorPaths ι ρ).exists_covering
  refine ⟨E, tE, p, hp, i.e x, fun γ z => ?_⟩
  rw [← tensorPaths_loop]
  exact i.commutes γ.toPath z

end LocalSystem

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory

section Generation
/-- Right translations on the regular path action give the deck group. -/
private theorem regular_deck {B : Type} [TopologicalSpace B] [LocallyPathConnectedSpace B]
    {x : B} {E : Type} [TopologicalSpace E] {p : E → B} (hp : IsCoveringMap p)
    (i : (PathAction.ofLoops (x := x) (MulAction.toPermHom (FundamentalGroup B x)
      (FundamentalGroup B x))).Iso (Covering.action hp)) :
    ∃ a : FundamentalGroup B x → E → E, Deck p a ∧
      ∀ g y t, a g (i.e y t).val = (i.e y (t * g⁻¹)).val := by
  let G := FundamentalGroup B x
  let T := PathAction.ofLoops (x := x) (MulAction.toPermHom G G)
  let d (g : G) (y : B) (z : Pfiber p y) := i.e y ((i.e y).symm z * g⁻¹)
  have move (g : G) (y : B) (t : G) : d g y (i.e y t) = i.e y (t * g⁻¹) := by
    simp only [d, Equiv.symm_apply_apply]
  have act (g : G) : (Covering.action hp).Map (Covering.action hp) (d g) := by
    intro y z q u
    obtain ⟨t, rfl⟩ := (i.e y).surjective u
    rw [move, i.commutes, i.commutes, move]
    apply congrArg (i.e z)
    change T.act q (t * g⁻¹) = T.act q t * g⁻¹
    unfold T PathAction.ofLoops
    dsimp only
    split
    · exact (mul_assoc _ _ _).symm
    · rfl
  choose a ha hpa he using fun g => Covering.exists_continuous hp hp (d g) (act g)
  have eq (g : G) (y : B) (t : G) : a g (i.e y t).val = (i.e y (t * g⁻¹)).val := by
    rw [he, move]
  have repr (z : E) : ∃ t, (i.e (p z) t).val = z := by
    obtain ⟨t, ht⟩ := (i.e (p z)).surjective ⟨z, rfl⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  refine ⟨a, ⟨ha, hpa, ?_, ?_, ?_, ?_⟩, eq⟩
  · intro z g h heq
    obtain ⟨t, ht⟩ := repr z
    change a g z = a h z at heq
    have h' : a g (i.e (p z) t).val = a h (i.e (p z) t).val := by rw [ht, heq]
    rw [eq, eq] at h'
    exact inv_injective (mul_left_cancel ((i.e (p z)).injective (Subtype.ext h')))
  · intro z w hw
    obtain ⟨t, ht⟩ := repr z
    obtain ⟨s, hs⟩ := (i.e (p z)).surjective ⟨w, hw.symm⟩
    refine ⟨(t⁻¹ * s)⁻¹, ?_⟩
    exact (congrArg (a _) ht.symm).trans (by rw [eq, inv_inv, mul_inv_cancel_left, hs])
  · intro z
    obtain ⟨t, ht⟩ := repr z
    exact (congrArg (a 1) ht.symm).trans (by rw [eq, inv_one, mul_one, ht])
  · intro g h z
    obtain ⟨t, ht⟩ := repr z
    exact (congrArg (a (g * h)) ht.symm).trans (by
      rw [eq, mul_inv_rev, ← mul_assoc, ← eq, ← eq, ht])

/-- Apply the project's good-cover argument to the regular action, not the
claim (false in general) that subgroups of finitely generated groups are FG. -/
theorem smooth_pi1_fg {O : SchFT ℂ} [Smooth O.π] (o : O.ratPt) :
    Group.FG (FundamentalGroup O.ratPt o) := by
  have := ret_ratPt_locallyPathConnected O
  have := Analytic.CManifold.slc O.ratPt
  let G := FundamentalGroup O.ratPt o
  let ρ := MulAction.toPermHom G G
  obtain ⟨E, tE, p, hp, ⟨i⟩⟩ := (PathAction.ofLoops (x := o) ρ).exists_covering
  obtain ⟨a, D, act⟩ := regular_deck hp i
  have onto : Function.Surjective p := fun y => ⟨(i.e y 1).val, (i.e y 1).property⟩
  let b := i.e o 1
  have full : D.pathGroup b.val = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    intro g
    change Joined (i.e o 1).val (a g (i.e o 1).val)
    rw [act, one_mul]
    have h := i.commutes (g⁻¹).toPath 1
    rw [PathAction.ofLoops_loop] at h
    change hp.monodromy (g⁻¹).toPath b = i.e o (g⁻¹ * 1) at h
    rw [mul_one] at h
    rw [← h]
    obtain ⟨q⟩ := hp.liftPathQuotient (g⁻¹).toPath b
    exact ⟨q⟩
  rw [Group.fg_def, ← full]
  exact D.ret_pathGroup_fg hp onto b.val

end Generation

section Frame
open Bridge434.Cech OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Twelve.PeriodFrames
open Positive.TransportAdapter OrderComparison Resolved TransverseOrders BoundaryDetection
attribute [local instance] discreteGL discreteGL_spec FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6000
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H L f P} (ι : Type) (r : F.Restriction)

/-- The actual real commutant of the frame, extended to complex scalars. -/
abbrev FrameSpace (F : SelectedFrame G H L f P) :=
  ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀

/-- Complexified action of the full group of routes on the component. -/
def frameGL : F.C.loopGroup r.b →* (FrameSpace F ≃ₗ[ℂ] FrameSpace F) :=
  (complexGL _).comp (F.C.loopGroup r.b).subtype

theorem frameGL_fg : (frameGL r).range.FG := by
  have : Group.FG (F.C.loopGroup r.b) := (Group.fg_iff_subgroup_fg _).mpr r.fg
  exact (Group.fg_iff_subgroup_fg _).mp inferInstance

/-- Restrict the tensor representation to loops in the selected window. -/
def frameTensor : FundamentalGroup P.O.ratPt r.o →*
    (Power ι (FrameSpace F) ≃ₗ[ℂ] Power ι (FrameSpace F)) :=
  (representation ι (frameGL r)).comp r.monodromy

theorem frameTensor_fg : (frameTensor ι r).range.FG := by
  have := smooth_pi1_fg r.o
  exact (Group.fg_iff_subgroup_fg _).mp inferInstance

theorem frameTensor_residual [Finite ι] : ResiduallyFiniteByMaps (frameTensor ι r).range := by
  have := smooth_pi1_fg r.o
  exact representation_residual ι ((frameGL r).comp r.monodromy)
    ((Group.fg_iff_subgroup_fg _).mp inferInstance)

/-- Changing the atlas chains conjugates the actual window representation by
one tensor automorphism, independent of the loop. -/
theorem frameTensor_rechain (C : Chains F.C.Z.proj J.source F.C.act r.b)
    (γ : FundamentalGroup P.O.ratPt r.o) :
    let u := r.chains.change C F.C.deck F.C.equivariant (F.B.obj r.x.val)
    let A := representation ι (frameGL r) u
    frameTensor ι { r with chains := C } γ = A * frameTensor ι r γ * A⁻¹ := by
  have h := Window.Comparison.restriction_change F.C.deck F.C.equivariant F.C.covering
    F.C.laws r.hv r.comparison r.chains C r.x γ
  exact (congrArg (representation ι (frameGL r)) h).trans (representation_conj ι (frameGL r) _ _)

/-- Whether a loop acts trivially on tensors is independent of those chains. -/
theorem frameTensor_rechain_eq_one (C : Chains F.C.Z.proj J.source F.C.act r.b)
    (γ : FundamentalGroup P.O.ratPt r.o) :
    frameTensor ι { r with chains := C } γ = 1 ↔ frameTensor ι r γ = 1 := by
  rw [frameTensor_rechain ι r C γ, mul_inv_eq_one, mul_eq_left]

/-- Realize the complex tensor fibre as the fibre of a topological covering
of the selected window, with the specified action of each loop. -/
theorem frameTensor_covering :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → P.O.ratPt) (hp : IsCoveringMap p)
      (e : Power ι (FrameSpace F) ≃ (p ⁻¹' {r.o})),
      ∀ (γ : FundamentalGroup P.O.ratPt r.o) (z : Power ι (FrameSpace F)),
        hp.monodromyPerm r.o γ (e z) = e (frameTensor ι r γ z) := by
  have := Analytic.CManifold.slc P.O.ratPt
  exact tensor_covering ι ((frameGL r).comp r.monodromy)

theorem frameTensor_tprod (γ : FundamentalGroup P.O.ratPt r.o) (c : ι → ℂ)
    (v : ι → Commutant (J := J) G H F.A F.q F.i₀) :
    frameTensor ι r γ (tprod ℂ (fun i => c i ⊗ₜ[ℝ] v i)) =
      tprod ℂ (fun i => c i ⊗ₜ[ℝ] (r.monodromy γ).val (v i)) :=
  representation_tprod (frameGL r) (r.monodromy γ) (fun i => c i ⊗ₜ[ℝ] v i)

theorem frameTensor_boundaryWord {n m : ℕ} (T : Fin n → FundamentalGroup P.O.ratPt r.o)
    (a : Fin n → Fin m) (c : ι → ℂ) (v : ι → Commutant (J := J) G H F.A F.q F.i₀) :
    boundaryWord (fun j => frameTensor ι r (T j)) a (tprod ℂ (fun i => c i ⊗ₜ[ℝ] v i)) =
      tprod ℂ (fun i => c i ⊗ₜ[ℝ] (boundaryWord (fun j => (r.monodromy (T j)).val) a) (v i)) := by
  simp only [← word_fin, ← map_word, frameTensor_tprod]
  rw [map_word]
  exact congrArg (fun u : Commutant (J := J) G H F.A F.q F.i₀ ≃ₗ[ℝ]
      Commutant (J := J) G H F.A F.q F.i₀ =>
    tprod ℂ (fun i => c i ⊗ₜ[ℝ] u (v i)))
    (map_word (F.C.loopGroup r.b).subtype (fun j => r.monodromy (T j)) (fun j => (a j).val))

variable [Finite ι] {Y : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {D : Type} {I : D → Y.X.IdealSheafData} (hs : Y.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)

/-- For one finite étale realization, on every sheet, bounded powers of
all normal-slice products lift closed exactly when they act trivially on
the tensor fibre. No faithfulness of the tensor action is needed. -/
theorem frame_quotient (m : ℕ) :
    ∃ (q : FiniteImage (F.C.loopGroup r.b)) (A : SchFT ℂ) (π : A ⟶ P.O),
      (representation ι (frameGL r)).ker ≤ q.map.ker ∧ Realizes r.monodromy q π ∧
      ∃ hp : IsCoveringMap (π.pt : A.ratPt → P.O.ratPt),
        ∀ d : SliceTuples j I r.o (normalSlice hs he),
          ∀ a : Fin d.val.1 → ℕ, (∀ i, a i < m) → ∀ e ≤ m, ∀ z,
            ClosedLift hp (word d.val.2 a ^ e) z ↔ frameTensor ι r (word d.val.2 a ^ e) = 1 := by
  obtain ⟨q, hker, hq⟩ := short_quotient ι (frameGL r) (frameGL_fg r)
    (matrices hs he r.monodromy) m (matrices_finite hs he r.monodromy m)
  obtain ⟨A, π, real⟩ := realization r.monodromy q
  obtain ⟨hp, ⟨B⟩⟩ := real.2.2.2
  refine ⟨q, A, π, hker, real, hp, ?_⟩
  intro d a ha e hpow z
  obtain ⟨w, rfl⟩ := B.coord.surjective z
  rw [closedLift_iff, B.follow, B.coord.injective.eq_iff, mul_eq_right, frameTensor,
    MonoidHom.comp_apply, map_pow r.monodromy, map_word]
  exact hq d a ha e hpow

/-- A deep regular refinement also separates the prescribed tensor words.
The refinement can distinguish more elements, so closed lifting implies
tensor triviality, not conversely. -/
theorem frame_deep {C : Type} [Finite C] {k : C → ℕ}
    (T : (c : C) → Fin (k c) → FundamentalGroup P.O.ratPt r.o) (b m : ℕ) :
    ∃ (q : FiniteImage (F.C.loopGroup r.b)) (A : SchFT ℂ) (π : A ⟶ P.O),
      PreservesInertia (matrices hs he r.monodromy) m q ∧ TorsionFreeKernel q ∧
      Realizes r.monodromy q π ∧ TorsionFreeOn r.monodromy π ∧
      ∃ hp : IsCoveringMap (π.pt : A.ratPt → P.O.ratPt),
        ∀ c (a : Fin (k c) → Fin b) (e : ℕ), e ≤ b → ∀ z,
          ClosedLift hp (boundaryWord (T c) a ^ e) z →
            frameTensor ι r (boundaryWord (T c) a ^ e) = 1 := by
  let U := fun c i => r.monodromy (T c i)
  obtain ⟨start, _, test⟩ := short_quotient ι (frameGL r) (frameGL_fg r) U b (classes_finite U b)
  obtain ⟨q, A, π, le, inertia, free, real, onA⟩ := r.deep hs he m start
  obtain ⟨hp, ⟨B⟩⟩ := real.2.2.2
  refine ⟨q, A, π, inertia, free, real, onA, hp, ?_⟩
  intro c a e hpow z h
  obtain ⟨w, rfl⟩ := B.coord.surjective z
  rw [closedLift_iff, B.follow, B.coord.injective.eq_iff, mul_eq_right] at h
  rw [frameTensor, MonoidHom.comp_apply, ← word_fin, map_pow r.monodromy, map_word]
  apply (test c (fun i => (a i).val) (fun i => (a i).isLt) e hpow).mp
  rw [← map_word r.monodromy, ← map_pow]
  exact le (show _ ∈ q.map.ker from h)

end Frame

end Positive.Active.Deng.TensorMonodromy
end
