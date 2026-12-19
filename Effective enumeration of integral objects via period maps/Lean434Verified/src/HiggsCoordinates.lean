import HiggsWeak

/-! # Extracting coordinates for the contraction kernel in §4

A separating collection of global maps may be infinite. Greedy restriction to
successive kernels extracts a family indexed by the generic rank. We only use
finite dimensionality at the generic point, allowing singular sheaf kernels.
The other constructions use exterior functionals with cofinal twists, or a
single full-rank augmented map at one stalk of the ambient bundle.
-/

open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume

namespace Positive.Active.Higgs
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

/-- Cut a subspace down to zero with at most its dimension many tests.
If the bound is loose, repeated tests are allowed. -/
private theorem select_tests {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {I : Type*} [Nonempty I] {W : I → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] (f : ∀ i, V →ₗ[k] W i)
    (sep : ∀ x : V, x ≠ 0 → ∃ i, f i x ≠ 0) (r : ℕ) (S : Submodule k V)
    (hr : finrank k S ≤ r) :
    ∃ a : Fin r → I, ∀ x ∈ S, (∀ j, f (a j) x = 0) → x = 0 := by
  classical
  induction r generalizing S with
  | zero =>
    have hS : S = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
    exact ⟨Fin.elim0, fun x hx _ => by simpa only [hS, Submodule.mem_bot] using hx⟩
  | succ r ih =>
    by_cases hS : S = ⊥
    · exact ⟨fun _ => Classical.arbitrary I, fun x hx _ => by simpa only [hS, Submodule.mem_bot] using hx⟩
    obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    obtain ⟨i, hi⟩ := sep x hne
    have hlt : S ⊓ LinearMap.ker (f i) < S := by
      refine lt_of_le_not_ge inf_le_left (fun e => hi ?_)
      exact (e hx).2
    have hd := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨a, ha⟩ := ih _ (Nat.le_of_lt_succ (lt_of_lt_of_le hd hr))
    refine ⟨Fin.cons i a, fun y hy h => ha y ⟨hy, ?_⟩ ?_⟩
    · exact h 0
    · exact fun j => h j.succ

variable {X : Scheme.{0}} [IsIntegral X] {K E M : ModSh.{0,0,0} X.𝒪} {r p n : ℕ}
local notation "η" => genericPoint X

private theorem approx_inverse_product (L : Fin r → X.Line)
    (h : ∀ i, Approximable (L i)⁻¹) (s : Finset (Fin r)) :
    Approximable (∏ i ∈ s, L i)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simpa using (approximable_of_qEff (X := X) qEff_one)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_inv_rev]
    exact approx_mul ih (h i)

/-- Each nonzero generic vector can be detected by some global map into a
line with approximable inverse. Neither a uniform line nor a list is needed. -/
def LineSeparated (K : ModSh.{0,0,0} X.𝒪) : Prop :=
  ∀ x : K η, x ≠ 0 → ∃ L : X.Line, Approximable L⁻¹ ∧ ∃ f : K.Hom L.toMod, f η x ≠ 0

/-- Generic generation of the dual by global functionals. This is a span over
    the function field, so the linear combinations need not be global. -/
def DualGenerated (K : ModSh.{0,0,0} X.𝒪) : Prop :=
  Submodule.span (X.𝒪 η) (Set.range fun f : K.Hom X.𝒪.self =>
    (f η : Dual (X.𝒪 η) (K η))) = ⊤

/-- Annihilation by all global sections extends to their entire generic span. -/
theorem DualGenerated.lineSeparated (h : DualGenerated K) : LineSeparated K := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  intro x hx
  refine ⟨1, by simpa using (approximable_of_qEff (X := X) qEff_one), ?_⟩
  change ∃ f : K.Hom X.𝒪.self, f η x ≠ 0
  by_contra! hz
  let ev := Dual.eval (X.𝒪 η) (K η) x
  have he : (⊤ : Submodule (X.𝒪 η) (Dual (X.𝒪 η) (K η))) ≤ LinearMap.ker ev := by
    rw [← show Submodule.span (X.𝒪 η) _ = ⊤ from h]
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    exact hz f
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero (X.𝒪 η) hx
  exact hg (he (Submodule.mem_top (x := g)))

/-- Extract finite line coordinates using only an upper bound on generic rank. -/
theorem CoordinateWeak.of_lineSeparated [Module.Finite (X.𝒪 η) (K η)]
    (hr : finrank (X.𝒪 η) (K η) ≤ r) (hs : LineSeparated K) : CoordinateWeak K r := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let I := Σ L : {L : X.Line // Approximable L⁻¹}, K.Hom L.val.toMod
  let : Nonempty I := ⟨⟨⟨1, by simpa using (approximable_of_qEff (X := X) qEff_one)⟩, 0⟩⟩
  let W : I → Type := fun i => i.1.val.toMod η
  let f : ∀ i, K η →ₗ[X.𝒪 η] W i := fun i => i.2 η
  have sep : ∀ x : K η, x ≠ 0 → ∃ i, f i x ≠ 0 := by
    intro x hx
    obtain ⟨L, hL, g, hg⟩ := hs x hx
    exact ⟨⟨⟨L, hL⟩, g⟩, hg⟩
  obtain ⟨a, ha⟩ := select_tests f sep r ⊤ (by rwa [finrank_top])
  refine ⟨fun j => (a j).1.val, fun j => (a j).2, ?_,
    approx_inverse_product _ (fun j => (a j).1.property) Finset.univ⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  exact ha x Submodule.mem_top (fun j => congrFun hx j)

/-- Rank-nullity supplies the coordinate count even when the kernel and image
are not bundles. -/
theorem CoordinateWeak.of_surjection (u : E.Hom M) (hE : E.VBOfRank p)
    (hM : M.VBOfRank n) (hu : Function.Surjective (u η))
    (hs : LineSeparated u.ker.mod) : CoordinateWeak u.ker.mod (p - n) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (hE.vb η).finite
  let : Module.Finite (X.𝒪 η) (u.ker.mod η) :=
    inferInstanceAs (Module.Finite (X.𝒪 η) (LinearMap.ker (u η)))
  apply CoordinateWeak.of_lineSeparated _ hs
  change finrank (X.𝒪 η) (LinearMap.ker (u η)) ≤ p - n
  have he := (u η).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hu, finrank_top, hM.finrank η, hE.finrank η] at he
  omega

/-- The usual generic generation test gives the kernel bound for arbitrary
surjective generic bundle maps, including a singular sheaf kernel. -/
theorem KernelBound.of_dualGenerated (u : E.Hom M) (hE : E.VBOfRank p)
    (hM : M.VBOfRank n) (hu : Function.Surjective (u η))
    (hg : DualGenerated u.ker.mod) : KernelBound u.ker.mod (p - n) :=
  .of_coordinateWeak (.of_surjection u hE hM hu hg.lineSeparated)

/-- When the source rank is at most the target rank, generic surjectivity
alone supplies the coordinates. The kernel has zero generic stalk. -/
theorem CoordinateWeak.of_rank_le (u : E.Hom M) (hE : E.VBOfRank p)
    (hM : M.VBOfRank n) (hu : Function.Surjective (u η)) (hr : p ≤ n) :
    CoordinateWeak u.ker.mod (p - n) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (hE.vb η).finite
  let := (hM.vb η).finite
  have hd := rank_eq_of_surjective u hE hM hu hr
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := u η) (by rw [hE.finrank η, hM.finrank η, hd])).mpr hu
  apply CoordinateWeak.of_surjection u hE hM hu
  intro x hx
  exact (hx (Subtype.ext (hinj (x.property.trans (map_zero (u η)).symm)))).elim

/-! ## Constructing weak positivity forms from a single exterior functional -/

variable {L T : X.Line} {d : ℕ}

/-- Multiply the images of the exterior vectors and clear the line twist
with a section of `T / L ^ d`. -/
private def scaledProduct (f : (K.exterior r).Hom L.toMod) (a : X.Raw)
    (ha : (T / L ^ d).Reg a) : KernelForm K r d T where
  stalk x := (MultilinearMap.mkPiRing (X.𝒪 x) (Fin d) (show X.𝒪 x from a x)).compLinearMap
    (fun _ => f x)
  good := by
    refine Sheets.map_of_regAt fun x v hv => ?_
    have hp := LineBundle.regAt_prod (I := Finset.univ) (N := fun _ : Fin d => L)
      (f := fun i => (show X.Raw from fun y => f y (v y i))) (fun i _ =>
        LineBundle.toMod_regAt.mp (f.regAt (ModSh.regAt_pi_iff.mp hv i)))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
    have h := hp.mul (ha x)
    rw [mul_comm (L ^ d), div_mul_cancel] at h
    apply LineBundle.toMod_regAt.mpr
    convert h using 1
    funext y
    change (∏ i, (show X.Os y from f y (v y i))) * a y = _
    rw [Pi.mul_apply, Finset.prod_apply]

/-- Testing nonvanishing at any stalk suffices even for a singular domain. -/
private theorem hom_generic_ne_zero (f : K.Hom L.toMod) (hf : f ≠ 0) : f η ≠ 0 := by
  intro h
  apply hf
  apply ModSh.Hom.ext
  funext x
  apply LinearMap.ext
  intro v
  obtain ⟨s, hs, he⟩ := K.exists_regAt v
  have hr := LineBundle.toMod_regAt.mp (f.regAt hs)
  rw [← he]
  exact hr.eq_apply (L.reg_zero x) (DFunLike.congr_fun h (s η))

/-- A single nonzero exterior functional and an effective twist produce a
nonzero global multilinear form in the prescribed degree. -/
theorem KernelForm.of_effective_twist (f : (K.exterior r).Hom L.toMod) (hf : f ≠ 0)
    (h : Eff (T / L ^ d)) : ∃ φ : KernelForm K r d T, φ η ≠ 0 := by
  obtain ⟨a, ha, hne⟩ := eff_iff_atGen.mp h
  obtain ⟨v, hv⟩ : ∃ v, f η v ≠ 0 := by
    by_contra! hz
    exact hom_generic_ne_zero f hf (LinearMap.ext hz)
  refine ⟨scaledProduct f a ha, fun e => ?_⟩
  have hz := DFunLike.congr_fun e (fun _ => v)
  change (∏ _i : Fin d, (show X.Os η from f η v)) * a η = 0 at hz
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => hv) hne hz

/-- The line and exterior functional can depend on both the big test bundle
and the requested slope. Only rational effectivity is used at each test. -/
theorem KernelBound.of_exterior_tests
    (h : ∀ A : X.Line, Big A → ∀ s : ℕ, 0 < s →
      ∃ L : X.Line, QEff (A / L ^ s) ∧ ∃ f : (K.exterior r).Hom L.toMod, f ≠ 0) :
    KernelBound K r := by
  apply KernelBound.forms
  intro A hA s hs
  obtain ⟨L, ⟨b, hb, he⟩, f, hf⟩ := h A hA s hs
  rw [div_pow, ← pow_mul] at he
  exact ⟨b, hb, KernelForm.of_effective_twist f hf he⟩

/-- In particular, a fixed exterior functional with approximable inverse
target suffices. This does not require the functional to factor as a wedge
of ordinary line coordinates, or the kernel to be locally free. -/
theorem KernelBound.of_exterior_map (f : (K.exterior r).Hom L.toMod)
    (hf : f ≠ 0) (hL : Approximable L⁻¹) : KernelBound K r := by
  apply KernelBound.of_exterior_tests
  intro A hA s _
  refine ⟨L, ?_, f, hf⟩
  rw [div_eq_mul_inv, ← inv_pow]
  exact (hL.big_mul_pow hA s).qEff

/-- Cofinal slopes are enough. Interpolate a larger slope `t` down to `s`
by multiplying `s` copies of the test with `t-s` copies of the big line. -/
theorem KernelBound.of_cofinal_exterior_tests
    (h : ∀ A : X.Line, Big A → ∀ s : ℕ, 0 < s → ∃ t : ℕ, s ≤ t ∧
      ∃ L : X.Line, QEff (A / L ^ t) ∧ ∃ f : (K.exterior r).Hom L.toMod, f ≠ 0) :
    KernelBound K r := by
  apply KernelBound.of_exterior_tests
  intro A hA s hs
  obtain ⟨t, ht, L, he, hf⟩ := h A hA s hs
  refine ⟨L, ?_, hf⟩
  apply QEff.of_pow _ (lt_of_lt_of_le hs ht)
  have hq := (hA.qEff.pow (t - s)).mul (he.pow s)
  rw [div_pow, ← mul_div_assoc, ← pow_add, Nat.sub_add_cancel ht, pow_right_comm L t s] at hq
  rwa [div_pow]

/-- In generic corank one, any nonzero global functional into an inverse
approximable line works, regardless of its zero set. -/
theorem KernelBound.of_rank_one (f : K.Hom L.toMod) (hf : f ≠ 0)
    (hL : Approximable L⁻¹) : KernelBound K 1 := by
  apply KernelBound.of_exterior_map (f.comp K.exteriorOne.toHom) _ hL
  intro hz
  apply hf
  apply ModSh.Hom.ext
  funext x
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := (K.exteriorOne x).surjective v
  exact DFunLike.congr_fun (congrArg (fun g => ModSh.Hom.stalk g x) hz) w

variable {π : X ⟶ Sp ℂ} {D : Set X} {H : X.Line} {l : ℕ}

/-- A single immersive point and a generically generated kernel dual suffice
for the coordinate criterion, keeping the graded weight test explicit. -/
theorem CoordinateGradedCriterion.of_dualGenerated (C : Grading (logCotangent π D) E)
    (h : SNCN π D n) (x : X.pt ℂ) (hi : C.DetectsAt x)
    (hg : DualGenerated C.contraction.ker.mod) (hw : Approximable (C.weight ^ l / H)) :
    CoordinateGradedCriterion π D H l n := by
  have hs := C.separates_of_point h.logCot x hi
  exact ⟨E, C, hs, .of_surjection _ C.vb h.logCot (C.surjective hs) hg.lineSeparated, hw⟩

/-- In the full-dimensional case no kernel positivity hypothesis remains. -/
theorem Grading.determinant_of_rank_le (C : Grading (logCotangent π D) E)
    (h : SNCN π D n) (x : X.pt ℂ) (hi : C.DetectsAt x) (hr : C.rank ≤ n)
    (hw : Approximable (C.weight ^ l / H)) : Approximable (logCanonical π D ^ l / H) := by
  have hs := C.separates_of_point h.logCot x hi
  exact C.determinant h hs (.of_coordinateWeak
    (.of_rank_le _ C.vb h.logCot (C.surjective hs) hr)) hw

/-- For the actual contraction kernel one alternating test at one stalk
can replace all coordinate tests. The point need not be the point witnessing
immersion and the value need not be a unit. -/
theorem Grading.determinant_of_alternating (C : Grading (logCotangent π D) E)
    (h : SNCN π D n) (x : X.pt ℂ) (hi : C.DetectsAt x)
    (a : C.contraction.ker.mod.Alt L.toMod (Fin (C.rank - n)))
    {y : X} (v : Fin (C.rank - n) → C.contraction.ker.mod y) (hv : a y v ≠ 0)
    (hL : Approximable L⁻¹) (hw : Approximable (C.weight ^ l / H)) :
    Approximable (logCanonical π D ^ l / H) := by
  apply C.determinant h (C.separates_of_point h.logCot x hi) _ hw
  apply KernelBound.of_exterior_map a.lift _ hL
  intro hz
  apply hv
  rw [← a.lift_wedge y v, hz]
  rfl

/-- Corank one on a model needs just a nonzero global functional on the
kernel, with no condition on any other stalk. -/
theorem Grading.determinant_of_corank_one (C : Grading (logCotangent π D) E)
    (h : SNCN π D n) (x : X.pt ℂ) (hi : C.DetectsAt x) (hr : C.rank = n + 1)
    (f : C.contraction.ker.mod.Hom X.𝒪.self) (hf : f ≠ 0)
    (hw : Approximable (C.weight ^ l / H)) : Approximable (logCanonical π D ^ l / H) := by
  apply C.determinant h (C.separates_of_point h.logCot x hi) _ hw
  rw [hr, Nat.add_sub_cancel_left]
  exact KernelBound.of_rank_one (L := 1) f hf
    (by simpa using (approximable_of_qEff (X := X) qEff_one))

/-- A maximal minor of the augmented map at any single stalk supplies both
generic surjectivity and the required kernel embedding. The minor is allowed
to be a nonunit. No trivialization of the kernel is involved. -/
theorem KernelBound.of_augmented_minor {B : ModSh.{0,0,0} X.𝒪}
    (u : E.Hom M) (g : E.Hom B) (hE : E.VBOfRank p) (hM : M.VBOfRank n)
    (hB : B.VBOfRank r) (hr : p = n + r) (hb : Approximable B.detLine⁻¹)
    {x : X} (v : Fin (n+r) → E x)
    (hi : LinearIndependent (X.Os x) (u.prod g x ∘ v)) :
    Function.Surjective (u η) ∧ KernelBound u.ker.mod (p - n) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let : Field (X.Os η) := X.fieldGeneric
  let w := u.prod g
  have hT := hM.prod hB
  choose z hz ez using fun i => E.exists_regAt (v i)
  have hreg := hT.regAt_volume (fun i => w.regAt (hz i))
  have hn : hT.volume η (fun i => w η (z i η)) ≠ 0 := by
    intro he
    apply LogDifferential.volume_ne_zero hT (x := x) hi
    have hx := hreg.eq_apply ((M.prod B).detLine.reg_zero x) he
    rw [← funext ez]
    exact hx
  obtain ⟨b, hbasis⟩ := (hT.isUnit_volume_iff _).mp (isUnit_iff_ne_zero.mpr hn)
  have hs : Function.Surjective (w η) := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← b.span_eq, hbasis]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨z i η, rfl⟩
  let := (hE.vb η).finite
  let := (hT.vb η).finite
  have hiw := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := w η) (by rw [hE.finrank η, hT.finrank η, hr])).mpr hs
  constructor
  · intro y
    obtain ⟨a, ha⟩ := hs (y, 0)
    exact ⟨a, congrArg Prod.fst ha⟩
  · rw [hr, Nat.add_sub_cancel_left]
    refine .into hB (g.comp u.ker.subtype) ?_ hb
    intro a b hab
    apply Subtype.ext
    apply hiw
    exact Prod.ext (a.property.trans b.property.symm) hab

/-- A single augmented minor replaces the separate immersion and kernel
tests in the graded determinant comparison. -/
theorem Grading.determinant_of_augmented_minor (C : Grading (logCotangent π D) E)
    (h : SNCN π D n) {B : ModSh.{0,0,0} X.𝒪} (g : C.source.Hom B)
    (hB : B.VBOfRank r) (hr : C.rank = n + r) (hb : Approximable B.detLine⁻¹)
    {x : X} (v : Fin (n+r) → C.source x)
    (hi : LinearIndependent (X.Os x) (C.contraction.prod g x ∘ v))
    (hw : Approximable (C.weight ^ l / H)) : Approximable (logCanonical π D ^ l / H) := by
  obtain ⟨hs, hk⟩ := KernelBound.of_augmented_minor C.contraction g C.vb h.logCot hB hr hb v hi
  exact log_det_of_kernel h C.contraction C.vb hs hk C.detLine hw

end
end Positive.Active.Higgs

#print axioms Positive.Active.Higgs.CoordinateWeak.of_lineSeparated
#print axioms Positive.Active.Higgs.CoordinateWeak.of_surjection
#print axioms Positive.Active.Higgs.KernelBound.of_dualGenerated
#print axioms Positive.Active.Higgs.CoordinateGradedCriterion.of_dualGenerated
#print axioms Positive.Active.Higgs.Grading.determinant_of_rank_le
#print axioms Positive.Active.Higgs.KernelForm.of_effective_twist
#print axioms Positive.Active.Higgs.KernelBound.of_exterior_tests
#print axioms Positive.Active.Higgs.KernelBound.of_exterior_map
#print axioms Positive.Active.Higgs.KernelBound.of_cofinal_exterior_tests
#print axioms Positive.Active.Higgs.KernelBound.of_rank_one
#print axioms Positive.Active.Higgs.Grading.determinant_of_alternating
#print axioms Positive.Active.Higgs.Grading.determinant_of_corank_one
#print axioms Positive.Active.Higgs.KernelBound.of_augmented_minor
#print axioms Positive.Active.Higgs.Grading.determinant_of_augmented_minor
