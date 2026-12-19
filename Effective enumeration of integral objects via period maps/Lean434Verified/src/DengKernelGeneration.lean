import DengKernelComparison
import DengHiggsIntegrable
import OAI.NumberTheory.Transcendence.Geo.ModSh.IHom

/-! # Deng, Step 3: from generic generation to diagonal tests

The symmetric power is the permutation quotient at every stalk. Its coaction
is descended from the tensor-product generators. In particular, regularity
of evaluation is not a hypothesis on diagonal polynomials. We distinguish
the dual of a symmetric power from the symmetric power of a dual.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace KernelSym
open Site (G)

section Sheaf
variable {S : Site.{0}} {R : RingSh.{0,0} S} (M : ModSh.{0,0,0} R) (d : ℕ)

/-- Multiplying the germs of the factors respects permutation of the factors. -/
private theorem germs_perm (p : S.pt) (σ : Equiv.Perm (Fin d)) (v : Fin d → G M.stalk p) :
    G.mapMulti (A := fun _ : Fin d => M.stalk) (fun q => SymmetricPower.tprod (R q)) (v ∘ σ) =
    G.mapMulti (A := fun _ : Fin d => M.stalk) (fun q => SymmetricPower.tprod (R q)) v := by
  let reindex (q : S.pt) (w : Fin d → M q) := w ∘ σ
  have he : G.bundle (B := fun _ : Fin d => M.stalk) (v ∘ σ) =
      G.map reindex (G.bundle (B := fun _ : Fin d => M.stalk) v) := by
    apply (G.splitEquiv (B := fun _ : Fin d => M.stalk)).injective
    change G.split _ = G.split _
    rw [G.split_bundle]
    funext i
    change v (σ i) = G.map (fun _ w => w i) (G.map reindex _)
    rw [G.map_map]
    exact (congrFun (G.split_bundle (B := fun _ : Fin d => M.stalk) v) (σ i)).symm
  rw [G.mapMulti_apply, G.mapMulti_apply, he, G.map_map]
  congr 1
  funext q w
  exact SymmetricPower.tprod_equiv σ w

private theorem exists_delta (p : S.pt) :
    ∃ l : Sym[R p]^d (M p) →ₛₗ[R.coact p] G (fun q => Sym[R q]^d (M q)) p,
    ∀ v : Fin d → M p, l (SymmetricPower.tprod (R p) v) =
      G.map (fun q => SymmetricPower.tprod (R q)) ((ModSh.pi (fun _ : Fin d => M)).coact p v) := by
  let := Module.compHom (G (fun q => Sym[R q]^d (M q)) p) (R.coact p)
  let g := G.mapMulti (p := p) (A := fun _ : Fin d => M.stalk)
    (fun q => SymmetricPower.tprod (R q))
  let h : MultilinearMap (R p) (fun _ : Fin d => M p) (G (fun q => Sym[R q]^d (M q)) p) := {
    toFun v := g (M.coact p ∘ v)
    map_update_add' _ _ _ _ := by
      rw [Function.comp_update, Function.comp_update, Function.comp_update, map_add,
        MultilinearMap.map_update_add]
    map_update_smul' _ _ _ _ := by
      rw [Function.comp_update, Function.comp_update, LinearMap.map_smulₛₗ,
        MultilinearMap.map_update_smul]; rfl }
  let l := Integrable.symmetricLift h (fun σ v => germs_perm M d p σ (M.coact p ∘ v))
  refine ⟨{ toFun := l, map_add' := map_add l, map_smul' := l.map_smul }, fun v => ?_⟩
  rw [ModSh.coact_pi]
  exact Integrable.symmetricLift_tprod h (fun σ w => germs_perm M d p σ (M.coact p ∘ w)) v

private def delta (p : S.pt) := (exists_delta M d p).choose

private theorem delta_tprod (p : S.pt) (v : Fin d → M p) :
    delta M d p (SymmetricPower.tprod (R p) v) =
    G.map (fun q => SymmetricPower.tprod (R q)) ((ModSh.pi (fun _ : Fin d => M)).coact p v) :=
  (exists_delta M d p).choose_spec v

private theorem coaction : G.IsCoaction (fun p => delta M d p) :=
  ModSh.isCoaction_of_map_span (delta M d) (ModSh.pi (fun _ : Fin d => M)).sheets
    (fun p => SymmetricPower.tprod (R p)) (delta_tprod M d)
    (fun _ => SymmetricPower.span_tprod_eq_top ..)

/-- Symmetric power sheaf, without flatness or local freeness. -/
abbrev symSheaf : ModSh R := ModSh.ofCoact _ (coaction M d)

/-- The quotient map on local tuples is a sheaf multilinear map. -/
def quotient : ModSh.Multi (fun _ : Fin d => M) (symSheaf M d) where
  stalk p := SymmetricPower.tprod (R p)
  good := (Sheets.map_iff_coact ..).mpr fun p v => by
    change (symSheaf M d).coact p _ = _
    unfold symSheaf
    rw [ModSh.coact_ofCoact]
    exact delta_tprod M d p v

theorem generates : ModSh.Generates (symSheaf M d) (ModSh.pi (fun _ : Fin d => M)).sheets
    (fun p => SymmetricPower.tprod (R p)) :=
  ⟨(quotient M d).good, fun _ => SymmetricPower.span_tprod_eq_top ..⟩

/-- Universal property in sheaves, not just at the generic stalk. -/
theorem existsUnique_lift {N : ModSh.{0,0,0} R}
    (f : ModSh.Multi (fun _ : Fin d => M) N)
    (hf : ∀ p (σ : Equiv.Perm (Fin d)) v, f p (v ∘ σ) = f p v) :
    ∃! g : (symSheaf M d).Hom N, (quotient M d).postcomp g = f := by
  let g : (symSheaf M d).Hom N := {
    stalk p := Integrable.symmetricLift (f p) (hf p)
    good := ((generates M d).map_iff N _).mpr (by
      simp only [Integrable.symmetricLift_tprod]
      exact f.good) }
  refine ⟨g, ?_, fun u hu => ?_⟩
  · ext p v
    exact Integrable.symmetricLift_tprod (f p) (hf p) v
  · apply ModSh.Hom.ext
    funext p
    apply LinearMap.ext_on (SymmetricPower.span_tprod_eq_top (R p) (Fin d) (M p))
    rintro _ ⟨v,rfl⟩
    exact (congrArg (fun F : ModSh.Multi (fun _ : Fin d => M) N => F p v) hu).trans
      (Integrable.symmetricLift_tprod (f p) (hf p) v).symm

end Sheaf

section Linear
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (d : ℕ)

/-- The ordinary product of copies of a linear form descends to the quotient. -/
def pureDual (f : Dual R V) : Dual R (Sym[R]^d V) :=
  Integrable.symmetricLift
    ((MultilinearMap.mkPiRing R (Fin d) (1 : R)).compLinearMap fun _ => f) (by
      intro σ v
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply,
        smul_eq_mul, mul_one]
      exact Equiv.prod_comp σ (fun i => f (v i)))

@[simp] theorem pureDual_diag (f : Dual R V) (v : V) :
    pureDual d f (SymmetricPower.tprod R (fun _ => v)) = (f v)^d := by
  simp [pureDual, MultilinearMap.compLinearMap_apply]

/-- Restriction of a functional on the quotient to diagonal tensors. -/
def diagonal : Dual R (Sym[R]^d V) →ₗ[R] (V → R) where
  toFun q v := q (SymmetricPower.tprod R (fun _ => v))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- The unnormalised symmetrisation is defined over every base ring.
Only the later *generic* span argument cancels the factorial. -/
variable {d} {W : Type} [AddCommGroup W] [Module R W]

private def orbit (f : Fin d → Dual R V) : MultilinearMap R (fun _ : Fin d => V) R :=
  ∑ σ : Equiv.Perm (Fin d),
    (MultilinearMap.mkPiRing R (Fin d) (1 : R)).compLinearMap fun i => f (σ i)

private theorem orbit_apply (f : Fin d → Dual R V) (v : Fin d → V) :
    orbit f v = ∑ σ : Equiv.Perm (Fin d), ∏ i, f (σ i) (v i) := by
  simp only [orbit, sum_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]

private theorem orbit_perm (f : Fin d → Dual R V) (σ : Equiv.Perm (Fin d)) (v : Fin d → V) :
    orbit (f ∘ σ) v = orbit f v := by
  rw [orbit_apply, orbit_apply]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => ∏ i, f (τ i) (v i))

/-- Exchange the two sets of slots by inverting the matching permutation. -/
private theorem orbit_swap (f : Fin d → Dual R V) (v : Fin d → V) :
    orbit f v = orbit (Dual.eval R V ∘ v) f := by
  rw [orbit_apply, orbit_apply]
  simp only [Function.comp_apply, Dual.eval_apply]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin d)))
    (fun σ => ∏ i, f i (v (σ i))))
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (∏ i, f (σ i) (v i)) = ∏ i, f i (v (σ⁻¹ i))
  rw [← Equiv.prod_comp σ (fun i => f i (v (σ⁻¹ i)))]
  simp

private def against (f : Fin d → Dual R V) : Dual R (Sym[R]^d V) :=
  Integrable.symmetricLift (orbit f) (by
    intro σ v
    rw [orbit_swap, orbit_swap f v]
    exact orbit_perm (Dual.eval R V ∘ v) σ f)

private theorem against_apply (f : Fin d → Dual R V) (v : Fin d → V) :
    against f (SymmetricPower.tprod R v) = orbit (Dual.eval R V ∘ v) f :=
  (Integrable.symmetricLift_tprod _ _ v).trans (orbit_swap f v)

private def multiAgainst (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] (d : ℕ) :
    MultilinearMap R (fun _ : Fin d => Dual R V) (Dual R (Sym[R]^d V)) where
  toFun := against
  map_update_add' _ _ _ _ := by
    apply LinearMap.ext_on (SymmetricPower.span_tprod_eq_top R (Fin d) V)
    rintro _ ⟨v,rfl⟩
    rw [LinearMap.add_apply, against_apply, against_apply, against_apply,
      MultilinearMap.map_update_add]
  map_update_smul' _ _ _ _ := by
    apply LinearMap.ext_on (SymmetricPower.span_tprod_eq_top R (Fin d) V)
    rintro _ ⟨v,rfl⟩
    rw [LinearMap.smul_apply, against_apply, against_apply, MultilinearMap.map_update_smul]

/-- The matching sum descends through **both** permutation quotients. -/
def matchPair (d : ℕ) (e : W →ₗ[R] Dual R V) :
    Sym[R]^d W →ₗ[R] Dual R (Sym[R]^d V) :=
  Integrable.symmetricLift ((multiAgainst R V d).compLinearMap fun _ => e) (by
    intro σ w
    apply LinearMap.ext_on (SymmetricPower.span_tprod_eq_top R (Fin d) V)
    rintro _ ⟨v,rfl⟩
    change against ((e ∘ w) ∘ σ) (SymmetricPower.tprod R v) =
      against (e ∘ w) (SymmetricPower.tprod R v)
    simp only [against, Integrable.symmetricLift_tprod, orbit_perm])

theorem matchPair_tprod (e : W →ₗ[R] Dual R V) (w : Fin d → W) (v : Fin d → V) :
    matchPair d e (SymmetricPower.tprod R w) (SymmetricPower.tprod R v) =
      ∑ σ : Equiv.Perm (Fin d), ∏ i, e (w (σ i)) (v i) := by
  rw [matchPair, Integrable.symmetricLift_tprod]
  change against (e ∘ w) (SymmetricPower.tprod R v) = _
  rw [against, Integrable.symmetricLift_tprod, orbit_apply]
  rfl

@[simp] theorem matchPair_diag (d : ℕ) (e : W →ₗ[R] Dual R V) (w : W) (v : V) :
    matchPair d e (SymmetricPower.tprod R (fun _ => w)) (SymmetricPower.tprod R (fun _ => v)) =
      (d.factorial : R) * (e w v)^d := by
  simp [matchPair_tprod, Fintype.card_perm]

end Linear

section Evaluation
variable {Y : Type} [TopologicalSpace Y] {R : RingSh.{0,0} (TopSite Y)}
  {D K : ModSh.{0,0,0} R} (e : D.Pairing K R.self)

/-- Test regularity first on tuples of regular germs, then use the quotient
spans on *both* sides. No local decomposition of a global section is assumed. -/
def pairing (d : ℕ) : (symSheaf D d).Pairing (symSheaf K d) R.self where
  stalk x := matchPair d (e x)
  good := by
    apply ((generates D d).map₂_iff (generates K d) R.self
      (fun x => matchPair d (e x))).mpr
    refine Sheets.map₂_of_regAt fun x w v hw hv => ?_
    let a (σ : Equiv.Perm (Fin d)) (i : Fin d) : R.Raw :=
      fun y => e y (w y (σ i)) (v y i)
    have ha (σ : Equiv.Perm (Fin d)) (i : Fin d) : (1 : LineBundle R).RegAt x (a σ i) :=
      e.regAt (ModSh.regAt_pi_iff.mp hw (σ i)) (ModSh.regAt_pi_iff.mp hv i)
    have hp (σ : Equiv.Perm (Fin d)) : R.RegAt x (∏ i, a σ i) := by
      have h := LineBundle.regAt_prod (I := Finset.univ) (N := fun _ => (1 : LineBundle R))
        (f := a σ) (fun i _ => ha σ i)
      simpa only [Finset.prod_const_one, LineBundle.one_regAt] using h
    have hr := R.regAt_sum (I := Finset.univ) (s := fun σ => ∏ i, a σ i) (fun σ _ => hp σ)
    convert hr using 1
    funext y
    simp only [matchPair_tprod, Finset.sum_apply, Finset.prod_apply, a]

/-- A twist in the first variable is carried to the output in the same frame. -/
def twistPairing (L : LineBundle R) : (D.twist L).Pairing K L.toMod where
  stalk x := e x
  good := by
    refine Sheets.map₂_of_regAt fun x w v hw hv => ?_
    obtain ⟨u,hu⟩ := L.exists_frame x
    apply LineBundle.toMod_regAt.mpr
    apply hu.frame_iff.mpr
    have h := e.regAt (hu.twist_iff.mp hw) hv
    convert h using 1
    funext y
    rw [Pi.smul_apply', map_smul, LinearMap.smul_apply]
    rfl

/-- A section of `Sym^d D ⊗ L` evaluates on `Sym^d K` as a sheaf Hom to `L`. -/
def evaluate (L : LineBundle R) (d : ℕ) (a : ((symSheaf D d).twist L).Sections) :
    (symSheaf K d).Hom L.toMod :=
  (twistPairing (pairing e d) L).applySections a

theorem evaluate_stalk (L : LineBundle R) (d : ℕ) (a : ((symSheaf D d).twist L).Sections)
    (x : Y) : evaluate e L d a x = matchPair d (e x) (a x ()) := rfl

end Evaluation
end KernelSym

open KernelSym
variable {X : Scheme.{0}} [IsIntegral X] {K : ModSh.{0,0,0} X.𝒪}
local notation "η" => genericPoint X

/-- Generic generation for the line-valued dual of the symmetric power.
The global sections are written as sheaf Hom's. No finiteness, local freeness
or characteristic hypothesis on the kernel or on the generic field is needed. -/
theorem dualTests_of_generic_sym_hom [CompactSpace X] [QuasiSeparatedSpace X] (T : X.Line)
    (h : ∀ s : ℕ, 0 < s → ∃ b : ℕ, 0 < b ∧
      Submodule.span (X.𝒪 η) (Set.range fun q : (symSheaf K (s*b)).Hom (T^b).toMod =>
        (show Dual (X.𝒪 η) (Sym[X.𝒪 η]^(s*b) (K η)) from q η)) = ⊤) : DualTests K := by
  apply dualTests_of_generic_powers T
  intro s hs
  obtain ⟨b,hb,hgen⟩ := h s hs
  refine ⟨b,hb,fun f => ?_⟩
  have he : (fun v => (f v) ^ (s*b)) = diagonal (s*b) (pureDual (s*b) f) :=
    funext fun v => (pureDual_diag _ f v).symm
  rw [he]
  have hp := hgen.ge (Submodule.mem_top (R := X.𝒪 η) (x := pureDual (s*b) f))
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (diagonal (s*b)) hp)
  rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
  exact ⟨(quotient K (s*b)).postcomp q, rfl⟩

/-- Global sections (not sections defined just on the generic point) span
at the generic stalk. In particular this is not `GeneratedOn {η}`. -/
def KernelSym.GeneratedAtGeneric (M : ModSh.{0,0,0} X.𝒪) : Prop :=
  Submodule.span (X.𝒪 η) (Set.range fun a : M.Sections => a η ()) = ⊤

/-- Section formulation of the dual-of-symmetric-power criterion whenever
we have finite presentations for the powers used to form the internal Hom. -/
theorem dualTests_of_generic_dual_sym [CompactSpace X] [QuasiSeparatedSpace X] (T : X.Line)
    (h : ∀ s : ℕ, 0 < s → ∃ b : ℕ, 0 < b ∧ ∃ hp : (symSheaf K (s*b)).FP,
      GeneratedAtGeneric ((hp.ihom X.𝒪.self).twist (T^b))) : DualTests K := by
  apply dualTests_of_generic_sym_hom T
  intro s hs
  obtain ⟨b,hb,hp,hgen⟩ := h s hs
  refine ⟨b,hb,top_unique (hgen.ge.trans (Submodule.span_mono ?_))⟩
  rintro _ ⟨a,rfl⟩
  exact ⟨(twistPairing (hp.eval X.𝒪.self) (T^b)).applySections a, rfl⟩

/-- One may pair with any sheaf surjecting onto the dual at the generic point.
No finite presentation is needed in this version. The factorial is cancelled
only in the function field, never in the local rings. -/
theorem dualTests_of_generic_sym_pairing [CompactSpace X] [QuasiSeparatedSpace X]
    [CharZero X.Fn] {D : ModSh.{0,0,0} X.𝒪} (e : D.Pairing K X.𝒪.self)
    (he : Function.Surjective (e η)) (T : X.Line)
    (h : ∀ s : ℕ, 0 < s → ∃ b : ℕ, 0 < b ∧
      GeneratedAtGeneric ((symSheaf D (s*b)).twist (T^b))) : DualTests K := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  apply dualTests_of_generic_powers T
  intro s hs
  obtain ⟨b,hb,hgen⟩ := h s hs
  refine ⟨b,hb,fun f => ?_⟩
  obtain ⟨w,hw⟩ := he f
  have hn : ((s*b).factorial : X.𝒪 η) ≠ 0 :=
    (show ((s*b).factorial : X.Fn) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply (Submodule.smul_mem_iff _ hn).mp
  let z : Sym[X.𝒪 η]^(s*b) (D η) := SymmetricPower.tprod (X.𝒪 η) (fun _ => w)
  let ev := (diagonal (s*b)).comp (matchPair (s*b) (e η))
  have hv : ((s*b).factorial : X.𝒪 η) • (fun v => (f v) ^ (s*b)) = ev z := by
    funext v
    change _ = matchPair (s*b) (e η) z (SymmetricPower.tprod (X.𝒪 η) (fun _ => v))
    unfold z
    rw [matchPair_diag, hw]
    rfl
  rw [hv]
  unfold GeneratedAtGeneric at hgen
  have hp := hgen.ge (Submodule.mem_top (R := X.𝒪 η) (x := z))
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span ev hp)
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  exact ⟨(quotient K (s*b)).postcomp (evaluate e (T^b) (s*b) a), rfl⟩

/-- The usual `Sym^{sb}(K^∨) ⊗ T^b` criterion for a finitely presented
kernel. The evaluation pairing comes from the internal Hom; in particular
`K` is **not** assumed to be a vector bundle. -/
theorem dualTests_of_generic_sym_dual [CompactSpace X] [QuasiSeparatedSpace X]
    [CharZero X.Fn] (hK : K.FP) (T : X.Line)
    (h : ∀ s : ℕ, 0 < s → ∃ b : ℕ, 0 < b ∧
      GeneratedAtGeneric ((symSheaf (hK.ihom X.𝒪.self) (s*b)).twist (T^b))) : DualTests K :=
  dualTests_of_generic_sym_pairing (hK.eval X.𝒪.self) (fun f => ⟨f,rfl⟩) T h

#print axioms KernelSym.existsUnique_lift
#print axioms dualTests_of_generic_sym_hom
#print axioms dualTests_of_generic_dual_sym
#print axioms dualTests_of_generic_sym_pairing
#print axioms dualTests_of_generic_sym_dual

end Positive.Active.Deng
