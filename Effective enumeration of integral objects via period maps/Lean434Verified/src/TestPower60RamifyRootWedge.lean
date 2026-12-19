import TestPower60RamifyRootAdapted
import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
import OAI.NumberTheory.Transcendence.Geo.ModSh.ExteriorTop
import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull

/-! The ordinary exterior power and the actual differential pullback. The
source of the latter is scalar extended, even at a ramification point. -/
noncomputable section
namespace Q478.Power60.Ramify
open AlgebraicGeometry CategoryTheory Limits Scheme OAI.NumberTheory.Transcendence
open Module Function
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500

variable {X Y : Scheme.{0}} {m d : ℕ} {p : Y ⟶ X} {f : X ⟶ base} {y : Y}

abbrev plain (f : X ⟶ base) : LogFam (LogSch.units base) :=
  ⟨LogSch.units X, LogSch.unitsMap f⟩

def plainMap (p : Y ⟶ X) (f : X ⟶ base) : (plain (p ≫ f)).Map (plain f) (𝟙 _) :=
  ⟨LogSch.unitsMap p, by rw [Category.comp_id]; exact (LogSch.unitsMap_comp p f).symm⟩

def forms (f : X ⟶ base) (d : ℕ) : ModSh X.𝒪 := (plain f).diff.omega.exterior d

abbrev wedgeMap (p : Y ⟶ X) (f : X ⟶ base) (d : ℕ) :
    ModSh.Map p.map𝒪 (forms f d) (forms (p ≫ f) d) :=
  (plainMap p f).allows.omegaMap.exterior d

abbrev pullForms (p : Y ⟶ X) (f : X ⟶ base) (d : ℕ) := p.map𝒪.pullMod (forms f d)

def jacobian (p : Y ⟶ X) (f : X ⟶ base) (d : ℕ) :
    (pullForms p f d).Hom (forms (p ≫ f) d) := (wedgeMap p f d).fromPull

lemma dx_pow {R : Type} [CommRing R] {P : Prelog R} (D : Diff P) (x : R) (m : ℕ) :
    D.dx (x ^ m) = ((m : R) * x ^ (m - 1)) • D.dx x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, D.dx_mul, ih, smul_smul, ← add_smul, Nat.succ_sub_one, Nat.cast_succ]
    cases m with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, pow_succ]
      congr 1
      ring

private lemma base_generator {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {u : M → N} (h : IsBC σ u) (e : M ≃ₗ[R] R) :
    Bijective fun r : S ↦ r • u (e.symm 1) := by
  have hb : IsBC σ (fun x ↦ u (e.symm x)) := h.comp (IsBC.of_linearEquiv e.symm)
  let i := (IsBC.ringHom σ).liftEquiv hb
  have hi : i 1 = u (e.symm 1) := by
    simpa only [map_one] using (IsBC.ringHom σ).liftEquiv_apply hb 1
  have he : (fun r : S ↦ r • u (e.symm 1)) = i := by
    funext r; rw [← hi, ← map_smul, smul_eq_mul, mul_one]
  rw [he]; exact i.bijective

lemma pull_generator (p : Y ⟶ X) (f : X ⟶ base) (y : Y)
    (b : Basis (Fin d) (X.Os (p y)) ((plain f).diff.stalk (p y)).Omega) :
    Bijective fun r : Y.Os y ↦
      r • p.map𝒪.unitMod (forms f d) y (Wedge.wedge (X.Os (p y)) d b) := by
  have h := base_generator (σ := p.mapOs y) (M := Wedge (X.Os (p y)) d
    ((plain f).diff.stalk (p y)).Omega) (N := pullForms p f d y)
    (u := fun a ↦ p.map𝒪.unitMod (forms f d) y a) (p.map𝒪.isBC_unitMod (forms f d) y)
    (Wedge.volume b)
  rw [Wedge.volume_symm_apply, one_smul] at h
  exact h

lemma Adapted.rdim {H : Ideal (Y.Os y)} (a : Adapted f p y m H) :
    (p ≫ f).rdim y = f.rdim (p y) := by
  obtain ⟨_,_,_,_,_,_,b,c,-⟩ := a
  exact c.rdim_eq.trans b.rdim_eq.symm

/-- In primitive generators of the two top exterior powers the coefficient
is a unit times the product of the active root equations to power `m-1`. -/
theorem Adapted.determinant {H : Ideal (Y.Os y)} (a : Adapted f p y m H)
    (hm : 0 < m) (hd : f.rdim (p y) = d) :
    ∃ (v : pullForms p f d y) (w : forms (p ≫ f) d y) (t : Y.Os y),
      Bijective (fun r : Y.Os y ↦ r • v) ∧ Bijective (fun r : Y.Os y ↦ r • w) ∧
      jacobian p f d y v = t • w ∧ H ^ (m-1) = Ideal.span {t} := by
  obtain ⟨β,ft,k,z,u,r,hx,hy,eq,prod⟩ := a
  let e := Finite.equivFinOfCardEq (hx.rdim_eq.symm.trans hd)
  let b := (plain f).strictBasis (LogSch.unitsMap_strict f (p y)) hx
  let c := (plain (p ≫ f)).strictBasis (LogSch.unitsMap_strict (p ≫ f) y) hy
  let g := ((plainMap p f).allows y).omegaMap
  let s : β ⊕ Fin k → Y.Os y := Sum.elim (fun i ↦ (m : Y.Os y) * u i ^ (m-1)) (fun _ ↦ 1)
  have hg (i) : g (b i) = s i • c i := by
    rw [show b i = _ from (plain f).strictBasis_apply _ hx i,
      show c i = _ from (plain (p ≫ f)).strictBasis_apply _ hy i]
    refine (((plainMap p f).allows y).omegaMap_dx (Sum.elim z r i)).trans ?_
    change ((plain (p ≫ f)).diff.stalk y).dx (p.mapOs y (Sum.elim z r i)) = _
    cases i with
    | inl j => rw [Sum.elim_inl, eq, dx_pow]; rfl
    | inr j => exact (one_smul _ _).symm
  have he : g ∘ (b.reindex e) = fun i ↦ s (e.symm i) • c.reindex e i := by
    funext i
    rw [Function.comp_apply, Basis.reindex_apply, Basis.reindex_apply, hg]
  refine ⟨_, _, ∏ i, s i, pull_generator p f y (b.reindex e),
    (Wedge.volume (c.reindex e)).symm.bijective, ?_, ?_⟩
  · rw [jacobian, ModSh.Map.fromPull_unitMod]
    refine (Wedge.mapₛₗ_wedge g (b.reindex e)).trans ?_
    change Wedge.wedge (Y.Os y) d (g ∘ (b.reindex e)) = _
    rw [he, AlternatingMap.map_smul_univ, e.symm.prod_comp s]; rfl
  · rw [Fintype.prod_sum_type, prod, Ideal.span_singleton_pow]
    simp only [s, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, mul_one,
      Finset.prod_mul_distrib, ← Finset.prod_pow]
    rw [Finset.prod_const]
    exact (Ideal.span_singleton_mul_left_unit ((cast_unit (g := p ≫ f) hm y).pow _) _).symm

#print axioms Adapted.rdim
#print axioms Adapted.determinant
end Q478.Power60.Ramify
