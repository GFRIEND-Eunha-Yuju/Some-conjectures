import TestPower60FieldTrace

/-! From the generic trace to an actual O_X-linear retraction of the canonical
map into the direct image. Representatives are only compared at the generic point. -/
noncomputable section
namespace Q478.Power60.FieldTrace
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 550000

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Sp ℂ) (f : Y ⟶ X) [IsDominant f]

abbrev direct := f.map𝒪.pushMod Y.𝒪.self

def value (s : (direct f).Raw) : Y.Fn :=
  (f.map𝒪.counitMod Y.𝒪.self).rawMap s (genericPoint Y)

private lemma gen_mem {x : X} {U : X.Opens} (hx : x ∈ U) : f (genericPoint Y) ∈ U := by
  rw [f.genericPoint_map]
  exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

lemma value_eq {x : X} {s t : (direct f).Raw} (hs : (direct f).RegAt x s)
    (ht : (direct f).RegAt x t) (he : s x = t x) : value f s = value f t := by
  obtain ⟨U,hx,hU⟩ := TopSite.exists_open_forall (hs.eventuallyEq ht he)
  exact congrArg (f.map𝒪.counitMod Y.𝒪.self (genericPoint Y)) (hU _ (gen_mem f hx))

lemma value_smul {x : X} {r : X.Raw} (hr : X.RegAt x r) (s : (direct f).Raw) :
    value f (r • s) = f.mapFn (X.toFn x (r x)) * value f s := by
  rw [hr.toFn, ← f.atGen_rawMap]
  exact LinearMap.map_smulₛₗ (f.map𝒪.counitMod Y.𝒪.self (genericPoint Y)) _ _

variable [IsFinite f] (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))

include hn in
lemma regular_trace {x : X} {s : (direct f).Raw} (hs : (direct f).RegAt x s) :
    ∃ u : X.Os x, X.toFn x u = tr π f (value f s) := by
  obtain ⟨W,hx,hW⟩ := hs.exists_regOn
  obtain ⟨U,hU,hxU,hUW⟩ := exists_isAffineOpen_mem_and_subset hx
  have he : f (genericPoint Y) ∈ U := gen_mem f hxU
  let a : X.𝒪.Sec U →+* X.Os x := X.𝒪.germ U x ⟨hxU⟩
  let b : Y.𝒪.Sec (f ⁻¹ᵁ U) →+* Y.Fn := Y.𝒪.germ (f ⁻¹ᵁ U) (genericPoint Y) ⟨he⟩
  have hc (r : X.𝒪.Sec U) : b (f.map𝒪.app U r) = f.mapFn (X.toFn x (a r)) := by
    have eq : X.toFn x (a r) = X.toFn (f (genericPoint Y)) (r (f (genericPoint Y)) ⟨he⟩) := by
      have hx' := (X.regAt_𝒪.mp (r.regOn_extend hxU)).toFn
      have hy' := (X.regAt_𝒪.mp (r.regOn_extend he)).toFn
      rw [r.extend_of_mem hxU] at hx'
      rw [r.extend_of_mem he] at hy'
      exact hx'.trans hy'.symm
    rw [eq, f.mapFn_toFn, Y.toFn_genericPoint]
    rfl
  have hsU : (direct f).RegOn U s := fun _ hy => hW (hUW hy)
  exact tr_local π f x (hn x) (f.map𝒪.app U) a b (f.finite_map𝒪_app hU) hc
    ((f.map𝒪.counitMod Y.𝒪.self).app U hsU.sec)

include hn in
private lemma stalk_exists (x : X) (z : direct f x) :
    ∃ u : X.Os x, ∀ s : (direct f).Raw, (direct f).RegAt x s → s x = z →
      X.toFn x u = tr π f (value f s) := by
  obtain ⟨t,ht,rfl⟩ := (direct f).exists_regAt z
  obtain ⟨u,hu⟩ := regular_trace π f hn ht
  exact ⟨u,fun _ hs e => by rw [value_eq f hs ht e,hu]⟩

def atStalk (x : X) (z : direct f x) : X.Os x := (stalk_exists π f hn x z).choose

lemma atStalk_spec {x : X} {s : (direct f).Raw} (hs : (direct f).RegAt x s) :
    X.toFn x (atStalk π f hn x (s x)) = tr π f (value f s) :=
  (stalk_exists π f hn x (s x)).choose_spec s hs rfl

def linear (x : X) : direct f x →ₗ[X.𝒪 x] X.𝒪.self x where
  toFun := atStalk π f hn x
  map_add' z w := by
    obtain ⟨s,hs,rfl⟩ := (direct f).exists_regAt z
    obtain ⟨t,ht,rfl⟩ := (direct f).exists_regAt w
    apply X.toFn_injective x
    change X.toFn x (atStalk π f hn x ((s + t) x)) = X.toFn x
      (atStalk π f hn x (s x) + atStalk π f hn x (t x))
    have hv : value f (s + t) = value f s + value f t :=
      map_add (f.map𝒪.counitMod Y.𝒪.self (genericPoint Y)) _ _
    rw [map_add, atStalk_spec π f hn (hs.add ht), atStalk_spec π f hn hs,
      atStalk_spec π f hn ht, hv, tr_add]
  map_smul' a z := by
    obtain ⟨r,hr,rfl⟩ := X.exists_regAt (x := x) a
    obtain ⟨s,hs,rfl⟩ := (direct f).exists_regAt z
    apply X.toFn_injective x
    change X.toFn x (atStalk π f hn x ((r • s) x)) = X.toFn x (r x * atStalk π f hn x (s x))
    rw [map_mul, atStalk_spec π f hn (hr.smul hs), atStalk_spec π f hn hs, value_smul f hr, tr_mul]

lemma linear_reg : (direct f).HomRegOn X.𝒪.self Set.univ (linear π f hn) := by
  intro x _ s hs
  obtain ⟨r,hr,he⟩ := X.exists_regAt (atStalk π f hn x (s x))
  apply hr.to𝒪.congr
  filter_upwards [hr.eventually, hs.eventually] with y hy ht
  apply X.toFn_injective y
  change X.toFn y (r y) = X.toFn y (atStalk π f hn y (s y))
  rw [hy.toFn, ← hr.toFn, he, atStalk_spec π f hn hs, atStalk_spec π f hn ht]

def retraction : (direct f).Hom X.𝒪.self := (linear_reg π f hn).hom

theorem retraction_comp : (retraction π f hn).comp f.map𝒪.toMod.transpose =
    ModSh.Hom.id X.𝒪.self := by
  apply ModSh.Hom.ext
  funext x
  apply LinearMap.ext
  intro z
  obtain ⟨r,hr,rfl⟩ := X.exists_regAt (x := x) z
  have hs := f.map𝒪.toMod.transpose.regAt hr.to𝒪
  apply X.toFn_injective x
  change X.toFn x (atStalk π f hn x (f.map𝒪.toMod.transpose.rawMap r x)) = X.toFn x (r x)
  have h : value f (f.map𝒪.toMod.transpose.rawMap r) = Y.atGen (f.rawMap r) :=
    f.map𝒪.toMod.counitMod_transpose (genericPoint Y) _
  rw [atStalk_spec π f hn hs, h, f.atGen_rawMap, tr_base, hr.toFn]

#print axioms regular_trace
#print axioms retraction_comp
end Q478.Power60.FieldTrace
