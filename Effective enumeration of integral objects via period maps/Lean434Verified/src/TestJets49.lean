import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Étale local jets and ideals supported at a closed point -/
noncomputable section
open IsLocalRing AlgebraicGeometry CategoryTheory Function
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.Active.Deng.SatSingular.Jets49

section Local
variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f]

/-- The actual map induced by `f` modulo the two maximal ideal powers. -/
def jetMap (n : ℕ) : R ⧸ (maximalIdeal R) ^ n →+* S ⧸ (maximalIdeal S) ^ n :=
  Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (map_maximalIdeal_le f) n))

@[simp] theorem jetMap_mk (n : ℕ) (r : R) :
    jetMap f n (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (f r) := rfl

private theorem jetMap_comp_mk (n : ℕ) :
    (jetMap f n).comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp f :=
  Ideal.quotientMap_comp_mk _

private theorem ker_factor_pow (A : Type*) [CommRing A] [IsLocalRing A]
    {n : ℕ} (hn : n ≠ 0) :
    (RingHom.ker (Ideal.Quotient.factor
      (Ideal.pow_le_self hn : (maximalIdeal A) ^ n ≤ maximalIdeal A))) ^ n = ⊥ := by
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
  exact Ideal.map_mk_eq_bot_of_le le_rfl

private theorem jetZero (A : Type*) [CommRing A] [IsLocalRing A] :
    Subsingleton (A ⧸ (maximalIdeal A) ^ 0) := by
  rw [pow_zero, Ideal.one_eq_top]
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact Ideal.Quotient.eq.mpr trivial

/-- Formal étaleness and a trivial residue extension suffice; no finiteness hypothesis. -/
theorem jetMap_bijective (hf : f.FormallyEtale) (hk : Surjective (ResidueField.map f))
    (n : ℕ) : Bijective (jetMap f n) := by
  by_cases hn : n = 0
  · subst n
    let := jetZero R
    let := jetZero S
    exact ⟨fun _ _ _ ↦ Subsingleton.elim .., fun _ ↦ ⟨0, Subsingleton.elim ..⟩⟩
  let qR := Ideal.Quotient.mk ((maximalIdeal R) ^ n)
  let qS := Ideal.Quotient.mk ((maximalIdeal S) ^ n)
  let pR : R ⧸ (maximalIdeal R) ^ n →+* ResidueField R :=
    Ideal.Quotient.factor (Ideal.pow_le_self hn)
  let pS : S ⧸ (maximalIdeal S) ^ n →+* ResidueField S :=
    Ideal.Quotient.factor (Ideal.pow_le_self hn)
  let e := RingEquiv.ofBijective (ResidueField.map f) ⟨(ResidueField.map f).injective, hk⟩
  let a := e.symm.toRingHom.comp (residue S)
  have hsq : pR.comp qR = a.comp f := by
    ext r
    exact (e.symm_apply_apply (residue R r)).symm
  -- Lift the inverse on residue fields to a map from S to the R-jet.
  obtain ⟨g, hpg, hgf⟩ := hf.formallySmooth.lift
    (p := pR) (Ideal.Quotient.factor_surjective _) ⟨n, ker_factor_pow R hn⟩ hsq
  have hker : (maximalIdeal S) ^ n ≤ RingHom.ker g := by
    have hle : (maximalIdeal S).map g ≤ RingHom.ker pR := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro s hs
      change (pR.comp g) s = 0
      rw [hpg, show a s = e.symm (residue S s) from rfl,
        (residue_eq_zero_iff s).mpr hs, map_zero]
    apply (Ideal.map_eq_bot_iff_le_ker g).mp
    rw [Ideal.map_pow]
    exact eq_bot_iff.mpr ((Ideal.pow_right_mono hle n).trans_eq (ker_factor_pow R hn))
  -- Uniqueness forces the composite back into the S-jet to be its quotient map.
  have hpg' : pS.comp (jetMap f n) = e.toRingHom.comp pR := by
    ext r
    rfl
  have hg : (jetMap f n).comp g = qS := by
    apply hf.formallyUnramified.ext (p := pS) ⟨n, ker_factor_pow S hn⟩
    · rw [← RingHom.comp_assoc, hpg', RingHom.comp_assoc, hpg]
      ext s
      exact e.apply_symm_apply (residue S s)
    · rw [RingHom.comp_assoc, hgf]
      exact jetMap_comp_mk f n
  constructor
  · let t := Ideal.Quotient.lift _ g (fun _ hx ↦ hker hx)
    suffices LeftInverse t (jetMap f n) from this.injective
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact RingHom.congr_fun hgf r
  · intro z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨g s, RingHom.congr_fun hg s⟩

/-- The jet isomorphism with prescribed forward map. -/
def jetEquiv (hf : f.FormallyEtale) (hk : Surjective (ResidueField.map f)) (n : ℕ) :
    R ⧸ (maximalIdeal R) ^ n ≃+* S ⧸ (maximalIdeal S) ^ n :=
  RingEquiv.ofBijective _ (jetMap_bijective f hf hk n)

@[simp] theorem jetEquiv_mk (hf : f.FormallyEtale) (hk : Surjective (ResidueField.map f))
    (n : ℕ) (r : R) :
    jetEquiv f hf hk n (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (f r) := rfl

/-- Extension and contraction on the source require only bijectivity on this jet. -/
theorem comap_map_of_jet {n : ℕ} (hb : Bijective (jetMap f n))
    {I : Ideal R} (hI : (maximalIdeal R) ^ n ≤ I) : (I.map f).comap f = I := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro r hr
  let q := Ideal.Quotient.mk ((maximalIdeal R) ^ n)
  rw [← Ideal.comap_map_mk hI]
  change q r ∈ I.map q
  rw [← Ideal.comap_map_of_bijective (jetMap f n) hb (I := I.map q)]
  change jetMap f n (q r) ∈ (I.map q).map (jetMap f n)
  rw [Ideal.map_map, jetMap_comp_mk, ← Ideal.map_map]
  exact Ideal.mem_map_of_mem _ (show f r ∈ I.map f from hr)

/-- For target ideals one must also control the power lying in the extension. -/
theorem map_comap_of_jet {n : ℕ} (hs : Surjective (jetMap f n))
    (hm : (maximalIdeal R).map f = maximalIdeal S)
    {J : Ideal S} (hJ : (maximalIdeal S) ^ n ≤ J) : (J.comap f).map f = J := by
  have hp : ((maximalIdeal R) ^ n).map f = (maximalIdeal S) ^ n := by
    rw [Ideal.map_pow, hm]
  have hle : (maximalIdeal S) ^ n ≤ (J.comap f).map f := by
    rw [← hp]
    exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mp (hp.le.trans hJ))
  refine le_antisymm Ideal.map_comap_le ?_
  intro s hsJ
  obtain ⟨z, hz⟩ := hs (Ideal.Quotient.mk _ s)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [jetMap_mk] at hz
  have hd := Ideal.Quotient.eq.mp hz
  have hr : r ∈ J.comap f := by
    change f r ∈ J
    exact (sub_add_cancel (f r) s) ▸ J.add_mem (hJ hd) hsJ
  exact sub_sub_cancel (f r) s ▸ ((J.comap f).map f).sub_mem (Ideal.mem_map_of_mem f hr) (hle hd)

end Local

section Geometry
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (π : X ⟶ Sp K) [LocallyOfFiniteType π] (f : Y ⟶ X) [Etale f]
    {y : Y} (hy : IsClosed {y})

include π hy in
/-- A closed point over an algebraically closed field has trivial residue extension
along `f`; the closedness of its image need not be supplied. -/
theorem surjective_residue_mapOs : Surjective (ResidueField.map (f.mapOs y)) := by
  have h : Surjective ((f ≫ π).mapRes y) := by
    apply (Scheme.pt.surjective_res_iff _ _).mp
    apply (Scheme.pt.exists_rational_iff _ _).mp
    exact ⟨⟨pointOfClosedPoint (f ≫ π) y hy⟩, pointOfClosedPoint_apply ..,
      Scheme.pt.ext ((pointOfClosedPoint_comp (f ≫ π) y hy).trans Sp.map_id.symm)⟩
  rw [f.comp_mapRes] at h
  intro b
  obtain ⟨a, ha⟩ := h b
  exact ⟨π.mapRes (f y) a, ha⟩

include π hy in
theorem mapOs_jetMap_bijective (n : ℕ) : Bijective (jetMap (f.mapOs y) n) :=
  jetMap_bijective _ (f.etaleAt y).formal (surjective_residue_mapOs π f hy) n

/-- The isomorphism of local rings modulo powers at a closed point of an étale morphism. -/
def mapOsJetEquiv (n : ℕ) :
    (X.Os (f y)) ⧸ (maximalIdeal (X.Os (f y))) ^ n ≃+*
      (Y.Os y) ⧸ (maximalIdeal (Y.Os y)) ^ n :=
  jetEquiv _ (f.etaleAt y).formal (surjective_residue_mapOs π f hy) n

@[simp] theorem mapOsJetEquiv_mk (n : ℕ) (r : X.Os (f y)) :
    mapOsJetEquiv π f hy n (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk _ (f.mapOs y r) := rfl

include π hy in
/-- Extend an ideal from `X` to `Y`, then contract it back to `X`. -/
theorem comap_map_mapOs {n : ℕ} {I : Ideal (X.Os (f y))}
    (hI : (maximalIdeal (X.Os (f y))) ^ n ≤ I) :
    (I.map (f.mapOs y)).comap (f.mapOs y) = I :=
  comap_map_of_jet _ (mapOs_jetMap_bijective π f hy n) hI

include π hy in
/-- Contract an ideal from `Y` to `X`, then extend it back to `Y`. -/
theorem map_comap_mapOs {n : ℕ} {J : Ideal (Y.Os y)}
    (hJ : (maximalIdeal (Y.Os y)) ^ n ≤ J) :
    (J.comap (f.mapOs y)).map (f.mapOs y) = J :=
  map_comap_of_jet _ (mapOs_jetMap_bijective π f hy n).2 (f.etaleAt y).map_maximalIdeal hJ

end Geometry

end Positive.Active.Deng.SatSingular.Jets49
