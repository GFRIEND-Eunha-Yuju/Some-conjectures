import TestGrowth55Uniform
import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria

/-! The correction used in the growth estimate is uniform also in the
birational model. Only the finitely many original denominators are cleared. -/
noncomputable section
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry Volume
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4200
variable {K F E G : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  [AddCommGroup G] [LinearOrder G] {d : ℕ}

/-- Change the presentation of the function field without changing its
order group or the field of constants. -/
def FlagOrder.transport (v : FlagOrder K F G) (e : F ≃ₐ[K] E) : FlagOrder K E G where
  ord x := v.ord (e.symm x)
  mul := by
    intro x y hx hy
    rw [map_mul,v.mul ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy)]
  scal := by intro c hc; rw [AlgEquiv.commutes,v.scal hc]
  add := by
    intro x y hx hy h
    obtain ⟨hn,he⟩ := v.add ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy) h
    rw [map_add]
    exact ⟨fun h0 ↦ hn (by rw [← map_add,h0,map_zero]),he⟩
  cancel := by
    intro x y hx hy h
    obtain ⟨c,hc⟩ := v.cancel ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy) h
    refine ⟨c,?_⟩
    rw [map_sub,map_smul]
    exact hc.imp_left (fun h0 ↦ e.symm.injective (by rw [map_sub,map_smul,h0,map_zero]))

variable {v : FlagOrder K F G}

def Grid.transport (b : Grid v d) (e : F ≃ₐ[K] E) : Grid (v.transport e) d where
  read := b.read
  param i := e (b.param i)
  nz i := (map_ne_zero _).mpr (b.nz i)
  unit i j := by simp [FlagOrder.transport,b.unit]

theorem Grid.transport_mon (b : Grid v d) (e : F ≃ₐ[K] E) {k : ℕ} (a : Fin d → Fin k) :
    (b.transport e).mon a = e (b.mon a) := by simp [Grid.mon,Grid.transport,map_prod]

variable {X : Scheme.{0}} [IsIntegral X] [CharZero K] [IsAlgClosed K]

/-- Pull a single correction to *all* proper integral birational models.
The line M is arbitrary upstairs; it need not descend to X. -/
theorem uniform_birat (π : X ⟶ Sp K) [IsProper π] {A : X.Line} (ha : Big A) :
    ∃ r : ℕ, 0 < r ∧ ∀ {Y : Scheme.{0}} [IsIntegral Y] (f : Y ⟶ X) [IsProper f],
      Birat f → ∀ (M : Y.Line) (k : ℕ), 0 < k →
        h0 (f ≫ π) M * k ^ dim X ≤ h0 (f ≫ π) ((M * f.lineMap (A^r))^k) := by
  let := π.spFn.toAlgebra
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨G,ag,lo,om,v,⟨b⟩⟩ := functionGrid π
  obtain ⟨r,hr,z,hz,hb⟩ := clearBox ha b.param
  refine ⟨r,hr,?_⟩
  intro Y hY f pf hf M k hk
  have := hf.isDominant
  let := (f ≫ π).spFn.toAlgebra
  let u : X.Fn →ₐ[K] Y.Fn := { f.mapFn with commutes' := fun c ↦ (f.spFn_comp π c).symm }
  let e := AlgEquiv.ofBijective u hf.bijective_mapFn
  have := finite_sections (f ≫ π) M
  have := finite_sections (f ≫ π) ((M * f.lineMap (A^r))^k)
  refine (b.transport e).count hk (sections (f ≫ π) M)
    (sections (f ≫ π) ((M * f.lineMap (A^r))^k))
    ((map_ne_zero e).mpr (pow_ne_zero k hz)) ?_
  rintro _ ⟨s,hs,rfl⟩ a
  obtain ⟨t,ht,et⟩ := hb k (fun i ↦ (a i).val) (fun i ↦ (a i).isLt.le)
  refine ⟨s^k * f.rawMap t,by rw [mul_pow,← map_pow]; exact (hs.pow _).mul (ht.pull f),?_⟩
  rw [map_mul,map_pow,f.atGen_rawMap,et,b.transport_mon,mul_assoc,← map_mul]
  rfl

#print axioms uniform_birat
end Positive.Active.Deng.Growth55
