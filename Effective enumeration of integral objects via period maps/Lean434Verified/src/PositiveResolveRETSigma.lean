import PositiveResolveRETSigmaFinite
import OAI.NumberTheory.Transcendence.Geo.An.Coprod

open AlgebraicGeometry CategoryTheory Limits
namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem resolveRETSigma {X : SFT (Sp ℂ)} {s : (Sp ℂ).pt ℂ}
    {ι : Type} [Finite ι] {E : ι → Type} [∀ i, TopologicalSpace (E i)]
    (f : ∀ i, E i → X.pt s)
    (h : ∀ i, ∃ (T : SFT (Sp ℂ)) (p : T ⟶ X) (e : E i ≃ₜ T.pt s),
      IsFinite p.hom ∧ Etale p.hom ∧ ∀ z, p.pt (e z) = f i z) :
    ∃ (T : SFT (Sp ℂ)) (p : T ⟶ X) (e : (Σ i, E i) ≃ₜ T.pt s),
      IsFinite p.hom ∧ Etale p.hom ∧ ∀ z, p.pt (e z) = f z.1 z.2 := by
  choose A p e hf he hpt using h
  let k : (Σ i, E i) ≃ₜ (Σ i, (A i).pt s) := {
    toEquiv := Equiv.sigmaCongrRight (fun i => (e i).toEquiv)
    continuous_toFun := continuous_sigma_iff.mpr fun i =>
      continuous_sigmaMk.comp (e i).continuous
    continuous_invFun := continuous_sigma_iff.mpr fun i =>
      continuous_sigmaMk.comp (e i).symm.continuous }
  obtain ⟨hf',he'⟩ := finite_etale_sigma A p hf he
  refine ⟨∐ A, Sigma.desc p, k.trans (SFT.sigmaPtHomeo A s), hf', he', ?_⟩
  rintro ⟨i,z⟩
  change (Sigma.desc p).pt ((Sigma.ι A i).pt (e i z)) = f i z
  rw [← SFT.pt_comp, Sigma.ι_comp_desc]
  exact hpt i z

#print axioms resolveRETSigma
end Positive

