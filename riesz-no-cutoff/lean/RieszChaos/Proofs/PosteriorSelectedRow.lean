module
public import RieszChaos.Proofs.PosteriorFixedCube

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

theorem selected_row_affinity {ell : ℕ} {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [Nonempty Z]
    (ν : Measure Z) [SFinite ν] (D : Set (Space ell)) (hD : MeasurableSet D)
    (f : Space ell → Y×Z → ℝ≥0∞) (g : Space ell → Y → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (A : Set (Y×Z)) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (oneSided : Bool) (hSub : oneSided=false → Subsingleton Z)
    (B₀ B₁ : Mat ell) (c C N : ℝ) (hc : 0<c) (hC : 0<C) (hN : 0<N)
    (h₀ : B₀.transpose=B₀) (h₁ : B₁.transpose=B₁)
    (hb₀ : matrixSpectralBounds c C B₀) (hb₁ : matrixSpectralBounds c C B₁)
    (E δ : ℝ≥0∞) (hE : E≠⊤) (hδ : δ≠0) (hδ' : δ≠⊤)
    (hF : ∀ yz∈A, ∃ z, LocalGaussianFit D (fun x => maskDensity f A x yz) (N • B₀) z E δ)
    (hG : ∀ y∈B, ∃ z, LocalGaussianFit D (fun x => maskDensity g B x y) (N • B₁) z E δ)
    (y : Y) :
    densityAffinity (volume.restrict D) (fun x => marginalDensity ν (maskDensity f A) x y)
      (fun x => maskDensity g B x y) ≤ E*E*δ⁻¹*
      ENNReal.ofReal (Real.exp (-(1/(4*(1+C/c)^2*(C^2*(C/c)^2)))*
        matrixHSSq (if oneSided then matrixPositivePart (B₁-B₀) else B₁-B₀)))*
      (∫⁻ x in D, marginalDensity ν (maskDensity f A) x y)^((1:ℝ)/2)*
      (∫⁻ x in D, maskDensity g B x y)^((1:ℝ)/2) := by
  classical
  let zbase := Classical.choice (inferInstance : Nonempty Z)
  have hf' : Measurable (Function.uncurry (fun x w => maskDensity f A x (y,w))) :=
    (maskDensity_measurable f hf A hA).comp (by fun_prop : Measurable (fun p : Space ell × Z => (p.1,(y,p.2))))
  have hg' : Measurable (fun x => maskDensity g B x y) :=
    (maskDensity_measurable g hg B hB).comp (measurable_id.prodMk measurable_const)
  unfold densityAffinity marginalDensity
  apply local_fit_affinity ν D hD (fun x w => maskDensity f A x (y,w)) (fun x => maskDensity g B x y)
    hf' hg' oneSided B₀ B₁ c C N hc hC hN h₀ h₁ hb₀ hb₁ E δ hE hδ hδ'
  · cases hs : oneSided
    · haveI := hSub hs
      by_cases hy : (y,zbase)∈A
      · obtain ⟨z,hz⟩ := hF (y,zbase) hy
        refine ⟨z,fun w => Or.inr ⟨z,Or.inr rfl,?_⟩⟩
        rw [Subsingleton.elim w zbase]
        exact hz
      · refine ⟨0,fun w => Or.inl (fun x _ => ?_)⟩
        rw [Subsingleton.elim w zbase]
        simp [maskDensity,hy]
    · refine ⟨0,fun w => ?_⟩
      by_cases h : (y,w)∈A
      · obtain ⟨z,hz⟩ := hF (y,w) h
        exact Or.inr ⟨z,Or.inl rfl,hz⟩
      · exact Or.inl (fun x _ => by simp [maskDensity,h])
  · by_cases h : y∈B
    · exact Or.inr (hG y h)
    · exact Or.inl (fun x _ => by simp [maskDensity,h])

end RieszChaos.Proofs
