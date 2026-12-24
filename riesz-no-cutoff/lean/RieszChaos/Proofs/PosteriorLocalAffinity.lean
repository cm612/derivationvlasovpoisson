module
public import RieszChaos.Proofs.PosteriorLocalFit

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

theorem local_fit_affinity {ell : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [SFinite ν] (D : Set (Space ell)) (hD : MeasurableSet D)
    (f : Space ell → Z → ℝ≥0∞) (g : Space ell → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable g)
    (oneSided : Bool) (B₀ B₁ : Mat ell) (c C N : ℝ) (hc : 0<c) (hC : 0<C) (hN : 0<N)
    (h₀ : B₀.transpose=B₀) (h₁ : B₁.transpose=B₁)
    (hb₀ : matrixSpectralBounds c C B₀) (hb₁ : matrixSpectralBounds c C B₁)
    (E δ : ℝ≥0∞) (hE : E≠⊤) (hδ : δ≠0) (hδ' : δ≠⊤)
    (hF : ∃ z₀ : Space ell, ∀ w : Z,
      (∀ x∈D, f x w=0) ∨ ∃ z, (oneSided=true ∨ z=z₀) ∧
        LocalGaussianFit D (fun x => f x w) (N • B₀) z E δ)
    (hG : (∀ x∈D, g x=0) ∨ ∃ z₁,
      LocalGaussianFit D g (N • B₁) z₁ E δ) :
    (∫⁻ x in D, (∫⁻ w, f x w ∂ν)^((1:ℝ)/2)*g x^((1:ℝ)/2)) ≤
      E*E*δ⁻¹*ENNReal.ofReal (Real.exp
        (-(1/(4*(1+C/c)^2*(C^2*(C/c)^2)))*matrixHSSq
          (if oneSided then matrixPositivePart (B₁-B₀) else B₁-B₀)))*
        (∫⁻ x in D, ∫⁻ w, f x w ∂ν)^((1:ℝ)/2)*(∫⁻ x in D, g x)^((1:ℝ)/2) := by
  obtain ⟨z₀,hF⟩ := hF
  rcases hG with hzero|⟨z₁,hFit⟩
  · have he : (∫⁻ x in D, (∫⁻ w, f x w ∂ν)^((1:ℝ)/2)*g x^((1:ℝ)/2))=0 := by
      calc
        _ = ∫⁻ x in D, 0 := by
          apply setLIntegral_congr_fun hD
          intro x hx
          dsimp; rw [hzero x hx,ENNReal.zero_rpow_of_pos (by norm_num),mul_zero]
        _ = _ := lintegral_zero
    rw [he]; exact zero_le
  · obtain ⟨φ,A₀,A₁,hφ,hA₀,hA₁,hP,hQ,hα⟩ := scaled_precision_tests oneSided B₀ B₁ c C N hc hC hN h₀ h₁ hb₀ hb₁ z₀ z₁
    apply mixture_density_affinity_test (volume.restrict D) ν f g hf hg φ hφ (E*E*δ⁻¹) A₀ A₁ _ ?_ ?_ hα
    · intro w
      rcases hF w with hz|⟨z,hz,hfit⟩
      · have he : (∫⁻ x in D, f x w*ENNReal.ofReal (Real.exp (φ x)))=0 := by
          calc
            _ = ∫⁻ x in D, 0 := by
              apply setLIntegral_congr_fun hD
              intro x hx
              dsimp; rw [hz x hx,zero_mul]
            _ = _ := lintegral_zero
        rw [he]; exact zero_le
      · exact hfit.moment hD hE hδ hδ' _ (ENNReal.measurable_ofReal.comp hφ.exp) A₀ (hP z hz)
    · exact hFit.moment hD hE hδ hδ' _ (ENNReal.measurable_ofReal.comp hφ.neg.exp) A₁ hQ

end RieszChaos.Proofs
