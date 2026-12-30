module

public import RieszChaos.ProofsB.VarSup.ProcessQuadMoment
public import RieszChaos.ProofsB.VarSup.ProcessKernelL2

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Small squared error between centred kernels controls the probability
of a large error between their pair statistics uniformly in sample size. -/
theorem varSup_quad_compare {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) (t : processTimeInterval T)
    {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Q : VarSupQuadratic (vlasovMeasure f 0) T) (k : ℕ),
      (∫ p, (Q.K t p.1 p.2 - varSupProcKernel P t k p.1 p.2)^2
        ∂(vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ η →
      ∀ n, initialProductLaw (f 0) n
        {z | ε < |pairKernelAverage (Q.K t) z - pairKernelAverage (varSupProcKernel P t k) z|} ≤ δ := by
  by_cases htop : δ = ⊤
  · exact ⟨1, zero_lt_one, fun _ _ _ _ => htop ▸ le_top⟩
  let η := ε^2 * δ.toReal
  have hdreal : 0 < δ.toReal := ENNReal.toReal_pos hd.ne' htop
  refine ⟨η, mul_pos (pow_pos he 2) hdreal, ?_⟩
  intro Q k hQ n
  let μ := initialProductLaw (f 0) n
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_initialProductLaw_of_base hf n
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  let X (z : Config n) := pairKernelAverage (Q.K t) z - pairKernelAverage (varSupProcKernel P t k) z
  obtain ⟨hm, h2, hc, hs⟩ := varSup_process_kernel_l2 P t k
  have hsub := varSup_quad_sub Q t hm h2 hc hs n
  have hi : Integrable (fun z => X z ^ 2) μ := hsub.1
  let A : Set (Config n) := {z | ε^2 ≤ X z ^ 2}
  have hmark : ε^2 * μ.real A ≤ η :=
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => sq_nonneg (X z))
      hi (ε^2)).trans (hsub.2.trans hQ)
  have hreal : μ.real A ≤ δ.toReal :=
    le_of_mul_le_mul_left hmark (pow_pos he 2)
  have hA : μ A ≤ δ := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ A),
      ENNReal.ofReal_toReal htop] using ENNReal.ofReal_le_ofReal hreal
  refine (measure_mono (show {z | ε < |X z|} ⊆ A from ?_)).trans hA
  intro z hz
  change ε < |X z| at hz
  change ε^2 ≤ X z ^ 2
  rw [← sq_abs (X z)]
  exact pow_le_pow_left₀ he.le hz.le 2

end RieszChaos.ProofsB
