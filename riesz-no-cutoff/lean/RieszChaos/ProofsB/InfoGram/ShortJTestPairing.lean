module

public import RieszChaos.Proofs.TbLink2

/-! # Kernel pairing of the short-window integrated adjoint generator -/

@[expose] public section
namespace RieszChaos
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Kernel form of the pairing with `J_t` on bounded continuous representatives. -/
theorem infoGram_short_J_test_pairing [IsFiniteMeasure (vlasovMeasure f 0)]
    (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t)
    {G K : Lp ℝ 2 (vlasovMeasure f 0)} {φ ψ : Phase → ℝ}
    (hI : Integrable (fun q : ℝ×(Phase×Phase) =>
      bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2 * ψ q.2.2 * φ q.2.1)
      ((volume.restrict (Ioc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))))
    (hGφ : (G : Phase → ℝ) =ᵐ[vlasovMeasure f 0] φ) (hKψ : (K : Phase → ℝ) =ᵐ[vlasovMeasure f 0] ψ) :
    inner ℝ G (J_t D.Tfam t K) = ∫ p, J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 * ψ p.2 * φ p.1
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have hsub : Set.uIcc 0 t ⊆ profileTimeInterval T := by
    rw [Set.uIcc_of_le ht0]
    exact fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩
  have hIb : IntervalIntegrable (fun s => b_s D.Tfam s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    have hT : ContinuousOn D.Tfam (Set.uIcc 0 t) := D.T_continuous.mono hsub
    exact hT.add (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hT)
  have h1 : inner ℝ G (J_t D.Tfam t K) = ∫ s in (0 : ℝ)..t, inner ℝ G (b_s D.Tfam s K) := by
    have hc := ((innerSL ℝ G).comp
      (ContinuousLinearMap.apply ℝ (Lp ℝ 2 (vlasovMeasure f 0)) K)).intervalIntegral_comp_comm hIb
    simpa [J_t] using hc.symm
  have h2 : ∀ s ∈ Set.uIcc 0 t, inner ℝ G (b_s D.Tfam s K) =
      ∫ p, bKernel (pulledBackKernel 2 f D.Φ) s p.1 p.2 * ψ p.2 * φ p.1
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    intro s hs
    rw [tb_inner_bs D (hsub hs) (D.kernel_schur s (hsub hs)) G K]
    apply integral_congr_ae
    have e1 : ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
        (K : Phase → ℝ) p.2 = ψ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hKψ
    have e2 : ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
        (G : Phase → ℝ) p.1 = φ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hGφ
    filter_upwards [e1, e2] with p hp1 hp2
    rw [hp1, hp2]
  rw [h1, intervalIntegral.integral_congr h2]
  rw [intervalIntegral.integral_of_le ht0,integral_integral_swap hI]
  congr 1
  ext p
  rw [J_kernel,intervalIntegral.integral_of_le ht0,integral_mul_const,integral_mul_const]


end RieszChaos
