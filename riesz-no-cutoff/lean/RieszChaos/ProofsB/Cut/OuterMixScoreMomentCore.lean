module

public import RieszChaos.ProofsB.IndCMom

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory CoulombCutoff
open scoped ENNReal

set_option maxHeartbeats 520000 in
theorem cut_outer_mix_moment_core (l : ℕ) (hl : 1 ≤ l) :
    ∃ C > 0, ∀ {f : ℝ → Phase → ℝ} {s : ℝ} [IsProbabilityMeasure (vlasovMeasure f s)]
      {N : ℕ}, 1 ≤ N → ∀ {P : Phase → Phase → ℝ},
      Measurable (Function.uncurry P) → (∀ z w, P z w = P w z) →
      IsSeparatelyCentred (vlasovMeasure f s) P →
      ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ z, (∫⁻ w, ENNReal.ofReal (P z w ^ 2) ∂vlasovMeasure f s) ≤ ENNReal.ofReal (A^2)) →
      (∀ z w, |P z w| ≤ B) →
      eLpNorm (pairKernelAverage P) (ENNReal.ofReal (2*(l:ℝ))) (productLaw f s N) ≤
        ENNReal.ofReal (C*(A+(N:ℝ)⁻¹*B)) := by
  obtain ⟨C,hC,HC⟩ := mic_graph_moment_pairKernel l hl
  refine ⟨C,hC,?_⟩
  intro f s hμ N hN P hPm hsym hc A B hA hB hrow hsup
  let μ := vlasovMeasure f s
  have hr : rowNorm μ P ≤ ENNReal.ofReal A := by
    unfold rowNorm
    exact iSup_le fun z => indc_eLpNorm_two_le μ _ hA
      (hPm.comp (measurable_prodMk_left (x := z))).aestronglyMeasurable (hrow z)
  have hb : supNorm P ≤ ENNReal.ofReal B := by
    unfold supNorm
    refine iSup₂_le fun z w => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hsup z w)
  have hn : (0:ℝ) ≤ (N:ℝ)⁻¹ := by positivity
  refine (HC f s N hN P hPm hsym hc.1).trans ?_
  refine (mul_le_mul' le_rfl (add_le_add hr (mul_le_mul' le_rfl hb))).trans_eq ?_
  rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_add hA (mul_nonneg hn hB),ENNReal.ofReal_mul hn]

end RieszChaos.ProofsB
