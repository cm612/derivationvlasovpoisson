module

public import RieszChaos.ProofsB.SignCore.SgeWeightLabel
public import RieszChaos.ProofsB.S4.S4Scales

@[expose] public section

namespace RieszChaos.ProofsB

open G

/-- The three uses of the update in the predictor. -/
inductive SgePathStep
  | coarse
  | fine
  | tested

noncomputable def SgePathStep.radius : SgePathStep → ScalesRow → ℕ → ℝ
  | .fine, row, N => signBPrime row N
  | _, row, N => signB row N

noncomputable def SgePathStep.inputScale : SgePathStep → ScalesRow → ℕ → ℝ
  | .tested, row, N => linkD row N
  | _, _, _ => 1

noncomputable def SgePathStep.outputScale : SgePathStep → ScalesRow → ℕ → ℝ
  | .fine, row, N => linkD row N
  | _, _, _ => 1

noncomputable def SgePathStep.linkScale : SgePathStep → ScalesRow → ℕ → ℝ
  | .fine, row, N => (linkD row N)⁻¹
  | .coarse, _, _ => 1
  | .tested, row, N => linkD row N

/-- The force derivative factor is paid by the output scale and the corresponding link. -/
theorem sge_path_scale_deriv (e : SgePathStep) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) :
    (signBPrime row N / e.radius row N) ^ (j - 1) * (e.inputScale row N)^j ≤
      e.outputScale row N * e.linkScale row N := by
  cases e with
  | coarse =>
      simp only [SgePathStep.radius, SgePathStep.inputScale, SgePathStep.outputScale,
        SgePathStep.linkScale, one_pow, mul_one]
      exact pow_le_one₀ (div_nonneg (signBPrime_pos' row hN).le (signB_pos' row hN).le)
        ((div_le_one (signB_pos' row hN)).mpr (signBPrime_le_signB_le_signH row hrow hN).1)
  | fine =>
      have hb := (signBPrime_pos' row hN).ne'
      have hD := (linkD_pos row hN).ne'
      simp [SgePathStep.radius, SgePathStep.inputScale, SgePathStep.outputScale,
        SgePathStep.linkScale, hb, hD]
  | tested =>
      simpa [SgePathStep.radius, SgePathStep.inputScale,
        SgePathStep.outputScale, SgePathStep.linkScale, linkD] using
        deriv_weight_absorption_fine row hrow hN hj

/-- The normalized link of each update is controlled by the common symmetric weight. -/
theorem sge_path_scale_link (e : SgePathStep) (κ' : ℝ) (hκ : 0 ≤ κ')
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (Z : Config N) {p q : Fin N} (hne : p ≠ q) :
    e.linkScale row N * predictionH row N (e.radius row N) Φ s p q Z ≤
      sgeLabelWeight κ' row N Φ s Z s(p,q) := by
  obtain ⟨hc, hf, ht⟩ := sge_labelWeight_terms κ' hκ row hN Φ s Z hne
  cases e with
  | coarse =>
      simpa [SgePathStep.linkScale, SgePathStep.radius, linkH] using hc
  | fine =>
      simpa [SgePathStep.linkScale, SgePathStep.radius, linkHPrime,
        div_eq_mul_inv, mul_comm] using hf
  | tested =>
      simpa [SgePathStep.linkScale, SgePathStep.radius, linkH] using ht

#print axioms sge_path_scale_deriv
#print axioms sge_path_scale_link

end RieszChaos.ProofsB
