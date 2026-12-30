module

public import RieszChaos.ProofsB.S2.S2CondMCore

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace RieszChaos

/-- Conditional mean (2) before `eq:caps`:
`E_k M^l_{ik} ≲_* 1`, uniformly at every offset and conditionally on either
mark `ξ`. -/
theorem s2_conditional_M
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {chi : ℝ → ℝ} (hχ : SmoothCutoff chi) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase,
            predictionM row N lval (ξ.1 - z.1) (ξ.2 - z.2)
              ∂(vlasovMeasure f t)
          ≤ C * (N : ℝ) ^ η := by
  intro η hη
  obtain ⟨C0, hC00, hC0⟩ := s2_M_volume_integral_le (f := f) hbase (row := row) hrow
  refine ⟨C0 * (1 + 1 / η), mul_nonneg hC00 (by positivity), ?_⟩
  filter_upwards [hC0, eventually_ge_atTop 1] with N hN hN1
  intro lval hlval t ht ξ
  have hvol := hN lval hlval t ht ξ
  have hEq : (∫ z : Phase,
        predictionM row N lval (ξ.1 - z.1) (ξ.2 - z.2) ∂(vlasovMeasure f t))
      = ∫ z : Phase, f t z * predictionM row N lval (ξ.1 - z.1) (ξ.2 - z.2)
          ∂(volume : Measure Phase) := by
    rw [ProofsB.densityPackage_vlasov_integral hbase.toC2 ht
      (fun z : Phase => predictionM row N lval (ξ.1 - z.1) (ξ.2 - z.2))]
    simp [smul_eq_mul]
  rw [hEq]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog := Real.log_natCast_le_rpow_div N hη
  have hNpow1 : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow (by exact_mod_cast hN1) hη.le
  have hbig : 1 + Real.log (N : ℝ) ≤ (1 + 1 / η) * (N : ℝ) ^ η := by
    have hdiv : Real.log (N : ℝ) ≤ (N : ℝ) ^ η * η⁻¹ := by
      rwa [div_eq_mul_inv] at hlog
    have hpow_ge : (1 : ℝ) ≤ (N : ℝ) ^ η := hNpow1
    simp only [one_div]
    nlinarith [hdiv, hpow_ge, inv_pos.mpr hη]
  calc ∫ z : Phase, f t z * predictionM row N lval (ξ.1 - z.1) (ξ.2 - z.2)
        ∂(volume : Measure Phase)
      ≤ C0 * (1 + Real.log (N : ℝ)) := hvol
    _ ≤ C0 * ((1 + 1 / η) * (N : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_left hbig hC00
    _ = C0 * (1 + 1 / η) * (N : ℝ) ^ η := by ring

end RieszChaos
