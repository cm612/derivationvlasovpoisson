module

public import RieszChaos.ProofsB.Cut.DiscardScale
public import RieszChaos.ProofsB.S11Defs

@[expose] public section
namespace RieszChaos.ProofsB

/-- Both contributions to the initial source norm fit below the exponent
used in the truncation argument. -/
theorem cut_source_scale (row : ScalesRow) (hr : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    let d := (row.d : ℝ)
    (N : ℝ) * signRstar row N ^ (1 + d) ≤ (N : ℝ) ^ ((49 : ℝ) / 100) ∧
    signA row N ^ (-1 / 2 + d) ≤ (N : ℝ) ^ ((49 : ℝ) / 100) := by
  intro d
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  change (N : ℝ) * ((N : ℝ) ^ (-(row.Rstar : ℝ))) ^ (1 + d) ≤ _ ∧
    ((N : ℝ) ^ (-(row.a : ℝ))) ^ (-1 / 2 + d) ≤ _
  have he (p : ℝ) : (N : ℝ) * (N : ℝ)^p = (N : ℝ)^(1+p) := by
    rw [Real.rpow_add hp, Real.rpow_one]
  rw [← Real.rpow_mul hp.le, he, ← Real.rpow_mul hp.le]
  refine ⟨Real.rpow_le_rpow_of_exponent_le hn ?_, Real.rpow_le_rpow_of_exponent_le hn ?_⟩
  all_goals
    unfold d
    rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- The deterministic constant projection has room for the prescribed gain
on both rows. -/
theorem cut_discard_constant_power (row : ScalesRow) (hr : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * signRstar row N ^ 2 ≤
      (N : ℝ) ^ (cut_budget_exponent row - 1 / 125) := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  have he (p : ℝ) : (N : ℝ) * (N : ℝ)^p = (N : ℝ)^(1+p) := by
    rw [Real.rpow_add hp, Real.rpow_one]
  unfold signRstar lengthScale
  rw [← Real.rpow_mul_natCast hp.le, he]
  apply Real.rpow_le_rpow_of_exponent_le hn
  rcases hr with rfl | rfl <;>
    norm_num [cut_budget_exponent, scalesRowSubcritical, scalesRowCoulomb, coulombOmega]

end RieszChaos.ProofsB
