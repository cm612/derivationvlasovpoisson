module
public import RieszChaos.ProofsB.Cut.PathBallistic

public import RieszChaos.ProofsB.Cut.RepRowApply
public import RieszChaos.ProofsB.S5.Local.S5LocalRateArith

@[expose] public section

namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function
open scoped Topology ENNReal

theorem cut_path_position_increment {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (hf : SgcPath α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 (signH row N),
      ∀ z z' : Phase, velocity z = velocity z' →
      ‖position (independentPath flow.Φ s u z) - position (independentPath flow.Φ s u z') -
        (position z - position z')‖ ≤ (1/2 : ℝ) * ‖position z - position z'‖ := by
  obtain ⟨K, hK, hrem⟩ := cut_path_independent_remainder hf flow.characteristic hf.hT.le
  have hh : (0 : ℝ) < row.h := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signH row N) atTop (𝓝 0) := by
    simpa only [signH, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hh).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Tendsto (fun N : ℕ => K * signH row N ^ 2) atTop (𝓝 0) := by
    simpa using (hlim.pow 2).const_mul K
  filter_upwards [hlim'.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop (1 : ℕ)] with N hsmall hN
  intro s hs u hu z z' hv
  have h := hrem s hs u ⟨hu.1, hu.2.trans (signH_le_one hrow hN)⟩ z z'
  simp only [hv, sub_self, smul_zero, add_zero, norm_zero, mul_zero] at h
  refine h.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 2) hK).trans hsmall

end RieszChaos.ProofsB
