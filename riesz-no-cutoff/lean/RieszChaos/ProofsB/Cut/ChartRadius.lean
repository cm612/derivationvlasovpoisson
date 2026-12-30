module

public import RieszChaos.ProofsB.Cut.RepRowLocalScales
public import RieszChaos.ProofsB.S5.RadiusOne.RadiusOneArith

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

theorem cut_chart_radius (row : ScalesRow) (hrow : IsSignScaleRow row) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      let b := signBPrime row N
      let B := signB row N
      let e := 2 * (B/b) * predictionTarget row N 0
      let d := 2 * predictionTarget row N 1
      36 * M * predictionTarget row N 0 ≤ 1 ∧
      4 * e ≤ 1/2 ∧
      ∀ δ : ℝ, δ ≤ 2 → b * (e+d+δ) * (predictionP row + 1) ≤ B / 2 := by
  have hd : (row.d:ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical,scalesRowCoulomb]
  have hp := predictionP_pos_s1 hd
  filter_upwards [cut_repeat_eventually_local_smallness_bundle row hrow (M := M) zero_le_one,
    cut_repeat_eventually_local_smallness_bundle row hrow (M := 1) zero_le_one,
    M2RadiusOne.eventually_signBPrime_mul_le_div row hrow
      (show 0 ≤ 2 * (predictionP row + 1) by positivity) (show (0:ℝ) < 4 by norm_num),
    eventually_ge_atTop (1:ℕ)] with N h g h' hn
  intro b B e d
  have h0 : 18 * e ≤ 1 := by simpa only [e,B,b,one_mul,mul_one] using g.2.2.1
  refine ⟨by simpa only [mul_one] using h.1,by linarith,?_⟩
  intro δ hδ
  have hh : b * (e+d) * (predictionP row + 1) ≤ B/4 := by
    simpa only [b,e,d,B,one_mul] using h.2.2.2.2.2.2.2
  have hb : 0 < b := lengthScale_pos _ hn
  have hj : b * δ * (predictionP row + 1) ≤ B / 4 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ (by positivity)) hb.le).trans h'
  linarith

end RieszChaos.ProofsB
