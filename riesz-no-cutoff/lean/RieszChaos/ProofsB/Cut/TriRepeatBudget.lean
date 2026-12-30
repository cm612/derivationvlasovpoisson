module

public import RieszChaos.ProofsB.Cut.TriRepeatMass
public import RieszChaos.ProofsB.Cut.TriScaleBudget

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- The repeated-visit contribution keeps the exact exponent
`3/(1+p)` after taking the volume of its relative-speed ball. -/
theorem cut_tri_repeated_budget {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (ν : Measure Pos) (hν : ν ≤ volume) (v : Pos)
    {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    let p := predictionP row
    let r := 4 * A * (signRstar row N / signm row N + signH row N ^ 2) +
      (L * (signB row N / signm row N)) ^ (1 / (1 + p))
    (∫⁻ W : Pos, (Metric.closedBall v r).indicator (fun _ => (1 : ℝ≥0∞)) W ∂ν) ≤
      ENNReal.ofReal (270 * ((4 * A)^3 + L ^ (3 / (1 + p))) * cut_tri_scale row N) := by
  intro p r
  let R := signRstar row N
  let h := signH row N
  let m := signm row N
  let b := signB row N
  let θ := predictionTheta row N b
  let q := 3 / (1 + p)
  have hR : 0 ≤ R := (signRstar_pos row hN).le
  have hh : h ∈ Icc (0 : ℝ) 1 := ⟨(signH_pos row hN).le,signH_le_one hrow hN⟩
  have hm : 0 < m := signm_pos row hN
  have hb : 0 < b := signB_pos row hN
  have hθ : 0 < θ := predictionTheta_pos row hN hb
  have hbm : 0 ≤ b / m := div_nonneg hb.le hm.le
  refine (cut_tri_repeated_mass ν hν v hh hR hm (cut_tri_Rstar_le_m hrow hN) hA
    (mul_nonneg hL hbm)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  change 270 * ((4 * A) ^ 3 * ((R/m)^2 + h^4) + (L * (b/m)) ^ q) ≤ _
  rw [Real.mul_rpow hL hbm]
  have h₁ : (R / m)^2 + h^4 ≤ cut_tri_scale row N := by
    have hk := Real.rpow_nonneg hbm q
    have hq : 0 ≤ b ^ 2 * θ ^ (3 - 4 * p) / m ^ 2 := by positivity
    change (R / m) ^ 2 + h ^ 4 ≤ h ^ 4 + (R / m) ^ 2 + _ + (b / m) ^ q
    linarith only [hk, hq]
  have h₂ : (b/m) ^ q ≤ cut_tri_scale row N := by
    have hq : 0 ≤ b ^ 2 * θ ^ (3 - 4 * p) / m ^ 2 := by positivity
    change (b/m) ^ q ≤ h ^ 4 + (R / m) ^ 2 + _ + (b / m) ^ q
    linarith only [hq, pow_nonneg hh.1 4, sq_nonneg (R/m)]
  have h₁' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (4 * A)^3 by positivity)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hL q)
  nlinarith only [h₁', h₂']

end RieszChaos.ProofsB
