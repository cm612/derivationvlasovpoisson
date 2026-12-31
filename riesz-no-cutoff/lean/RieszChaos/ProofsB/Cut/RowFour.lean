module

public import RieszChaos.ProofsB.Cut.RowPositive

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_row_four {x y z t u : ℝ} (h : |t| ≤ u) :
    |x - (y + z) + t|^64 ≤ (2^63:ℝ)^2 * ((|x|^64 + u^64) + (|y|^64 + |z|^64)) := by
  have hu := (abs_nonneg t).trans h
  have h' : |x - (y + z) + t| ≤ (|x|+u) + (|y|+|z|) := by
    rw [show x - (y+z) + t = x+t-(y+z) by ring]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add le_rfl h)) (abs_add_le _ _))
  refine (pow_le_pow_left₀ (abs_nonneg _) h' 64).trans ?_
  refine (add_pow_le (by positivity) (by positivity) 64).trans ?_
  rw [sq,mul_assoc, mul_add (2^63:ℝ) (_ + _) (_ + _)]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_pow_le (abs_nonneg x) hu 64)
    (add_pow_le (abs_nonneg y) (abs_nonneg z) 64)) (by positivity)

set_option maxHeartbeats 500000 in
theorem cut_row_norm {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    (h : ∀ x, |f x|^64 ≤ g x) {C η : ℝ} (hc : 0 ≤ C) {N : ℕ} (hn : 1 ≤ N)
    (hb : (∫ x, g x ∂μ) ≤ C * (N:ℝ)^(64*η) * (N:ℝ)^(-192/100:ℝ)) :
    eLpNorm f 64 μ ≤ ENNReal.ofReal (C ^ (1/64:ℝ) * (N:ℝ)^η * (N:ℝ)^(-3/100:ℝ)) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hn' (x : X) : 0 ≤ g x := (by positivity : 0 ≤ |f x|^64).trans (h x)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  have he : (64:ℝ≥0∞).toReal = ((64:ℕ):ℝ) := by norm_num
  rw [he]
  simp_rw [ENNReal.rpow_natCast,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _)]
  have hi := ENNReal.ofReal_le_ofReal hb
  rw [ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hn')] at hi
  refine (ENNReal.rpow_le_rpow ((lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
    (h x))).trans hi) (by positivity : (0:ℝ) ≤ 1/((64:ℕ):ℝ))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),Real.mul_rpow
    (by positivity) (by positivity),Real.mul_rpow hc (by positivity),
    ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le]
  norm_num
  ring_nf

end RieszChaos.ProofsB
