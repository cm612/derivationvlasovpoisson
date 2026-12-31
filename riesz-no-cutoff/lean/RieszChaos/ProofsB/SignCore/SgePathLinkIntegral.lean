module

public import RieszChaos.ProofsB.SignCore.SgePathScale

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace RieszChaos.ProofsB

open G

/-- A time prefix of the force majorant is bounded by the link on the
whole prediction interval, with the scale of the actual update. -/
theorem sge_path_link_integral (e : SgePathStep) (κ' : ℝ) (hκ : 0 ≤ κ')
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (Z : Config N) {p q : Fin N} (hne : p ≠ q) {u : ℝ}
    (hu : 0 ≤ u) (huh : u ≤ signH row N)
    (hcont : ContinuousOn
      (fun t => predictionMAt row N (e.radius row N) Φ s t (Z p) (Z q))
      (Icc 0 (signH row N))) :
    e.linkScale row N * (signH row N / (N : ℝ)) *
      (∫ t in (0 : ℝ)..u, predictionMAt row N (e.radius row N) Φ s t (Z p) (Z q)) ≤
      sgeLabelWeight κ' row N Φ s Z s(p,q) := by
  have hh := (signH_pos' row hN).le
  have hl : 0 < e.radius row N := by
    cases e <;> first | exact signB_pos' row hN | exact signBPrime_pos' row hN
  have hD := (linkD_pos row hN).le
  have hf : 0 ≤ e.linkScale row N := by
    cases e
    · exact zero_le_one
    · exact inv_nonneg.mpr hD
    · exact hD
  have hI : IntervalIntegrable
      (fun t => predictionMAt row N (e.radius row N) Φ s t (Z p) (Z q))
      volume 0 (signH row N) := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hh]
  have hp : ∀ t : ℝ, 0 ≤ predictionMAt row N (e.radius row N) Φ s t (Z p) (Z q) := by
    intro t
    exact zero_le_one.trans (predictionM_ge_one row hN hl _ _)
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl hu huh (Filter.Eventually.of_forall hp) hI)
    (mul_nonneg hf (div_nonneg hh (Nat.cast_nonneg _)))).trans ?_
  rw [mul_assoc, ← show predictionH row N (e.radius row N) Φ s p q Z =
    (signH row N / (N : ℝ)) *
      ∫ t in (0 : ℝ)..(signH row N), predictionMAt row N (e.radius row N) Φ s t (Z p) (Z q) from rfl]
  exact sge_path_scale_link e κ' hκ row hN Φ s Z hne

#print axioms sge_path_link_integral

end RieszChaos.ProofsB
