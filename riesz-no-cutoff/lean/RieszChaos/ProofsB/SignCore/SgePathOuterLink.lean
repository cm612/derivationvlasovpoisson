module

public import RieszChaos.ProofsB.SignCore.SgePathOuter
public import RieszChaos.ProofsB.SignCore.SgePathLinkIntegral

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace RieszChaos.ProofsB

open G

/-- Time-dependent derivative cost of a single two-input force. -/
noncomputable def sgePathOuterCost (e : SgePathStep) (row : ScalesRow) (N : ℕ)
    (A : ℝ) (M : ℝ) : ℝ :=
  (A * e.outputScale row N) * (e.linkScale row N * (signBPrime row N / (N : ℝ))) * M

/-- The pointwise one-summand derivative estimate, with the input scale
from the preceding iterates and the output scale from the current update. -/
theorem sge_path_outer_link (e : SgePathStep) {α : ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N j M : ℕ}
    (hN : 1 ≤ N) (hj : 1 ≤ j) (hjM : j ≤ M)
    (D : PredictionScaledForceDerivInput α χ row N (e.radius row N) M)
    (hG : ContDiff ℝ j (scaledPredictionQ α χ row N (e.radius row N) (signBPrime row N) (signH row N)))
    (z : Phase × Phase) {A K M₀ : ℝ} (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀)
    (hA : D.C j * (2 : ℝ)^j * K ≤ A)
    (hM : predictionMScaled row N (e.radius row N) (signBPrime row N) (signH row N)
      (z.1 - z.2) ≤ K * M₀) :
    ‖iteratedFDeriv ℝ j
      (sgePathOuter α χ row N (e.radius row N) (signBPrime row N) (signH row N)) z‖ *
        (e.inputScale row N)^j ≤ sgePathOuterCost e row N A M₀ := by
  let b := signBPrime row N
  let h := signH row N
  let l := e.radius row N
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos' row hN
  have hl : 0 < l := by cases e <;> first | exact signB_pos' row hN | exact signBPrime_pos' row hN
  have hD : 0 ≤ linkD row N := (linkD_pos row hN).le
  have hL : 0 ≤ e.inputScale row N := by cases e <;> first | exact zero_le_one | exact hD
  have hR := pow_nonneg (div_nonneg hb.le hl.le) (j - 1)
  have hC0 := D.C_nonneg j
  have hcoef : 0 ≤ D.C j * (b / l)^(j-1) * h := by positivity
  have hbn := sge_path_outer_deriv hb hh hG z
  have hQ := (D.deriv j hj hjM (z.1 - z.2)).trans (mul_le_mul_of_nonneg_left hM hcoef)
  have hin : 0 ≤ (e.inputScale row N)^j := pow_nonneg hL _
  refine (mul_le_mul_of_nonneg_right hbn hin).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by positivity)) (by positivity)) hin).trans ?_
  change (b / h / (N : ℝ) * (D.C j * (b / l)^(j-1) * h * (K * M₀)) * 2^j) *
    (e.inputScale row N)^j ≤ _
  have heq : (b / h / (N : ℝ) * (D.C j * (b / l)^(j-1) * h * (K * M₀)) * 2^j) *
      (e.inputScale row N)^j =
      (D.C j * 2^j * K) * (((b / l)^(j-1) * (e.inputScale row N)^j) * (b / (N : ℝ)) * M₀) := by
    field_simp [hh.ne']
    <;> ring
  rw [heq]
  have hscale := sge_path_scale_deriv e row hrow hN hj
  have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale
    (div_nonneg hb.le (Nat.cast_nonneg N))) hM₀
  have hpos : 0 ≤ (((b / l)^(j-1) * (e.inputScale row N)^j) * (b / (N : ℝ)) * M₀) := by
    positivity
  refine (mul_le_mul hA hz hpos (le_trans (by positivity : 0 ≤ D.C j * 2^j * K) hA)).trans_eq ?_
  unfold sgePathOuterCost
  change _ = (A * e.outputScale row N) * (e.linkScale row N * (b / (N : ℝ))) * M₀
  ring

/-- Integrating the pointwise cost pays the same persistent edge for each update. -/
theorem sge_path_outer_cost_integral (e : SgePathStep) (κ' : ℝ) (hκ : 0 ≤ κ')
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (Z : Config N) {p q : Fin N} (hne : p ≠ q) {u A : ℝ}
    (hA : 0 ≤ A) (hu : 0 ≤ u) (huh : u ≤ signH row N)
    (hc : ContinuousOn (fun t => predictionMAt row N (e.radius row N) Φ s t (Z p) (Z q))
      (Icc 0 (signH row N))) :
    (signH row N / signBPrime row N) *
      (∫ t in (0 : ℝ)..u, sgePathOuterCost e row N A
        (predictionMAt row N (e.radius row N) Φ s t (Z p) (Z q))) ≤
      (A * e.outputScale row N) * sgeLabelWeight κ' row N Φ s Z s(p,q) := by
  have hb := (signBPrime_pos' row hN).ne'
  have hOut : 0 ≤ e.outputScale row N := by
    cases e <;> first | exact zero_le_one | exact (linkD_pos row hN).le
  simp only [sgePathOuterCost, intervalIntegral.integral_const_mul]
  calc
    _ = (A * e.outputScale row N) *
        (e.linkScale row N * (signH row N / (N : ℝ)) *
          ∫ t in (0 : ℝ)..u, predictionMAt row N (e.radius row N) Φ s t (Z p) (Z q)) := by
      field_simp [hb]
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sge_path_link_integral e κ' hκ row hN Φ s Z hne hu huh hc) (mul_nonneg hA hOut)

#print axioms sge_path_outer_link
#print axioms sge_path_outer_cost_integral

end RieszChaos.ProofsB
