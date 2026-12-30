module

public import RieszChaos.ProofsB.Cut.CutRegularity
public import RieszChaos.ProofsB.Cut.CutSwitchMeas
public import RieszChaos.ProofsB.Sign.SignSwitchGeom

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped BigOperators

/-- Extend the time gate constantly to negative arguments, without changing
any switch or prediction evaluated on the integration window. -/
noncomputable def cutLClamped (χ : ℝ → ℝ) (row : ScalesRow) {N : ℕ}
    (L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ)
    (s : ℝ) (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  (1 - (1 - smoothExtend χ (u / (20 * signm row N))) * cutSwitch χ row i j Z) *
    L s i j u Z

theorem cut_L_clamped_eq {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ)
    (s : ℝ) (i j : Fin N) {u : ℝ} (hu : 0 ≤ u) (Z : Config N) :
    cutLClamped χ row L s i j u Z = cutL χ row L s i j u Z := by
  unfold cutLClamped cutL cutEta
  rw [smoothExtend_eq_chi_of_nonneg hχ
    (div_nonneg hu (mul_nonneg (by norm_num) (signm_pos row hN).le))]

theorem cut_meas_L_clamped {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ} (i j : Fin N)
    (hL : Measurable (fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2)) :
    Measurable (fun p : (ℝ × Config N) × ℝ => cutLClamped χ row L p.1.1 i j p.2 p.1.2) := by
  have he : Measurable (fun u : ℝ => 1 - smoothExtend χ (u / (20 * signm row N))) :=
    measurable_const.sub ((contDiff_smoothExtend hχ).continuous.measurable.comp
      (measurable_id.div_const _))
  have hS : Measurable (fun p : (ℝ × Config N) × ℝ => cutSwitch χ row i j p.1.2) :=
    (cut_meas_switch hχ row hN i j).comp (measurable_snd.comp measurable_fst)
  exact (measurable_const.sub ((he.comp measurable_snd).mul hS)).mul hL

theorem cut_P_clamped_eq {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ) :
    cutP row (cutLClamped χ row L) = cutP row (cutL χ row L) := by
  funext s Z
  unfold cutP
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (signH_pos row hN).le] at hu
  exact congrArg (fun v => (1 - u / signH row N) * v)
    (cut_L_clamped_eq hχ row hN L s i j hu.1 Z)

theorem cut_A_clamped_eq {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ) :
    cutA row (cutLClamped χ row L) = cutA row (cutL χ row L) := by
  funext s Z
  unfold cutA
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (signH_pos row hN).le] at hu
  exact cut_L_clamped_eq hχ row hN L s i j hu.1 Z

theorem cut_meas_P_of_smoothCutoff {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ}
    (hL : ∀ i j, Measurable (fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2)) :
    Measurable (Function.uncurry (cutP row (cutL χ row L))) := by
  rw [← cut_P_clamped_eq hχ row hN L]
  exact cut_measurable_P (signH_pos row hN).le
    (fun i j => cut_meas_L_clamped hχ row hN i j (hL i j))

theorem cut_meas_A_of_smoothCutoff {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ}
    (hL : ∀ i j, Measurable (fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2)) :
    Measurable (Function.uncurry (cutA row (cutL χ row L))) := by
  rw [← cut_A_clamped_eq hχ row hN L]
  exact cut_measurable_A (signH_pos row hN).le
    (fun i j => cut_meas_L_clamped hχ row hN i j (hL i j))

end RieszChaos.ProofsB
