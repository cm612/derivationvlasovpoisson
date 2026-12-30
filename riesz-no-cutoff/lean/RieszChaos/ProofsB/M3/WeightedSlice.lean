module

public import RieszChaos.ProofsB.M3.WeightedAux

/-! # One-time weighted shell rows -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 400000 in
theorem mthree_weighted_slice {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ D M : ℝ, 0 ≤ D ∧ 0 ≤ M ∧
      ∀ (C r h s u : ℝ), 0 ≤ C → 0 < r → r ≤ h → h ≤ H → s ∈ Icc (0 : ℝ) T →
        u ∈ Icc (0 : ℝ) h → ∀ (x : Phase) (ζ : Pos),
        (∫⁻ y, ENNReal.ofReal (varSupGradBound α C r Φ s x y u *
            ‖rieszKernel α (position y - ζ)‖) ∂vlasovMeasure f s) ≤
          ENNReal.ofReal (C * r ^ (2 - α) *
            (D * (r + u) ^ (-1 : ℝ) + M * (r + u))) := by
  obtain ⟨J, hJ, D, hD, hj⟩ := shl_M2_weighted (χ := fun _ => 0) (d := 0)
    hα.1 hα2 le_rfl (by linarith) (by norm_num) hf hΦ
  obtain ⟨M, hM, hm⟩ := varSup_aux_row hf hα
  refine ⟨min J 1, lt_min hJ (by norm_num), min_le_right _ _, D, M, hD, hM, ?_⟩
  intro C r h s u hC hr hrh hh hs hu x ζ
  have hrupos : 0 < r + u := add_pos_of_pos_of_nonneg hr hu.1
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hsu : s + u ∈ profileTimeInterval T := ⟨by linarith [hs.1, hu.1],
    by linarith [hs.2, hu.2, hh.trans (min_le_right J 1)]⟩
  let W (y : Phase) := ‖rieszKernel α (position y - ζ)‖
  have hW : Measurable W :=
    ((pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_const)).norm
  obtain ⟨hi, hI⟩ := hm s hs' ζ
  have hWint : (∫⁻ y, ENNReal.ofReal (W y) ∂vlasovMeasure f s) ≤ ENNReal.ofReal M := by
    dsimp [W, position]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hI
  let A : Set Phase := {y | ‖position (Φ (s + u) s x) - position (Φ (s + u) s y)‖ ≤ 2 * r}
  have hA : MeasurableSet A := measurableSet_le
    (continuous_const.sub (continuous_fst.comp
      (flow_two_time_continuous hΦ hs' hsu))).norm.measurable measurable_const
  have hvisit : (∫⁻ y, ENNReal.ofReal (A.indicator W y) ∂vlasovMeasure f s) ≤
      ENNReal.ofReal (D * r ^ 3 * (r + u) ^ (-2 : ℝ)) := by
    simpa only [add_zero] using
      hj r h s u hr hrh (hr.trans_le hrh) (hh.trans (min_le_left _ _)) hs hu.1 hu.2 ζ x
  refine (mthree_weighted_row hA hW (fun _ => norm_nonneg _)
    (mul_nonneg hC hrupos.le) (by positivity : 0 ≤ r ^ (-1 - α))
    (by positivity : 0 ≤ r ^ (2 - α)) hvisit hWint (by positivity) hM).trans ?_
  have hrExp : r ^ (-1 - α) * r ^ 3 = r ^ (2 - α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  have hruExp : (r + u) * (r + u) ^ (-2 : ℝ) = (r + u) ^ (-1 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one hrupos.ne']
    norm_num
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C * D * ((r + u) * (r + u) ^ (-2 : ℝ)) * (r ^ (-1 - α) * r ^ 3) +
          C * (r + u) * r ^ (2 - α) * M := by ring
    _ ≤ C * r ^ (2 - α) * (D * (r + u) ^ (-1 : ℝ) + M * (r + u)) := by
      rw [hrExp, hruExp]
      exact le_of_eq (by ring)

end RieszChaos.ProofsB
