module

public import RieszChaos.ProofsB.M3.MarkLift
public import RieszChaos.ProofsB.M3.MarkUniform
public import RieszChaos.ProofsB.Mid.MidResidualM3Data

@[expose] public section

namespace RieszChaos.ProofsB
set_option synthInstance.maxSize 256
set_option maxSynthPendingDepth 8

open Filter MeasureTheory Set
open scoped ENNReal

variable {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    (hp : ∃ C ≥ 0, ∀ r h s, 0 < r → r ≤ h → h ≤ 1 → s ∈ Icc 0 T →
      mthree_primitive_jets (shlP T h α χ r f Φ s)
        (mthree_moment_envelope α C r h Φ s) (2 * (h/r)))

include scData hf hα hα2 hd hχ hΦ hp

set_option maxHeartbeats 520000 in
/-- The base M3 rows follow from the primitive velocity jets and envelope. -/
theorem mthree_base_conditional : MidBaseM3Rows (K := K) sc α T f Φ χ := by
  intro η hη
  obtain ⟨Q, hQ, h⟩ := mthree_mark_uniform_conditional scData hf hα hα2 hd hχ hΦ hp hη
  refine ⟨4 * Q, by positivity, h.mono ?_⟩
  intro N hN z hz s hs
  obtain ⟨hr, hrh, E, hjets, hrows⟩ := hN z hz s hs
  have hQ' : 0 ≤ Q * (N : ℝ) ^ η := by positivity
  obtain ⟨hgC, hgm, hHm, hMm, ⟨B,D,hB,hD,hgb,hHb,hMb⟩, hj⟩ :=
    mthree_mark_lift_conditional hjets hrows hQ' hr (hr.le.trans hrh)
    (ContinuousLinearMap.id ℝ (Pos →L[ℝ] ℝ)) ContinuousLinearMap.norm_id_le false
  simp only [ContinuousLinearMap.id_apply] at hgC hHm hHb hj
  simp only [mthree_primitiveG_eq_marked]
  refine ⟨fun x j => (hgC x j).of_le (by norm_num), hHm, ⟨B,hB,hHb⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using hj.grad_square
  · simpa only [mul_assoc] using hj.hess_square
  · simpa only [mul_assoc] using hj.hess_column
  · simpa only [mul_assoc] using hj.grad_mass
  · simpa only [mul_assoc] using hj.grad_weighted

set_option maxHeartbeats 520000 in
/-- Both marked M3 rows follow from the primitive velocity jets and envelope. -/
theorem mthree_marked_conditional (sourceJ : Bool) :
    MidMarkedM3Rows (K := K) sc α T f Φ χ sourceJ := by
  intro η hη
  obtain ⟨Q, hQ, h⟩ := mthree_mark_uniform_conditional scData hf hα hα2 hd hχ hΦ hp hη
  refine ⟨4 * Q, by positivity, h.mono ?_⟩
  intro N hN z hz s hs
  obtain ⟨hr, hrh, E, hjets, hrows⟩ := hN z hz s hs
  have hQ' : 0 ≤ Q * (N : ℝ) ^ η := by positivity
  obtain ⟨hgC, hgm, hHm, hMm, ⟨B,D,hB,hD,hgb,hHb,hMb⟩, hj⟩ :=
    mthree_mark_lift_conditional hjets hrows hQ' hr (hr.le.trans hrh)
    (ContinuousLinearMap.id ℝ (Pos →L[ℝ] ℝ)) ContinuousLinearMap.norm_id_le sourceJ
  simp only [ContinuousLinearMap.id_apply] at hgC hgm hHm hHb hj
  refine ⟨hgm, fun x j => (hgC x j).of_le (by norm_num), hHm, ⟨B,hB,hHb⟩, ?_, ?_⟩
  · simpa only [mul_assoc] using hj.hess_mass
  · simpa only [mul_assoc] using hj.hess_weighted

set_option maxHeartbeats 520000 in
/-- The inner vector rows follow from the three primitive velocity jets. -/
theorem mthree_inner_conditional (sourceJ : Bool) :
    MidInnerM3Rows (K := K) sc α T f Φ χ sourceJ := by
  intro η hη
  obtain ⟨Q, hQ, h⟩ := mthree_mark_uniform_conditional scData hf hα hα2 hd hχ hΦ hp hη
  refine ⟨4 * Q, by positivity, h.mono ?_⟩
  intro N hN z hz s hs
  obtain ⟨hr, hrh, E, hjets, hrows⟩ := hN z hz s hs
  have hQ' : 0 ≤ Q * (N : ℝ) ^ η := by positivity
  have hR : ‖midRieszCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro D
    rw [mid_riesz_norm, one_mul]
  obtain ⟨hgC, hgm, hHm, hMm, ⟨B,D,hB,hD,hgb,hHb,hMb⟩, hj⟩ :=
    mthree_mark_lift_conditional hjets hrows hQ' hr (hr.le.trans hrh)
    midRieszCLM hR sourceJ
  refine ⟨hgm, hgC, hHm, hMm, ⟨D,hD,hMb⟩, ?_, ?_⟩
  · simpa only [mul_assoc] using hj.hess_mass
  · simpa only [mul_assoc] using hj.third_mass

end RieszChaos.ProofsB
