module

public import RieszChaos.ProofsB.Cut.SymComplementMoments
public import RieszChaos.ProofsB.Cut.SymMidJetsPrimitive
public import RieszChaos.ProofsB.Cut.SymMidJetsRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 650000 in
theorem cut_sym_mark_uniform (D : CutTrial) (R : ℕ→ℝ) (H : cut_sym_data D R)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hd : ∀ z∈K,(sc z).d≤2-2) {η : ℝ} (hη : 0<η) :
    ∃ Q ≥ 0,∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 D.T,
      let a := sc z
      let p := cut_sym_p D R N (a.r N) (a.h N) s
      0<a.r N ∧ a.r N≤a.h N ∧ ∃ E : Phase→Phase→ℝ,
        mthree_primitive_jets p E (2*(a.h N/a.r N)) ∧
        mthree_moment_bounds (vlasovMeasure D.g s) 2 E a N (Q*(N:ℝ)^η) := by
  exact cut_sym_complement_mark_uniform D R H hsc
    (fun z hz=>by simpa using hd z hz)
    (fun ε hε=>cut_sym_primitive_jets D R H hε) hη

variable {K : Set ℝ} {sc : ℝ→MidScales} (scData : ShellMidScaleData K sc)
    (D : CutTrial) (R : ℕ→ℝ) (H : cut_sym_data D R)
    (hd : ∀ z∈K,(sc z).d≤2-2)

include scData H hd

set_option maxHeartbeats 520000 in
/-- The base M3 rows follow from the primitive velocity jets and envelope. -/
theorem cut_sym_M3_base_of_moments : cut_sym_M3_base_rows (K := K) sc D R := by
  intro η hη
  obtain ⟨Q, hQ, h⟩ := cut_sym_mark_uniform D R H scData hd hη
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
theorem cut_sym_M3_marked_of_moments (sourceJ : Bool) :
    cut_sym_M3_marked_rows (K := K) sc D R sourceJ := by
  intro η hη
  obtain ⟨Q, hQ, h⟩ := cut_sym_mark_uniform D R H scData hd hη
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
theorem cut_sym_M3_inner_of_moments (sourceJ : Bool) :
    cut_sym_M3_inner_rows (K := K) sc D R sourceJ := by
  intro η hη
  obtain ⟨Q, hQ, h⟩ := cut_sym_mark_uniform D R H scData hd hη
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
