module
public import RieszChaos.ProofsB.Cut.SwcSgcCloseness
public import RieszChaos.ProofsB.Cut.PathRelative

public import RieszChaos.ProofsB.Cut.ChartStep
public import RieszChaos.ProofsB.Cut.ChartRadius

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

set_option maxHeartbeats 610000 in
/-- A near pair of initial positions with the same velocity and background.
The estimate is relative to their actual distance even for arbitrarily
close arguments, uniformly over the full number of Picard iterations. -/
theorem cut_path_picard {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d:ℝ) ≤ 2-α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
    ∀ (i j : Fin N) (Z W : Config N), i ≠ j →
    PredictionGoodRow 1 α T f χ row flow s N Z →
    PredictionGoodRow 1 α T f χ row flow s N W →
    (∀ k ∈ predictionIndexSet i j, Z k = W k) → velocity (Z j) = velocity (W j) →
    let x := position (Z j) - position (W j)
    let P := fun A t r => testedPath α χ row flow.Φ n s N i j j t r A
    ‖x‖ ≤ signBPrime row N → ∀ u ∈ Icc 0 (signH row N),
      ‖position (P Z n u) - position (P W n u) - x‖ ≤ ‖x‖ / 2 := by
  let M := forceOrderOneMajorant α χ hχ row
  have hd1 : (row.d:ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical,scalesRowCoulomb]
  filter_upwards [cut_swc_sgc_all_closeness_row flow hα hf hχ hrow hd,
    cut_path_independent_lip flow hf row hrow,cut_chart_radius row hrow M,
    eventually_ge_atTop (1:ℕ)] with N he hi hr hn
  intro s hs n hpos i j Z W hij hz hw hfix hv x P hx
  let b := signBPrime row N
  let h := signH row N
  let D := ‖x‖ / b
  let Q := orderOneForceDerivInputSignB hα hχ row hrow hd1 hd hn
  have hb : 0 < b := lengthScale_pos _ hn
  have hh : 0 < h := lengthScale_pos _ hn
  have hD : 0 ≤ D := by unfold D; positivity
  have hD1 : D ≤ 1 := (div_le_one hb).mpr hx
  have hq : Q.C 1 = M := (orderOneForceDerivInputs_C_one hα hχ row hrow hd1 hd hn).1
  have hscale : 9 * Q.C 1 * predictionTarget row N 0 * (2*D) ≤ D/2 := by
    rw [hq]
    linarith only [mul_le_mul_of_nonneg_right hr.1 hD]
  have hZ := he s hs n hpos i j Z hij hz
  have hW := he s hs n hpos i j W hij hw
  have hinit : ‖scalePhase b h (Z j - W j)‖ = D := by
    rw [norm_scalePhase_eq hb hh]
    change max D (h/b * ‖velocity (Z j) - velocity (W j)‖) = _
    rw [hv, sub_self, norm_zero, mul_zero, max_eq_left hD]
  let A := fun t : ℕ => ∀ r ∈ Icc 0 h,
    ‖scalePhase b h (P Z t r - P W t r)‖ ≤ 2*D
  have hstep (t : ℕ) (ht : t ≤ n) (hprev : A t) (u : ℝ) (hu : u ∈ Icc 0 h) :
      ‖scalePhase b h (P Z (t+1) u - P W (t+1) u - (Z j - W j))‖ ≤ D/2 := by
    have htZ := hZ.1 j (Or.inr rfl) t ht
    have htW := hW.1 j (Or.inr rfl) t ht
    exact (cut_chart_step flow hχ hrow hd1 hn hs hz Q hij hfix hv n t
      (δ := 2*D) (by positivity) (hr.2.2 _ (by linarith))
      htZ.2 htW.2 hZ.2.2.2 htZ.1 hZ.2.2.1 hprev u hu).trans hscale
  have hA (t : ℕ) (ht : t ≤ n) : A t := by
    induction t with
    | zero =>
      intro r hru
      exact hi s hs r hru _ _ hv
    | succ t ih =>
      intro r hru
      have H := hstep t (by omega) (ih (by omega)) r hru
      rw [scalePhase_sub] at H
      have hle := norm_le_norm_sub_add (scalePhase b h (P Z (t+1) r - P W (t+1) r))
        (scalePhase b h (Z j - W j))
      rw [hinit] at hle
      exact hle.trans ((add_le_add_left H D).trans (by linarith))
  intro u hu
  have H := hstep (n-1) (by omega) (hA _ (by omega)) u hu
  rw [Nat.sub_add_cancel hpos] at H
  have ht := (position_norm_div_le_norm_scalePhase hb hh _).trans H
  have hfinal := (div_le_iff₀ hb).mp ht
  refine hfinal.trans_eq ?_
  unfold D
  field_simp

end RieszChaos.ProofsB
