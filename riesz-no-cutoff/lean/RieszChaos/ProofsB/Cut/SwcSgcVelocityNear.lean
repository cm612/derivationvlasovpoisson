module

public import RieszChaos.ProofsB.Cut.SwcVelocityStep
public import RieszChaos.ProofsB.Cut.SwcSgcVelocityBase
public import RieszChaos.ProofsB.Cut.SwcSgcCloseness
public import RieszChaos.ProofsB.Cut.SwcVelocityIntegral
public import RieszChaos.ProofsB.Cut.ChartRadius

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

set_option maxHeartbeats 750000 in
/-- Same-position nearby prediction paths retain the offset factor in the free-flow error. -/
theorem cut_swc_sgc_velocity_near {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d:ℝ) ≤ 2-α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
    ∀ (i j : Fin N) (Z W : Config N), i ≠ j →
    PredictionGoodRow 1 α T f χ row flow s N Z →
    PredictionGoodRow 1 α T f χ row flow s N W →
    (∀ k ∈ predictionIndexSet i j, Z k = W k) → position (Z j) = position (W j) →
    let v := velocity (Z j) - velocity (W j)
    let P := fun A t r => testedPath α χ row flow.Φ n s N i j j t r A
    (signH row N / signBPrime row N) * ‖v‖ ≤ 1 → ∀ u ∈ Icc 0 (signH row N),
      ‖position (P Z n u) - position (P W n u) - u • v‖ ≤ u * (‖v‖ / 2) := by
  let M := forceOrderOneMajorant α χ hχ row
  have hd1 : (row.d:ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical,scalesRowCoulomb]
  filter_upwards [cut_swc_sgc_all_closeness_row flow hα hf hχ hrow hd,
    cut_swc_sgc_independent_velocity flow hf row hrow,cut_chart_radius row hrow M,
    eventually_ge_atTop (1:ℕ)] with N he hi hr hn
  intro s hs n hpos i j Z W hij hz hw hfix hx v P hD1
  let b := signBPrime row N
  let h := signH row N
  let D := (h/b) * ‖v‖
  let Q := orderOneForceDerivInputSignB hα hχ row hrow hd1 hd hn
  have hb : 0 < b := lengthScale_pos _ hn
  have hh : 0 < h := lengthScale_pos _ hn
  have hD : 0 ≤ D := by unfold D; positivity
  have hq : Q.C 1 = M := (orderOneForceDerivInputs_C_one hα hχ row hrow hd1 hd hn).1
  have hscale : 9 * Q.C 1 * predictionTarget row N 0 * (2*D) ≤ D/2 := by
    rw [hq]
    linarith only [mul_le_mul_of_nonneg_right hr.1 hD]
  have hZ := he s hs n hpos i j Z hij hz
  have hW := he s hs n hpos i j W hij hw
  have hinit (u : ℝ) (hu : u ∈ Icc 0 h) :
      ‖scalePhase b h (cut_swc_free_increment (Z j) (W j) u)‖ ≤ D := by
    rw [norm_scalePhase_eq hb hh]
    change max (‖position (Z j) - position (W j) + u • v‖ / b) D ≤ D
    rw [hx, sub_self, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact max_le ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)) hb.le).trans_eq (by dsimp [D]; ring)) le_rfl
  let A := fun t : ℕ => ∀ r ∈ Icc 0 h,
    ‖scalePhase b h (P Z t r - P W t r)‖ ≤ 2*D
  have hstep (t : ℕ) (ht : t ≤ n) (hprev : A t) (u : ℝ) (hu : u ∈ Icc 0 h) :
      ‖scalePhase b h (P Z (t+1) u - P W (t+1) u - cut_swc_free_increment (Z j) (W j) u)‖ ≤ D/2 := by
    have htZ := hZ.1 j (Or.inr rfl) t ht
    have htW := hW.1 j (Or.inr rfl) t ht
    exact (cut_swc_velocity_step flow hχ hrow hd1 hn hs hz Q hij hfix n t
      (δ := 2*D) (by positivity) (hr.2.2 _ (by linarith))
      htZ.2 htW.2 hZ.2.2.2 htZ.1 hZ.2.2.1 hprev u hu).trans hscale
  have hA (t : ℕ) (ht : t ≤ n) : A t := by
    induction t with
    | zero =>
      intro r hru
      exact (hi s hs r hru _ _ hx).1
    | succ t ih =>
      intro r hru
      have H := hstep t (by omega) (ih (by omega)) r hru
      rw [scalePhase_sub] at H
      have hle := norm_le_norm_sub_add (scalePhase b h (P Z (t+1) r - P W (t+1) r))
        (scalePhase b h (cut_swc_free_increment (Z j) (W j) r))
      exact hle.trans ((add_le_add H (hinit r hru)).trans (by linarith))
  intro u hu
  have hV (r : ℝ) (hr : r ∈ Icc 0 u) :
      ‖velocity (P Z n r - P W n r) - v‖ ≤ ‖v‖ / 2 := by
    have H := hstep (n-1) (by omega) (hA _ (by omega)) r ⟨hr.1,hr.2.trans hu.2⟩
    rw [Nat.sub_add_cancel hpos] at H
    have hp := (velocity_norm_mul_le_norm_scalePhase hb hh _).trans H
    change (h/b) * ‖velocity (P Z n r - P W n r) - v‖ ≤ ((h/b) * ‖v‖) / 2 at hp
    exact (le_of_mul_le_mul_left (hp.trans_eq (by ring)) (div_pos hh hb))
  have hcZ : ContinuousOn (P Z n) (Icc 0 u) :=
    ((hZ.1 j (Or.inr rfl) n le_rfl).2).mono (Icc_subset_Icc_right hu.2)
  have hcW : ContinuousOn (P W n) (Icc 0 u) :=
    ((hW.1 j (Or.inr rfl) n le_rfl).2).mono (Icc_subset_Icc_right hu.2)
  have hzrep : position (P Z n u) =
      position (Z j) + ∫ r in (0 : ℝ)..u, velocity (P Z n r) := by
    simpa only [P, Nat.sub_add_cancel hpos] using
      cut_swc_tested_position_eq (α := α) (χ := χ) (row := row) (n := n) flow.Φ s i j Z (n-1) u
  have hwrep : position (P W n u) =
      position (Z j) + ∫ r in (0 : ℝ)..u, velocity (P W n r) := by
    simpa only [P, Nat.sub_add_cancel hpos, ← hx] using
      cut_swc_tested_position_eq (α := α) (χ := χ) (row := row) (n := n) flow.Φ s i j W (n-1) u
  exact cut_swc_position_integral_error hu.1 (by positivity) hcZ hcW
    (cut_swc_position_integral_sub hu.1 hcZ hcW hzrep hwrep) hV

end RieszChaos.ProofsB
