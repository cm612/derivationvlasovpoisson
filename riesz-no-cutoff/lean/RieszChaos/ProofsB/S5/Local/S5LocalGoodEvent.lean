module

public import RieszChaos.ProofsB.S5.Local.S5LocalDerivBase
public import RieszChaos.ProofsB.S4.S4Row
public import RieszChaos.ProofsB.S5.Base.S5Neighbourhood

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- The row sum over `predictionIndexSet i j` at the good configuration `Z`
is bounded by the good-event target, with coefficient `1`. -/
lemma good_rowSum_predictionIndexSet
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hrow : IsSignScaleRow row) (_hN : 1 ≤ N)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    {i j start other : Fin N}
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other) {jrad : Fin 2}
    (hlval : signB row N = predictionRadii row N jrad) :
    (∑ k ∈ predictionIndexSet i j,
      predictionHAt row N (signB row N) flow.Φ s (Z start) (Z k)) ≤
      C * predictionTarget row N jrad := by
  obtain ⟨r, hrrow⟩ := (isSignScaleRow_iff_exists).mp hrow
  have hset : predictionOmitIndex start other other = predictionIndexSet i j := by
    ext l
    simp only [mem_predictionOmitIndex, mem_predictionIndexSet]
    rcases hstart with rfl | rfl <;> rcases hother with rfl | rfl
    · exact False.elim (hne rfl)
    · constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, h2⟩
    · constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h3, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h1⟩
    · exact False.elim (hne rfl)
  have hsum := prediction_good_row_bound hC flow s N Z hgood r jrad start other other
  have hsum' : predictionHSum row N (signB row N) flow.Φ s start other other Z ≤
      C * predictionTarget row N jrad := by
    rw [hrrow] at hsum
    rw [← hlval] at hsum
    exact hsum
  have hEq : (∑ k ∈ predictionIndexSet i j,
      predictionHAt row N (signB row N) flow.Φ s (Z start) (Z k)) =
      predictionHSum row N (signB row N) flow.Φ s start other other Z := by
    rw [predictionHSum, hset]
    refine Finset.sum_congr rfl fun k hk => ?_
    rfl
  rw [hEq]
  exact hsum'

/-- Good row-sum persistence on a scaled ball around a good configuration:
there is a positive radius in scaled coordinates `(X,hV)/b'` on which the row
sum over `predictionIndexSet i j` is at most `(C+1) * predictionTarget`. -/
lemma exists_ball_rowSum_good_scaled
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    {i j start other : Fin N}
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other) (jrad : Fin 2)
    (hlval : signB row N = predictionRadii row N jrad) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Phase,
      z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ →
      (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase (signBPrime row N) (signH row N) z) (Z k)) ≤
        (C + 1) * predictionTarget row N jrad := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hlpos : 0 < signB row N := signB_pos' row hN
  have hsum0 := good_rowSum_predictionIndexSet (flow := flow)
    hrow hN hC hgood hstart hother hne hlval
  obtain ⟨δ, hδpos, hδ⟩ := exists_ball_rowSum_le (Φ := flow.Φ)
    flow.characteristic hs hT row hrow hN hhle hlpos jrad
    (fun _ : Fin N => (1 : ℝ)) (Z start) Z (predictionIndexSet i j) C
    (by simpa using hsum0)
  let ρ : ℝ := δ / (‖unscalePhaseCLM b h‖ + 1)
  have hρpos : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ, hρpos, fun z hz => ?_⟩
  let z₀ : Phase := scalePhase b h (Z start)
  have hz₀ : unscalePhase b h z₀ = Z start :=
    unscalePhase_scalePhase hbpos.ne' hhpos.ne' (Z start)
  have hz_norm : ‖unscalePhase b h z - Z start‖ < δ := by
    have hz' : ‖z - z₀‖ < ρ := by
      simpa [Metric.mem_ball, dist_eq_norm, z₀] using hz
    have hlin : unscalePhase b h z - Z start =
        unscalePhaseCLM b h (z - z₀) := by
      rw [map_sub, unscalePhaseCLM_apply, unscalePhaseCLM_apply, hz₀]
    rw [hlin]
    have hnorm := (unscalePhaseCLM b h).le_opNorm (z - z₀)
    have hdenpos : 0 < ‖unscalePhaseCLM b h‖ + 1 := by positivity
    have hlt : ‖unscalePhaseCLM b h‖ * ‖z - z₀‖ <
        ‖unscalePhaseCLM b h‖ * ρ + ρ := by
      have h1 : ‖unscalePhaseCLM b h‖ * ‖z - z₀‖ ≤
          ‖unscalePhaseCLM b h‖ * ρ :=
        mul_le_mul_of_nonneg_left hz'.le (norm_nonneg _)
      have h2 : ‖unscalePhaseCLM b h‖ * ρ <
          (‖unscalePhaseCLM b h‖ + 1) * ρ := by
        nlinarith [hρpos]
      have h3 : (‖unscalePhaseCLM b h‖ + 1) * ρ = δ := by
        dsimp [ρ]; field_simp [hdenpos.ne']
      nlinarith
    have h4 : ‖unscalePhaseCLM b h‖ * ‖z - z₀‖ < δ := by
      have h5 : ‖unscalePhaseCLM b h‖ * ρ + ρ =
          (‖unscalePhaseCLM b h‖ + 1) * ρ := by ring
      rw [h5] at hlt
      rwa [show (‖unscalePhaseCLM b h‖ + 1) * ρ = δ by
        dsimp [ρ]; field_simp [hdenpos.ne']] at hlt
    exact lt_of_le_of_lt hnorm h4
  have h := hδ (unscalePhase b h z) hz_norm
  simpa using h

end RieszChaos
