module

public import RieszChaos.ProofsB.SignCore.SgeDetIntegral
public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound

/-! # The determinant of the one-mark variational limit -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace Matrix Interval

namespace RieszChaos.ProofsB

set_option maxHeartbeats 790000 in
theorem sge_det_limit_at_mark
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (i j start : Fin N)
    (Z : Config N) (hstart : start = i ∨ start = j)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (h₁ : ∀ t : ℕ, ScaledPathDerivInput (signBPrime row N) (signH row N)
      (signB row N) (testedFamily α χ row Φ n s N i j start Z t) 1)
    (hScont : ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q z)
      (Icc (0 : ℝ) (signH row N)))
    (hJcont : ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q) z)
      (Icc (0 : ℝ) (signH row N)))
    (hBcont : ∀ k : Fin N, ContinuousOn (fun q : ℝ =>
      backgroundPath α χ row Φ n s N i j n k q Z) (Icc (0 : ℝ) (signH row N)))
    (z : Phase)
    (hzero : ∀ t : ℕ, fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row Φ n s N i j start Z t) 0) z = ContinuousLinearMap.id ℝ Phase)
    {D Kp Kj L : ℝ} (hD : 0 ≤ D) (hKp : 0 ≤ Kp) (hKj : 0 ≤ Kj)
    (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hJbound : ∀ t : ℕ, ∀ q ∈ Icc (0 : ℝ) (signH row N),
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q) z‖ ≤ D)
    (hpath : ∀ t : ℕ, ∀ q ∈ Icc (0 : ℝ) (signH row N),
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z (t + 1)) q z -
        scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t) q z‖ ≤ Kp * L ^ t)
    (hjac : ∀ t : ℕ, ∀ q ∈ Icc (0 : ℝ) (signH row N),
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) q) z -
          fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z t) q) z‖ ≤ Kj * L ^ t) :
    ∃ J : ℝ → (Phase →L[ℝ] Phase), ∀ q ∈ Icc (0 : ℝ) (signH row N),
      (clmMatrix (J q)).det = 1 ∧ ‖J q‖ ≤ D ∧
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z n) q) z - J q‖ ≤
          Kj * L ^ n / (1 - L) := by
  let b := signBPrime row N
  let h := signH row N
  let P : ℕ → ℝ → Phase := fun t q =>
    scaledPath b h (testedFamily α χ row Φ n s N i j start Z t) q z
  let J : ℕ → ℝ → (Phase →L[ℝ] Phase) := fun t q =>
    fderiv ℝ (scaledPath b h (testedFamily α χ row Φ n s N i j start Z t) q) z
  obtain ⟨S, hSt, _, hSc⟩ := exists_geometric_limit_family (E := Phase) (h := h)
    (F := fun t q _ => P t q) hKp hL0 hL1 (fun t q hq _ => hpath t q hq)
    (fun t _ => hScont t z)
  obtain ⟨Jlim, hJt, hJtail, hJc⟩ := exists_geometric_limit_family (E := Phase →L[ℝ] Phase)
    (h := h) (F := fun t q _ => J t q) hKj hL0 hL1 (fun t q hq _ => hjac t q hq)
    (fun t _ => hJcont t z)
  let S' : ℝ → Phase → Phase := fun q _ => S q z
  let J' : ℝ → Phase → (Phase →L[ℝ] Phase) := fun q _ => Jlim q z
  let B := fun k q => backgroundPath α χ row Φ n s N i j n k q Z
  let Q := fun p : Phase => scaledPredictionQ α χ row N (signB row N) b h p
  have hh : 0 < h := signH_pos'' row hN
  have hb : 0 < b := signBPrime_pos' row hN
  have hl := signB_pos' row hN
  have hEq : ∀ q ∈ Icc (0 : ℝ) h, ∀ x : Phase,
      J' q x = freeScaledCLM h q + ∑ k ∈ predictionIndexSet i j,
        JSummandUpdateLim (α := α) (χ := χ) (row := row) (N := N)
          (lval := signB row N) (b := b) (h := h) S' J' (B k) q x := by
    intro q hq x
    exact sge_det_limit_J_integral_eq hχ hN hrow hd Φ n s i j start Z hstart
      hQ h₁ hScont hJcont hBcont (Slim := S') (Jlim := J') z hD
      (fun r hr => hSt r hr z) (fun r hr => hJt r hr z) hJbound hq
  have hG : ∀ x : Phase, ∀ k ∈ predictionIndexSet i j,
      ContinuousOn (fun q => (fderiv ℝ Q (S' q x - scalePhase b h (B k q))).comp (J' q x))
        (Icc (0 : ℝ) h) := by
    intro x k hk
    have hQ' : Continuous (fderiv ℝ Q) :=
      (contDiff_scaledPredictionQ' hχ row N hN hl).continuous_fderiv (by simp)
    exact (hQ'.comp_continuousOn ((hSc z).sub
      ((continuous_scalePhase b h).comp_continuousOn (hBcont k)))).clm_comp (hJc z)
  let A := fun q => scaledVarMatrix (α := α) (χ := χ) (row := row)
    (N := N) (lval := signB row N) (b := b) (h := h) (S := predictionIndexSet i j)
    B S' q z
  have hJzero : J' 0 z = ContinuousLinearMap.id ℝ Phase := by
    exact tendsto_nhds_unique (hJt 0 ⟨le_rfl, hh.le⟩ z)
      (by simpa only [J, b, h, hzero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => ContinuousLinearMap.id ℝ Phase)
          atTop (𝓝 (ContinuousLinearMap.id ℝ Phase))))
  have hVar : ∀ q ∈ Ioo (0 : ℝ) h, ∀ a c : Sum (Fin 3) (Fin 3),
      HasDerivAt (fun r => clmMatrix (J' r z) a c) ((A q * clmMatrix (J' q z)) a c) q := by
    intro q hq a c
    have hder := hasDerivWithinAt_Jlim_integral (α := α) (χ := χ) (row := row) (N := N)
      (B := B) (S := predictionIndexSet i j) hh hEq hG ⟨hq.1.le, hq.2.le⟩ z
    have hentry := clmMatrix_deriv_entry hder a c
    rw [clmMatrix_comp] at hentry
    exact hentry.hasDerivAt (Icc_mem_nhds hq.1 hq.2)
  refine ⟨fun q => J' q z, fun q hq => ⟨?_, ?_, hJtail n q hq z⟩⟩
  · exact det_eq_one_of_trace_zero_flow_Ioo (J := fun q => clmMatrix (J' q z)) (A := A)
      hh.le (by rw [hJzero, clmMatrix_id])
      (fun a c => continuousOn_clmMatrix_entry (hJc z) a c) hVar
      (fun q _ => trace_scaledVarMatrix_zero (α := α) (χ := χ)
        (S := predictionIndexSet i j) hχ row hN hl hb.ne' hh.ne' B S' q z) q hq
  · exact le_of_tendsto (tendsto_norm.comp (hJt q hq z))
      (.of_forall fun t => hJbound t q hq)

#print axioms sge_det_limit_at_mark

end RieszChaos.ProofsB
