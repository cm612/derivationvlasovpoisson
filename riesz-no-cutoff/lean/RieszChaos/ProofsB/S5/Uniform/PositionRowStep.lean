module

public import RieszChaos.ProofsB.S5.Uniform.PositionRowSummand

/-!
# Position-row one-step perturbation
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open RieszChaos.ProofsB.M2RadiusOne

set_option maxHeartbeats 600000 in
/-- Position-row version of `norm_fderiv_testedFamily_succ_sub_freeScaledCLM_le`:
the position component of the successor derivative difference from free
transport is bounded by `(r / h) * 9 * C₁ * D * R`. -/
theorem norm_fst_comp_fderiv_testedFamily_succ_sub_freeScaledCLM_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} {N : ℕ} {Z : Config N}
    (_hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (hstart : start = i ∨ start = j)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    {t : ℕ}
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) (signB row N)
      (testedFamily α χ row flow.Φ n s N i j start Z t) 1)
    (hγcont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j start Z t) r x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hJcont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j start Z t) r) x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hBcont : ∀ k : Fin N, ContinuousOn (fun r : ℝ =>
      backgroundPath α χ row flow.Φ n s N i j n k r Z)
      (Set.Icc (0 : ℝ) (signH row N)))
    {z₀ : Phase} {ρ D R : ℝ} (hD0 : 0 ≤ D) (_hR0 : 0 ≤ R)
    (hD : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z ∈ Metric.ball z₀ ρ,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤ D)
    (hRowSum : ∀ z ∈ Metric.ball z₀ ρ,
      (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N)
            (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤ R)
    (hMcomp : ∀ k ∈ predictionIndexSet i j, ∀ z ∈ Metric.ball z₀ ρ,
      MajorantComparable row N (signB row N) (signBPrime row N) (signH row N) 9
        flow.Φ
        (testedFamily α χ row flow.Φ n s N i j start Z t)
        (fun q _ => backgroundPath α χ row flow.Φ n s N i j n k q Z)
        s (z, scalePhase (signBPrime row N) (signH row N) (Z k))) :
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z ∈ Metric.ball z₀ ρ,
      ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
          (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j start Z (t + 1)) r) z -
            freeScaledCLM (signH row N) r)‖ ≤
        (r / signH row N) * (9 * (hQ.C 1) * D * R) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let S : Finset (Fin N) := predictionIndexSet i j
  let w₂ : Fin N → Phase := fun k => scalePhase b h (Z k)
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hlpos : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ h := (signBPrime_le_signB_le_signH row hrow hN).2
  intro r hr z hz
  have hder := hasFDerivAt_scaledPath_testedFamily_succ (α := α) (χ := χ) hχ
    (row := row) (N := N) hN hrow hd flow.Φ n s i j start Z hstart hQ h₁
    hγcont hJcont hBcont hr z
  have hfd : fderiv ℝ (scaledPath b h
      (testedFamily α χ row flow.Φ n s N i j start Z (t + 1)) r) z =
      freeScaledCLM h r +
        ∑ k ∈ S,
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := signB row N) (b := b) (h := h)
            (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
            (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
            (w₂ := (0 : Phase)) r z := by
    simpa [b, h, S] using hder.fderiv
  have hsub : fderiv ℝ (scaledPath b h
      (testedFamily α χ row flow.Φ n s N i j start Z (t + 1)) r) z -
        freeScaledCLM h r =
      ∑ k ∈ S,
        fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
          (lval := signB row N) (b := b) (h := h)
          (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
          (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
          (w₂ := (0 : Phase)) r z := by
    rw [hfd]
    abel
  rw [hsub]
  have hcomp_sum : (ContinuousLinearMap.fst ℝ Pos Pos).comp
      (∑ k ∈ S,
        fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
          (lval := signB row N) (b := b) (h := h)
          (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
          (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
          (w₂ := (0 : Phase)) r z) =
      ∑ k ∈ S,
        (ContinuousLinearMap.fst ℝ Pos Pos).comp
          (fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := signB row N) (b := b) (h := h)
            (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
            (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
            (w₂ := (0 : Phase)) r z) := by
    apply ContinuousLinearMap.ext
    intro w
    simp [ContinuousLinearMap.comp_apply, map_sum]
  rw [hcomp_sum]
  have hterm : ∀ k ∈ S,
      ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
          (fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := signB row N) (b := b) (h := h)
            (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
            (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
            (w₂ := (0 : Phase)) r z)‖ ≤
        (r / h) * (9 * (hQ.C 1) * D *
          predictionHAt row N (signB row N) flow.Φ s
            (unscalePhase b h z) (unscalePhase b h (w₂ k))) := by
    intro k hk
    have hlocal := norm_fst_comp_fderivScaledSummandUpdate_le_local
      (α := α) (T := T) (f := f) (χ := χ) (row := row) (N := N)
      (lval := signB row N)
      (Φ := flow.Φ) (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
      (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
      (w₂ := w₂ k) flow.characteristic hs hT hχ hrow hd hN hlpos hlh hQ
      hγcont hJcont (hBcont k) hD0 (fun q hq => hD q hq z hz)
      (hMcomp k hk z hz) hr
    have heq := fderivScaledSummandUpdate_const_w₂_eq
      (α := α) (χ := χ) (row := row) (N := N) (lval := signB row N)
      (b := b) (h := h)
      (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
      (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
      (w₂ := w₂ k) r z
    rw [← heq]
    simpa [b, h] using hlocal
  have hsum : ‖∑ k ∈ S,
        (ContinuousLinearMap.fst ℝ Pos Pos).comp
          (fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := signB row N) (b := b) (h := h)
            (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
            (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
            (w₂ := (0 : Phase)) r z)‖ ≤
      (r / h) * (9 * (hQ.C 1) * D * R) := by
    have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    have h2 : (∑ k ∈ S,
        (r / h) * (9 * (hQ.C 1) * D *
          predictionHAt row N (signB row N) flow.Φ s
            (unscalePhase b h z) (unscalePhase b h (w₂ k)))) =
        (r / h) * ((9 * (hQ.C 1) * D) *
          ∑ k ∈ S, predictionHAt row N (signB row N) flow.Φ s
            (unscalePhase b h z) (unscalePhase b h (w₂ k))) := by
      calc (∑ k ∈ S,
            (r / h) * (9 * (hQ.C 1) * D *
              predictionHAt row N (signB row N) flow.Φ s
                (unscalePhase b h z) (unscalePhase b h (w₂ k))))
          = ∑ k ∈ S, ((r / h) * (9 * (hQ.C 1) * D)) *
              predictionHAt row N (signB row N) flow.Φ s
                (unscalePhase b h z) (unscalePhase b h (w₂ k)) := by
                refine Finset.sum_congr rfl fun k _ => by ring
        _ = ((r / h) * (9 * (hQ.C 1) * D)) *
              ∑ k ∈ S, predictionHAt row N (signB row N) flow.Φ s
                (unscalePhase b h z) (unscalePhase b h (w₂ k)) := by
                rw [Finset.mul_sum]
        _ = (r / h) * ((9 * (hQ.C 1) * D) *
              ∑ k ∈ S, predictionHAt row N (signB row N) flow.Φ s
                (unscalePhase b h z) (unscalePhase b h (w₂ k))) := by ring
    have h3 : (r / h) * ((9 * (hQ.C 1) * D) *
        ∑ k ∈ S, predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase b h z) (unscalePhase b h (w₂ k))) ≤
        (r / h) * ((9 * (hQ.C 1) * D) * R) := by
      have hr0 : 0 ≤ r / h := div_nonneg hr.1 hhpos.le
      have hC1 : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
      have hprod : 0 ≤ 9 * (hQ.C 1) * D := by positivity
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hRowSum z hz) hprod) hr0
    exact h1.trans (h2.trans_le (h3.trans_eq (by ring)))
  simpa [S, b, h, w₂] using hsum

end RieszChaos.ProofsB.S5Uniform
