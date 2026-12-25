module

public import RieszChaos.ProofsB.S5.Local.S5LocalGood

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

lemma fderivScaledSummandUpdate_const_w₂_eq
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {b h : ℝ} {γ : ℝ → Phase → Phase} {B : ℝ → Phase} {w₂ : Phase} (u : ℝ) (z : Phase) :
    fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := b) (h := h) (γ := γ) (B := B) (w₂ := w₂) u z =
      fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := b) (h := h) (γ := γ) (B := B) (w₂ := (0 : Phase)) u z := by
  have hrel : ∀ q : ℝ, scaledRelativePath b h γ (fun r _ => B r) q (z, w₂) =
      scaledRelativePath b h γ (fun r _ => B r) q (z, 0) := by
    intro q
    simp [scaledRelativePath, scaledPath]
  unfold fderivScaledSummandUpdate
  simp only [hrel]

set_option maxHeartbeats 600000 in
/-- One-step local propagation for the tested family: if the previous iterate
has first-derivative bound `D` on a ball `ball z₀ ρ`, the good row sum is at
most `R` there, and the majorant is comparable with factor `9` on the same
ball, then the next iterate has first-derivative bound
`2 + 9 * hQ.C 1 * D * R` on that ball. -/
theorem testedFamily_step_fderiv_bound_local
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
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j start Z (t + 1)) r) z‖ ≤
        2 + 9 * (hQ.C 1) * D * R := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let S : Finset (Fin N) := predictionIndexSet i j
  let w₂ : Fin N → Phase := fun k => scalePhase b h (Z k)
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hlpos : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ h := (signBPrime_le_signB_le_signH row hrow hN).2
  have hw₂ : ∀ k : Fin N,
      unscalePhase b h (w₂ k) = Z k := by
    intro k
    exact unscalePhase_scalePhase hbpos.ne' hhpos.ne' (Z k)
  have hC1nonneg : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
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
  rw [hfd]
  refine (norm_add_le _ _).trans ?_
  have hfree : ‖freeScaledCLM h r‖ ≤ 2 := norm_freeScaledCLM_le_two hhpos hr.1 hr.2
  have hterm : ∀ k ∈ S,
      ‖fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
          (lval := signB row N) (b := b) (h := h)
          (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
          (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
          (w₂ := (0 : Phase)) r z‖ ≤
        9 * (hQ.C 1) * D * predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase b h z) (unscalePhase b h (w₂ k)) := by
    intro k hk
    have hlocal := norm_fderivScaledSummandUpdate_le_local
      (α := α) (T := T) (f := f) (χ := χ) (row := row) (N := N) (lval := signB row N)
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
    exact hlocal
  have hsum : ‖∑ k ∈ S,
      fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := signB row N) (b := b) (h := h)
        (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
        (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
        (w₂ := (0 : Phase)) r z‖ ≤ 9 * (hQ.C 1) * D * R := by
    have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    have h2 : (∑ k ∈ S,
        9 * (hQ.C 1) * D * predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase b h z) (unscalePhase b h (w₂ k))) =
        (9 * (hQ.C 1) * D) *
          ∑ k ∈ S, predictionHAt row N (signB row N) flow.Φ s
            (unscalePhase b h z) (unscalePhase b h (w₂ k)) := by
      rw [Finset.mul_sum]
    have h3 : (9 * (hQ.C 1) * D) *
        ∑ k ∈ S, predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase b h z) (unscalePhase b h (w₂ k)) ≤
        (9 * (hQ.C 1) * D) * R := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hRowSum z hz
    exact h1.trans (h2.trans_le h3)
  exact (add_le_add hfree hsum).trans_eq (by ring)

end RieszChaos
