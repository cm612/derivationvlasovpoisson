module

public import RieszChaos.ProofsB.S5.Local.S5LocalDiffStep
public import RieszChaos.ProofsB.S5.Local.S5LocalOneStep
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepBasic

/-! # One tested Jacobian step on the local good fibre -/

@[expose] public section

open Set

namespace RieszChaos.ProofsB

set_option maxHeartbeats 790000 in
theorem sge_det_jac_step
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ2 : PredictionScaledForceDerivInput α χ row N (signB row N) 2)
    {t : ℕ}
    (H : ∀ u : ℕ, ScaledPathDerivInput (signBPrime row N) (signH row N)
      (signB row N) (testedFamily α χ row Φ n s N i j start Z u) 1)
    (hJcont_all : ∀ u : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z u) q) z)
      (Set.Icc (0 : ℝ) (signH row N)))
    (z : Phase) {D1 δp0 δJ0 ε R : ℝ}
    (hD1_nonneg : 0 ≤ D1) (hδp0 : 0 ≤ δp0) (hδJ0 : 0 ≤ δJ0)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ signB row N / 2)
    (hrowSum : (∑ k ∈ predictionIndexSet i j,
      predictionHAt row N (signB row N) Φ s
        (unscalePhase (signBPrime row N) (signH row N) z) (Z k)) ≤ R)
    (hclose : ∀ (a : ℕ) (k : Fin N), ∀ q ∈ Icc (0 : ℝ) (signH row N),
      ‖scaledRelativePath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z a)
          (fun r _ => backgroundPath α χ row Φ n s N i j n k r Z)
          q (z, scalePhase (signBPrime row N) (signH row N) (Z k)) -
        scaledRelativePath (signBPrime row N) (signH row N)
          (fun r x => independentPath Φ s r x) (fun r x => independentPath Φ s r x)
          q (z, scalePhase (signBPrime row N) (signH row N) (Z k))‖ ≤ ε)
    (hD1 : ∀ u : ℕ, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z u) q) z‖ ≤ D1)
    (hδp : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z (t + 1)) q z -
        scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t) q z‖ ≤ δp0)
    (hδJ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) q) z -
          fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z t) q) z‖ ≤ δJ0) :
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 2)) r) z -
          fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z‖ ≤
        9 * (hQ2.C 2 * (signBPrime row N / signB row N) * δp0 * D1 +
          hQ1.C 1 * δJ0) * R := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let lval : ℝ := signB row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hlpos : 0 < lval := signB_pos' row hN
  have hlh : lval ≤ signH row N := (signBPrime_le_signB_le_signH row hrow hN).2
  let S : Finset (Fin N) := predictionIndexSet i j
  let B : Fin N → ℝ → Phase := fun k q =>
    backgroundPath α χ row Φ n s N i j n k q Z
  have hScont : ∀ u : ℕ, ∀ x : Phase, ContinuousOn (fun q : ℝ =>
      scaledPath b h (testedFamily α χ row Φ n s N i j start Z u) q x)
      (Set.Icc (0 : ℝ) h) := by
    intro u x
    exact continuousOn_scaledPath_testedFamily (Φ := Φ) hΦ hχ hrow hN hs hT
      n i j start Z u x
  have hBcont : ∀ k : Fin N, ContinuousOn (fun q : ℝ => B k q) (Set.Icc (0 : ℝ) h) :=
    continuousOn_backgroundPath_final (Φ := Φ) hΦ hχ hrow hN hs hT n i j Z
  intro r hr
  have hJnext := hasFDerivAt_scaledPath_testedFamily_succ (α := α) (χ := χ) hχ
    (row := row) (N := N) hN hrow hd Φ n s i j start Z hstart hQ1 (H (t + 1))
    (hScont (t + 1)) (hJcont_all (t + 1)) hBcont hr z
  have hJcurr := hasFDerivAt_scaledPath_testedFamily_succ (α := α) (χ := χ) hχ
    (row := row) (N := N) hN hrow hd Φ n s i j start Z hstart hQ1 (H t)
    (hScont t) (hJcont_all t) hBcont hr z
  have hdiff_eq :
      fderiv ℝ (scaledPath b h (testedFamily α χ row Φ n s N i j start Z (t + 2)) r) z -
        fderiv ℝ (scaledPath b h (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z =
      ∑ k ∈ S,
        (fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z (t + 1))
            (B := B k) (w₂ := (0 : Phase)) r z -
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z t)
            (B := B k) (w₂ := (0 : Phase)) r z) := by
    have h1 : fderiv ℝ (scaledPath b h
        (testedFamily α χ row Φ n s N i j start Z (t + 2)) r) z =
        freeScaledCLM h r + ∑ k ∈ S,
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z (t + 1))
            (B := B k) (w₂ := (0 : Phase)) r z := by
      simpa [b, h, lval, S, B, Nat.add_assoc] using hJnext.fderiv
    have h2 : fderiv ℝ (scaledPath b h
        (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z =
        freeScaledCLM h r + ∑ k ∈ S,
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z t)
            (B := B k) (w₂ := (0 : Phase)) r z := by
      simpa [b, h, lval, S, B] using hJcurr.fderiv
    rw [h1, h2, add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
  let C := 9 * (hQ2.C 2 * (b / lval) * δp0 * D1 + hQ1.C 1 * δJ0)
  have hC : 0 ≤ C := by
    have hC1 := hQ1.C_nonneg 1
    have hC2 := hQ2.C_nonneg 2
    dsimp [C]
    positivity
  have hterm : ∀ k ∈ S,
      ‖fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z (t + 1))
            (B := B k) (w₂ := (0 : Phase)) r z -
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z t)
            (B := B k) (w₂ := (0 : Phase)) r z‖ ≤
      C * predictionHAt row N lval Φ s (unscalePhase b h z) (Z k) := by
    intro k hk
    let w := scalePhase b h (Z k)
    have hlocal := norm_fderivScaledSummandUpdate_diff_le_local_of_close
      (w₂ := w) hΦ hs hT hχ hrow hd hN hlpos hlh hQ1 hQ2 (hScont (t + 1)) (hScont t)
      (hJcont_all (t + 1)) (hJcont_all t) (hBcont k) (hclose (t + 1) k) (hclose t k)
      hε (hD1 (t + 1)) hδp hδJ hr
    rw [fderivScaledSummandUpdate_const_w₂_eq, fderivScaledSummandUpdate_const_w₂_eq,
      show unscalePhase b h w = Z k from unscalePhase_scalePhase hbpos.ne' hhpos.ne' _] at hlocal
    exact hlocal
  rw [hdiff_eq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hrowSum hC

#print axioms sge_det_jac_step

end RieszChaos.ProofsB
