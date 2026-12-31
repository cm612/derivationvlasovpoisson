module

public import RieszChaos.ProofsB.SignCore.SgeDetIndependent
public import RieszChaos.ProofsB.S5.Local.S5LocalOneStep

/-! # Uniform first derivatives on the local tested fibre -/

@[expose] public section

open Set

namespace RieszChaos.ProofsB

set_option maxHeartbeats 790000 in
theorem sge_det_first_step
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
    (z : Phase) {D R : ℝ} (hD0 : 0 ≤ D) (_hR0 : 0 ≤ R)
    (hD : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤ D)
    (hRowSum : (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N)
            (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤ R)
    (hMcomp : ∀ k ∈ predictionIndexSet i j,
      MajorantComparable row N (signB row N) (signBPrime row N) (signH row N) 9
        flow.Φ
        (testedFamily α χ row flow.Φ n s N i j start Z t)
        (fun q _ => backgroundPath α χ row flow.Φ n s N i j n k q Z)
        s (z, scalePhase (signBPrime row N) (signH row N) (Z k))) :
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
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
  intro r hr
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
      hγcont hJcont (hBcont k) hD0 (fun q hq => hD q hq)
      (hMcomp k hk) hr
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
      exact hRowSum
    exact h1.trans (h2.trans_le h3)
  exact (add_le_add hfree hsum).trans_eq (by ring)

set_option maxHeartbeats 500000 in
theorem sge_det_iterate_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Icc 0 T)
      (n : ℕ) (i j start : Fin N) (Z : Config N) (hstart : start = i ∨ start = j)
      (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
      (h₁ : ∀ t : ℕ, ScaledPathDerivInput (signBPrime row N) (signH row N)
        (signB row N) (testedFamily α χ row flow.Φ n s N i j start Z t) 1)
      (hγcont : ∀ t : ℕ, ∀ x : Phase, ContinuousOn (fun q : ℝ =>
        scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q x)
        (Icc (0 : ℝ) (signH row N)))
      (hJcont : ∀ t : ℕ, ∀ x : Phase, ContinuousOn (fun q : ℝ =>
        fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q) x)
        (Icc (0 : ℝ) (signH row N)))
      (hBcont : ∀ k : Fin N, ContinuousOn (fun q : ℝ =>
        backgroundPath α χ row flow.Φ n s N i j n k q Z) (Icc (0 : ℝ) (signH row N)))
      (z : Phase) {R : ℝ} (hR : 0 ≤ R)
      (hsmall : 9 * (hQ.C 1) * R ≤ 1 / 2)
      (hRowSum : (∑ k ∈ predictionIndexSet i j,
          predictionHAt row N (signB row N) flow.Φ s
            (unscalePhase (signBPrime row N) (signH row N) z)
            (unscalePhase (signBPrime row N) (signH row N)
              (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤ R)
      (hMcomp : ∀ t : ℕ, ∀ k ∈ predictionIndexSet i j,
        MajorantComparable row N (signB row N) (signBPrime row N) (signH row N) 9
          flow.Φ (testedFamily α χ row flow.Φ n s N i j start Z t)
          (fun q _ => backgroundPath α χ row flow.Φ n s N i j n k q Z)
          s (z, scalePhase (signBPrime row N) (signH row N) (Z k))),
      ∀ t : ℕ, ∀ q ∈ Icc (0 : ℝ) (signH row N),
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤ D := by
  obtain ⟨C, hC, hind⟩ := sge_det_independent_bound hf flow
  let D := max C 4
  have hD : 0 ≤ D := hC.trans (le_max_left _ _)
  refine ⟨D, hD, ?_⟩
  intro N hN s hs n i j start Z hstart hQ h₁ hγcont hJcont hBcont
    z R hR hsmall hRowSum hMcomp t
  induction t with
  | zero =>
    intro q hq
    have hzero : testedFamily α χ row flow.Φ n s N i j start Z 0 =
        fun r w => independentPath flow.Φ s r w :=
      funext fun r => funext fun w => testedFamily_zero α χ row flow.Φ n s N i j start Z r w
    rw [hzero]
    exact (hind s hs (signBPrime row N) (signH row N) (signBPrime_pos' row hN)
        (signH_pos'' row hN) (signH_le_one'' row hrow hN) q hq z).trans
        (show C ≤ D from le_max_left _ _)
  | succ t ih =>
    intro q hq
    have hstep := sge_det_first_step flow hα hχ hrow hd hN hs hf.hT.le
      n i j start hstart hQ (h₁ t) (hγcont t) (hJcont t) hBcont z hD hR
      ih hRowSum (hMcomp t) q hq
    have hfactor := mul_le_mul_of_nonneg_right hsmall hD
    have hfour : 4 ≤ D := le_max_right _ _
    exact hstep.trans (by nlinarith)

#print axioms sge_det_first_step
#print axioms sge_det_iterate_bound

end RieszChaos.ProofsB
