module

public import RieszChaos.ProofsB.S9.MicJSpatialIntegrate
public import RieszChaos.ProofsB.N2.N2Shell
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# S9 spatial shell estimate: pointwise ENNReal cover

Pointwise cover of the second-mark majorant `M^l |K|` by the inner ball,
the dyadic balls of radius `shellA (R/2) j`, and the far tail, in the ENNReal
form consumed by `MicJSpatialShellAux.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Pointwise ENNReal cover inequality for the second-mark integrand of the
spatial-shell bound. -/
lemma micJ_spatial_enn_pointwise
    (flow : IndependentVlasovFlow α T f)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (s u : ℝ) (z : Phase) (ζ : Pos)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hlR : lval ≤ R) :
    ∀ z' : Phase,
      ENNReal.ofReal
        (predictionM row N lval
          (position (independentRel flow.Φ s u z z'))
          (velocity (independentRel flow.Φ s u z z')) *
        ‖rieszKernel α (position z' - ζ)‖) ≤
      ENNReal.ofReal (2 * lval ^ (-3 + (row.d : ℝ))) *
          (({z' : Phase | ‖position (independentRel flow.Φ s u z z')‖ ≤ lval}).indicator
            (fun z' => ENNReal.ofReal (‖rieszKernel α (position z' - ζ)‖)) z') +
      (∑ j ∈ Finset.range (RieszChaos.N2.shellJ (R / 2) lval),
        ENNReal.ofReal (16 * (RieszChaos.N2.shellA (R / 2) j) ^ (-3 + (row.d : ℝ))) *
          (({z' : Phase | ‖position (independentRel flow.Φ s u z z')‖ ≤
              RieszChaos.N2.shellA (R / 2) j}).indicator
            (fun z' => ENNReal.ofReal (‖rieszKernel α (position z' - ζ)‖)) z')) +
      ENNReal.ofReal (1 + R ^ (-3 + (row.d : ℝ))) *
        (({z' : Phase | R < ‖position (independentRel flow.Φ s u z z')‖}).indicator
          (fun z' => ENNReal.ofReal (‖rieszKernel α (position z' - ζ)‖)) z') := by
  have hrow_d0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hrow_dhalf : (row.d : ℝ) < 1 / 2 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have hl1 : lval ≤ 1 := le_trans hlR hR1
  -- abbreviations
  let Yf : Phase → Pos := fun z' => position (independentRel flow.Φ s u z z')
  let Wf : Phase → Pos := fun z' => velocity (independentRel flow.Φ s u z z')
  let Kf : Phase → ℝ := fun z' => ‖rieszKernel α (position z' - ζ)‖
  let Mf : Phase → ℝ := fun z' =>
    predictionM row N lval (Yf z') (Wf z')
  let Ke : Phase → ENNReal := fun z' => ENNReal.ofReal (Kf z')
  let B : ℝ := R / 2
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hBle1 : B ≤ 1 := by dsimp [B]; linarith
  have h2B : 2 * B = R := by dsimp [B]; ring
  let r : ℕ → ℝ := fun j => RieszChaos.N2.shellA B j
  have hr_pos : ∀ j, 0 < r j := fun j => RieszChaos.N2.shellA_pos hBpos j
  have hr_le_R : ∀ j, r j ≤ R := by
    intro j
    have h := RieszChaos.N2.shellA_le_twoB hBpos j
    simpa [r, h2B] using h
  let J : ℕ := RieszChaos.N2.shellJ B lval
  have hJspec : RieszChaos.N2.shellA B J ≤ lval :=
    RieszChaos.N2.shellJ_spec hBpos hlpos
  have hK_nonneg : ∀ z' : Phase, 0 ≤ Kf z' := fun z' => norm_nonneg _
  let Ain : Set Phase := {z' : Phase | ‖Yf z'‖ ≤ lval}
  let Atail : Set Phase := {z' : Phase | R < ‖Yf z'‖}
  let Ball : ℕ → Set Phase := fun j => {z' : Phase | ‖Yf z'‖ ≤ r j}
  -- constants and their nonnegativity
  let Cin : ℝ := 2 * lval ^ (-3 + (row.d : ℝ))
  let Csh : ℕ → ℝ := fun j => 16 * r j ^ (-3 + (row.d : ℝ))
  let Ctail : ℝ := 1 + R ^ (-3 + (row.d : ℝ))
  have hCin_nn : 0 ≤ Cin := by
    dsimp [Cin]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg hlpos.le _)
  have hCsh_nn : ∀ j, 0 ≤ Csh j := fun j => by
    dsimp [Csh]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hr_pos j).le _)
  have hCtail_nn : 0 ≤ Ctail := by
    dsimp [Ctail]
    have := Real.rpow_nonneg hR0.le (-3 + (row.d : ℝ))
    linarith
  have hind_nn : ∀ (S : Set Phase) (z' : Phase),
      0 ≤ S.indicator Kf z' := fun S z' =>
    Set.indicator_nonneg (fun a _ => norm_nonneg _) z'
  -- pointwise cover inequality
  have hpoint : ∀ z' : Phase, Mf z' * Kf z' ≤
      Cin * (Ain.indicator Kf z') +
        (∑ j ∈ Finset.range J, Csh j * ((Ball j).indicator Kf z')) +
        Ctail * (Atail.indicator Kf z') := by
    intro z'
    have hKnn : 0 ≤ Kf z' := hK_nonneg z'
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range J,
        Csh j * ((Ball j).indicator Kf z') :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hCsh_nn j) (hind_nn (Ball j) z'))
    by_cases hYin : ‖Yf z'‖ ≤ lval
    · have hMle : Mf z' ≤ Cin := by
        simpa [Mf, Cin] using
          micJ_predictionM_le_norm_le_lval (row := row) hrow hN hlpos hlh hl1 (Yf z') (Wf z')
      have hAinind : Ain.indicator Kf z' = Kf z' := Set.indicator_of_mem hYin Kf
      have hrest : 0 ≤ (∑ j ∈ Finset.range J,
          Csh j * ((Ball j).indicator Kf z')) + Ctail * (Atail.indicator Kf z') :=
        add_nonneg hsum_nn (mul_nonneg hCtail_nn (hind_nn Atail z'))
      calc Mf z' * Kf z' ≤ Cin * Kf z' := mul_le_mul_of_nonneg_right hMle hKnn
        _ = Cin * (Ain.indicator Kf z') := by rw [hAinind]
        _ ≤ (Cin * (Ain.indicator Kf z') +
              (∑ j ∈ Finset.range J, Csh j * ((Ball j).indicator Kf z'))) +
              Ctail * (Atail.indicator Kf z') := by
            have h1 : Cin * (Ain.indicator Kf z') ≤
                Cin * (Ain.indicator Kf z') +
                  ((∑ j ∈ Finset.range J, Csh j * ((Ball j).indicator Kf z')) +
                    Ctail * (Atail.indicator Kf z')) :=
              le_add_of_nonneg_right hrest
            linarith
    · have hlY : lval < ‖Yf z'‖ := lt_of_not_ge hYin
      by_cases hYtail : R < ‖Yf z'‖
      · have hMle : Mf z' ≤ Ctail := by
          simpa [Mf, Ctail] using
            micJ_predictionM_le_tail (row := row) hN hlpos hrow_dhalf (Yf z') (Wf z') hR0 hYtail
        have hAtailind : Atail.indicator Kf z' = Kf z' := Set.indicator_of_mem hYtail Kf
        have hleft_nn : 0 ≤ Cin * (Ain.indicator Kf z') +
            ∑ j ∈ Finset.range J, Csh j * ((Ball j).indicator Kf z') :=
          add_nonneg (mul_nonneg hCin_nn (hind_nn Ain z')) hsum_nn
        calc Mf z' * Kf z' ≤ Ctail * Kf z' := mul_le_mul_of_nonneg_right hMle hKnn
          _ = Ctail * (Atail.indicator Kf z') := by rw [hAtailind]
          _ ≤ (Cin * (Ain.indicator Kf z') +
                (∑ j ∈ Finset.range J, Csh j * ((Ball j).indicator Kf z'))) +
                Ctail * (Atail.indicator Kf z') := by
              have h1 : Ctail * (Atail.indicator Kf z') ≤
                  (Cin * (Ain.indicator Kf z') +
                    ∑ j ∈ Finset.range J, Csh j * ((Ball j).indicator Kf z')) +
                    Ctail * (Atail.indicator Kf z') :=
                le_add_of_nonneg_left hleft_nn
              linarith
      · have hYleR : ‖Yf z'‖ ≤ R := le_of_not_gt hYtail
        have hmem := RieszChaos.N2.mem_shell_of_lt hBpos hlpos hJspec hlY
          (by simpa [h2B] using hYleR)
        obtain ⟨j, hjJ, hrj_lower, hrj_upper⟩ := hmem
        have hjJ' : j < J := hjJ
        have hYlower : r j / 2 < ‖Yf z'‖ := by
          have hs : RieszChaos.N2.shellA B (j + 1) = r j / 2 := by
            simpa [r] using RieszChaos.N2.shellA_succ B j
          have hl := hrj_lower
          rw [hs] at hl
          exact hl
        have hrj_le1 : r j ≤ 1 := le_trans (hr_le_R j) hR1
        have hMle : Mf z' ≤ Csh j := by
          have h16 := micJ_predictionM_le_half_lt_norm (row := row) (N := N) hN hlpos
            hrow_d0 hrow_dhalf (Yf z') (Wf z') (hr_pos j) hrj_le1 hYlower
          simpa [Mf, Csh] using h16
        have hmemBall : z' ∈ Ball j := by
          have hupper : ‖Yf z'‖ ≤ r j := hrj_upper
          simpa [Ball, r] using hupper
        have hBallind : (Ball j).indicator Kf z' = Kf z' :=
          Set.indicator_of_mem hmemBall Kf
        have hterm_le_sum : Csh j * ((Ball j).indicator Kf z') ≤
            ∑ k ∈ Finset.range J, Csh k * ((Ball k).indicator Kf z') := by
          refine Finset.single_le_sum (s := Finset.range J)
            (fun k _ => mul_nonneg (hCsh_nn k) (hind_nn (Ball k) z')) ?_
          exact Finset.mem_range.mpr hjJ'
        have hinner_nn : 0 ≤ Cin * (Ain.indicator Kf z') :=
          mul_nonneg hCin_nn (hind_nn Ain z')
        have htail_nn : 0 ≤ Ctail * (Atail.indicator Kf z') :=
          mul_nonneg hCtail_nn (hind_nn Atail z')
        calc Mf z' * Kf z' ≤ Csh j * ((Ball j).indicator Kf z') := by
              rw [hBallind]
              exact mul_le_mul_of_nonneg_right hMle hKnn
          _ ≤ ∑ k ∈ Finset.range J, Csh k * ((Ball k).indicator Kf z') := hterm_le_sum
          _ ≤ (Cin * (Ain.indicator Kf z') +
                (∑ k ∈ Finset.range J, Csh k * ((Ball k).indicator Kf z'))) +
                Ctail * (Atail.indicator Kf z') := by
              have h1 : (∑ k ∈ Finset.range J,
                  Csh k * ((Ball k).indicator Kf z')) ≤
                  Cin * (Ain.indicator Kf z') +
                    ∑ k ∈ Finset.range J, Csh k * ((Ball k).indicator Kf z') :=
                le_add_of_nonneg_left hinner_nn
              have h2 : Cin * (Ain.indicator Kf z') +
                    ∑ k ∈ Finset.range J, Csh k * ((Ball k).indicator Kf z') ≤
                  (Cin * (Ain.indicator Kf z') +
                    ∑ k ∈ Finset.range J, Csh k * ((Ball k).indicator Kf z')) +
                    Ctail * (Atail.indicator Kf z') :=
                le_add_of_nonneg_right htail_nn
              exact le_trans h1 h2
  -- pointwise ENNReal inequality
  let RHSreal : Phase → ℝ := fun z' =>
    Cin * (Ain.indicator Kf z') +
      (∑ j ∈ Finset.range J, Csh j * ((Ball j).indicator Kf z')) +
      Ctail * (Atail.indicator Kf z')
  have hRHS_nn : ∀ z', 0 ≤ RHSreal z' := by
    intro z'
    dsimp [RHSreal]
    exact add_nonneg (add_nonneg (mul_nonneg hCin_nn (hind_nn Ain z'))
      (Finset.sum_nonneg (fun j _ => mul_nonneg (hCsh_nn j) (hind_nn (Ball j) z'))))
      (mul_nonneg hCtail_nn (hind_nn Atail z'))
  have hof_rhs : ∀ z' : Phase, ENNReal.ofReal (RHSreal z') =
      ENNReal.ofReal Cin * (Ain.indicator Ke z') +
        (∑ j ∈ Finset.range J,
          ENNReal.ofReal (Csh j) * ((Ball j).indicator Ke z')) +
        ENNReal.ofReal Ctail * (Atail.indicator Ke z') := by
    intro z'
    have hInR : 0 ≤ Cin * (Ain.indicator Kf z') :=
      mul_nonneg hCin_nn (hind_nn Ain z')
    have hSumR : 0 ≤ ∑ j ∈ Finset.range J, Csh j * ((Ball j).indicator Kf z') :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hCsh_nn j) (hind_nn (Ball j) z'))
    have hTailR : 0 ≤ Ctail * (Atail.indicator Kf z') :=
      mul_nonneg hCtail_nn (hind_nn Atail z')
    have hIn_eq : ENNReal.ofReal (Cin * (Ain.indicator Kf z')) =
        ENNReal.ofReal Cin * (Ain.indicator Ke z') := by
      rw [ENNReal.ofReal_mul hCin_nn, micJ_ofReal_indicator_eq Kf z']
    have hSum_eq : ENNReal.ofReal
        (∑ j ∈ Finset.range J, Csh j * ((Ball j).indicator Kf z')) =
        ∑ j ∈ Finset.range J,
          ENNReal.ofReal (Csh j) * ((Ball j).indicator Ke z') := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg (hCsh_nn j) (hind_nn (Ball j) z'))]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [ENNReal.ofReal_mul (hCsh_nn j), micJ_ofReal_indicator_eq Kf z']
    have hTail_eq : ENNReal.ofReal (Ctail * (Atail.indicator Kf z')) =
        ENNReal.ofReal Ctail * (Atail.indicator Ke z') := by
      rw [ENNReal.ofReal_mul hCtail_nn, micJ_ofReal_indicator_eq Kf z']
    dsimp [RHSreal]
    rw [ENNReal.ofReal_add (add_nonneg hInR hSumR) hTailR,
      ENNReal.ofReal_add hInR hSumR, hIn_eq, hSum_eq, hTail_eq]
  have hEnn_point : ∀ z' : Phase, ENNReal.ofReal (Mf z' * Kf z') ≤
      ENNReal.ofReal Cin * (Ain.indicator Ke z') +
        (∑ j ∈ Finset.range J,
          ENNReal.ofReal (Csh j) * ((Ball j).indicator Ke z')) +
        ENNReal.ofReal Ctail * (Atail.indicator Ke z') := by
    intro z'
    rw [← hof_rhs z']
    exact ENNReal.ofReal_le_ofReal (hpoint z')

  simpa [Mf, Yf, Wf, Kf, Ke, Ain, Ball, Atail, Cin, Csh, Ctail, J, r, B] using hEnn_point

end RieszChaos
