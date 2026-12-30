module

public import RieszChaos.ProofsB.S9.Velocity.MicJVelShell
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# S9 velocity shell: summability and interchange

Dyadic-shell summability of the per-shell majorant, vanishing of empty
shells, and interchange of the second-mark integral and the dyadic sum.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The exponent of `U_k` in the summed per-shell majorant. -/
noncomputable def micJVelA (row : ScalesRow) : ℝ :=
  -(predictionP row) * (2 * (row.d : ℝ)) + (1 - 2 * (row.d : ℝ)) / (2 - (row.d : ℝ))

lemma micJVelA_pos {row : ScalesRow} (hrow : IsSignScaleRow row) : 0 < micJVelA row := by
  rcases hrow with rfl | rfl <;>
    norm_num [micJVelA, predictionP, scalesRowSubcritical, scalesRowCoulomb]

lemma micJVelU_rpow_A (row : ScalesRow) (k : ℕ) :
    (micJVelU k) ^ (micJVelA row) = ((1 / 2 : ℝ) ^ (micJVelA row)) ^ k := by
  unfold micJVelU
  rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (micJVelA row)) k]
  rw [← Real.rpow_natCast (1 / 2 : ℝ) k]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

lemma micJVelU_rpow_P (row : ScalesRow) (k : ℕ) :
    (micJVelU k) ^ (predictionP row) = ((1 / 2 : ℝ) ^ (predictionP row)) ^ k := by
  unfold micJVelU
  rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (predictionP row)) k]
  rw [← Real.rpow_natCast (1 / 2 : ℝ) k]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

lemma micJVelC_rpow_mul (row : ScalesRow) {lval : ℝ} (hl : 0 < lval) (k : ℕ) :
    (micJVelC row lval k) ^ (2 * (row.d : ℝ)) *
      (micJVelU k) ^ ((1 - 2 * (row.d : ℝ)) / (2 - (row.d : ℝ))) =
    lval ^ (2 * (row.d : ℝ)) * (micJVelU k) ^ (micJVelA row) := by
  have hU0 : 0 < micJVelU k := micJVelU_pos k
  have hc : micJVelC row lval k = lval * (micJVelU k) ^ (-(predictionP row)) := rfl
  rw [hc, Real.mul_rpow hl.le (Real.rpow_nonneg hU0.le _)]
  rw [← Real.rpow_mul hU0.le]
  rw [mul_assoc, ← Real.rpow_add hU0]
  congr 1

lemma micJVel_shell_majorant_summable {row : ScalesRow} (hrow : IsSignScaleRow row)
    {lval : ℝ} (hl : 0 < lval) (C : ℝ) :
    Summable (fun k : ℕ => C * (micJVelC row lval k) ^ (2 * (row.d : ℝ)) *
      (micJVelU k) ^ ((1 - 2 * (row.d : ℝ)) / (2 - (row.d : ℝ)))) := by
  have ha : 0 < micJVelA row := micJVelA_pos hrow
  have hr0 : 0 ≤ (1 / 2 : ℝ) ^ (micJVelA row) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (1 / 2 : ℝ) ^ (micJVelA row) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hgeom : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ (micJVelA row)) ^ k) :=
    summable_geometric_of_lt_one hr0 hr1
  have hfun : (fun k : ℕ => C * (micJVelC row lval k) ^ (2 * (row.d : ℝ)) *
      (micJVelU k) ^ ((1 - 2 * (row.d : ℝ)) / (2 - (row.d : ℝ)))) =
      fun k : ℕ => C * lval ^ (2 * (row.d : ℝ)) * ((1 / 2 : ℝ) ^ (micJVelA row)) ^ k := by
    funext k
    calc C * (micJVelC row lval k) ^ (2 * (row.d : ℝ)) *
          (micJVelU k) ^ ((1 - 2 * (row.d : ℝ)) / (2 - (row.d : ℝ)))
        = C * ((micJVelC row lval k) ^ (2 * (row.d : ℝ)) *
            (micJVelU k) ^ ((1 - 2 * (row.d : ℝ)) / (2 - (row.d : ℝ)))) := by ring
      _ = C * (lval ^ (2 * (row.d : ℝ)) * (micJVelU k) ^ (micJVelA row)) := by
            rw [micJVelC_rpow_mul row hl k]
      _ = C * lval ^ (2 * (row.d : ℝ)) * ((1 / 2 : ℝ) ^ (micJVelA row)) ^ k := by
            rw [micJVelU_rpow_A row k]; ring
  rw [hfun]
  exact hgeom.mul_left _

lemma micJVelCoeffBnd_pos {row : ScalesRow} {lval : ℝ} (hl : 0 < lval) (k : ℕ) :
    0 < micJVelCoeffBnd row lval k := by
  unfold micJVelCoeffBnd
  have hU := micJVelU_pos k
  have hc := micJVelC_pos (row := row) hl k
  have hpow : 0 < (micJVelC row lval k) ^ (-(2 - (row.d : ℝ))) :=
    Real.rpow_pos_of_pos hc _
  positivity

lemma micJVelCoeffBnd_summable {row : ScalesRow} (hd1 : (row.d : ℝ) < 1)
    {lval : ℝ} (hl : 0 < lval) :
    Summable (micJVelCoeffBnd row lval) := by
  have hp : 0 < predictionP row := predictionP_pos_s1 hd1
  have hr0 : 0 ≤ (1 / 2 : ℝ) ^ (predictionP row) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (1 / 2 : ℝ) ^ (predictionP row) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hp
  have hgeom : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ (predictionP row)) ^ k) :=
    summable_geometric_of_lt_one hr0 hr1
  have hcomb : ∀ k : ℕ, (micJVelU k)⁻¹ *
      (micJVelU k) ^ (predictionP row * (2 - (row.d : ℝ))) =
      (micJVelU k) ^ (predictionP row) := by
    intro k
    have hU0 : 0 < micJVelU k := micJVelU_pos k
    rw [← Real.rpow_neg_one (micJVelU k), ← Real.rpow_add hU0]
    congr 1
    unfold predictionP
    have h1 : (1 : ℝ) - (row.d : ℝ) ≠ 0 := by linarith
    field_simp [h1]
    ring
  have hfun : micJVelCoeffBnd row lval = fun k : ℕ =>
      2 * lval ^ (-(2 - (row.d : ℝ))) * ((1 / 2 : ℝ) ^ (predictionP row)) ^ k := by
    funext k
    unfold micJVelCoeffBnd
    have hU0 : 0 < micJVelU k := micJVelU_pos k
    have hc : micJVelC row lval k = lval * (micJVelU k) ^ (-(predictionP row)) := rfl
    rw [hc, Real.mul_rpow hl.le (Real.rpow_nonneg hU0.le _)]
    rw [← Real.rpow_mul hU0.le]
    have hexp : -(predictionP row) * -(2 - (row.d : ℝ)) =
        predictionP row * (2 - (row.d : ℝ)) := by ring
    rw [hexp]
    calc 2 * (micJVelU k)⁻¹ *
          (lval ^ (-(2 - (row.d : ℝ))) *
            (micJVelU k) ^ (predictionP row * (2 - (row.d : ℝ))))
        = 2 * lval ^ (-(2 - (row.d : ℝ))) *
            ((micJVelU k)⁻¹ *
              (micJVelU k) ^ (predictionP row * (2 - (row.d : ℝ)))) := by ring
      _ = 2 * lval ^ (-(2 - (row.d : ℝ))) * (micJVelU k) ^ (predictionP row) := by
            rw [hcomb k]
      _ = 2 * lval ^ (-(2 - (row.d : ℝ))) *
            ((1 / 2 : ℝ) ^ (predictionP row)) ^ k := by
            rw [micJVelU_rpow_P row k]
  rw [hfun]
  exact hgeom.mul_left _

lemma micJVel_shellTerm_eq_zero_of_theta_gt
    (flow : IndependentVlasovFlow α T f) (row : ScalesRow)
    (hd1 : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (s : ℝ) (z : Phase) (ζ : Pos) (k : ℕ) {u : ℝ}
    (hgt : micJVelU k < predictionTheta row N lval) :
    micJVelShellTerm (f := f) flow row N lval s z ζ k u = 0 := by
  unfold micJVelShellTerm
  have hzero : ∀ z' : Phase,
      micJVelShellIntegrand (f := f) flow row N lval s z ζ k (u, z') = 0 := by
    intro z'
    unfold micJVelShellIntegrand
    have hcoeff : micJVelShellCoeff row N lval flow.Φ s z k (u, z') = 0 := by
      rw [micJVelShellCoeff_apply]
      have hnot : ¬ ((1 / 2 : ℝ) ^ (k + 1) <
            predictionRho row N lval (velocity (independentRel flow.Φ s u z z')) ∧
          predictionRho row N lval (velocity (independentRel flow.Φ s u z z')) ≤
            (1 / 2 : ℝ) ^ k) := by
        intro h
        have hρle : predictionRho row N lval
            (velocity (independentRel flow.Φ s u z z')) ≤ micJVelU k := by
          simpa [micJVelU] using h.2
        have hρge := predictionTheta_le_rho hd1 hN hl hlh
          (velocity (independentRel flow.Φ s u z z'))
        linarith
      rw [if_neg hnot]
    rw [hcoeff, zero_mul]
  rw [show (fun z' : Phase =>
      micJVelShellIntegrand (f := f) flow row N lval s z ζ k (u, z')) = fun _ => 0 by
    funext z'; exact hzero z']
  simp

lemma micJVel_inner_eq_tsum_shellTerm
    (flow : IndependentVlasovFlow α T f)
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd1 : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) (ζ : Pos) (u : ℝ) :
    ∫ z' : Phase, predictionJCoeff row N lval flow.Φ s z z' u *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)
      = ∑' k : ℕ, micJVelShellTerm (f := f) flow row N lval s z ζ k u := by
  classical
  let K : Phase → ℝ := fun z' => ‖rieszKernel α (position z' - ζ)‖
  let g : ℕ → Phase → ℝ := fun k z' =>
    micJVelShellIntegrand (f := f) flow row N lval s z ζ k (u, z')
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  have hKint : Integrable K (vlasovMeasure f s) := by
    simpa [K, position] using (hKr s hsprof ζ).1
  have hKbound : ∫ z' : Phase, K z' ∂(vlasovMeasure f s) ≤ Kr := by
    simpa [K, position] using (hKr s hsprof ζ).2
  have hg_meas : ∀ k, AEStronglyMeasurable (g k) (vlasovMeasure f s) := by
    intro k
    have h1 : Measurable (micJVelShellIntegrand (f := f) flow row N lval s z ζ k) :=
      measurable_micJVelShellIntegrand (f := f) flow row hN hl s z ζ k
    have h2 : Measurable (fun z' : Phase => (u, z')) :=
      measurable_const.prodMk measurable_id
    simpa [g, Function.comp_def] using (h1.comp h2).aestronglyMeasurable
  have hg_nn : ∀ k z', 0 ≤ g k z' := by
    intro k z'
    have hcoeff_nn : 0 ≤ micJVelShellCoeff row N lval flow.Φ s z k (u, z') :=
      micJVelShellCoeff_nonneg hrow hN hl flow.Φ s z k u z'
    have hKnn : 0 ≤ K z' := norm_nonneg _
    simpa [g, micJVelShellIntegrand, K] using mul_nonneg hcoeff_nn hKnn
  have hg_int : ∀ k, Integrable (g k) (vlasovMeasure f s) := by
    intro k
    refine Integrable.mono' (hKint.const_mul (micJVelCoeffBnd row lval k)) (hg_meas k) ?_
    filter_upwards with z'
    have hKnn : 0 ≤ K z' := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn k z')]
    have hle := micJVelShellCoeff_le_bound hrow hd1 hN hl hlh flow.Φ s z k u z'
    simpa [g, micJVelShellIntegrand, K, micJVelCoeffBnd, micJVelU, micJVelC] using
      mul_le_mul_of_nonneg_right hle hKnn
  have hlin_le : ∀ k, ∫⁻ z', ‖g k z'‖ₑ ∂(vlasovMeasure f s) ≤
      ENNReal.ofReal (micJVelCoeffBnd row lval k * Kr) := by
    intro k
    have hcb0 : 0 ≤ micJVelCoeffBnd row lval k := le_of_lt (micJVelCoeffBnd_pos hl k)
    have hint_le : ∫ z', g k z' ∂(vlasovMeasure f s) ≤ micJVelCoeffBnd row lval k * Kr := by
      calc ∫ z', g k z' ∂(vlasovMeasure f s)
          ≤ ∫ z', micJVelCoeffBnd row lval k * K z' ∂(vlasovMeasure f s) := by
            refine integral_mono_of_nonneg
              (Eventually.of_forall (fun z' => hg_nn k z'))
              (hKint.const_mul (micJVelCoeffBnd row lval k))
              (Eventually.of_forall (fun z' => ?_))
            have hle := micJVelShellCoeff_le_bound hrow hd1 hN hl hlh flow.Φ s z k u z'
            have hKnn : 0 ≤ K z' := norm_nonneg _
            simpa [g, micJVelShellIntegrand, K, micJVelCoeffBnd, micJVelU, micJVelC] using
              mul_le_mul_of_nonneg_right hle hKnn
        _ = micJVelCoeffBnd row lval k * ∫ z', K z' ∂(vlasovMeasure f s) :=
              integral_const_mul _ _
        _ ≤ micJVelCoeffBnd row lval k * Kr :=
              mul_le_mul_of_nonneg_left hKbound hcb0
    calc ∫⁻ z', ‖g k z'‖ₑ ∂(vlasovMeasure f s)
        = ∫⁻ z', ENNReal.ofReal (g k z') ∂(vlasovMeasure f s) := by
            apply lintegral_congr
            intro z'
            exact Real.eNorm_eq_ofReal (hg_nn k z')
      _ = ENNReal.ofReal (∫ z', g k z' ∂(vlasovMeasure f s)) :=
            (ofReal_integral_eq_lintegral_ofReal (hg_int k)
              (Eventually.of_forall (hg_nn k))).symm
      _ ≤ ENNReal.ofReal (micJVelCoeffBnd row lval k * Kr) :=
            ENNReal.ofReal_le_ofReal hint_le
  have hcb_sum : Summable (fun k : ℕ => micJVelCoeffBnd row lval k * Kr) :=
    Summable.mul_right Kr (micJVelCoeffBnd_summable hd1 hl)
  have hlin_ne : ∑' k, ∫⁻ z', ‖g k z'‖ₑ ∂(vlasovMeasure f s) ≠ ∞ := by
    have hle : ∑' k, ∫⁻ z', ‖g k z'‖ₑ ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal (∑' k, micJVelCoeffBnd row lval k * Kr) := by
      calc ∑' k, ∫⁻ z', ‖g k z'‖ₑ ∂(vlasovMeasure f s)
          ≤ ∑' k, ENNReal.ofReal (micJVelCoeffBnd row lval k * Kr) :=
              ENNReal.tsum_le_tsum hlin_le
        _ = ENNReal.ofReal (∑' k, micJVelCoeffBnd row lval k * Kr) := by
              rw [ENNReal.ofReal_tsum_of_nonneg
                (fun k => mul_nonneg (le_of_lt (micJVelCoeffBnd_pos hl k)) hKr0) hcb_sum]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have htsum_eq := integral_tsum (μ := vlasovMeasure f s) (f := g) hg_meas hlin_ne
  have hsum_point : ∀ z' : Phase,
      (∑' k, g k z') = predictionJCoeff row N lval flow.Φ s z z' u * K z' := by
    intro z'
    have hpart := micJVelJCoeff_eq_tsum_shell hd1 hN hl hlh flow.Φ s z u z'
    calc ∑' k, g k z'
        = ∑' k, micJVelShellCoeff row N lval flow.Φ s z k (u, z') * K z' := by
            apply tsum_congr
            intro k
            simp [g, micJVelShellIntegrand, K]
      _ = (∑' k, micJVelShellCoeff row N lval flow.Φ s z k (u, z')) * K z' :=
            tsum_mul_right
      _ = predictionJCoeff row N lval flow.Φ s z z' u * K z' := by rw [hpart]
  have hleft : (fun z' : Phase => predictionJCoeff row N lval flow.Φ s z z' u * K z') =
      fun z' => ∑' k, g k z' := by
    funext z'
    exact (hsum_point z').symm
  rw [hleft, htsum_eq]
  apply tsum_congr
  intro k
  rfl

lemma micJVel_outer_eq_tsum
    (flow : IndependentVlasovFlow α T f)
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd1 : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) (ζ : Pos) :
    ∫ u in (0 : ℝ)..(signH row N),
        (∫ z' : Phase, predictionJCoeff row N lval flow.Φ s z z' u *
          ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s))
      = ∑' k : ℕ, ∫ u in (0 : ℝ)..(signH row N),
          micJVelShellTerm (f := f) flow row N lval s z ζ k u := by
  classical
  set h : ℝ := signH row N with hhdef
  have hpos : 0 ≤ h := (signH_pos' row hN).le
  have hle1 : h ≤ 1 := signH_le_one' row hrow hN
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 h)
  haveI : IsFiniteMeasure ν := by
    change IsFiniteMeasure (volume.restrict (Set.Ioc 0 h))
    exact Real.isFiniteMeasure_restrict_Ioc 0 h
  let F : ℕ → ℝ → ℝ := fun k u => micJVelShellTerm (f := f) flow row N lval s z ζ k u
  have hFint : ∀ k, Integrable (F k) ν := by
    intro k
    have hI := micJVelShellTerm_intervalIntegrable (f := f) flow hbase hα row hrow hd1 hN hl hlh hs z ζ k
    simpa [IntegrableOn, ν, F, h] using hI.1
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hKint : Integrable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖)
      (vlasovMeasure f s) := by
    simpa [position] using (hKr s hsprof ζ).1
  have hKbound : ∫ z' : Phase, ‖rieszKernel α (position z' - ζ)‖
      ∂(vlasovMeasure f s) ≤ Kr := by
    simpa [position] using (hKr s hsprof ζ).2
  have hFnn : ∀ k u, 0 ≤ F k u := by
    intro k u
    exact micJVelShellTerm_nonneg (f := f) flow row hrow hN hl s z ζ k u
  have hFbound : ∀ k u, F k u ≤ micJVelCoeffBnd row lval k * Kr := by
    intro k u
    unfold F micJVelShellTerm
    have hcb0 : 0 ≤ micJVelCoeffBnd row lval k := le_of_lt (micJVelCoeffBnd_pos hl k)
    have hRint : Integrable (fun z' : Phase => micJVelCoeffBnd row lval k *
        ‖rieszKernel α (position z' - ζ)‖) (vlasovMeasure f s) :=
      hKint.const_mul _
    have hmono := integral_mono_of_nonneg
      (μ := vlasovMeasure f s)
      (Eventually.of_forall (fun z' => mul_nonneg
        (micJVelShellCoeff_nonneg hrow hN hl flow.Φ s z k u z')
        (norm_nonneg (rieszKernel α (position z' - ζ)))))
      hRint
      (Eventually.of_forall (fun z' => ?_))
    · calc ∫ z', micJVelShellCoeff row N lval flow.Φ s z k (u, z') *
            ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)
          ≤ ∫ z', micJVelCoeffBnd row lval k *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) := hmono
        _ = micJVelCoeffBnd row lval k *
              ∫ z', ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) :=
              integral_const_mul _ _
        _ ≤ micJVelCoeffBnd row lval k * Kr :=
              mul_le_mul_of_nonneg_left hKbound hcb0
    · have hle := micJVelShellCoeff_le_bound hrow hd1 hN hl hlh flow.Φ s z k u z'
      have hKnn : 0 ≤ ‖rieszKernel α (position z' - ζ)‖ := norm_nonneg _
      simpa [micJVelCoeffBnd, micJVelU, micJVelC] using mul_le_mul_of_nonneg_right hle hKnn
  have hcb_sum : Summable (fun k : ℕ => micJVelCoeffBnd row lval k * Kr) :=
    Summable.mul_right Kr (micJVelCoeffBnd_summable hd1 hl)
  have hFsum : Summable (fun k : ℕ => ∫ u, ‖F k u‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hcb_sum
    · exact integral_nonneg (fun u => norm_nonneg _)
    · have hnorm_eq : (fun u => ‖F k u‖) = F k := by
        funext u
        exact Real.norm_of_nonneg (hFnn k u)
      rw [hnorm_eq]
      have hcb0 : 0 ≤ micJVelCoeffBnd row lval k * Kr :=
        mul_nonneg (le_of_lt (micJVelCoeffBnd_pos hl k)) hKr0
      have hmono := integral_mono_of_nonneg
        (μ := ν) (Eventually.of_forall (fun u => hFnn k u))
        (integrable_const (micJVelCoeffBnd row lval k * Kr))
        (Eventually.of_forall (fun u => hFbound k u))
      have hnu : ν.real Set.univ = h := by
        simp [ν, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, hpos]
      calc ∫ u, F k u ∂ν
          ≤ ∫ u, (micJVelCoeffBnd row lval k * Kr) ∂ν := hmono
        _ = ν.real Set.univ • (micJVelCoeffBnd row lval k * Kr) :=
              integral_const _
        _ = h * (micJVelCoeffBnd row lval k * Kr) := by rw [hnu]; rfl
        _ ≤ micJVelCoeffBnd row lval k * Kr := by
              simpa using mul_le_mul_of_nonneg_right hle1 hcb0
  have hsum_eq := integral_tsum_of_summable_integral_norm hFint hFsum
  have hpoint_eq : (fun u => ∑' k, F k u) =
      fun u => ∫ z' : Phase, predictionJCoeff row N lval flow.Φ s z z' u *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) := by
    funext u
    exact (micJVel_inner_eq_tsum_shellTerm flow hbase hα hrow hd1 hN hl hlh hs z ζ u).symm
  have hconv_inner : ∫ u in (0 : ℝ)..(signH row N),
        (∫ z' : Phase, predictionJCoeff row N lval flow.Φ s z z' u *
          ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) =
      ∫ u, (∫ z' : Phase, predictionJCoeff row N lval flow.Φ s z z' u *
          ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) ∂ν := by
    rw [intervalIntegral.integral_of_le (signH_pos' row hN).le]
  have hconv_F : ∀ k : ℕ, ∫ u in (0 : ℝ)..(signH row N),
        micJVelShellTerm (f := f) flow row N lval s z ζ k u =
      ∫ u, F k u ∂ν := by
    intro k
    rw [intervalIntegral.integral_of_le (signH_pos' row hN).le]
  rw [hconv_inner]
  calc ∫ u, (∫ z' : Phase, predictionJCoeff row N lval flow.Φ s z z' u *
          ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) ∂ν
      = ∫ u, (∑' k, F k u) ∂ν := by rw [hpoint_eq]
    _ = ∑' k, ∫ u, F k u ∂ν := hsum_eq.symm
    _ = ∑' k, ∫ u in (0 : ℝ)..(signH row N),
          micJVelShellTerm (f := f) flow row N lval s z ζ k u := by
        apply tsum_congr
        intro k
        exact (hconv_F k).symm

end RieszChaos
