module

public import RieszChaos.ProofsB.VarSup.LocalOperator

/-! # Uniform short-time proximity of the propagator to the identity -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Proofs
open scoped ENNReal

private theorem varSup_small_schur {μ : Measure Phase} [IsFiniteMeasure μ]
    {K : Phase → Phase → ℝ} {R : ℝ≥0∞} {A : VarSupOp μ}
    (hu : VarSupUniform μ K R) (hrep : RepresentsIntegralOperator K A) :
    ‖A‖ ≤ R.toReal := by
  have h := pr_norm_le_of_sq A hrep (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun f => by
      have hb := pr_schur_lintegral_sq hu.meas (Cr := R.toNNReal) (Cc := R.toNNReal)
        (by simpa only [ENNReal.coe_toNNReal hu.fin.ne] using ae_of_all μ hu.row)
        (by simpa only [ENNReal.coe_toNNReal hu.fin.ne] using ae_of_all μ hu.col)
        (f : Phase → ℝ) (Lp.aestronglyMeasurable f).aemeasurable
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hu.fin.ne, mul_assoc]
      simpa only [ENNReal.coe_toNNReal hu.fin.ne] using hb)
  simpa only [← pow_two, Real.sqrt_sq ENNReal.toReal_nonneg] using h

private theorem varSup_small_dyson_congr {μ : Measure Phase} {A B : ℝ → VarSupOp μ}
    {τ : ℝ} (heq : ∀ r ∈ Icc 0 τ, A r = B r) (n : ℕ) :
    ∀ t ∈ Icc 0 τ, pr_dyson A 0 n t = pr_dyson B 0 n t := by
  induction n with
  | zero => intro t ht; rfl
  | succ n ih =>
    intro t ht
    simp only [pr_dyson]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro r hr
    have h : r ∈ Icc 0 τ := ⟨hr.1, hr.2.trans ht.2⟩
    change A r * pr_dyson A 0 n r = B r * pr_dyson B 0 n r
    rw [heq r h, ih r h]

private theorem varSup_small_dyson_bound {μ : Measure Phase} {A : ℝ → VarSupOp μ}
    (ha : Continuous A) {M t : ℝ} (hM : ∀ r, ‖A r‖ ≤ M) (ht : 0 ≤ t) :
    ‖pr_U A t 0 - 1‖ ≤ Real.exp (M * t) - 1 := by
  have hs := pr_dyson_summable ha hM 0 t
  have hnorm (n : ℕ) : ‖pr_dyson A 0 n t‖ ≤ (M * t) ^ n / n.factorial := by
    have hMt : 0 ≤ M * t := mul_nonneg ((norm_nonneg _).trans (hM 0)) ht
    have h := pr_dyson_norm_le ha hM 0 n t
    rw [sub_zero, abs_of_nonneg ht] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg hMt _) ContinuousLinearMap.norm_id_le) (by positivity))
  have hr := Real.summable_pow_div_factorial (M * t)
  have hnormsum := Summable.of_nonneg_of_le (fun n => norm_nonneg (pr_dyson A 0 n t)) hnorm hr
  have htail : Summable (fun n : ℕ => ‖pr_dyson A 0 (n + 1) t‖) :=
    (summable_nat_add_iff 1).mpr hnormsum
  rw [pr_U, hs.tsum_eq_zero_add]
  simp only [pr_dyson, add_sub_cancel_left]
  calc
    ‖∑' n : ℕ, pr_dyson A 0 (n + 1) t‖ ≤ ∑' n : ℕ, ‖pr_dyson A 0 (n + 1) t‖ :=
      norm_tsum_le_tsum_norm htail
    _ ≤ ∑' n : ℕ, (M * t) ^ (n + 1) / (n + 1).factorial :=
      htail.tsum_le_tsum (fun n => hnorm (n + 1)) ((summable_nat_add_iff 1).mpr hr)
    _ = Real.exp (M * t) - 1 := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      change _ = (∑' n : ℕ, (M * t) ^ n / n.factorial) - 1
      rw [hr.tsum_eq_zero_add]
      simp

theorem varSup_local_small {α T : ℝ} (hα : 2 < α ∧ α < 3) (hT : 0 < T + 1)
    (L H E S : ℝ) (hL : 0 ≤ L) (hH : 0 ≤ H) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    ∃ δ ∈ Ioc 0 (T + 1), ∀ {f : ℝ → Phase → ℝ}, VarSupLocal α T L H E S f →
      ∀ D : LinearisedPropagatorData α T f, ∀ t ∈ Icc 0 δ, ‖D.Ufam t 0 - 1‖ ≤ 1 / 2 := by
  obtain ⟨τ, hτ, R, hR, hrows⟩ := varSup_local_rows hα hT L H hL hH
  obtain ⟨C, _, hgen⟩ := varSup_local_generator (T := T) hα E S hE hS
  let M := (C * R).toReal
  have hcont : Continuous (fun t : ℝ => Real.exp (M * t) - 1) := by fun_prop
  obtain ⟨ε, hε, hnear⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (1 / 2) (by norm_num)
  let δ := min τ (ε / 2)
  have hδτ : δ ≤ τ := min_le_left _ _
  refine ⟨δ, ⟨lt_min hτ.1 (by positivity), hδτ.trans hτ.2⟩, ?_⟩
  intro f hf D t ht
  let μ := vlasovMeasure f 0
  let : IsProbabilityMeasure μ := hf.prob
  obtain ⟨A, ha, heq, hU⟩ := varSup_local_flow_solution hT.le D
  have hrow := hrows hf.pos D.frame hf.lip hf.decay τ ⟨hτ.1.le, le_rfl⟩
  have hg := hgen hf.scorec hf.fieldc D hf.field hf.score A heq hτ hR hrow
  have hA (r : ℝ) (hr : r ∈ Icc 0 τ) : ‖A r‖ ≤ M := by
    obtain ⟨_, hu, hrep⟩ := hg r hr
    simpa only [norm_neg] using varSup_small_schur hu hrep
  let B : ℝ → VarSupOp μ := fun r => A (projIcc 0 τ hτ.1.le r)
  have hb : Continuous B := ha.comp (continuous_subtypeVal.comp continuous_projIcc)
  have hB (r : ℝ) : ‖B r‖ ≤ M := hA _ (projIcc 0 τ hτ.1.le r).2
  have hAB (r : ℝ) (hr : r ∈ Icc 0 τ) : A r = B r := by
    simp [B, projIcc_of_mem hτ.1.le hr]
  have htt : t ∈ Icc 0 τ := ⟨ht.1, ht.2.trans hδτ⟩
  have he : pr_U A t 0 = pr_U B t 0 := by
    unfold pr_U
    exact tsum_congr (fun n => varSup_small_dyson_congr hAB n t htt)
  rw [hU t ⟨ht.1, htt.2.trans hτ.2⟩, he]
  refine (varSup_small_dyson_bound hb hB ht.1).trans ?_
  have htε : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_right _ _)).trans_lt (by linarith)
  have hn := hnear htε
  simp only [Real.dist_eq, mul_zero, Real.exp_zero, sub_self, sub_zero] at hn
  exact (le_abs_self _).trans hn.le

end RieszChaos.ProofsB
