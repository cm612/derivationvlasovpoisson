module

public import RieszChaos.ProofsB.SoftReverse.RvsVal2A
public import RieszChaos.ProofsB.SoftReverse.RvsVal2B
public import RieszChaos.ProofsB.SoftReverse.RvsValTrunc
public import RieszChaos.ProofsB.SoftReverse.RvsNormalLimit
public import RieszChaos.ProofsB.SoftReverse.RvsTruncScale

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace RieszChaos.ProofsB

/-- The normalised form is a.s. bounded when `P` is a.s. bounded. -/
lemma rvsVal_form_bound {m k : ℕ} {P : Measure (RvsV m)} [IsProbabilityMeasure P] {R : ℝ}
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (h : RvsV m →L[ℝ] RvsV m) :
    ∃ B : ℝ, ∀ᵐ Z ∂(Measure.pi fun _ : Fin k => P), |rvsForm h Finset.univ Z| ≤ B := by
  have hcont : Continuous fun Z : Fin k → RvsV m => rvsForm h Finset.univ Z := by
    unfold rvsForm; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_univ_pi fun _ : Fin k => ProperSpace.isCompact_closedBall (0 : RvsV m) R)
    |>.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B, ?_⟩
  filter_upwards [rvsVal_ae_pi hPR k] with Z hZ
  have hmem : Z ∈ Set.pi univ (fun _ : Fin k => Metric.closedBall (0 : RvsV m) R) :=
    fun i _ => mem_closedBall_zero_iff.mpr (hZ i)
  have := hB Z hmem
  rwa [Real.norm_eq_abs] at this

/-- Square-integrability of the normalised form. -/
lemma rvsVal_form_sq_int {m k : ℕ} {P : Measure (RvsV m)} [IsProbabilityMeasure P] {R : ℝ}
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (h : RvsV m →L[ℝ] RvsV m) :
    Integrable (fun Z : Fin k → RvsV m => rvsForm h Finset.univ Z ^ 2)
      (Measure.pi fun _ : Fin k => P) := by
  obtain ⟨B, hB⟩ := rvsVal_form_bound (k := k) hPR h
  have hm : Measurable fun Z : Fin k → RvsV m => rvsForm h Finset.univ Z ^ 2 :=
    ((Continuous.measurable (by unfold rvsForm; fun_prop))).pow_const 2
  refine (integrable_const (B ^ 2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hB] with Z hZ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hZ 2

/-- **Chebyshev bound.** If `s ≥ rvsHS h / 12` and `rvsHS h > 0` then
`P(rvsForm ≤ −s/2) ≤ 288 / rvsHS h`. -/
lemma rvsVal_cheb {m k : ℕ} {P : Measure (RvsV m)} [IsProbabilityMeasure P]
    (hP : RvsMom P) (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) {R : ℝ} (hR : 0 ≤ R)
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) {s : ℝ} (hsH : rvsHS h / 12 ≤ s) (hH : 0 < rvsHS h)
    (hk : 1 ≤ k) :
    (Measure.pi fun _ : Fin k => P).real {Z | rvsForm h Finset.univ Z ≤ -(s / 2)}
      ≤ 288 / rvsHS h := by
  set μ := Measure.pi fun _ : Fin k => P with hμ
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun Z => sq_nonneg (rvsForm h Finset.univ Z))
    (rvsVal_form_sq_int (k := k) hPR h) ((s / 2) ^ 2)
  have hsec := rvsVal_second_moment hP h hs hR hPR hk
  have hsub : {Z : Fin k → RvsV m | rvsForm h Finset.univ Z ≤ -(s / 2)}
      ⊆ {Z | (s / 2) ^ 2 ≤ rvsForm h Finset.univ Z ^ 2} := by
    intro Z hZ
    simp only [mem_setOf_eq] at hZ ⊢
    have hs0 : 0 ≤ s := by linarith
    nlinarith
  have hmono := measureReal_mono (μ := μ) hsub
  have hH2 : rvsHS h / 24 ≤ s / 2 := by linarith
  have hH0 : 0 ≤ rvsHS h / 24 := by linarith
  have hsq : (rvsHS h / 24) ^ 2 ≤ (s / 2) ^ 2 := pow_le_pow_left₀ hH0 hH2 2
  have hm0 : 0 ≤ μ.real {Z : Fin k → RvsV m | rvsForm h Finset.univ Z ≤ -(s / 2)} :=
    measureReal_nonneg
  have key : (rvsHS h / 24) ^ 2 * μ.real {Z : Fin k → RvsV m | rvsForm h Finset.univ Z ≤ -(s / 2)}
      ≤ rvsHS h / 2 := by
    have h1 : (rvsHS h / 24) ^ 2 * μ.real {Z : Fin k → RvsV m | rvsForm h Finset.univ Z ≤ -(s / 2)}
        ≤ (s / 2) ^ 2 * μ.real {Z : Fin k → RvsV m | rvsForm h Finset.univ Z ≤ -(s / 2)} :=
      mul_le_mul_of_nonneg_right hsq hm0
    have h2 : (s / 2) ^ 2 * μ.real {Z : Fin k → RvsV m | rvsForm h Finset.univ Z ≤ -(s / 2)}
        ≤ (s / 2) ^ 2 * μ.real {Z : Fin k → RvsV m | (s / 2) ^ 2 ≤ rvsForm h Finset.univ Z ^ 2} :=
      mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
    linarith
  rw [le_div_iff₀ hH]
  nlinarith

/-- **Theorem 2 (`rvs_val_inf`).** For symmetric `hp j` with `‖hp j x‖ ≤ ‖x‖/4`, `rvsHS (hp j) → ∞`,
centred unit-covariance `P j` that are a.s. bounded, the truncated integral `I j` tends to `1`. -/
theorem rvs_val_inf (m k : ℕ → ℕ) (P : (j : ℕ) → Measure (RvsV (m j)))
    [∀ j, IsProbabilityMeasure (P j)] (hk : ∀ j, 1 ≤ k j)
    (hp : (j : ℕ) → RvsV (m j) →L[ℝ] RvsV (m j)) (hps : ∀ j, (hp j).IsSymmetric)
    (hb : ∀ j (x : RvsV (m j)), ‖hp j x‖ ≤ (1 / 4) * ‖x‖)
    (A : ℕ → ℝ) (hA : ∀ j, 1 ≤ A j)
    (hHS : Tendsto (fun j => rvsHS (hp j)) atTop atTop)
    (hmom : ∀ j, RvsMom (P j))
    (hbdd : ∀ j, ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂(P j), ‖x‖ ≤ R) :
    Tendsto (fun j => ∫ x, max (1 - rvsTruncGA (A j)
        (-rvsM (hp j) - rvsForm (hp j) Finset.univ x)) 0
        ∂(Measure.pi fun _ : Fin (k j) => P j)) atTop (𝓝 1) := by
  have hs_lower : ∀ j, rvsHS (hp j) / 12 ≤ rvsM (hp j) :=
    fun j => rvsVal_M_lower (hp j) (hps j) (hb j)
  have hs_top : Tendsto (fun j => rvsM (hp j)) atTop atTop :=
    tendsto_atTop_mono hs_lower (hHS.atTop_div_const (by norm_num : (0 : ℝ) < 12))
  have hexp : Tendsto (fun j => Real.exp (-(rvsM (hp j) / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hs_top.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hg : Tendsto (fun j => 288 / rvsHS (hp j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hHS
  have hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun j => (Measure.pi fun _ : Fin (k j) => P j).real
      {ω | ε < Real.exp (-rvsM (hp j) - rvsForm (hp j) Finset.univ ω)}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
    · exact Eventually.of_forall fun j => measureReal_nonneg
    · have hev : ∀ᶠ j in atTop, Real.exp (-(rvsM (hp j) / 2)) < ε := hexp.eventually (gt_mem_nhds hε)
      filter_upwards [hev, hHS.eventually_gt_atTop 0] with j hj hHj
      obtain ⟨R, hR, hPR⟩ := hbdd j
      have hcheb := rvsVal_cheb (hmom j) (hp j) (hps j) hR hPR (hs_lower j) hHj (hk j)
      refine le_trans (measureReal_mono ?_) hcheb
      intro ω hω
      simp only [mem_setOf_eq] at hω ⊢
      by_contra hc
      have hX : -(rvsM (hp j) / 2) < rvsForm (hp j) Finset.univ ω := by
        linarith [not_le.mp hc]
      have : Real.exp (-rvsM (hp j) - rvsForm (hp j) Finset.univ ω) < Real.exp (-(rvsM (hp j) / 2)) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
  have hY : ∀ j, Measurable fun ω : Fin (k j) → RvsV (m j) =>
      Real.exp (-rvsM (hp j) - rvsForm (hp j) Finset.univ ω) := by
    intro j
    have hcont : Continuous fun ω : Fin (k j) → RvsV (m j) => rvsForm (hp j) Finset.univ ω := by
      unfold rvsForm; fun_prop
    exact (Real.continuous_exp.comp (continuous_const.sub hcont)).measurable
  have hfin := rvs_normal_limit_zero (fun j => Measure.pi fun _ : Fin (k j) => P j)
    (fun j ω => Real.exp (-rvsM (hp j) - rvsForm (hp j) Finset.univ ω))
    hY (fun j ω => (Real.exp_pos _).le) hprob
  refine Tendsto.congr (fun j => ?_) hfin
  exact integral_congr_ae (ae_of_all _ fun ω =>
    (rvsVal_trunc_max_eq (hA j) (-rvsM (hp j) - rvsForm (hp j) Finset.univ ω)).symm)

end RieszChaos.ProofsB
