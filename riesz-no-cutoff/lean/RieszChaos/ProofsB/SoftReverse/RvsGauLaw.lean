module

public import RieszChaos.ProofsB.SoftReverse.RvsGauLaw2
public import RieszChaos.ProofsB.SoftReverse.RvsGauLogC
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyConvergence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Spectral data of a symmetric operator: an orthonormal eigenbasis with `|λᵢ| ≤ ‖h‖`. -/
lemma rvs_spec {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (hh : h.toLinearMap.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ),
      (∀ i, h (b i) = lam i • b i) ∧ ∀ i, |lam i| ≤ ‖h‖ := by
  have hn : Module.finrank ℝ (RvsV m) = m := finrank_euclideanSpace_fin
  refine ⟨hh.eigenvectorBasis hn, hh.eigenvalues hn, fun i => hh.apply_eigenvectorBasis hn i,
    fun i => ?_⟩
  have hb1 : ‖hh.eigenvectorBasis hn i‖ = 1 := (hh.eigenvectorBasis hn).norm_eq_one i
  have hx : ‖h (hh.eigenvectorBasis hn i)‖ = |hh.eigenvalues hn i| := by
    have e : h (hh.eigenvectorBasis hn i) = hh.eigenvalues hn i • hh.eigenvectorBasis hn i :=
      hh.apply_eigenvectorBasis hn i
    rw [e, norm_smul, hb1, mul_one, Real.norm_eq_abs]
  calc |hh.eigenvalues hn i| = ‖h (hh.eigenvectorBasis hn i)‖ := hx.symm
    _ ≤ ‖h‖ * ‖hh.eigenvectorBasis hn i‖ := h.le_opNorm _
    _ = ‖h‖ := by rw [hb1, mul_one]

/-- `∑ |λᵢ|³ ≤ ‖h‖ · ‖h‖²_HS` when `|λᵢ| ≤ ‖h‖`. -/
lemma rvs_cube_sum_le {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hlam : ∀ i, |lam i| ≤ ‖h‖) :
    ∑ i, |lam i| ^ 3 ≤ ‖h‖ * rvsHS h := by
  rw [rvs_HS_eq h b lam hb, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : |lam i| ^ 3 = |lam i| * lam i ^ 2 := by rw [← sq_abs (lam i)]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (hlam i) (sq_nonneg _)

/-- Quantitative bound `|rvsM h - ‖h‖²_HS / 4| ≤ ‖h‖ ‖h‖²_HS` for `‖h‖ ≤ 1/2`. -/
lemma rvs_M_norm_bound {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (hh : h.toLinearMap.IsSymmetric)
    (hn : ‖h‖ ≤ 1 / 2) :
    |rvsM h - rvsHS h / 4| ≤ ‖h‖ * rvsHS h := by
  obtain ⟨b, lam, hb, hlam⟩ := rvs_spec h hh
  have hl : ∀ i, -1 < lam i := fun i => by
    linarith [(abs_le.mp ((hlam i).trans hn)).1]
  have hA := rvs_M_approx h b lam hb hl (fun i => (hlam i).trans hn)
  have hB := rvs_cube_sum_le h b lam hb hlam
  rw [rvs_HS_eq h b lam hb] at hB ⊢
  exact hA.trans hB

/-- Quadratic-form limit: if `‖h_N‖ → 0` and `‖h_N‖²_HS → v` then `rvsQuad h_N ⇒ N(0, v/2)`. -/
theorem rvs_gauss_law_quad {m : ℕ → ℕ} (h : ∀ N, RvsV (m N) →L[ℝ] RvsV (m N))
    (hh : ∀ N, (h N).toLinearMap.IsSymmetric) (v : ℝ≥0)
    (hop : Tendsto (fun N => ‖h N‖) atTop (𝓝 0))
    (hv : Tendsto (fun N => rvsHS (h N)) atTop (𝓝 (v : ℝ))) :
    TendstoInDistribution (fun N => rvsQuad (h N)) atTop (id : ℝ → ℝ)
      (fun N => stdGaussian (RvsV (m N))) (gaussianReal 0 (v / 2)) := by
  apply TendstoInDistribution.of_tendsto_charFun
  · intro N
    exact (Continuous.measurable (by unfold rvsQuad; fun_prop)).aemeasurable
  · exact measurable_id.aemeasurable
  intro t
  rw [Measure.map_id]
  have hc : (0 : ℝ) < 1 / (2 * (|t| + 1)) := by positivity
  have hc2 : |t| * (1 / (2 * (|t| + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg t]
  have hR : ∀ N, ∃ R : ℂ, ‖h N‖ < 1 / (2 * (|t| + 1)) →
      charFun ((stdGaussian (RvsV (m N))).map (rvsQuad (h N))) t
        = cexp (((-(t ^ 2 / 4) * rvsHS (h N) : ℝ) : ℂ) + R) ∧
      ‖R‖ ≤ |t| ^ 3 / 3 * (‖h N‖ * rvsHS (h N)) := by
    intro N
    by_cases hN : ‖h N‖ < 1 / (2 * (|t| + 1))
    · obtain ⟨b, lam, hb, hlam⟩ := rvs_spec (h N) (hh N)
      have ht : ∀ i, |t * lam i| ≤ 1 / 2 := fun i => by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left ((hlam i).trans hN.le) (abs_nonneg t)).trans hc2
      obtain ⟨R, hRe, hRb⟩ := rvs_charFun_approx (h N) b lam hb t ht
      refine ⟨R, fun _ => ⟨?_, ?_⟩⟩
      · rw [hRe, rvs_HS_eq (h N) b lam hb]
      · exact hRb.trans (mul_le_mul_of_nonneg_left (rvs_cube_sum_le (h N) b lam hb hlam)
          (by positivity))
    · exact ⟨0, fun h' => absurd h' hN⟩
  choose R hR using hR
  have ha : Tendsto (fun N => |t| ^ 3 / 3 * (‖h N‖ * rvsHS (h N))) atTop (𝓝 0) := by
    have := (hop.mul hv).const_mul (|t| ^ 3 / 3)
    simpa using this
  have hRlim : Tendsto (fun N => R N) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ha
    exact (hop.eventually (gt_mem_nhds hc)).mono fun N hN => (hR N hN).2
  have hA : Tendsto (fun N => (((-(t ^ 2 / 4)) * rvsHS (h N) : ℝ) : ℂ)) atTop
      (𝓝 (((-(t ^ 2 / 4)) * (v : ℝ) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hv.const_mul _)
  have hB : Tendsto (fun N => cexp (((-(t ^ 2 / 4)) * rvsHS (h N) : ℝ) : ℂ)) atTop
      (𝓝 (cexp (((-(t ^ 2 / 4)) * (v : ℝ) : ℝ) : ℂ))) :=
    (Complex.continuous_exp.tendsto _).comp hA
  have hC : Tendsto (fun N => cexp (R N)) atTop (𝓝 1) := by
    have := (Complex.continuous_exp.tendsto 0).comp hRlim
    rw [Complex.exp_zero] at this
    exact this
  have hprod := hB.mul hC
  rw [mul_one] at hprod
  have htgt : charFun (gaussianReal 0 (v / 2)) t
      = cexp (((-(t ^ 2 / 4)) * (v : ℝ) : ℝ) : ℂ) := by
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [htgt]
  refine Tendsto.congr' ?_ hprod
  exact (hop.eventually (gt_mem_nhds hc)).mono fun N hN => by
    dsimp only
    rw [(hR N hN).1, Complex.exp_add]


/-- `rvsM h_N → v/4` when `‖h_N‖ → 0` and `‖h_N‖²_HS → v`. -/
theorem rvs_gauss_law_M {m : ℕ → ℕ} (h : ∀ N, RvsV (m N) →L[ℝ] RvsV (m N))
    (hh : ∀ N, (h N).toLinearMap.IsSymmetric) (v : ℝ≥0)
    (hop : Tendsto (fun N => ‖h N‖) atTop (𝓝 0))
    (hv : Tendsto (fun N => rvsHS (h N)) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun N => rvsM (h N)) atTop (𝓝 ((v : ℝ) / 4)) := by
  have hd : Tendsto (fun N => rvsM (h N) - rvsHS (h N) / 4) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hop.mul hv)
    exact (hop.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun N hN => by
      rw [Real.norm_eq_abs]
      exact rvs_M_norm_bound (h N) (hh N) hN.le
  have hs := (hd.add (hv.div_const 4))
  rw [zero_add] at hs
  refine Tendsto.congr (fun N => ?_) hs
  ring

/-- Large deviations for the square-root weight: for `ε > 0`,
`γ_N {ε ≤ exp(-(rvsM + rvsQuad))} → 0` when `‖h_N‖ ≤ 1/8` and `‖h_N‖²_HS → ∞`. -/
theorem rvs_gauss_law_prob {m : ℕ → ℕ} (h : ∀ N, RvsV (m N) →L[ℝ] RvsV (m N))
    (hh : ∀ N, (h N).toLinearMap.IsSymmetric)
    (hop : ∀ᶠ N in atTop, ‖h N‖ ≤ 1 / 8)
    (hHS : Tendsto (fun N => rvsHS (h N)) atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => (stdGaussian (RvsV (m N))).real
      {y | ε ≤ rexp (-(rvsM (h N) + rvsQuad (h N) y))}) atTop (𝓝 0) := by
  set δ : ℝ := Real.sqrt ε with hδdef
  have hδ : 0 < δ := Real.sqrt_pos.mpr hε
  have hsq : ∀ x : ℝ, rexp (-x) = rexp (-x / 2) ^ 2 := fun x => by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have bound : ∀ N, ‖h N‖ ≤ 1 / 8 →
      (stdGaussian (RvsV (m N))).real {y | ε ≤ rexp (-(rvsM (h N) + rvsQuad (h N) y))}
        ≤ rexp (-(rvsHS (h N)) / 200) / δ := by
    intro N hN
    obtain ⟨b, lam, hb, hlam⟩ := rvs_spec (h N) (hh N)
    have hlam' : ∀ i, |lam i| ≤ 1 / 8 := fun i => (hlam i).trans hN
    have hl : ∀ i, -1 < lam i := fun i => by
      linarith [(abs_le.mp (hlam' i)).1]
    have hint := rvs_integrable_sqrt (h N) b lam hb hl
    have hmom := rvs_sqrt_moment (h N) b lam hb hlam'
    have hmark : δ * (stdGaussian (RvsV (m N))).real
        {y | δ ≤ rexp (-(rvsM (h N) + rvsQuad (h N) y) / 2)}
        ≤ ∫ y, rexp (-(rvsM (h N) + rvsQuad (h N) y) / 2) ∂(stdGaussian (RvsV (m N))) :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y => (exp_pos _).le) hint δ
    have hsub : {y | ε ≤ rexp (-(rvsM (h N) + rvsQuad (h N) y))}
        ⊆ {y | δ ≤ rexp (-(rvsM (h N) + rvsQuad (h N) y) / 2)} := by
      intro y hy
      simp only [mem_setOf_eq] at hy ⊢
      calc δ = Real.sqrt ε := rfl
        _ ≤ Real.sqrt (rexp (-(rvsM (h N) + rvsQuad (h N) y))) := Real.sqrt_le_sqrt hy
        _ ≤ rexp (-(rvsM (h N) + rvsQuad (h N) y) / 2) :=
          Real.sqrt_le_iff.mpr ⟨(exp_pos _).le, (hsq _).le⟩
    have hmono := measureReal_mono (μ := stdGaussian (RvsV (m N))) hsub
    have key : δ * (stdGaussian (RvsV (m N))).real
        {y | ε ≤ rexp (-(rvsM (h N) + rvsQuad (h N) y))}
        ≤ rexp (-(rvsHS (h N)) / 200) :=
      (mul_le_mul_of_nonneg_left hmono hδ.le).trans (hmark.trans hmom)
    rw [le_div_iff₀ hδ, mul_comm]
    exact key
  have hexp : Tendsto (fun N => rexp (-(rvsHS (h N)) / 200 ) / δ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => rexp (-(rvsHS (h N)) / 200)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp hHS).atBot_div_const (by norm_num))
    have := h1.div_const δ
    rwa [zero_div] at this
  refine squeeze_zero' ?_ (hop.mono fun N hN => bound N hN) hexp
  exact Eventually.of_forall fun N => measureReal_nonneg

/-- Main law theorem: quadratic form converges in law, `rvsM` converges, and the weight
`exp(-(rvsM + rvsQuad))` tends to zero in probability in the high-variance regime. -/
theorem rvs_gauss_law {m : ℕ → ℕ} (h : ∀ N, RvsV (m N) →L[ℝ] RvsV (m N))
    (hh : ∀ N, (h N).toLinearMap.IsSymmetric) (v : ℝ≥0)
    (hop : Tendsto (fun N => ‖h N‖) atTop (𝓝 0))
    (hv : Tendsto (fun N => rvsHS (h N)) atTop (𝓝 (v : ℝ))) :
    TendstoInDistribution (fun N => rvsQuad (h N)) atTop (id : ℝ → ℝ)
      (fun N => stdGaussian (RvsV (m N))) (gaussianReal 0 (v / 2))
    ∧ Tendsto (fun N => rvsM (h N)) atTop (𝓝 ((v : ℝ) / 4)) :=
  ⟨rvs_gauss_law_quad h hh v hop hv, rvs_gauss_law_M h hh v hop hv⟩

end RieszChaos.ProofsB
