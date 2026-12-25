module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpMarginalBase

/-!
# Marginal jets: the dominated-differentiation assembly

This file completes `RieszChaos.I1.marginal_jets` from the restricted phase jets
and their decay/integrability lemmas proved in `SPExpMarginalBase`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos

set_option maxHeartbeats 700000 in
/-- **Marginal jets.**  If `f : Phase → ℝ` is `C^m` with exponentially decaying
iterated derivatives, then `ρ y = ∫ v, f (y, v) dv` has iterated derivatives
`iteratedFDeriv ℝ j ρ y = ∫ v, yJet j f y v dv` with exponential decay, and
each `iteratedFDeriv ℝ j ρ` (`j < m`) is differentiable with derivative
`curryLeft (iteratedFDeriv ℝ (j+1) ρ y)`.

The proof uses no `Integrable`/`AEStronglyMeasurable` statement on the
CLM-valued jets: the dominated modulus is the real-valued double integral
over `(0, 1] × Pos`, and the derivative is assembled through
`hasFDerivAt_iff_isLittleO_nhds_zero` and the standard operator-norm bound
`‖∫ ...‖ ≤ ∫ ‖...‖`.  This avoids the `ContinuousLinearMap`/`ContinuousENorm`
instance diamond of the CLM-valued dominated-differentiation API. -/
theorem marginal_jets {m : ℕ} {f : Phase → ℝ} (hf : ContDiff ℝ m f)
    (hb : ∀ j ≤ m, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j f z‖ ≤ C * Real.exp (-(c * ‖z‖))) :
    (∀ j ≤ m, iteratedFDeriv ℝ j (fun y => ∫ v : Pos, f (y, v)) =
        fun y => ∫ v : Pos, yJet j f y v) ∧
      (∀ j ≤ m, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ y : Pos,
        ‖iteratedFDeriv ℝ j (fun y => ∫ v : Pos, f (y, v)) y‖ ≤
          C * Real.exp (-(c * ‖y‖))) ∧
      (∀ j < m, ∀ y : Pos, HasFDerivAt (fun y' => ∫ v : Pos, yJet j f y' v)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
          (∫ v : Pos, yJet (j + 1) f y v)) y) := by
  let ρ : Pos → ℝ := fun y => ∫ v : Pos, f (y, v)
  have hint : ∀ j ≤ m, ∀ y : Pos, Integrable (fun v : Pos => yJet j f y v) volume := by
    intro j hj y
    obtain ⟨C, c, hC0, hc, hC⟩ := hb j hj
    exact yJet_integrable hf hj hC0 hc hC y
  -- Differentiability of the integral representation of the restricted jets.
  have hfd : ∀ j < m, ∀ y : Pos, HasFDerivAt (fun y' => ∫ v : Pos, yJet j f y' v)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (∫ v : Pos, yJet (j + 1) f y v)) y := by
    intro j hj y
    obtain ⟨Cq, cq, hCq0, hcq, hCq⟩ := hb (j + 1) (by omega)
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
    let L : Pos →L[ℝ] (Pos [×j]→L[ℝ] ℝ) := e (∫ v : Pos, yJet (j + 1) f y v)
    have hψc : Continuous (fun v : Pos => yJet (j + 1) f y v) :=
      yJet_continuous hf (by omega) y
    have hψint : Integrable (fun v : Pos => yJet (j + 1) f y v) volume :=
      hint (j + 1) (by omega) y
    have hLapply : ∀ h : Pos, L h = ∫ v : Pos,
        (e (yJet (j + 1) f y v)) h :=
      fun h => curryLeft_integral_apply hψc hψint h
    -- a finite measure on `(0, 1]`
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)
    haveI hμfin : IsFiniteMeasure μ := by
      constructor
      simp only [μ, Measure.restrict_apply_univ]
      rw [Real.volume_Ioc]
      norm_num
    -- the modulus double integral
    let F : Pos → ℝ × Pos → ℝ := fun h p =>
      ‖yJet (j + 1) f (y + p.1 • h) p.2 - yJet (j + 1) f y p.2‖
    have hFcont : ∀ h : Pos, Continuous (F h) := by
      intro h
      have h1 : Continuous (fun p : ℝ × Pos => yJet (j + 1) f (y + p.1 • h) p.2) :=
        (yJet_joint_continuous hf (by omega)).comp
          (by fun_prop : Continuous fun p : ℝ × Pos => ((y + p.1 • h), p.2))
      have h2 : Continuous (fun p : ℝ × Pos => yJet (j + 1) f y p.2) :=
        (yJet_continuous hf (by omega) y).comp continuous_snd
      exact (h1.sub h2).norm
    let bound : ℝ × Pos → ℝ := fun p => 2 * Cq * Real.exp (-(cq * ‖p.2‖))
    have hbound_int : Integrable bound (μ.prod (volume : Measure Pos)) := by
      have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
      have h2 : Integrable (fun v : Pos => 2 * Cq * Real.exp (-(cq * ‖v‖))) volume :=
        (spExp_integrable_exp_neg_norm hcq).const_mul (2 * Cq)
      have h3 := Integrable.mul_prod (μ := μ) (ν := volume) h1 h2
      simpa [bound] using h3
    have hFbound_point : ∀ (h : Pos) (p : ℝ × Pos), ‖F h p‖ ≤ bound p := by
      intro h p
      have key : ∀ y' : Pos, ‖yJet (j + 1) f y' p.2‖ ≤ Cq * Real.exp (-(cq * ‖p.2‖)) := by
        intro y'
        refine (norm_yJet_le _ _ _ _).trans ((hCq _).trans ?_)
        apply mul_le_mul_of_nonneg_left _ hCq0
        apply Real.exp_le_exp.mpr
        have hv : ‖p.2‖ ≤ ‖((y', p.2) : Phase)‖ := by
          rw [Prod.norm_def]; exact le_max_right _ _
        nlinarith
      have hFn : ‖F h p‖ = ‖yJet (j + 1) f (y + p.1 • h) p.2 - yJet (j + 1) f y p.2‖ :=
        Real.norm_of_nonneg (norm_nonneg _)
      rw [hFn]
      calc ‖yJet (j + 1) f (y + p.1 • h) p.2 - yJet (j + 1) f y p.2‖
          ≤ ‖yJet (j + 1) f (y + p.1 • h) p.2‖ + ‖yJet (j + 1) f y p.2‖ := norm_sub_le _ _
        _ ≤ Cq * Real.exp (-(cq * ‖p.2‖)) + Cq * Real.exp (-(cq * ‖p.2‖)) :=
            add_le_add (key _) (key _)
        _ = bound p := by simp only [bound]; ring
    have htend : Tendsto (fun h : Pos => ∫ p, F h p ∂(μ.prod (volume : Measure Pos)))
        (𝓝 0) (𝓝 0) := by
      have hlim : Tendsto (fun h : Pos => ∫ p, F h p ∂(μ.prod (volume : Measure Pos)))
          (𝓝 0) (𝓝 (∫ p, F 0 p ∂(μ.prod (volume : Measure Pos)))) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (l := 𝓝 (0 : Pos)) (bound := bound) ?_ ?_ hbound_int ?_
        · exact Filter.Eventually.of_forall fun h =>
            (hFcont h).stronglyMeasurable.aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun h => Filter.Eventually.of_forall (hFbound_point h)
        · refine Filter.Eventually.of_forall fun p => ?_
          have h1 : Tendsto (fun h : Pos => yJet (j + 1) f (y + p.1 • h) p.2)
              (𝓝 0) (𝓝 (yJet (j + 1) f y p.2)) := by
            have hc : Continuous (fun h : Pos => yJet (j + 1) f (y + p.1 • h) p.2) :=
              (yJet_joint_continuous (m := m) (j := j + 1) hf (by omega)).comp
                (by fun_prop : Continuous fun h : Pos => ((y + p.1 • h), p.2))
            have := hc.tendsto (0 : Pos)
            have h0 : y + p.1 • (0 : Pos) = y := by simp
            rw [h0] at this
            exact this
          have hsub : Tendsto (fun h : Pos =>
              yJet (j + 1) f (y + p.1 • h) p.2 - yJet (j + 1) f y p.2)
              (𝓝 0) (𝓝 (0 : Pos [×(j+1)]→L[ℝ] ℝ)) := by
            have h := h1.sub (tendsto_const_nhds :
              Tendsto (fun _ : Pos => yJet (j + 1) f y p.2) (𝓝 0) (𝓝 (yJet (j + 1) f y p.2)))
            have h0 : yJet (j + 1) f y p.2 - yJet (j + 1) f y p.2 = 0 := sub_self _
            rwa [h0] at h
          have hsubn : Tendsto (fun h : Pos =>
              ‖yJet (j + 1) f (y + p.1 • h) p.2 - yJet (j + 1) f y p.2‖)
              (𝓝 0) (𝓝 0) := by
            have h := hsub.norm
            rw [norm_zero] at h
            exact h
          simpa [F] using hsubn
      have hzero : (∫ p, F 0 p ∂(μ.prod (volume : Measure Pos))) = 0 := by
        have h0 : ∀ p : ℝ × Pos, F 0 p = 0 := by
          intro p; simp [F]
        rw [show (fun p => F 0 p) = fun _ => 0 from funext h0, integral_zero]
      rwa [hzero] at hlim
    have hmod : ∀ ε > 0, ∃ δ > 0, ∀ h : Pos, ‖h‖ < δ →
        ∫ p, F h p ∂(μ.prod (volume : Measure Pos)) ≤ ε := by
      intro ε hε
      have h := (Metric.tendsto_nhds.mp htend) ε hε
      rw [Metric.eventually_nhds_iff] at h
      obtain ⟨δ, hδ, hball⟩ := h
      refine ⟨δ, hδ, fun h' hh => ?_⟩
      have hdist := hball (show dist h' (0 : Pos) < δ by simpa [dist_eq_norm] using hh)
      rw [Real.dist_eq, sub_zero] at hdist
      have hnn : 0 ≤ ∫ p, F h' p ∂(μ.prod (volume : Measure Pos)) :=
        integral_nonneg fun p => norm_nonneg _
      rw [abs_of_nonneg hnn] at hdist
      exact le_of_lt hdist
    -- Differentiability from the modulus of continuity.
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hδprop⟩ := hmod (c / 2) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : Pos) hδ] with h hh
    have hhnorm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hh
    have hDsmall := hδprop h hhnorm
    -- the difference identity
    have hexp : ∀ v : Pos, yJet j f (y + h) v - yJet j f y v =
        ∫ t in (0 : ℝ)..1, (e (yJet (j + 1) f (y + t • h) v)) h :=
      fun v => yJet_sub_integral hf (by omega) v y h
    have hIntA := yJet_tavg_integrable (f := f) hf (j := j) (by omega) hCq0 hcq hCq y h
    have hIntB := yJet_eval_integrable (f := f) hf (j := j) (by omega) hCq0 hcq hCq y h
    have hIntAB : ∀ v : Pos,
        (∫ t in (0 : ℝ)..1, (e (yJet (j + 1) f (y + t • h) v)) h) -
          (e (yJet (j + 1) f y v)) h =
        ∫ t in (0 : ℝ)..1,
          (e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h := by
      intro v
      have hc1 : Continuous (fun t : ℝ => (e (yJet (j + 1) f (y + t • h) v)) h) := by
        have hbase : Continuous (fun t : ℝ => yJet (j + 1) f (y + t • h) v) :=
          (yJet_continuous_left hf (by omega) v).comp (by fun_prop)
        exact (e.continuous.comp hbase).clm_apply continuous_const
      have hsub_t := intervalIntegral.integral_sub (μ := volume) (a := (0:ℝ)) (b := 1)
        (hc1.intervalIntegrable (μ := volume) 0 1)
        (intervalIntegrable_const (μ := volume) (c := (e (yJet (j + 1) f y v)) h))
      have hconst : (∫ t in (0 : ℝ)..1, (e (yJet (j + 1) f y v)) h) =
          (e (yJet (j + 1) f y v)) h := by
        rw [intervalIntegral.integral_const]; simp
      have hpt : ∀ t : ℝ,
          (e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h =
          (e (yJet (j + 1) f (y + t • h) v)) h - (e (yJet (j + 1) f y v)) h := by
        intro t
        rw [show e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v) =
            e (yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v) from (e.map_sub _ _).symm]
        rfl
      simp_rw [hpt]
      rw [hsub_t, hconst]
    have hsub : (∫ v : Pos, yJet j f (y + h) v) - (∫ v : Pos, yJet j f y v) - L h =
        ∫ v : Pos, ∫ t in (0 : ℝ)..1,
          (e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h := by
      have hD1 : (∫ v : Pos, yJet j f (y + h) v) - (∫ v : Pos, yJet j f y v) =
          ∫ v : Pos, (yJet j f (y + h) v - yJet j f y v) :=
        (integral_sub (hint j (by omega) (y + h)) (hint j (by omega) y)).symm
      have hrw1 : ∫ v : Pos, (yJet j f (y + h) v - yJet j f y v) =
          ∫ v : Pos, ∫ t in (0 : ℝ)..1, (e (yJet (j + 1) f (y + t • h) v)) h := by
        congr 1
        funext v
        exact hexp v
      have hBconst : (∫ v : Pos, (e (yJet (j + 1) f y v)) h) =
          ∫ v : Pos, ∫ t in (0 : ℝ)..1, (e (yJet (j + 1) f y v)) h := by
        congr 1
        funext v
        rw [intervalIntegral.integral_const]
        simp
      have hIntBt : Integrable (fun v : Pos =>
          ∫ t in (0 : ℝ)..1, (e (yJet (j + 1) f y v)) h) volume := by
        have heq : (fun v : Pos => ∫ t in (0 : ℝ)..1, (e (yJet (j + 1) f y v)) h) =
            fun v : Pos => (e (yJet (j + 1) f y v)) h := by
          funext v
          rw [intervalIntegral.integral_const]
          simp
        rw [heq]
        exact hIntB
      rw [hD1, hrw1, hLapply h, hBconst]
      rw [← integral_sub hIntA hIntBt]
      congr 1
      funext v
      rw [show (∫ t in (0:ℝ)..1, (e (yJet (j + 1) f y v)) h) = (e (yJet (j + 1) f y v)) h from by
        rw [intervalIntegral.integral_const]; simp]
      exact hIntAB v
    -- the norm bound
    have hIntABint : Integrable (fun v : Pos => ∫ t in (0 : ℝ)..1,
        (e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h) volume := by
      have heq : (fun v : Pos => ∫ t in (0 : ℝ)..1,
          (e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h) =
          fun v : Pos => (∫ t in (0 : ℝ)..1, (e (yJet (j + 1) f (y + t • h) v)) h) -
            (e (yJet (j + 1) f y v)) h := by
        funext v
        exact (hIntAB v).symm
      rw [heq]
      exact hIntA.sub hIntB
    -- modulus integrability
    have hIntNorm : Integrable (fun v : Pos => ∫ t in (0 : ℝ)..1,
        ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖) volume := by
      have hjc : Continuous (Function.uncurry (fun (v : Pos) (t : ℝ) =>
          ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖)) := by
        have hbase : Continuous (fun q : Pos × ℝ =>
            ‖yJet (j + 1) f (y + q.2 • h) q.1 - yJet (j + 1) f y q.1‖) := by
          have h1 : Continuous (fun q : Pos × ℝ => yJet (j + 1) f (y + q.2 • h) q.1) :=
            (yJet_joint_continuous hf (by omega)).comp
              (by fun_prop : Continuous fun q : Pos × ℝ => ((y + q.2 • h), q.1))
          have h2 : Continuous (fun q : Pos × ℝ => yJet (j + 1) f y q.1) :=
            (yJet_continuous hf (by omega) y).comp continuous_fst
          exact (h1.sub h2).norm
        exact hbase
      have hcontv := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hjc 0 1
      refine ((spExp_integrable_exp_neg_norm hcq).const_mul (2 * Cq)).mono'
        hcontv.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖ ≤
            2 * Cq * Real.exp (-(cq * ‖v‖)) := by
        intro t _
        have key : ∀ y' : Pos, ‖yJet (j + 1) f y' v‖ ≤ Cq * Real.exp (-(cq * ‖v‖)) := by
          intro y'
          refine (norm_yJet_le _ _ _ _).trans ((hCq _).trans ?_)
          apply mul_le_mul_of_nonneg_left _ hCq0
          apply Real.exp_le_exp.mpr
          have hv : ‖v‖ ≤ ‖((y', v) : Phase)‖ := by
            rw [Prod.norm_def]; exact le_max_right _ _
          nlinarith
        calc ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖
            ≤ ‖yJet (j + 1) f (y + t • h) v‖ + ‖yJet (j + 1) f y v‖ := norm_sub_le _ _
          _ ≤ Cq * Real.exp (-(cq * ‖v‖)) + Cq * Real.exp (-(cq * ‖v‖)) :=
              add_le_add (key _) (key _)
          _ = 2 * Cq * Real.exp (-(cq * ‖v‖)) := by ring
      have hcont_norm : Continuous (fun t : ℝ =>
          ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖) := by
        have hbase : Continuous (fun t : ℝ => yJet (j + 1) f (y + t • h) v) :=
          (yJet_continuous_left hf (by omega) v).comp (by fun_prop)
        exact (hbase.sub continuous_const).norm
      calc ‖∫ t in (0 : ℝ)..1, ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖‖
          ≤ ∫ t in (0 : ℝ)..1, ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖ := by
            rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun t _ => norm_nonneg _))]
        _ ≤ ∫ t in (0 : ℝ)..1, 2 * Cq * Real.exp (-(cq * ‖v‖)) :=
            intervalIntegral.integral_mono_on zero_le_one
              (hcont_norm.intervalIntegrable _ _) intervalIntegrable_const (fun t ht => hpt t ht)
        _ = 2 * Cq * Real.exp (-(cq * ‖v‖)) := by
            rw [intervalIntegral.integral_const]; simp
    have hIntNormH : Integrable (fun v : Pos => (∫ t in (0 : ℝ)..1,
        ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖) * ‖h‖) volume :=
      hIntNorm.mul_const ‖h‖
    have hpt_norm : ∀ v : Pos, ‖∫ t in (0 : ℝ)..1,
          (e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h‖ ≤
        (∫ t in (0 : ℝ)..1, ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖) * ‖h‖ := by
      intro v
      have hc1 : Continuous (fun t : ℝ =>
          (e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h) := by
        have hbase : Continuous (fun t : ℝ => yJet (j + 1) f (y + t • h) v) :=
          (yJet_continuous_left hf (by omega) v).comp (by fun_prop)
        have h2 : Continuous (fun t : ℝ => e (yJet (j + 1) f (y + t • h) v)) :=
          e.continuous.comp hbase
        exact (h2.sub continuous_const).clm_apply continuous_const
      have hpt : ∀ t : ℝ,
          ‖(e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h‖ ≤
            ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖ * ‖h‖ := by
        intro t
        rw [show e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v) =
            e (yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v) from (e.map_sub _ _).symm]
        calc ‖(e (yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v)) h‖
            ≤ ‖e (yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v)‖ * ‖h‖ :=
              (e (yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v)).le_opNorm h
          _ = ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖ * ‖h‖ := by
              rw [LinearIsometryEquiv.norm_map]
      have hcont_norm : Continuous (fun t : ℝ =>
          ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖ * ‖h‖) := by
        have hbase : Continuous (fun t : ℝ => yJet (j + 1) f (y + t • h) v) :=
          (yJet_continuous_left hf (by omega) v).comp (by fun_prop)
        exact ((hbase.sub continuous_const).norm).mul continuous_const
      calc ‖∫ t in (0 : ℝ)..1, (e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h‖
          ≤ ∫ t in (0 : ℝ)..1,
              ‖(e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1,
              ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖ * ‖h‖ :=
            intervalIntegral.integral_mono_on zero_le_one
              (hc1.norm.intervalIntegrable _ _)
              (hcont_norm.intervalIntegrable _ _) (fun t _ => hpt t)
        _ = (∫ t in (0 : ℝ)..1,
              ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖) * ‖h‖ := by
            rw [intervalIntegral.integral_mul_const]
    have hswap : (∫ v : Pos, ∫ t in (0 : ℝ)..1,
          ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖) =
        ∫ p, F h p ∂(μ.prod (volume : Measure Pos)) := by
      have h1 : ∀ v : Pos, (∫ t in (0 : ℝ)..1,
            ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖) =
          ∫ t, F h (t, v) ∂(volume.restrict (Set.Ioc (0:ℝ) 1)) := by
        intro v
        rw [intervalIntegral.integral_of_le zero_le_one]
      simp_rw [h1]
      have hIntF : Integrable (F h) ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod (volume : Measure Pos)) := by
        refine hbound_int.mono' (hFcont h).stronglyMeasurable.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => hFbound_point h p)
      rw [show (fun v : Pos => ∫ t, F h (t, v) ∂(volume.restrict (Set.Ioc (0:ℝ) 1))) =
          (fun v : Pos => ∫ t, F h (t, v) ∂μ) from rfl]
      rw [integral_prod_symm (F h) hIntF]
    have hbound_est : ‖∫ v : Pos, ∫ t in (0 : ℝ)..1,
          (e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h‖ ≤
        ‖h‖ * ∫ p, F h p ∂(μ.prod (volume : Measure Pos)) := by
      calc ‖∫ v : Pos, ∫ t in (0 : ℝ)..1,
          (e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h‖
        ≤ ∫ v : Pos, ‖∫ t in (0 : ℝ)..1,
            (e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v : Pos, (∫ t in (0 : ℝ)..1,
            ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖) * ‖h‖ :=
          integral_mono hIntABint.norm hIntNormH hpt_norm
      _ = (∫ v : Pos, ∫ t in (0 : ℝ)..1,
            ‖yJet (j + 1) f (y + t • h) v - yJet (j + 1) f y v‖) * ‖h‖ := by
          rw [integral_mul_const]
      _ = ‖h‖ * ∫ p, F h p ∂(μ.prod (volume : Measure Pos)) := by
          rw [hswap, mul_comm]
    have hfin : ‖(∫ v : Pos, yJet j f (y + h) v) - (∫ v : Pos, yJet j f y v) - L h‖ ≤
        c * ‖h‖ := by
      rw [hsub]
      calc ‖∫ v : Pos, ∫ t in (0 : ℝ)..1,
            (e (yJet (j + 1) f (y + t • h) v) - e (yJet (j + 1) f y v)) h‖
          ≤ ‖h‖ * ∫ p, F h p ∂(μ.prod (volume : Measure Pos)) := hbound_est
        _ ≤ ‖h‖ * (c / 2) := mul_le_mul_of_nonneg_left hDsmall (norm_nonneg _)
        _ ≤ ‖h‖ * c := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = c * ‖h‖ := by ring
    exact hfin
  -- the induction giving `iteratedFDeriv j ρ = ∫ yJet j f`
  have hA : ∀ j ≤ m, iteratedFDeriv ℝ j ρ = fun y => ∫ v : Pos, yJet j f y v := by
    intro j hj
    induction j with
    | zero =>
      funext y
      apply ContinuousMultilinearMap.ext
      intro w
      have h0 : iteratedFDeriv ℝ 0 ρ y =
          (continuousMultilinearCurryFin0 ℝ Pos ℝ).symm (ρ y) := rfl
      rw [h0]
      have hLval : (continuousMultilinearCurryFin0 ℝ Pos ℝ).symm (ρ y) w = ρ y := by
        have hw : w = (0 : Fin 0 → Pos) := Subsingleton.elim _ _
        rw [hw, ← continuousMultilinearCurryFin0_apply, LinearIsometryEquiv.apply_symm_apply]
      rw [hLval, ContinuousMultilinearMap.integral_apply (hint 0 (by omega) y) w]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => by
        change f (y, v) = (yJet 0 f y v) w
        rw [yJet_zero]
        have hw : w = (0 : Fin 0 → Pos) := Subsingleton.elim _ _
        rw [hw, ← continuousMultilinearCurryFin0_apply, LinearIsometryEquiv.apply_symm_apply]
    | succ j ih =>
      have hj' : j ≤ m := by omega
      funext y
      have h1 : fderiv ℝ (iteratedFDeriv ℝ j ρ) y =
          continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
            (∫ v : Pos, yJet (j + 1) f y v) := by
        rw [ih hj']
        exact (hfd j (by omega) y).fderiv
      have h2 : fderiv ℝ (iteratedFDeriv ℝ j ρ) y =
          continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
            (iteratedFDeriv ℝ (j + 1) ρ y) := by
        have h := congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (E := Pos) (F := ℝ)
          (f := ρ) (n := j)) y
        simpa [Function.comp_def] using h
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => Pos) ℝ).injective (h2.symm.trans h1)
  refine ⟨hA, ?_, hfd⟩
  intro j hj
  obtain ⟨C, c, hC0, hc, hC⟩ := hb j hj
  refine ⟨C * (∫ v : Pos, Real.exp (-(c / 2 * ‖v‖))), c / 2, ?_, by positivity, fun y => ?_⟩
  · exact mul_nonneg hC0 (integral_nonneg fun v => (Real.exp_pos _).le)
  rw [hA j hj]
  have hint_y := hint j hj y
  have hmajor : Integrable (fun v : Pos =>
      (C * Real.exp (-(c / 2 * ‖y‖))) * Real.exp (-(c / 2 * ‖v‖))) volume :=
    (spExp_integrable_exp_neg_norm (a := c / 2) (by positivity)).const_mul _
  have hnorm : ‖∫ v : Pos, yJet j f y v‖ ≤ ∫ v : Pos, ‖yJet j f y v‖ :=
    norm_integral_le_integral_norm _
  have hmono : (∫ v : Pos, ‖yJet j f y v‖) ≤
      ∫ v : Pos, (C * Real.exp (-(c / 2 * ‖y‖))) * Real.exp (-(c / 2 * ‖v‖)) :=
    integral_mono hint_y.norm hmajor (fun v => yJet_decay hC0 hc hC y v)
  have hint_eq : (∫ v : Pos, (C * Real.exp (-(c / 2 * ‖y‖))) *
        Real.exp (-(c / 2 * ‖v‖))) =
      C * Real.exp (-(c / 2 * ‖y‖)) * (∫ v : Pos, Real.exp (-(c / 2 * ‖v‖))) := by
    rw [integral_const_mul]
  calc ‖∫ v : Pos, yJet j f y v‖
      ≤ ∫ v : Pos, ‖yJet j f y v‖ := hnorm
    _ ≤ ∫ v : Pos, (C * Real.exp (-(c / 2 * ‖y‖))) * Real.exp (-(c / 2 * ‖v‖)) := hmono
    _ = C * Real.exp (-(c / 2 * ‖y‖)) * (∫ v : Pos, Real.exp (-(c / 2 * ‖v‖))) := hint_eq
    _ = (C * (∫ v : Pos, Real.exp (-(c / 2 * ‖v‖)))) * Real.exp (-(c / 2 * ‖y‖)) := by ring

end RieszChaos.I1
