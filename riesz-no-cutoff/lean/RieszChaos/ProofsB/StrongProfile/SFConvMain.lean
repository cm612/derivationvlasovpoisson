module

public import RieszChaos.ProofsB.StrongProfile.SFConvLimit
public import RieszChaos.ProofsB.StrongProfile.SFFixedPoint

/-!
# The `C¹` regularity theorem for the Riesz convolution

Uniform convergence of the regularised convolution and its derivative as
`R → 0⁺` yields `ContDiff ℝ 1` of `spConv α ρ`, the derivative formula
`fderiv (spConv α ρ) x = spConvDeriv α ρ x`, and the explicit derivative
bound `C * spConvDerivC`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

lemma spRegConv_uniform_tendsto {α C c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) :
    TendstoUniformly (fun n : ℕ => spRegConv α (spEps n) ρ) (spConv α ρ) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hα3 : α < 3 := by linarith
  have hden : 0 < 3 - α := by linarith
  have hpow := spEps_rpow_tendsto_zero (p := 3 - α) (by linarith)
  have hconst : Tendsto (fun n : ℕ =>
      (C * 2 * (4 * Real.pi / (3 - α))) * (3 * spEps n) ^ (3 - α))
      atTop (𝓝 ((C * 2 * (4 * Real.pi / (3 - α))) * 0)) :=
    hpow.const_mul _
  have htend : Tendsto (fun n : ℕ =>
      C * 2 * (4 * Real.pi * (3 * spEps n) ^ (3 - α) / (3 - α)))
      atTop (𝓝 0) := by
    have h0 : (C * 2 * (4 * Real.pi / (3 - α))) * 0 = 0 := mul_zero _
    rw [h0] at hconst
    refine hconst.congr fun n => ?_
    ring
  have hev := (Metric.tendsto_nhds.mp htend ε hε)
  filter_upwards [hev] with n hn
  intro x
  have hb0 : 0 ≤ C * 2 * (4 * Real.pi * (3 * spEps n) ^ (3 - α) / (3 - α)) := by
    have hbase : 0 ≤ 3 * spEps n :=
      mul_nonneg (by norm_num) (spEps_pos n).le
    have hr : 0 ≤ (3 * spEps n) ^ (3 - α) :=
      Real.rpow_nonneg hbase _
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hb0] at hn
  rw [dist_eq_norm]
  exact (spConv_sub_reg_bound hα hα2 (spEps_pos n) hC0 hc hρc hρ x).trans_lt hn

lemma spRegConvDeriv_uniform_tendsto {α C c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) :
    TendstoUniformly (fun n : ℕ => spRegConvDeriv α (spEps n) ρ)
      (spConvDeriv α ρ) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hden : 0 < 2 - α := by linarith
  let C0 : ℝ := spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)
  have hpow := spEps_rpow_tendsto_zero (p := 2 - α) (by linarith)
  have hconst : Tendsto (fun n : ℕ =>
      (C * C0 * (4 * Real.pi / (2 - α))) * (3 * spEps n) ^ (2 - α))
      atTop (𝓝 ((C * C0 * (4 * Real.pi / (2 - α))) * 0)) :=
    hpow.const_mul _
  have htend : Tendsto (fun n : ℕ =>
      C * C0 * (4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α)))
      atTop (𝓝 0) := by
    have h0 : (C * C0 * (4 * Real.pi / (2 - α))) * 0 = 0 := mul_zero _
    rw [h0] at hconst
    refine hconst.congr fun n => ?_
    ring
  have hev := (Metric.tendsto_nhds.mp htend ε hε)
  filter_upwards [hev] with n hn
  intro x
  have hC00 : 0 ≤ C0 := by
    have h1 := (spRkFarDerivC_spec α hα).1
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (α + 1) := Real.rpow_nonneg (by norm_num) _
    simp only [C0]; nlinarith [hα]
  have hb0 : 0 ≤ C * C0 * (4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α)) := by
    have hbase : 0 ≤ 3 * spEps n :=
      mul_nonneg (by norm_num) (spEps_pos n).le
    have hr : 0 ≤ (3 * spEps n) ^ (2 - α) :=
      Real.rpow_nonneg hbase _
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hb0] at hn
  rw [dist_eq_norm]
  exact (spConvDeriv_sub_reg_bound hα hα2 (spEps_pos n) hC0 hc hρc hρ x).trans_lt hn

/-- Joint `C¹` regularity and derivative bounds for the Riesz convolution
of a continuous Gaussian-decaying density. -/
theorem spConv_contDiff {α C c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) :
    ContDiff ℝ 1 (spConv α ρ) ∧
    (∀ x : Pos, fderiv ℝ (spConv α ρ) x = spConvDeriv α ρ x) ∧
    (∀ x : Pos, ‖fderiv ℝ (spConv α ρ) x‖ ≤ C * spConvDerivC α c hα hα2 hc) := by
  have hUnifVal := spRegConv_uniform_tendsto hα hα2 hC0 hc hρc hρ
  have hUnifDer := spRegConvDeriv_uniform_tendsto hα hα2 hC0 hc hρc hρ
  have hfReg : ∀ (n : ℕ) (x : Pos),
      HasFDerivAt (spRegConv α (spEps n) ρ) (spRegConvDeriv α (spEps n) ρ x) x :=
    fun n x => spRegConv_hasFDerivAt hα hα2 (spEps_pos n) hC0 hc hρc hρ x
  have hfg : ∀ x : Pos,
      Tendsto (fun n : ℕ => spRegConv α (spEps n) ρ x) atTop (𝓝 (spConv α ρ x)) := by
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h := (Metric.tendstoUniformly_iff.mp hUnifVal) ε hε
    filter_upwards [h] with n hn
    simpa [dist_eq_norm, norm_sub_rev] using hn x
  have hDeriv : ∀ x : Pos, HasFDerivAt (spConv α ρ) (spConvDeriv α ρ x) x :=
    fun x => hasFDerivAt_of_tendstoUniformly hUnifDer hfReg hfg x
  have hDiff : Differentiable ℝ (spConv α ρ) :=
    fun x => (hDeriv x).differentiableAt
  have hfderiv_eq : ∀ x : Pos, fderiv ℝ (spConv α ρ) x = spConvDeriv α ρ x :=
    fun x => (hDeriv x).fderiv
  have hDerCont : Continuous (spConvDeriv α ρ) := by
    have hreg : ∀ n : ℕ, Continuous (spRegConvDeriv α (spEps n) ρ) :=
      fun n => spRegConvDeriv_continuous hα (spEps_pos n) hC0 hc hρc hρ
    exact hUnifDer.continuous (Filter.Eventually.of_forall hreg).frequently
  refine ⟨?_, hfderiv_eq, ?_⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨hDiff, ?_⟩
    have hfun : fderiv ℝ (spConv α ρ) = spConvDeriv α ρ := funext hfderiv_eq
    rw [hfun]
    exact hDerCont
  · intro x
    rw [hfderiv_eq x]
    obtain ⟨hCder0, hKderInt, hKderBd⟩ := spConvDerivC_spec α c hα hα2 hc
    let F : Pos → (Pos →L[ℝ] Pos) := fun y => ρ y • fderiv ℝ (rieszKernel α) (x - y)
    have hKdmeas : Measurable (fun y : Pos => fderiv ℝ (rieszKernel α) (x - y)) :=
      (measurable_fderiv ℝ (rieszKernel α)).comp
        (measurable_const.sub measurable_id)
    have hmajor : Integrable (fun y : Pos =>
        C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2))) volume :=
      (hKderInt x).const_mul C
    have hFint : Integrable F (volume : Measure Pos) := by
      have hFmeas : AEStronglyMeasurable F (volume : Measure Pos) := by
        have h1 : AEStronglyMeasurable (fun y : Pos => ρ y) (volume : Measure Pos) :=
          hρc.aestronglyMeasurable
        have h2 : AEStronglyMeasurable
            (fun y : Pos => fderiv ℝ (rieszKernel α) (x - y)) (volume : Measure Pos) :=
          hKdmeas.aestronglyMeasurable
        have hsm := h1.smul h2
        change AEStronglyMeasurable (fun y : Pos => ρ y •
          fderiv ℝ (rieszKernel α) (x - y)) volume at hsm
        exact hsm
      refine hmajor.mono' hFmeas (Filter.Eventually.of_forall fun y => ?_)
      change ‖ρ y • fderiv ℝ (rieszKernel α) (x - y)‖ ≤ _
      rw [norm_smul]
      calc ‖ρ y‖ * ‖fderiv ℝ (rieszKernel α) (x - y)‖
          ≤ (C * Real.exp (-c * ‖y‖ ^ 2)) * ‖fderiv ℝ (rieszKernel α) (x - y)‖ :=
            mul_le_mul_of_nonneg_right (hρ y) (norm_nonneg _)
        _ = C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) := by ring
    have hpoint : ∀ y : Pos, ‖F y‖ ≤
        C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) := by
      intro y
      change ‖ρ y • fderiv ℝ (rieszKernel α) (x - y)‖ ≤ _
      rw [norm_smul]
      calc ‖ρ y‖ * ‖fderiv ℝ (rieszKernel α) (x - y)‖
          ≤ (C * Real.exp (-c * ‖y‖ ^ 2)) * ‖fderiv ℝ (rieszKernel α) (x - y)‖ :=
            mul_le_mul_of_nonneg_right (hρ y) (norm_nonneg _)
        _ = C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) := by ring
    calc ‖spConvDeriv α ρ x‖ = ‖∫ y : Pos, F y‖ := rfl
      _ ≤ ∫ y : Pos, ‖F y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Pos, C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ *
            Real.exp (-c * ‖y‖ ^ 2)) :=
          integral_mono hFint.norm hmajor hpoint
      _ = C * (∫ y : Pos, ‖fderiv ℝ (rieszKernel α) (x - y)‖ *
            Real.exp (-c * ‖y‖ ^ 2)) := integral_const_mul _ _
      _ ≤ C * spConvDerivC α c hα hα2 hc :=
          mul_le_mul_of_nonneg_left (hKderBd x) hC0

lemma spConv_continuous {α C c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) :
    Continuous (spConv α ρ) :=
  (spConv_contDiff hα hα2 hC0 hc hρc hρ).1.continuous


/-! ## Joint continuity in time and space -/

lemma spRegConv_continuousOn_joint {α R C c : ℝ} (hα : 1 < α) (hR : 0 < R)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {S : Set ℝ} {ρ : ℝ → Pos → ℝ}
    (hρj : ContinuousOn (fun p : ℝ × Pos => ρ p.1 p.2) (S ×ˢ (univ : Set Pos)))
    (hρb : ∀ t ∈ S, ∀ y : Pos, ‖ρ t y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) :
    ContinuousOn (fun p : ℝ × Pos => spRegConv α R (ρ p.1) p.2)
      (S ×ˢ (univ : Set Pos)) := by
  obtain ⟨B, hB0, hB⟩ := RieszChaos.ProofsB.exists_bound_rkFar (α := α) hα
  have hKc : Continuous (fun z : Pos => spRegKernel α R z) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous
  have hKnorm : ∀ z : Pos, ‖spRegKernel α R z‖ ≤ R ^ (-α) * B := by
    intro z
    unfold spRegKernel
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hR _)]
    exact mul_le_mul_of_nonneg_left (hB (R⁻¹ • z)) (Real.rpow_pos_of_pos hR _).le
  let bound : Pos → ℝ := fun y => C * Real.exp (-c * ‖y‖ ^ 2) * (R ^ (-α) * B)
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    ((spGaussIntegrable c hc).const_mul C).mul_const _
  refine continuousOn_of_dominated (μ := (volume : Measure Pos))
    (X := ℝ × Pos) (α := Pos) (G := Pos) (s := S ×ˢ (univ : Set Pos))
    (F := fun p y => ρ p.1 y • spRegKernel α R (p.2 - y))
    (bound := bound) ?_ ?_ hbound_int ?_
  · intro p hp
    have hcont_y : Continuous (fun y : Pos => ρ p.1 y) :=
      continuous_of_continuousOn_joint hρj hp.1
    have hk : Continuous (fun y : Pos => spRegKernel α R (p.2 - y)) :=
      hKc.comp (continuous_const.sub continuous_id)
    exact (hcont_y.smul hk).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun y => ?_
    change ‖ρ p.1 y • spRegKernel α R (p.2 - y)‖ ≤ bound y
    rw [norm_smul]
    have h1 := hρb p.1 hp.1 y
    have h2 := hKnorm (p.2 - y)
    calc ‖ρ p.1 y‖ * ‖spRegKernel α R (p.2 - y)‖
        ≤ (C * Real.exp (-c * ‖y‖ ^ 2)) * (R ^ (-α) * B) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC0 (Real.exp_pos _).le)
      _ = bound y := rfl
  · refine Filter.Eventually.of_forall fun y => ?_
    have hρpart : ContinuousOn (fun p : ℝ × Pos => ρ p.1 y)
        (S ×ˢ (univ : Set Pos)) := by
      have hmap : Continuous (fun p : ℝ × Pos => ((p.1, y) : ℝ × Pos)) :=
        continuous_fst.prodMk continuous_const
      exact hρj.comp hmap.continuousOn (fun p hp => ⟨hp.1, mem_univ y⟩)
    have hkpart : ContinuousOn (fun p : ℝ × Pos => spRegKernel α R (p.2 - y))
        (S ×ˢ (univ : Set Pos)) :=
      (hKc.comp (continuous_snd.sub continuous_const)).continuousOn
    exact hρpart.smul hkpart

lemma spRegConvDeriv_continuousOn_joint {α R C c : ℝ} (hα : 1 < α) (hR : 0 < R)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {S : Set ℝ} {ρ : ℝ → Pos → ℝ}
    (hρj : ContinuousOn (fun p : ℝ × Pos => ρ p.1 p.2) (S ×ˢ (univ : Set Pos)))
    (hρb : ∀ t ∈ S, ∀ y : Pos, ‖ρ t y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) :
    ContinuousOn (fun p : ℝ × Pos => spRegConvDeriv α R (ρ p.1) p.2)
      (S ×ˢ (univ : Set Pos)) := by
  have hKdc : Continuous (fun z : Pos => fderiv ℝ (spRegKernel α R) z) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous_fderiv one_ne_zero
  let B : ℝ := spRkFarDerivC α hα * R ^ (-(1 + α))
  have hKnorm : ∀ z : Pos, ‖fderiv ℝ (spRegKernel α R) z‖ ≤ B :=
    fun z => spRegKernel_fderiv_bound hα hR z
  let bound : Pos → ℝ := fun y => C * Real.exp (-c * ‖y‖ ^ 2) * B
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    ((spGaussIntegrable c hc).const_mul C).mul_const _
  refine continuousOn_of_dominated (μ := (volume : Measure Pos))
    (X := ℝ × Pos) (α := Pos) (G := Pos →L[ℝ] Pos) (s := S ×ˢ (univ : Set Pos))
    (F := fun p y => ρ p.1 y • fderiv ℝ (spRegKernel α R) (p.2 - y))
    (bound := bound) ?_ ?_ hbound_int ?_
  · intro p hp
    have hcont_y : Continuous (fun y : Pos => ρ p.1 y) :=
      continuous_of_continuousOn_joint hρj hp.1
    have hk : Continuous (fun y : Pos => fderiv ℝ (spRegKernel α R) (p.2 - y)) :=
      hKdc.comp (continuous_const.sub continuous_id)
    exact (hcont_y.smul hk).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun y => ?_
    change ‖ρ p.1 y • fderiv ℝ (spRegKernel α R) (p.2 - y)‖ ≤ bound y
    rw [norm_smul]
    have h1 := hρb p.1 hp.1 y
    have h2 := hKnorm (p.2 - y)
    calc ‖ρ p.1 y‖ * ‖fderiv ℝ (spRegKernel α R) (p.2 - y)‖
        ≤ (C * Real.exp (-c * ‖y‖ ^ 2)) * B :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC0 (Real.exp_pos _).le)
      _ = bound y := rfl
  · refine Filter.Eventually.of_forall fun y => ?_
    have hρpart : ContinuousOn (fun p : ℝ × Pos => ρ p.1 y)
        (S ×ˢ (univ : Set Pos)) := by
      have hmap : Continuous (fun p : ℝ × Pos => ((p.1, y) : ℝ × Pos)) :=
        continuous_fst.prodMk continuous_const
      exact hρj.comp hmap.continuousOn (fun p hp => ⟨hp.1, mem_univ y⟩)
    have hkpart : ContinuousOn
        (fun p : ℝ × Pos => fderiv ℝ (spRegKernel α R) (p.2 - y))
        (S ×ˢ (univ : Set Pos)) :=
      (hKdc.comp (continuous_snd.sub continuous_const)).continuousOn
    exact hρpart.smul hkpart

lemma spConv_continuousOn_joint {α C c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {S : Set ℝ} {ρ : ℝ → Pos → ℝ}
    (hρj : ContinuousOn (fun p : ℝ × Pos => ρ p.1 p.2) (S ×ˢ (univ : Set Pos)))
    (hρb : ∀ t ∈ S, ∀ y : Pos, ‖ρ t y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) :
    ContinuousOn (fun p : ℝ × Pos => spConv α (ρ p.1) p.2)
      (S ×ˢ (univ : Set Pos)) := by
  have hUnif : TendstoUniformlyOn
      (fun (n : ℕ) (p : ℝ × Pos) => spRegConv α (spEps n) (ρ p.1) p.2)
      (fun p : ℝ × Pos => spConv α (ρ p.1) p.2) atTop (S ×ˢ (univ : Set Pos)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend := spConv_error_tendsto (α := α) (C := C) (c := c) hα hα2 hC0 hc
    have hev := Metric.tendsto_nhds.mp htend ε hε
    filter_upwards [hev] with n hn p hp
    have hb0 := spConv_error_nonneg (α := α) (C := C) (c := c) hα hα2 hC0 n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hb0] at hn
    have hρct : Continuous (ρ p.1) := continuous_of_continuousOn_joint hρj hp.1
    have hsub := spConv_sub_reg_bound hα hα2 (spEps_pos n) hC0 hc hρct (hρb p.1 hp.1) p.2
    rw [dist_eq_norm]
    exact hsub.trans_lt hn
  have hreg : ∀ n : ℕ, ContinuousOn
      (fun p : ℝ × Pos => spRegConv α (spEps n) (ρ p.1) p.2)
      (S ×ˢ (univ : Set Pos)) :=
    fun n => spRegConv_continuousOn_joint hα (spEps_pos n) hC0 hc hρj hρb
  exact hUnif.continuousOn (Filter.Eventually.of_forall hreg).frequently

lemma spConvDeriv_continuousOn_joint {α C c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {S : Set ℝ} {ρ : ℝ → Pos → ℝ}
    (hρj : ContinuousOn (fun p : ℝ × Pos => ρ p.1 p.2) (S ×ˢ (univ : Set Pos)))
    (hρb : ∀ t ∈ S, ∀ y : Pos, ‖ρ t y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) :
    ContinuousOn (fun p : ℝ × Pos => spConvDeriv α (ρ p.1) p.2)
      (S ×ˢ (univ : Set Pos)) := by
  have hUnif : TendstoUniformlyOn
      (fun (n : ℕ) (p : ℝ × Pos) => spRegConvDeriv α (spEps n) (ρ p.1) p.2)
      (fun p : ℝ × Pos => spConvDeriv α (ρ p.1) p.2) atTop (S ×ˢ (univ : Set Pos)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend := spConvDeriv_error_tendsto (α := α) (C := C) (c := c) hα hα2 hC0 hc
    have hev := Metric.tendsto_nhds.mp htend ε hε
    filter_upwards [hev] with n hn p hp
    have hb0 := spConvDeriv_error_nonneg (α := α) (C := C) (c := c) hα hα2 hC0 n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hb0] at hn
    have hρct : Continuous (ρ p.1) := continuous_of_continuousOn_joint hρj hp.1
    have hsub := spConvDeriv_sub_reg_bound hα hα2 (spEps_pos n) hC0 hc hρct (hρb p.1 hp.1) p.2
    rw [dist_eq_norm]
    exact hsub.trans_lt hn
  have hreg : ∀ n : ℕ, ContinuousOn
      (fun p : ℝ × Pos => spRegConvDeriv α (spEps n) (ρ p.1) p.2)
      (S ×ˢ (univ : Set Pos)) :=
    fun n => spRegConvDeriv_continuousOn_joint hα (spEps_pos n) hC0 hc hρj hρb
  exact hUnif.continuousOn (Filter.Eventually.of_forall hreg).frequently

theorem sp_exists_fixedField_transportContDiff (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    ∃ E : ℝ → Pos → Pos,
      (∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spM α hα hα2) ∧
      (∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spL α hα hα2 * ‖x - y‖) ∧
      Continuous (fun p : ℝ × Pos => E p.1 p.2) ∧
      (∀ (t : ℝ) (x : Pos), E t x = spFieldMap α (spTau α hα hα2) E t x) ∧
      (∀ t : ℝ, Differentiable ℝ (E t)) ∧
      (∃ D : ℝ, 0 ≤ D ∧ ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ D) ∧
      Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2) ∧
      ContDiff ℝ 1 (fun p : ℝ × Phase => spTransDens E p.1 p.2) ∧
      (∀ (t : ℝ), t ∈ Set.Icc 0 (spTau α hα hα2) → ∀ x : Pos,
        E t x = rieszField α (spTransDens E) t x) := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spConsts_spec α hα hα2
  set τ := spTau α hα hα2 with hτ_def
  obtain ⟨E, hbound, hlip, hcont, hfixed⟩ := sp_exists_fixedField α hα hα2
  let ρ : ℝ → Pos → ℝ := fun s y => spatialDensity (spTransDens E) s y
  have hρ_cont : ∀ s ∈ Set.Icc 0 τ, Continuous (ρ s) := fun s hs =>
    sp_density_continuous_y (E := E) (M := spM α hα hα2) (L := spL α hα hα2) (τ := τ)
      hL0 hcont hlip hbound hτ1 hMτ hs.1 hs.2
  have hρ_bound : ∀ s ∈ Set.Icc 0 τ, ∀ y : Pos,
      ‖ρ s y‖ ≤ spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := fun s hs y =>
    sp_density_bound_y (E := E) (M := spM α hα hα2) (L := spL α hα hα2) (τ := τ)
      hL0 hcont hlip hbound hτ1 hMτ hs.1 hs.2 y
  have hρ_joint : ContinuousOn (fun p : ℝ × Pos => ρ p.1 p.2)
      (Set.Icc 0 τ ×ˢ (univ : Set Pos)) :=
    sp_transport_density_continuousOn (E := E) (M := spM α hα hα2) (L := spL α hα hα2) (τ := τ)
      hL0 hcont hlip hbound hτpos.le hτ1 hMτ
  have hE_eq : ∀ t : ℝ, E t = spConv α (ρ (spClamp τ t)) := by
    intro t
    funext x
    calc E t x = spFieldMap α τ E t x := hfixed t x
      _ = rieszField α (spTransDens E) (spClamp τ t) x := rfl
      _ = spConv α (ρ (spClamp τ t)) x := rfl
  have hC1 : ∀ s ∈ Set.Icc 0 τ,
      ContDiff ℝ 1 (spConv α (ρ s)) ∧
      (∀ x : Pos, fderiv ℝ (spConv α (ρ s)) x = spConvDeriv α (ρ s) x) ∧
      (∀ x : Pos, ‖fderiv ℝ (spConv α (ρ s)) x‖ ≤
        spDensConst * spConvDerivC α (1 / 8) hα hα2 (by norm_num)) :=
    fun s hs => spConv_contDiff hα hα2 spDensConst_pos.le (by norm_num : (0 : ℝ) < 1 / 8)
      (hρ_cont s hs) (hρ_bound s hs)
  have hEd : ∀ t : ℝ, Differentiable ℝ (E t) := by
    intro t
    have hs := spClamp_mem hτpos.le t
    rw [hE_eq t]
    exact (hC1 (spClamp τ t) hs).1.differentiable one_ne_zero
  have hE_fderiv : ∀ (t : ℝ) (x : Pos),
      fderiv ℝ (E t) x = spConvDeriv α (ρ (spClamp τ t)) x := by
    intro t x
    have hs := spClamp_mem hτpos.le t
    rw [hE_eq t]
    exact (hC1 (spClamp τ t) hs).2.1 x
  have hE_bound : ∀ (t : ℝ) (x : Pos),
      ‖fderiv ℝ (E t) x‖ ≤
        spDensConst * spConvDerivC α (1 / 8) hα hα2 (by norm_num) := by
    intro t x
    rw [hE_fderiv t x]
    rw [← (hC1 (spClamp τ t) (spClamp_mem hτpos.le t)).2.1 x]
    exact (hC1 (spClamp τ t) (spClamp_mem hτpos.le t)).2.2 x
  have hAcont : ContinuousOn (fun p : ℝ × Pos => spConvDeriv α (ρ p.1) p.2)
      (Set.Icc 0 τ ×ˢ (univ : Set Pos)) :=
    spConvDeriv_continuousOn_joint hα hα2 spDensConst_pos.le (by norm_num : (0 : ℝ) < 1 / 8)
      hρ_joint hρ_bound
  have hmap : Continuous (fun p : ℝ × Pos => ((spClamp τ p.1, p.2) : ℝ × Pos)) :=
    ((continuous_spClamp τ).comp continuous_fst).prodMk continuous_snd
  let A : ℝ × Pos → (Pos →L[ℝ] Pos) := fun q => spConvDeriv α (ρ q.1) q.2
  have hAcont' : ContinuousOn A (Set.Icc 0 τ ×ˢ (univ : Set Pos)) := hAcont
  have hAcomp' : Continuous (A ∘ fun p : ℝ × Pos => ((spClamp τ p.1, p.2) : ℝ × Pos)) :=
    hAcont'.comp_continuous hmap
      (fun p : ℝ × Pos => ⟨spClamp_mem hτpos.le p.1, Set.mem_univ p.2⟩)
  have hAcomp : Continuous (fun p : ℝ × Pos =>
      spConvDeriv α (ρ (spClamp τ p.1)) p.2) := by
    simpa [A, Function.comp_def] using hAcomp'
  have hDEcont : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2) := by
    refine hAcomp.congr ?_
    intro p
    exact (hE_fderiv p.1 p.2).symm
  -- feed the spatial C1 regularity into the given-field transport theorem
  obtain ⟨φ, hφflow, -, -, -, -, -, hfcont, -, -, -, -, -⟩ :=
    sp_exists_field_transport (E := E) (K := spDensConst * spConvDerivC α (1 / 8) hα hα2 (by norm_num))
      hcont hEd hDEcont hE_bound spDatum_contDiff_one spDatum_pos spDatum_integrable spDatum_integral
  let f : ℝ → Phase → ℝ := fun t z => spDatum (φ 0 t z)
  have hφ_sp : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hcont hlip)
  have hφeq : φ = spFlow E :=
    CoulombCutoff.timedepFlow_unique (fun t => spVF_lipschitzWith hL0 hlip t) hφflow hφ_sp
  have hf_eq : f = spTransDens E := by
    funext t z
    change spDatum (φ 0 t z) = spDatum (spFlow E 0 t z)
    rw [hφeq]
  have hTransC1 : ContDiff ℝ 1 (fun p : ℝ × Phase => spTransDens E p.1 p.2) := by
    have hfun : (fun p : ℝ × Phase => spTransDens E p.1 p.2) =
        (fun p : ℝ × Phase => f p.1 p.2) := by
      funext p; rw [hf_eq]
    rw [hfun]
    exact hfcont
  refine ⟨E, hbound, hlip, hcont, hfixed, hEd, ?_, hDEcont, hTransC1, ?_⟩
  · refine ⟨spDensConst * spConvDerivC α (1 / 8) hα hα2 (by norm_num), ?_, hE_bound⟩
    exact mul_nonneg spDensConst_pos.le (spConvDerivC_spec α (1 / 8) hα hα2 (by norm_num)).1
  · intro t ht x
    have h := hfixed t x
    unfold spFieldMap at h
    rw [spClamp_eq_of_mem ht.1 ht.2] at h
    exact h


end RieszChaos.I1
