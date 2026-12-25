module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvGain

/-!
# Passage to the limit: `C¹` regularity and joint continuity of `spConv`

Exponential-weight counterpart of `SFConvLimit` and the `C¹` parts of
`SFConvMain`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-- Exponential-weight version of `spConvDerivC` (norm bound on
`spConvDeriv`). -/
lemma spExpConvDeriv_norm_le {α C a : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (ha : 0 < a)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(a * ‖y‖))) (x : Pos) :
    ‖spConvDeriv α ρ x‖ ≤ C * spExpKernelDerivC α a hα hα2 ha := by
  obtain ⟨hCd0, hKderInt, hKderBd⟩ := spExpKernelDerivC_spec α a hα hα2 ha
  let F : Pos → (Pos →L[ℝ] Pos) := fun y => ρ y • fderiv ℝ (rieszKernel α) (x - y)
  have hKdmeas : Measurable (fun y : Pos => fderiv ℝ (rieszKernel α) (x - y)) :=
    (measurable_fderiv ℝ (rieszKernel α)).comp (measurable_const.sub measurable_id)
  have hmajor : Integrable (fun y : Pos =>
      C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(a * ‖y‖)))) volume :=
    (hKderInt x).const_mul C
  have hFint : Integrable F (volume : Measure Pos) := by
    refine hmajor.mono' (hρc.measurable.smul hKdmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    change ‖ρ y • fderiv ℝ (rieszKernel α) (x - y)‖ ≤ _
    rw [norm_smul]
    calc ‖ρ y‖ * ‖fderiv ℝ (rieszKernel α) (x - y)‖
        ≤ (C * Real.exp (-(a * ‖y‖))) * ‖fderiv ℝ (rieszKernel α) (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hρ y) (norm_nonneg _)
      _ = C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(a * ‖y‖))) := by ring
  have hpoint : ∀ y : Pos, ‖F y‖ ≤
      C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(a * ‖y‖))) := by
    intro y
    change ‖ρ y • fderiv ℝ (rieszKernel α) (x - y)‖ ≤ _
    rw [norm_smul]
    calc ‖ρ y‖ * ‖fderiv ℝ (rieszKernel α) (x - y)‖
        ≤ (C * Real.exp (-(a * ‖y‖))) * ‖fderiv ℝ (rieszKernel α) (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hρ y) (norm_nonneg _)
      _ = C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(a * ‖y‖))) := by ring
  calc ‖spConvDeriv α ρ x‖ = ‖∫ y : Pos, F y‖ := rfl
    _ ≤ ∫ y : Pos, ‖F y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Pos, C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ *
          Real.exp (-(a * ‖y‖))) := integral_mono hFint.norm hmajor hpoint
    _ = C * (∫ y : Pos, ‖fderiv ℝ (rieszKernel α) (x - y)‖ *
          Real.exp (-(a * ‖y‖))) := integral_const_mul _ _
    _ ≤ C * spExpKernelDerivC α a hα hα2 ha :=
        mul_le_mul_of_nonneg_left (hKderBd x) hC0

lemma spExpRegConv_uniform_tendsto {α C a : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (ha : 0 < a)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(a * ‖y‖))) :
    TendstoUniformly (fun n : ℕ => spRegConv α (spEps n) ρ) (spConv α ρ) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hα3 : α < 3 := by linarith
  have hden : 0 < 3 - α := by linarith
  have hpow := spEps_rpow_tendsto_zero (p := 3 - α) hden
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
    have hr : 0 ≤ (3 * spEps n) ^ (3 - α) := Real.rpow_nonneg hbase _
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hb0] at hn
  rw [dist_eq_norm]
  exact (spExpConvSubRegBound hα hα2 (spEps_pos n) hC0 ha hρc hρ x).trans_lt hn

lemma spExpRegConvDeriv_uniform_tendsto {α C a : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (ha : 0 < a)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(a * ‖y‖))) :
    TendstoUniformly (fun n : ℕ => spRegConvDeriv α (spEps n) ρ)
      (spConvDeriv α ρ) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hden : 0 < 2 - α := by linarith
  let C0 : ℝ := spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)
  have hpow := spEps_rpow_tendsto_zero (p := 2 - α) hden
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
    have hr : 0 ≤ (3 * spEps n) ^ (2 - α) := Real.rpow_nonneg hbase _
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hb0] at hn
  rw [dist_eq_norm]
  exact (spExpConvDerivSubRegBound hα hα2 (spEps_pos n) hC0 ha hρc hρ x).trans_lt hn

/-- **`C¹` regularity of the Riesz convolution of an exponentially decaying
continuous density**. -/
theorem spExpConv_contDiff {α C a : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (ha : 0 < a)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(a * ‖y‖))) :
    ContDiff ℝ 1 (spConv α ρ) ∧
      (∀ x : Pos, fderiv ℝ (spConv α ρ) x = spConvDeriv α ρ x) ∧
      (∀ x : Pos, ‖fderiv ℝ (spConv α ρ) x‖ ≤ C * spExpKernelDerivC α a hα hα2 ha) := by
  have hUnifVal := spExpRegConv_uniform_tendsto hα hα2 hC0 ha hρc hρ
  have hUnifDer := spExpRegConvDeriv_uniform_tendsto hα hα2 hC0 ha hρc hρ
  have hfReg : ∀ (n : ℕ) (x : Pos),
      HasFDerivAt (spRegConv α (spEps n) ρ) (spRegConvDeriv α (spEps n) ρ x) x :=
    fun n x => spExpRegConv_hasFDerivAt hα hα2 (spEps_pos n) hC0 ha hρc hρ x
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
      fun n => spExpRegConvDeriv_continuous hα (spEps_pos n) hC0 ha hρc hρ
    exact hUnifDer.continuous (Filter.Eventually.of_forall hreg).frequently
  refine ⟨?_, hfderiv_eq, fun x => ?_⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨hDiff, ?_⟩
    have hfun : fderiv ℝ (spConv α ρ) = spConvDeriv α ρ := funext hfderiv_eq
    rw [hfun]
    exact hDerCont
  · rw [hfderiv_eq x]
    exact spExpConvDeriv_norm_le hα hα2 hC0 ha hρc hρ x

/-! ## Joint continuity in time and space -/

lemma spExpRegConv_continuousOn_joint {α R C a : ℝ} (hα : 1 < α) (hR : 0 < R)
    (hC0 : 0 ≤ C) (ha : 0 < a)
    {S : Set ℝ} {ρ : ℝ → Pos → ℝ}
    (hρj : ContinuousOn (fun p : ℝ × Pos => ρ p.1 p.2) (S ×ˢ (univ : Set Pos)))
    (hρb : ∀ t ∈ S, ∀ y : Pos, ‖ρ t y‖ ≤ C * Real.exp (-(a * ‖y‖))) :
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
  let bound : Pos → ℝ := fun y => C * Real.exp (-(a * ‖y‖)) * (R ^ (-α) * B)
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    ((spExp_integrable_exp_neg_norm ha).const_mul C).mul_const _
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
        ≤ (C * Real.exp (-(a * ‖y‖))) * (R ^ (-α) * B) :=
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

lemma spExpRegConvDeriv_continuousOn_joint {α R C a : ℝ} (hα : 1 < α) (hR : 0 < R)
    (hC0 : 0 ≤ C) (ha : 0 < a)
    {S : Set ℝ} {ρ : ℝ → Pos → ℝ}
    (hρj : ContinuousOn (fun p : ℝ × Pos => ρ p.1 p.2) (S ×ˢ (univ : Set Pos)))
    (hρb : ∀ t ∈ S, ∀ y : Pos, ‖ρ t y‖ ≤ C * Real.exp (-(a * ‖y‖))) :
    ContinuousOn (fun p : ℝ × Pos => spRegConvDeriv α R (ρ p.1) p.2)
      (S ×ˢ (univ : Set Pos)) := by
  have hKdc : Continuous (fun z : Pos => fderiv ℝ (spRegKernel α R) z) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous_fderiv one_ne_zero
  let B : ℝ := spRkFarDerivC α hα * R ^ (-(1 + α))
  have hKnorm : ∀ z : Pos, ‖fderiv ℝ (spRegKernel α R) z‖ ≤ B :=
    fun z => spRegKernel_fderiv_bound hα hR z
  let bound : Pos → ℝ := fun y => C * Real.exp (-(a * ‖y‖)) * B
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    ((spExp_integrable_exp_neg_norm ha).const_mul C).mul_const _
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
        ≤ (C * Real.exp (-(a * ‖y‖))) * B :=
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

lemma spExpConv_error_tendsto {α C : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    Tendsto (fun n : ℕ => C * 2 * (4 * Real.pi * (3 * spEps n) ^ (3 - α) / (3 - α)))
      atTop (𝓝 0) := by
  have hden : 0 < 3 - α := by linarith
  have hpow := spEps_rpow_tendsto_zero (p := 3 - α) hden
  have hconst : Tendsto (fun n : ℕ =>
      (C * 2 * (4 * Real.pi / (3 - α))) * (3 * spEps n) ^ (3 - α))
      atTop (𝓝 ((C * 2 * (4 * Real.pi / (3 - α))) * 0)) :=
    hpow.const_mul _
  have h0 : (C * 2 * (4 * Real.pi / (3 - α))) * 0 = 0 := mul_zero _
  rw [h0] at hconst
  refine hconst.congr fun n => ?_
  ring

lemma spExpConvDeriv_error_tendsto {α C : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    Tendsto (fun n : ℕ => C * (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) *
        (4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α))) atTop (𝓝 0) := by
  have hden : 0 < 2 - α := by linarith
  have hpow := spEps_rpow_tendsto_zero (p := 2 - α) hden
  have hconst : Tendsto (fun n : ℕ =>
      (C * (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) *
        (4 * Real.pi / (2 - α))) * (3 * spEps n) ^ (2 - α))
      atTop (𝓝 ((C * (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) *
        (4 * Real.pi / (2 - α))) * 0)) :=
    hpow.const_mul _
  have h0 : (C * (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) *
        (4 * Real.pi / (2 - α))) * 0 = 0 := mul_zero _
  rw [h0] at hconst
  refine hconst.congr fun n => ?_
  ring

lemma spExpConv_continuousOn_joint {α C a : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (ha : 0 < a)
    {S : Set ℝ} {ρ : ℝ → Pos → ℝ}
    (hρj : ContinuousOn (fun p : ℝ × Pos => ρ p.1 p.2) (S ×ˢ (univ : Set Pos)))
    (hρb : ∀ t ∈ S, ∀ y : Pos, ‖ρ t y‖ ≤ C * Real.exp (-(a * ‖y‖))) :
    ContinuousOn (fun p : ℝ × Pos => spConv α (ρ p.1) p.2)
      (S ×ˢ (univ : Set Pos)) := by
  have hUnif : TendstoUniformlyOn
      (fun (n : ℕ) (p : ℝ × Pos) => spRegConv α (spEps n) (ρ p.1) p.2)
      (fun p : ℝ × Pos => spConv α (ρ p.1) p.2) atTop (S ×ˢ (univ : Set Pos)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend := spExpConv_error_tendsto (α := α) (C := C) hα hα2
    have hev := Metric.tendsto_nhds.mp htend ε hε
    filter_upwards [hev] with n hn p hp
    have hb0 : 0 ≤ C * 2 * (4 * Real.pi * (3 * spEps n) ^ (3 - α) / (3 - α)) := by
      have hbase : 0 ≤ 3 * spEps n := mul_nonneg (by norm_num) (spEps_pos n).le
      have hr : 0 ≤ (3 * spEps n) ^ (3 - α) := Real.rpow_nonneg hbase _
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      have hnum : 0 ≤ 4 * Real.pi * (3 * spEps n) ^ (3 - α) := by positivity
      have hdiv : 0 ≤ 4 * Real.pi * (3 * spEps n) ^ (3 - α) / (3 - α) :=
        div_nonneg hnum (by linarith)
      have hC2 : 0 ≤ C * 2 := by linarith
      exact mul_nonneg hC2 hdiv
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hb0] at hn
    have hρct : Continuous (ρ p.1) := continuous_of_continuousOn_joint hρj hp.1
    have hsub := spExpConvSubRegBound (α := α) (C := C) (a := a) hα hα2 (spEps_pos n)
      hC0 ha hρct (hρb p.1 hp.1) p.2
    rw [dist_eq_norm]
    exact hsub.trans_lt hn
  have hreg : ∀ n : ℕ, ContinuousOn
      (fun p : ℝ × Pos => spRegConv α (spEps n) (ρ p.1) p.2)
      (S ×ˢ (univ : Set Pos)) :=
    fun n => spExpRegConv_continuousOn_joint hα (spEps_pos n) hC0 ha hρj hρb
  exact hUnif.continuousOn (Filter.Eventually.of_forall hreg).frequently

lemma spExpConvDeriv_continuousOn_joint {α C a : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (ha : 0 < a)
    {S : Set ℝ} {ρ : ℝ → Pos → ℝ}
    (hρj : ContinuousOn (fun p : ℝ × Pos => ρ p.1 p.2) (S ×ˢ (univ : Set Pos)))
    (hρb : ∀ t ∈ S, ∀ y : Pos, ‖ρ t y‖ ≤ C * Real.exp (-(a * ‖y‖))) :
    ContinuousOn (fun p : ℝ × Pos => spConvDeriv α (ρ p.1) p.2)
      (S ×ˢ (univ : Set Pos)) := by
  have hUnif : TendstoUniformlyOn
      (fun (n : ℕ) (p : ℝ × Pos) => spRegConvDeriv α (spEps n) (ρ p.1) p.2)
      (fun p : ℝ × Pos => spConvDeriv α (ρ p.1) p.2) atTop (S ×ˢ (univ : Set Pos)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend := spExpConvDeriv_error_tendsto (α := α) (C := C) hα hα2
    have hev := Metric.tendsto_nhds.mp htend ε hε
    filter_upwards [hev] with n hn p hp
    have hC00 : 0 ≤ spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α) := by
      have h1 := (spRkFarDerivC_spec α hα).1
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (α + 1) := Real.rpow_nonneg (by norm_num) _
      nlinarith [hα]
    have hb0 : 0 ≤ C * (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) *
        (4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α)) := by
      have hbase : 0 ≤ 3 * spEps n := mul_nonneg (by norm_num) (spEps_pos n).le
      have hr : 0 ≤ (3 * spEps n) ^ (2 - α) := Real.rpow_nonneg hbase _
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      have hnum : 0 ≤ 4 * Real.pi * (3 * spEps n) ^ (2 - α) := by positivity
      have hdiv : 0 ≤ 4 * Real.pi * (3 * spEps n) ^ (2 - α) / (2 - α) :=
        div_nonneg hnum (by linarith)
      exact mul_nonneg (mul_nonneg hC0 hC00) hdiv
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hb0] at hn
    have hρct : Continuous (ρ p.1) := continuous_of_continuousOn_joint hρj hp.1
    have hsub := spExpConvDerivSubRegBound (α := α) (C := C) (a := a) hα hα2 (spEps_pos n)
      hC0 ha hρct (hρb p.1 hp.1) p.2
    rw [dist_eq_norm]
    exact hsub.trans_lt hn
  have hreg : ∀ n : ℕ, ContinuousOn
      (fun p : ℝ × Pos => spRegConvDeriv α (spEps n) (ρ p.1) p.2)
      (S ×ˢ (univ : Set Pos)) :=
    fun n => spExpRegConvDeriv_continuousOn_joint hα (spEps_pos n) hC0 ha hρj hρb
  exact hUnif.continuousOn (Filter.Eventually.of_forall hreg).frequently

end RieszChaos.I1
