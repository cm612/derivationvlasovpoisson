module

public import ChaosF.Final.Proofs.AdjDefs
public import ChaosF.Final.Proofs.AdjFlow

/-! # ADJ: linearity of the operator `h ↦ K * J_{h,u}` on `C^1` tests with bounded derivative, and an integral. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit CoulombCutoff
open scoped ContDiff

/-- `|∫_t^τ |u-τ|^n du| = |t-τ|^{n+1}/(n+1)`. -/
theorem adj_uni_int_pow (t τ : ℝ) (n : ℕ) :
    |(∫ u in t..τ, |u - τ| ^ n)| = |t - τ| ^ (n + 1) / (n + 1) := by
  have h0 : (∫ u in t..τ, |u - τ| ^ n) = ∫ x in (t - τ)..0, |x| ^ n := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => |x| ^ n) τ, sub_self]
  rw [h0]
  have key : ∀ a : ℝ, 0 ≤ a → (∫ x in (0 : ℝ)..a, |x| ^ n) = a ^ (n + 1) / (n + 1) := by
    intro a ha
    have h : (∫ x in (0 : ℝ)..a, |x| ^ n) = ∫ x in (0 : ℝ)..a, x ^ n := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le ha] at hx
      simp only [abs_of_nonneg hx.1]
    rw [h, integral_pow]
    simp
  have hsym : |(∫ x in (t - τ)..0, |x| ^ n)| = |(∫ x in (0 : ℝ)..|t - τ|, |x| ^ n)| := by
    rcases le_total 0 (t - τ) with h | h
    · rw [abs_of_nonneg h, intervalIntegral.integral_symm, abs_neg]
    · have h2 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -(t - τ)) (fun x : ℝ => |x| ^ n)
      simp only [abs_neg, neg_neg, neg_zero] at h2
      rw [abs_of_nonpos h, h2]
  rw [hsym, key _ (abs_nonneg _), abs_of_nonneg]
  positivity

/-- The operator `G u h x = K * J_{h,u}(x)` for a time-independent test `h`. -/
noncomputable def adj_uni_G (f : ℝ → Phase → ℝ) (u : ℝ) (h : Phase → ℝ) (x : Pos) : ℝ :=
  adj_kernelConvolution (adj_testCurrent f (fun _ => h) u) x

/-- The velocity gradient of a test at a phase point. -/
noncomputable def adj_uni_grad (h : Phase → ℝ) (z : Phase) : Pos :=
  gradient (fun v : Pos => h (z.1, v)) z.2

theorem adj_uni_grad_eq {h : Phase → ℝ} (hh : Differentiable ℝ h) (z : Phase) :
    adj_uni_grad h z = (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ h z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  have h1 : HasFDerivAt (fun v : Pos => h (z.1, v))
      ((fderiv ℝ h z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hh (z.1, z.2)).hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  unfold adj_uni_grad gradient
  rw [h1.fderiv]

theorem adj_uni_grad_norm {h : Phase → ℝ} (hh : Differentiable ℝ h) {B : ℝ} (hB : ∀ z, ‖fderiv ℝ h z‖ ≤ B)
    (z : Phase) : ‖adj_uni_grad h z‖ ≤ B := by
  rw [adj_uni_grad_eq hh, LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one _ _ _
  exact (mul_le_mul (hB z) h1 (norm_nonneg _) ((norm_nonneg _).trans (hB z))).trans_eq (mul_one _)

theorem adj_uni_grad_cont {h : Phase → ℝ} (hh : ContDiff ℝ 1 h) : Continuous (adj_uni_grad h) := by
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have he : adj_uni_grad h = fun z => (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ h z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := funext (adj_uni_grad_eq hd)
  rw [he]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp
    ((hh.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- Linearity of `G u` (difference). -/
theorem adj_uni_G_sub {T pad : ℝ} {f : ℝ → Phase → ℝ} (hpad : 0 < pad) (hD : adj_Data T pad f)
    {u : ℝ} (hu : u ∈ adj_I T pad) {h₁ h₂ : Phase → ℝ} (hh₁ : ContDiff ℝ 1 h₁) (hh₂ : ContDiff ℝ 1 h₂)
    {B₁ B₂ : ℝ} (hB₁ : ∀ z, ‖fderiv ℝ h₁ z‖ ≤ B₁) (hB₂ : ∀ z, ‖fderiv ℝ h₂ z‖ ≤ B₂) (x : Pos) :
    adj_uni_G f u (fun z => h₁ z - h₂ z) x = adj_uni_G f u h₁ x - adj_uni_G f u h₂ x := by
  obtain ⟨⟨C, c, hC, hc, hdec⟩, _⟩ := hD.extra
  have huw : u ∈ paddedWindow T pad := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hfc : Continuous (f u) :=
    hD.smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨huw, mem_univ _⟩)
  have hfb : ∀ y v : Pos, ‖f u (y, v)‖ ≤ C * expW c y * expW c v := by
    intro y v
    have := hdec u huw (y, v) 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at this
    refine this.trans_eq ?_
    unfold expW
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hd₁ : Differentiable ℝ h₁ := hh₁.differentiable one_ne_zero
  have hd₂ : Differentiable ℝ h₂ := hh₂.differentiable one_ne_zero
  set J : (Phase → ℝ) → Pos → Pos := fun h y => ∫ v : Pos, f u (y, v) • adj_uni_grad h (y, v) with hJ
  set R : ℝ := ∫ v : Pos, expW c v with hR
  have hpt : ∀ (h : Phase → ℝ), Differentiable ℝ h → ∀ B : ℝ, (∀ z, ‖fderiv ℝ h z‖ ≤ B) → ∀ y v : Pos,
      ‖f u (y, v) • adj_uni_grad h (y, v)‖ ≤ (C * expW c y * B) * expW c v := by
    intro h hd B hB y v
    rw [norm_smul]
    refine (mul_le_mul (hfb y v) (adj_uni_grad_norm hd hB _) (norm_nonneg _)
      ((norm_nonneg _).trans (hfb y v))).trans_eq ?_
    ring
  have hcont : ∀ (h : Phase → ℝ), ContDiff ℝ 1 h →
      Continuous (fun p : Pos × Pos => f u p • adj_uni_grad h p) :=
    fun h hh => hfc.smul (adj_uni_grad_cont hh)
  have hint : ∀ (h : Phase → ℝ), ContDiff ℝ 1 h → ∀ B : ℝ, (∀ z, ‖fderiv ℝ h z‖ ≤ B) → ∀ y : Pos,
      Integrable (fun v : Pos => f u (y, v) • adj_uni_grad h (y, v)) := by
    intro h hh B hB y
    refine ((expW_integrable hc).const_mul (C * expW c y * B)).mono'
      (((hcont h hh).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun v => hpt h (hh.differentiable one_ne_zero) B hB y v)
  have hJb : ∀ (h : Phase → ℝ), Differentiable ℝ h → ∀ B : ℝ, (∀ z, ‖fderiv ℝ h z‖ ≤ B) → ∀ y : Pos,
      ‖J h y‖ ≤ (C * B * R) * expW c y := by
    intro h hd B hB y
    have h1 : ‖J h y‖ ≤ ∫ v : Pos, (C * expW c y * B) * expW c v :=
      norm_integral_le_of_norm_le ((expW_integrable hc).const_mul _)
        (ae_of_all _ fun v => hpt h hd B hB y v)
    rw [integral_const_mul, ← hR] at h1
    exact h1.trans_eq (by ring)
  have hmeas : Measurable (coulombKernel (1 : ℝ) : Pos → Pos) := by
    unfold coulombKernel
    fun_prop
  have hKint : ∀ (h : Phase → ℝ), ContDiff ℝ 1 h → ∀ B : ℝ, (∀ z, ‖fderiv ℝ h z‖ ≤ B) →
      Integrable (fun y : Pos => inner ℝ (coulombKernel 1 (x - y)) (J h y)) := by
    intro h hh B hB
    have hd := hh.differentiable one_ne_zero
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hR0 : 0 ≤ R := integral_nonneg fun v => expW_nonneg c v
    have hJm : StronglyMeasurable (J h) :=
      StronglyMeasurable.integral_prod_right' (ν := volume) (hcont h hh).stronglyMeasurable
    have hb : Integrable (fun y : Pos => (C * B * R * Real.exp (c * ‖x‖)) *
        (expW c (x - y) * ‖coulombKernel 1 (x - y)‖)) :=
      ((adj_flow_kernel_integrable hc).comp_sub_left x).const_mul _
    refine hb.mono' (((hmeas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).inner
      hJm.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    have hexp : expW c y ≤ Real.exp (c * ‖x‖) * expW c (x - y) := by
      unfold expW
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
    have h2 := (hJb h hd B hB y).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq ?_
    ring
  have hsubfd : ∀ z, fderiv ℝ (fun z => h₁ z - h₂ z) z = fderiv ℝ h₁ z - fderiv ℝ h₂ z :=
    fun z => fderiv_fun_sub (hd₁ z) (hd₂ z)
  have hgs : ∀ z, adj_uni_grad (fun z => h₁ z - h₂ z) z = adj_uni_grad h₁ z - adj_uni_grad h₂ z := by
    intro z
    rw [adj_uni_grad_eq (show Differentiable ℝ (fun z => h₁ z - h₂ z) from fun z => (hd₁ z).sub (hd₂ z)),
      adj_uni_grad_eq hd₁,
      adj_uni_grad_eq hd₂, hsubfd, ContinuousLinearMap.sub_comp, map_sub]
  have hJs : ∀ y, J (fun z => h₁ z - h₂ z) y = J h₁ y - J h₂ y := by
    intro y
    simp only [hJ, hgs, smul_sub]
    exact integral_sub (hint h₁ hh₁ B₁ hB₁ y) (hint h₂ hh₂ B₂ hB₂ y)
  show (∫ y : Pos, inner ℝ (coulombKernel 1 (x - y)) (J (fun z => h₁ z - h₂ z) y)) =
    (∫ y : Pos, inner ℝ (coulombKernel 1 (x - y)) (J h₁ y)) -
      ∫ y : Pos, inner ℝ (coulombKernel 1 (x - y)) (J h₂ y)
  simp only [hJs, inner_sub_right]
  exact integral_sub (hKint h₁ hh₁ B₁ hB₁) (hKint h₂ hh₂ B₂ hB₂)

end ChaosF.Proofs
