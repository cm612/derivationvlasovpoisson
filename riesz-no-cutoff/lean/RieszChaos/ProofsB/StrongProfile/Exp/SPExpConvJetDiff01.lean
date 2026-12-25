module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvJetBounds

/-!
# Differentiation of convolution jets
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

/-! ## Differentiation of the convolution jet -/

lemma spConvDeriv_apply {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {ρ : Pos → ℝ} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hρc : Continuous ρ) (hρd : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-(c * ‖y‖))) (x h : Pos) :
    spConvDeriv α ρ x h = ∫ y : Pos, ρ y • fderiv ℝ (rieszKernel α) (x - y) h := by
  obtain ⟨CK, hCK0, hKint, hKbound⟩ := spExpKernelDerivExpBound (α := α) (a := c) hα hα2 hc
  have hKdmeas : Measurable (fun y : Pos => fderiv ℝ (rieszKernel α) (x - y)) :=
    (measurable_fderiv ℝ (rieszKernel α)).comp (measurable_const.sub measurable_id)
  have hmajor : Integrable (fun y : Pos =>
      C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(c * ‖y‖)))) volume :=
    (hKint x).const_mul C
  have hint : Integrable (fun y : Pos => ρ y • fderiv ℝ (rieszKernel α) (x - y)) volume := by
    refine hmajor.mono' (hρc.measurable.smul hKdmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    calc ‖ρ y‖ * ‖fderiv ℝ (rieszKernel α) (x - y)‖
        ≤ (C * Real.exp (-(c * ‖y‖))) * ‖fderiv ℝ (rieszKernel α) (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hρd y) (norm_nonneg _)
      _ = C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(c * ‖y‖))) := by ring
  rw [spConvDeriv, ContinuousLinearMap.integral_apply hint h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => rfl

lemma dConvJetML_curryLeft_apply {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦd : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖)))
    (x h : Pos) (w : Fin j → Pos) :
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) Pos
        (dConvJetML α j Φ x)) h w =
      ∫ y : Pos, (Φ y w) • fderiv ℝ (rieszKernel α) (x - y) h := by
  have hint := integrable_kernelJetDeriv_fderiv hα hα2 hC0 hc hΦc hΦd x
  rw [show dConvJetML α j Φ x =
    ∫ y : Pos, kernelJetDeriv j (Φ y) (fderiv ℝ (rieszKernel α) (x - y)) from rfl]
  rw [curryLeft_integral_apply_pos hint h w]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    dsimp only
    rw [kernelJetDeriv_curryLeft (L := Φ y)
      (A := fderiv ℝ (rieszKernel α) (x - y)) (h := h), jetSmul_apply]

/-- Differentiating the kernel in the unregularised jet integral: the top gain. -/
lemma hasFDerivAt_convJet_kernel {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦd : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) (x : Pos) :
    HasFDerivAt (convJet α j Φ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) Pos
        (dConvJetML α j Φ x)) x := by
  refine hasFDerivAt_of_eval (G := convJet α j Φ)
    (L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) Pos
      (dConvJetML α j Φ x)) (x := x) ?_
  intro w
  let ρw : Pos → ℝ := fun y => Φ y w
  let Cw : ℝ := C * ∏ r : Fin j, ‖w r‖
  have hCw0 : 0 ≤ Cw := mul_nonneg hC0 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hρc : Continuous ρw :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Pos) ℝ w).continuous.comp hΦc
  have hρd : ∀ y : Pos, ‖ρw y‖ ≤ Cw * Real.exp (-(c * ‖y‖)) := by
    intro y
    have hle := ContinuousMultilinearMap.le_opNorm (Φ y) w
    calc ‖Φ y w‖ ≤ ‖Φ y‖ * ∏ r : Fin j, ‖w r‖ := hle
      _ ≤ (C * Real.exp (-(c * ‖y‖))) * ∏ r : Fin j, ‖w r‖ :=
          mul_le_mul_of_nonneg_right (hΦd y) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = Cw * Real.exp (-(c * ‖y‖)) := by simp only [Cw]; ring
  have hsc := spExpConv_contDiff (α := α) (C := Cw) (a := c) hα hα2 hCw0 hc hρc hρd
  have hfd : HasFDerivAt (spConv α ρw) (spConvDeriv α ρw x) x := by
    have hdiff : Differentiable ℝ (spConv α ρw) :=
      (contDiff_one_iff_fderiv.mp hsc.1).1
    have h1 : HasFDerivAt (spConv α ρw) (fderiv ℝ (spConv α ρw) x) x :=
      (hdiff x).hasFDerivAt
    rwa [hsc.2.1 x] at h1
  have hfun : (fun x' => convJet α j Φ x' w) = fun x' => spConv α ρw x' := by
    funext x'
    exact convJet_apply (integrable_jetSmul_kernel hα hα2 hC0 hc hΦc hΦd x') w
  rw [show (fun x' : Pos => convJet α j Φ x' w) = fun x' => spConv α ρw x' from hfun]
  refine hfd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro h
  rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
  show spConvDeriv α ρw x h = (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (j + 1) => Pos) Pos (dConvJetML α j Φ x)) h w
  rw [spConvDeriv_apply hα hα2 hCw0 hc hρc hρd x h,
    dConvJetML_curryLeft_apply hα hα2 hC0 hc hΦc hΦd x h w]


lemma integrable_jetSmul_kernel_self {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦ : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) :
    Integrable (fun z : Pos => jetSmul j (Φ z) (rieszKernel α z)) volume := by
  obtain ⟨CK, hCK0, hKint, hKbound⟩ := spExpKernelPowExpBound (α := α) (a := c) hα hα2 hc
  have hKself : Integrable (fun z : Pos =>
      ‖z‖ ^ (-(1 + α)) * Real.exp (-(c * ‖z‖))) volume := by
    have h0 := hKint 0
    simpa [sub_zero, norm_neg] using h0
  let bound : Pos → ℝ := fun z =>
    C * (‖z‖ ^ (-(1 + α)) * Real.exp (-(c * ‖z‖)) + Real.exp (-(c * ‖z‖)))
  have hb_int : Integrable bound volume :=
    ((hKself).add (spExp_integrable_exp_neg_norm hc)).const_mul C
  have hmeas : AEStronglyMeasurable (fun z : Pos => jetSmul j (Φ z) (rieszKernel α z)) volume := by
    have hcont : ContinuousOn (fun z : Pos => jetSmul j (Φ z) (rieszKernel α z)) {z : Pos | z ≠ 0} := by
      have hKc : ContinuousOn (fun z : Pos => rieszKernel α z) {z : Pos | z ≠ 0} :=
        continuousOn_rieszKernel_ne_zero α
      have h1 : ContinuousOn (fun z : Pos => jetSmulL j (Φ z)) {z : Pos | z ≠ 0} :=
        ((jetSmulL j).continuous.comp hΦc).continuousOn
      exact h1.clm_apply hKc
    exact aestronglyMeasurable_of_continuousOn_compl_null hcont isOpen_ne.measurableSet
      (by
        have : {z : Pos | z ≠ 0}ᶜ = {0} := by ext y; simp [eq_comm]
        rw [this]; exact measure_singleton 0)
  refine hb_int.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_jetSmul]
  have hKpow := norm_rieszKernel_le_pow_add_one (by linarith : (0 : ℝ) < α) z
  have hpow0 : 0 ≤ ‖z‖ ^ (-(1 + α)) := Real.rpow_nonneg (norm_nonneg _) _
  have hexp0 : 0 ≤ Real.exp (-(c * ‖z‖)) := (Real.exp_pos _).le
  calc ‖Φ z‖ * ‖rieszKernel α z‖
      ≤ (C * Real.exp (-(c * ‖z‖))) * (‖z‖ ^ (-(1 + α)) + 1) :=
        mul_le_mul (hΦ z) hKpow (norm_nonneg _) (by positivity)
    _ = bound z := by simp only [bound]; ring

lemma jetSmul_sub_left (j : ℕ) (L₁ L₂ : Pos [×j]→L[ℝ] ℝ) (v : Pos) :
    jetSmul j (L₁ - L₂) v = jetSmul j L₁ v - jetSmul j L₂ v := by
  change jetSmulL j (L₁ - L₂) v = jetSmulL j L₁ v - jetSmulL j L₂ v
  rw [map_sub]
  rfl

lemma integrable_exp_mul_norm_kernel {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Pos => Real.exp (-(c * ‖z‖)) * ‖rieszKernel α z‖) volume := by
  have hK := spExpKernelPowExpBound (α := α) (a := c) hα hα2 hc
  have hKint : Integrable (fun z : Pos =>
      ‖z‖ ^ (-(1 + α)) * Real.exp (-(c * ‖z‖))) volume := by
    have h0 := hK.choose_spec.2.1 0
    simpa [sub_zero, norm_neg] using h0
  have hexp := spExp_integrable_exp_neg_norm hc
  have hmajor := (hKint.add hexp).const_mul 1
  have hcont_norm : Continuous (fun z : Pos => Real.exp (-(c * ‖z‖))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_norm).neg
  have hmeasK : Measurable (fun z : Pos => ‖rieszKernel α z‖) :=
    (RieszChaos.ProofsB.measurable_rieszKernel α).norm
  refine (hmajor).mono' (hcont_norm.measurable.mul hmeasK).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hle := norm_rieszKernel_le_pow_add_one (by linarith : (0 : ℝ) < α) z
  have hpow0 : 0 ≤ ‖z‖ ^ (-(1 + α)) := Real.rpow_nonneg (norm_nonneg _) _
  have hexp0 : 0 ≤ Real.exp (-(c * ‖z‖)) := (Real.exp_pos _).le
  have hK0 : 0 ≤ ‖rieszKernel α z‖ := norm_nonneg _
  calc ‖Real.exp (-(c * ‖z‖)) * ‖rieszKernel α z‖‖
      = Real.exp (-(c * ‖z‖)) * ‖rieszKernel α z‖ :=
        Real.norm_of_nonneg (mul_nonneg hexp0 hK0)
    _ ≤ Real.exp (-(c * ‖z‖)) * (‖z‖ ^ (-(1 + α)) + 1) :=
        mul_le_mul_of_nonneg_left hle hexp0
    _ = 1 * (‖z‖ ^ (-(1 + α)) * Real.exp (-(c * ‖z‖)) + Real.exp (-(c * ‖z‖))) := by ring

/-- Evaluation of the `j + 1`-jet of the convolution in the first slot, moved
to the derivative of the density. -/
lemma curryLeft_convJet_apply {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ' : Pos → (Pos [×(j + 1)]→L[ℝ] ℝ)} {C' c' : ℝ}
    (hC'0 : 0 ≤ C') (hc' : 0 < c')
    (hΦ'c : Continuous Φ') (hΦ'd : ∀ y : Pos, ‖Φ' y‖ ≤ C' * Real.exp (-(c' * ‖y‖)))
    (x h : Pos) :
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) Pos
        (convJet α (j + 1) Φ' x)) h =
      ∫ z : Pos, jetSmul j
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
          (Φ' (x - z)) h) (rieszKernel α z) := by
  apply ContinuousMultilinearMap.ext
  intro w
  rw [continuousMultilinearCurryLeftEquiv_apply]
  have hL : (convJet α (j + 1) Φ' x) (Fin.cons h w) =
      ∫ y : Pos, Φ' y (Fin.cons h w) • rieszKernel α (x - y) := by
    unfold convJet
    rw [ContinuousMultilinearMap.integral_apply
      (integrable_jetSmul_kernel hα hα2 hC'0 hc' hΦ'c hΦ'd x) (Fin.cons h w)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y =>
      jetSmul_apply (j + 1) (Φ' y) (rieszKernel α (x - y)) (Fin.cons h w)
  let Ce : Pos → (Pos [×j]→L[ℝ] ℝ) :=
    fun z => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
      (Φ' (x - z)) h
  have hCe_c : Continuous Ce := by
    have h1 : Continuous (fun z : Pos =>
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
          (Φ' (x - z))) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ).continuous.comp
        (hΦ'c.comp (continuous_const.sub continuous_id))
    have hcomp : Continuous ((fun (p : (Pos →L[ℝ] (Pos [×j]→L[ℝ] ℝ))) =>
        p h) ∘ (fun z : Pos =>
          continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
            (Φ' (x - z)))) :=
      (ContinuousLinearMap.apply ℝ (Pos [×j]→L[ℝ] ℝ) h).continuous.comp h1
    simpa [Ce, Function.comp_def] using hcomp
  have hCe_d : ∀ z : Pos, ‖Ce z‖ ≤
      (C' * Real.exp (c' * ‖x‖) * ‖h‖) * Real.exp (-(c' * ‖z‖)) := by
    intro z
    have h1 : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      have := norm_add_le x (z - x)
      have hxz : x + (z - x) = z := by abel
      rw [hxz, norm_sub_rev] at this
      exact this
    calc ‖Ce z‖
        = ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
              (Φ' (x - z))) h‖ := rfl
      _ ≤ ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
              (Φ' (x - z))‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
      _ = ‖Φ' (x - z)‖ * ‖h‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ (C' * Real.exp (-(c' * ‖x - z‖))) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (hΦ'd (x - z)) (norm_nonneg _)
      _ ≤ (C' * Real.exp (-(c' * (‖z‖ - ‖x‖)))) * ‖h‖ := by
          gcongr
          linarith
      _ = (C' * Real.exp (c' * ‖x‖) * ‖h‖) * Real.exp (-(c' * ‖z‖)) := by
          have hexp : Real.exp (-(c' * (‖z‖ - ‖x‖))) =
              Real.exp (c' * ‖x‖) * Real.exp (-(c' * ‖z‖)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp]
          ring
  have hCe_int : Integrable (fun z : Pos => jetSmul j (Ce z) (rieszKernel α z)) volume :=
    integrable_jetSmul_kernel_self hα hα2
      (mul_nonneg (mul_nonneg hC'0 (Real.exp_pos _).le) (norm_nonneg _)) hc' hCe_c hCe_d
  rw [hL]
  have htrans := integral_sub_left_eq_self
    (fun y : Pos => Φ' y (Fin.cons h w) • rieszKernel α (x - y)) volume x
  rw [← htrans]
  rw [ContinuousMultilinearMap.integral_apply hCe_int w]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    dsimp only [Ce]
    rw [show x - (x - z) = z by abel]
    simp only [jetSmul_apply, continuousMultilinearCurryLeftEquiv_apply]


lemma integrable_jetSmul_kernel_shift {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦd : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) (p : Pos) :
    Integrable (fun z : Pos => jetSmul j (Φ (p - z)) (rieszKernel α z)) volume := by
  let Cs : ℝ := C * Real.exp (c * ‖p‖)
  have hCspos : 0 ≤ Cs := mul_nonneg hC0 (Real.exp_pos _).le
  have hΨc : Continuous (fun z : Pos => Φ (p - z)) :=
    hΦc.comp (continuous_const.sub continuous_id)
  have hΨd : ∀ z : Pos, ‖Φ (p - z)‖ ≤ Cs * Real.exp (-(c * ‖z‖)) := by
    intro z
    have htri : ‖z‖ ≤ ‖p‖ + ‖p - z‖ := by
      have := norm_add_le p ((p - z) - p) -- no, use norm_sub_le
      have hsub := norm_sub_le p (p - z)
      have hEq : p - (p - z) = z := by abel
      rw [hEq] at hsub
      exact hsub.trans (by rw [norm_sub_rev])
    calc ‖Φ (p - z)‖ ≤ C * Real.exp (-(c * ‖p - z‖)) := hΦd (p - z)
      _ ≤ C * Real.exp (-(c * (‖z‖ - ‖p‖))) := by
          gcongr
          linarith
      _ = Cs * Real.exp (-(c * ‖z‖)) := by
          have hexp : Real.exp (-(c * (‖z‖ - ‖p‖))) =
              Real.exp (c * ‖p‖) * Real.exp (-(c * ‖z‖)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; simp only [Cs]; ring
  exact integrable_jetSmul_kernel_self hα hα2 hCspos hc hΨc hΨd


end RieszChaos.I1
