module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvLimit

/-!
# All-order gain for the Riesz convolution of an exponentially decaying density

We prove that for `ρ : Pos → ℝ` whose iterated derivatives up to order `m`
exist, are continuous and decay exponentially, the Riesz convolution
`spConv α ρ` has `m + 1` spatial derivatives, given by

* `iteratedFDeriv j (spConv α ρ) x = ∫ y, jetSmul j (D^j ρ y) (K(x - y))`
  for `j ≤ m`,
* `fderiv (D^m (spConv α ρ)) x h = ∫ y, jetSmul m (D^m ρ y) (DK(x - y) h)`

with the derivative formula obtained by translation invariance of Lebesgue
measure (which moves the derivative onto `ρ`) and differentiation under the
integral (dominated by the exponential decay and the power singularity of the
kernel).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

/-! ## Elementary helpers -/

/-- A function that is continuous on a cocountable (measure-zero complement)
set is almost everywhere strongly measurable. -/
lemma aestronglyMeasurable_of_continuousOn_compl_null {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [SecondCountableTopologyEither α β] {μ : Measure α} {f : α → β} {s : Set α}
    (hf : ContinuousOn f s) (hs : MeasurableSet s) (hμ : μ sᶜ = 0) :
    AEStronglyMeasurable f μ := by
  have hμ' : μ.restrict s = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    change μ sᶜ = 0
    exact hμ
  rw [← hμ']
  exact hf.aestronglyMeasurable hs

/-- The Riesz kernel is continuous off the origin. -/
lemma continuousOn_rieszKernel_ne_zero (α : ℝ) :
    ContinuousOn (rieszKernel α) {z : Pos | z ≠ 0} := by
  have hnorm : ContinuousOn (fun z : Pos => ‖z‖ ^ (-(1 + α))) {z : Pos | z ≠ 0} :=
    continuous_norm.continuousOn.rpow_const
      (fun z hz => Or.inl (norm_ne_zero_iff.mpr hz))
  have h : ContinuousOn (fun z : Pos => ‖z‖ ^ (-(1 + α)) • z) {z : Pos | z ≠ 0} :=
    hnorm.smul continuousOn_id
  exact h.congr fun z hz => rieszKernel_of_ne_zero α hz

/-- Pointwise bound on the Riesz kernel by the truncated power `|z|^{-(1+α)}`. -/
lemma norm_rieszKernel_le_pow_add_one {α : ℝ} (hα : 0 < α) (z : Pos) :
    ‖rieszKernel α z‖ ≤ ‖z‖ ^ (-(1 + α)) + 1 := by
  by_cases hz : z = 0
  · subst hz
    rw [rieszKernel_zero, norm_zero]
    have h0 : (0 : ℝ) ^ (-(1 + α)) = 0 := Real.zero_rpow (by linarith)
    rw [h0]
    norm_num
  · rw [norm_rieszKernel α hz]
    rcases le_or_gt ‖z‖ 1 with hle | hgt
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have h := Real.rpow_le_rpow_of_exponent_ge hpos hle (by linarith : -(1 + α) ≤ -α)
      calc ‖z‖ ^ (-α) ≤ ‖z‖ ^ (-(1 + α)) := h
        _ ≤ ‖z‖ ^ (-(1 + α)) + 1 := by linarith [Real.rpow_nonneg (norm_nonneg z) (-(1 + α))]
    · have h1 : ‖z‖ ^ (-α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by linarith)
      have h0 : (0 : ℝ) ≤ ‖z‖ ^ (-(1 + α)) := Real.rpow_nonneg (norm_nonneg z) _
      linarith

/-- The continuous linear map `(L, v) ↦ (w ↦ L w • v)`. -/
noncomputable def jetSmulL (j : ℕ) :
    (Pos [×j]→L[ℝ] ℝ) →L[ℝ] Pos →L[ℝ] (Pos [×j]→L[ℝ] Pos) :=
  ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j => Pos) Pos

/-- `jetSmul j L v` is the multilinear form `w ↦ L w • v`. -/
noncomputable def jetSmul (j : ℕ) (L : Pos [×j]→L[ℝ] ℝ) (v : Pos) : Pos [×j]→L[ℝ] Pos :=
  jetSmulL j L v

lemma jetSmul_eq (j : ℕ) (L : Pos [×j]→L[ℝ] ℝ) (v : Pos) :
    jetSmul j L v = L.smulRight v := rfl

@[simp] lemma jetSmul_apply (j : ℕ) (L : Pos [×j]→L[ℝ] ℝ) (v : Pos) (w : Fin j → Pos) :
    jetSmul j L v w = L w • v := rfl

lemma norm_jetSmul (j : ℕ) (L : Pos [×j]→L[ℝ] ℝ) (v : Pos) :
    ‖jetSmul j L v‖ = ‖L‖ * ‖v‖ :=
  ContinuousMultilinearMap.norm_smulRight L v

/-- The map `(L, v) ↦ jetSmul j L v` is continuous. -/
lemma continuous_jetSmul (j : ℕ) :
    Continuous (fun p : (Pos [×j]→L[ℝ] ℝ) × Pos => jetSmul j p.1 p.2) := by
  have h : Continuous (fun p : (Pos [×j]→L[ℝ] ℝ) × Pos => (jetSmulL j p.1) p.2) :=
    (jetSmulL j).continuous.comp continuous_fst |>.clm_apply continuous_snd
  exact h

/-! ## Integrability of the jet-integrand -/

lemma integrable_jetSmul_kernel {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦ : ∀ y, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) (x : Pos) :
    Integrable (fun y : Pos => jetSmul j (Φ y) (rieszKernel α (x - y))) volume := by
  obtain ⟨CK, hCK0, hKint, hKbound⟩ := spExpKernelPowExpBound (α := α) (a := c) hα hα2 hc
  -- the majorant
  let bound : Pos → ℝ := fun y =>
    C * ((‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) + Real.exp (-(c * ‖y‖)))
  have hb_int : Integrable bound volume := by
    have h1 : Integrable (fun y : Pos => ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) volume :=
      hKint x
    have h2 : Integrable (fun y : Pos => Real.exp (-(c * ‖y‖))) volume :=
      spExp_integrable_exp_neg_norm hc
    have h3 := (h1.add h2).const_mul C
    simpa [bound, mul_add] using h3
  have hmeas : AEStronglyMeasurable
      (fun y : Pos => jetSmul j (Φ y) (rieszKernel α (x - y))) volume := by
    have hcont : ContinuousOn (fun y : Pos => jetSmul j (Φ y) (rieszKernel α (x - y)))
        {y : Pos | y ≠ x} := by
      have h1 : ContinuousOn (fun y : Pos => jetSmulL j (Φ y)) {y : Pos | y ≠ x} :=
        (jetSmulL j).continuous.comp_continuousOn hΦc.continuousOn
      have h2 : ContinuousOn (fun y : Pos => rieszKernel α (x - y)) {y : Pos | y ≠ x} := by
        have hsub : ContinuousOn (fun y : Pos => x - y) {y : Pos | y ≠ x} :=
          (continuous_const.sub continuous_id).continuousOn
        have hmaps : MapsTo (fun y : Pos => x - y) {y : Pos | y ≠ x} {z : Pos | z ≠ 0} := by
          intro y hy
          simpa [sub_eq_zero] using (sub_ne_zero.mpr hy.symm)
        exact (continuousOn_rieszKernel_ne_zero α).comp hsub hmaps
      exact h1.clm_apply h2
    have hs : MeasurableSet {y : Pos | y ≠ x} := isOpen_ne.measurableSet
    have hμ : (volume : Measure Pos) {y : Pos | y ≠ x}ᶜ = 0 := by
      have : {y : Pos | y ≠ x}ᶜ = {x} := by ext y; simp [eq_comm]
      rw [this]
      exact measure_singleton x
    exact aestronglyMeasurable_of_continuousOn_compl_null hcont hs hμ
  refine hb_int.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_jetSmul]
  have hKy := norm_rieszKernel_le_pow_add_one (by linarith : (0:ℝ) < α) (x - y)
  have hexp0 : 0 ≤ Real.exp (-(c * ‖y‖)) := (Real.exp_pos _).le
  have hpow0 : 0 ≤ ‖x - y‖ ^ (-(1 + α)) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖Φ y‖ * ‖rieszKernel α (x - y)‖
      ≤ (C * Real.exp (-(c * ‖y‖))) * (‖x - y‖ ^ (-(1 + α)) + 1) := by
        exact mul_le_mul (hΦ y) hKy (norm_nonneg _) (by positivity)
    _ = bound y := by
        simp only [bound]
        ring


/-! ## The convolution jet integral -/

/-- The jet of the Riesz convolution at order `j`, in untranslated form. -/
noncomputable def convJet (α : ℝ) (j : ℕ) (Φ : Pos → (Pos [×j]→L[ℝ] ℝ)) (x : Pos) :
    Pos [×j]→L[ℝ] Pos :=
  ∫ y : Pos, jetSmul j (Φ y) (rieszKernel α (x - y))

/-- The jet of the Riesz convolution at order `j`, in translated form (singularity
of the kernel fixed at the origin). -/
noncomputable def convJet' (α : ℝ) (j : ℕ) (Φ : Pos → (Pos [×j]→L[ℝ] ℝ)) (x : Pos) :
    Pos [×j]→L[ℝ] Pos :=
  ∫ z : Pos, jetSmul j (Φ (x - z)) (rieszKernel α z)

lemma convJet_eq_convJet' (α : ℝ) (j : ℕ) (Φ : Pos → (Pos [×j]→L[ℝ] ℝ)) (x : Pos) :
    convJet α j Φ x = convJet' α j Φ x := by
  rw [convJet, convJet']
  have h := integral_sub_left_eq_self
    (fun z : Pos => jetSmul j (Φ (x - z)) (rieszKernel α z)) volume x
  rw [← h]
  congr 1
  funext y
  rw [show x - (x - y) = y by abel]

/-- Continuity in `x` of the convolution jet integral, under exponential decay
of `Φ`. -/
lemma continuous_convJet {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦ : ∀ y, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) :
    Continuous (convJet α j Φ) := by
  obtain ⟨CK, hCK0, hKint, hKbound⟩ := spExpKernelPowExpBound (α := α) (a := c) hα hα2 hc
  have hEq : convJet α j Φ = convJet' α j Φ := funext (convJet_eq_convJet' α j Φ)
  rw [hEq, continuous_iff_continuousAt]
  intro x₀
  let s : Set Pos := Metric.ball x₀ 1
  have hs : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ one_pos
  refine ContinuousOn.continuousAt ?_ hs
  let M : ℝ := C * Real.exp (c * (‖x₀‖ + 1))
  let bound : Pos → ℝ := fun z =>
    M * (‖z‖ ^ (-(1 + α)) * Real.exp (-(c * ‖z‖)) + Real.exp (-(c * ‖z‖)))
  have hb_int : Integrable bound volume := by
    have h1 : Integrable (fun z : Pos => ‖z‖ ^ (-(1 + α)) * Real.exp (-(c * ‖z‖))) volume := by
      have := hKint 0
      simpa [zero_sub, norm_neg] using this
    have h2 : Integrable (fun z : Pos => Real.exp (-(c * ‖z‖))) volume :=
      spExp_integrable_exp_neg_norm hc
    have h3 := (h1.add h2).const_mul M
    simpa [bound, mul_add] using h3
  refine continuousOn_of_dominated (μ := (volume : Measure Pos)) (X := Pos)
    (F := fun x z => jetSmul j (Φ (x - z)) (rieszKernel α z)) (bound := bound) (s := s)
    ?_ ?_ hb_int ?_
  · intro x hx
    have h1 : ContinuousOn (fun z : Pos => jetSmulL j (Φ (x - z))) {z : Pos | z ≠ 0} :=
      (jetSmulL j).continuous.comp_continuousOn
        ((hΦc.comp (continuous_const.sub continuous_id)).continuousOn)
    have h2 : ContinuousOn (rieszKernel α) {z : Pos | z ≠ 0} :=
      continuousOn_rieszKernel_ne_zero α
    have hcont : ContinuousOn (fun z : Pos => jetSmul j (Φ (x - z)) (rieszKernel α z))
        {z : Pos | z ≠ 0} := h1.clm_apply h2
    have hs' : MeasurableSet {z : Pos | z ≠ 0} := isOpen_ne.measurableSet
    have hμ : (volume : Measure Pos) {z : Pos | z ≠ 0}ᶜ = 0 := by
      have : {z : Pos | z ≠ 0}ᶜ = {0} := by ext y; simp
      rw [this]
      exact measure_singleton 0
    exact aestronglyMeasurable_of_continuousOn_compl_null hcont hs' hμ
  · intro x hx
    filter_upwards with z
    have hx1 : ‖x - x₀‖ < 1 := by
      have h := hx
      simp only [s, Metric.mem_ball, dist_eq_norm] at h
      exact h
    have hnorm : ‖x‖ ≤ ‖x₀‖ + 1 := by
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + 1 := by linarith
    have htail : Real.exp (-(c * ‖x - z‖)) ≤ Real.exp (c * (‖x₀‖ + 1)) * Real.exp (-(c * ‖z‖)) := by
      have h1 : ‖z‖ - ‖x‖ ≤ ‖x - z‖ := by
        have := norm_sub_norm_le z x
        rw [norm_sub_rev] at this
        exact this
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [h1, hnorm]
    have h1 : ‖Φ (x - z)‖ ≤ M * Real.exp (-(c * ‖z‖)) := by
      calc ‖Φ (x - z)‖ ≤ C * Real.exp (-(c * ‖x - z‖)) := hΦ (x - z)
        _ ≤ C * (Real.exp (c * (‖x₀‖ + 1)) * Real.exp (-(c * ‖z‖))) := by
            gcongr
        _ = M * Real.exp (-(c * ‖z‖)) := by
            simp only [M]; ring
    have hKy := norm_rieszKernel_le_pow_add_one (by linarith : (0 : ℝ) < α) z
    calc ‖jetSmul j (Φ (x - z)) (rieszKernel α z)‖
        = ‖Φ (x - z)‖ * ‖rieszKernel α z‖ := norm_jetSmul _ _ _
      _ ≤ (M * Real.exp (-(c * ‖z‖))) * (‖z‖ ^ (-(1 + α)) + 1) := by
          exact mul_le_mul h1 hKy (norm_nonneg _) (by positivity)
      _ = bound z := by
          simp only [bound]
          ring
  · have hmem : ∀ᵐ z ∂(volume : Measure Pos), z ≠ 0 := by
      have h : (volume : Measure Pos) {z : Pos | ¬ z ≠ 0} = 0 := by
        have : {z : Pos | ¬ z ≠ 0} = {0} := by ext y; simp
        rw [this]
        exact measure_singleton 0
      exact ae_iff.mpr h
    filter_upwards [hmem] with z hz
    have h1 : Continuous (fun x : Pos => jetSmulL j (Φ (x - z))) :=
      (jetSmulL j).continuous.comp (hΦc.comp (continuous_id.sub continuous_const))
    exact (h1.clm_apply continuous_const).continuousOn

end RieszChaos.I1
