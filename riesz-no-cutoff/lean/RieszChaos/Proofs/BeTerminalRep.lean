module

public import RieszChaos.Proofs.KernelP10
public import RieszChaos.Proofs.BeKernelAlg

/-!
# Kernel representation of sums, products and adjoints

For continuous bounded real kernels `P, Q` on phase space and a probability
measure `μ`, the integral kernel `kernelComposition μ P Q` represents the
composed operator, sums represent sums, and transposed kernels represent
adjoints.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- For a bounded continuous kernel `P`, the section `z' ↦ P z z' * φ z'` is integrable. -/
theorem bq_integrable_row {P : Phase → Phase → ℝ}
    (hP : Continuous fun p : Phase × Phase => P p.1 p.2) {C : ℝ}
    (hPb : ∀ z z', |P z z'| ≤ C) (φ : Lp ℝ 2 μ) (z : Phase) :
    Integrable (fun z' => P z z' * (φ : Phase → ℝ) z') μ := by
  have hφ : Integrable (φ : Phase → ℝ) μ := (Lp.memLp φ).integrable one_le_two
  refine Integrable.mono' (hφ.norm.const_mul C) ?_ ?_
  · exact ((hP.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable φ)
  · refine ae_of_all _ fun z' => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hPb z z') (norm_nonneg _)

/-- Sums of represented operators are represented by the sums of the kernels. -/
theorem bq_rep_add {P Q : Phase → Phase → ℝ} {A B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP : Continuous fun p : Phase × Phase => P p.1 p.2) {CP : ℝ}
    (hPb : ∀ z z', |P z z'| ≤ CP)
    (hQ : Continuous fun p : Phase × Phase => Q p.1 p.2) {CQ : ℝ}
    (hQb : ∀ z z', |Q z z'| ≤ CQ)
    (hA : RepresentsIntegralOperator P A) (hB : RepresentsIntegralOperator Q B) :
    RepresentsIntegralOperator (fun z z' => P z z' + Q z z') (A + B) := by
  intro φ
  filter_upwards [hA φ, hB φ, Lp.coeFn_add (A φ) (B φ)] with z h1 h2 h3
  rw [show (A + B) φ = A φ + B φ from rfl, h3, Pi.add_apply, h1, h2,
    ← integral_add (bq_integrable_row hP hPb φ z) (bq_integrable_row hQ hQb φ z)]
  congr 1
  funext z'
  ring

/-- Products of represented operators are represented by the composed kernel. -/
theorem bq_rep_comp {P Q : Phase → Phase → ℝ} {A B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP : Continuous fun p : Phase × Phase => P p.1 p.2) {CP : ℝ}
    (hPb : ∀ z z', |P z z'| ≤ CP)
    (hQ : Continuous fun p : Phase × Phase => Q p.1 p.2) {CQ : ℝ}
    (hQb : ∀ z z', |Q z z'| ≤ CQ)
    (hA : RepresentsIntegralOperator P A) (hB : RepresentsIntegralOperator Q B) :
    RepresentsIntegralOperator (kernelComposition μ P Q) (A ∘L B) := by
  intro φ
  have hφ : Integrable (φ : Phase → ℝ) μ := (Lp.memLp φ).integrable one_le_two
  have hBφ := hB φ
  filter_upwards [hA (B φ)] with z hz
  rw [ContinuousLinearMap.comp_apply, hz]
  have hPz : Continuous fun w => P z w := hP.comp (continuous_const.prodMk continuous_id)
  -- integrability of the joint integrand
  have hint : Integrable (fun p : Phase × Phase => P z p.1 * (Q p.1 p.2 * (φ : Phase → ℝ) p.2))
      (μ.prod μ) := by
    have hm1 : AEStronglyMeasurable (fun p : Phase × Phase => P z p.1) (μ.prod μ) :=
      (hPz.comp continuous_fst).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun p : Phase × Phase => Q p.1 p.2 * (φ : Phase → ℝ) p.2)
        (μ.prod μ) :=
      hQ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ).comp_snd
    refine Integrable.mono' (((hφ.comp_snd μ).norm).const_mul (CP * CQ)) (hm1.mul hm2)
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := hPb z p.1
    have h2 := hQb p.1 p.2
    calc |P z p.1| * (|Q p.1 p.2| * |(φ : Phase → ℝ) p.2|)
        ≤ CP * (CQ * |(φ : Phase → ℝ) p.2|) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (by positivity)
            ((abs_nonneg _).trans h1)
      _ = CP * CQ * ‖(φ : Phase → ℝ) p.2‖ := by rw [Real.norm_eq_abs]; ring
  -- replace the inner value by its kernel expression, then apply Fubini
  have step1 : ∫ w, P z w * (B φ : Phase → ℝ) w ∂μ =
      ∫ w, ∫ z', P z w * (Q w z' * (φ : Phase → ℝ) z') ∂μ ∂μ := by
    refine integral_congr_ae (hBφ.mono fun w hw => ?_)
    dsimp only
    rw [hw, integral_const_mul]
  rw [step1, integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun z' => ?_)
  unfold kernelComposition
  dsimp only
  rw [← integral_mul_const]
  congr 1
  funext w
  ring


/-- The inner product on `L²(μ)` of real functions as an integral. -/
theorem bq_inner_eq (ψ x : Lp ℝ 2 μ) :
    ⟪ψ, x⟫_ℝ = ∫ z, (ψ : Phase → ℝ) z * (x : Phase → ℝ) z ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp [mul_comm]

/-- Integrated inner product: `⟪ψ, ∫ Op φ⟫ = ∫ ⟪ψ, Op r φ⟫` over `Ioc a b`. -/
theorem bq_inner_integral {Op : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hOp : Continuous Op)
    (a b : ℝ) (ψ φ : Lp ℝ 2 μ) :
    ⟪ψ, (∫ r in a..b, Op r) φ⟫_ℝ = ∫ r in a..b, ⟪ψ, Op r φ⟫_ℝ := by
  have hc : Continuous fun r => Op r φ := hOp.clm_apply continuous_const
  have hint : IntervalIntegrable (fun r => Op r φ) volume a b :=
    hc.intervalIntegrable a b
  have h1 : (∫ r in a..b, Op r) φ = ∫ r in a..b, Op r φ := by
    have := ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) φ) (μ := volume) (a := a) (b := b)
      (f := fun r => Op r) (hOp.intervalIntegrable a b)
    simpa using this.symm
  have h2 := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ ψ) (μ := volume)
    (a := a) (b := b) (f := fun r => Op r φ) hint
  rw [h1]
  simpa using h2.symm


/-- Joint continuity of `(r,z) ↦ ∫ K r z w φ(w) dμ(w)` for a jointly continuous bounded `K`. -/
theorem bq_I_cont {K : ℝ → Phase → Phase → ℝ} {C : ℝ}
    (hK : Continuous fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
    (hKb : ∀ r z z', |K r z z'| ≤ C) (φ : Lp ℝ 2 μ) :
    Continuous fun p : ℝ × Phase => ∫ w, K p.1 p.2 w * (φ : Phase → ℝ) w ∂μ := by
  have hφ : Integrable (φ : Phase → ℝ) μ := (Lp.memLp φ).integrable one_le_two
  refine continuous_of_dominated (bound := fun w => C * ‖(φ : Phase → ℝ) w‖)
    (fun p => ?_) (fun p => ae_of_all _ fun w => ?_) (hφ.norm.const_mul C)
    (ae_of_all _ fun w => ?_)
  · exact ((hK.comp (by fun_prop : Continuous fun w : Phase => (p.1, p.2, w))).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable φ)
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hKb _ _ _) (norm_nonneg _)
  · exact (hK.comp (by fun_prop : Continuous fun p : ℝ × Phase => (p.1, p.2, w))).mul continuous_const

/-- Integrated kernel: the interval integral `∫_a^b K_r` of a jointly continuous, bounded
family of kernels represents the integrated operator `∫_a^b Op_r`. -/
theorem bq_rep_interval {K : ℝ → Phase → Phase → ℝ} {Op : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {a b : ℝ} (hab : a ≤ b)
    (hK : Continuous fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2) {C : ℝ}
    (hKb : ∀ r z z', |K r z z'| ≤ C) (hOp : Continuous Op)
    (hrep : ∀ r, RepresentsIntegralOperator (K r) (Op r)) :
    RepresentsIntegralOperator (fun z z' => ∫ r in a..b, K r z z') (∫ r in a..b, Op r) := by
  intro φ
  have hφ : Integrable (φ : Phase → ℝ) μ := (Lp.memLp φ).integrable one_le_two
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hKb 0 0 0)
  have hKcont : Continuous fun p : (Phase × Phase) × ℝ => K p.2 p.1.1 p.1.2 :=
    hK.comp (by fun_prop : Continuous fun p : (Phase × Phase) × ℝ => (p.2, p.1.1, p.1.2))
  have hKint : Continuous fun q : Phase × Phase => ∫ r in a..b, K r q.1 q.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : Phase × Phase) (r : ℝ) => K r q.1 q.2) hKcont a b
  set Kint : Phase → Phase → ℝ := fun z z' => ∫ r in a..b, K r z z' with hKintdef
  set M : ℝ := (b - a) * C with hMdef
  have hKb' : ∀ z z', ‖Kint z z'‖ ≤ M := by
    intro z z'
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
      (f := fun r => K r z z') (fun r _ => by rw [Real.norm_eq_abs]; exact hKb r z z')
    calc ‖Kint z z'‖ ≤ C * |b - a| := this
      _ = M := by rw [hMdef, abs_of_nonneg (sub_nonneg.2 hab)]; ring
  set Gf : Phase → ℝ := fun z => ∫ w, Kint z w * (φ : Phase → ℝ) w ∂μ with hGf
  have hGc : Continuous Gf := by
    refine continuous_of_dominated (bound := fun w => M * ‖(φ : Phase → ℝ) w‖)
      (fun z => ?_) (fun z => ae_of_all _ fun w => ?_) (hφ.norm.const_mul M)
      (ae_of_all _ fun w => ?_)
    · exact ((hKint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable φ)
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hKb' z w) (norm_nonneg _)
    · exact (hKint.comp (continuous_id.prodMk continuous_const)).mul continuous_const
  have hGb : ∀ z, ‖Gf z‖ ≤ M * ∫ w, ‖(φ : Phase → ℝ) w‖ ∂μ := by
    intro z
    have := norm_integral_le_of_norm_le (μ := μ) (f := fun w => Kint z w * (φ : Phase → ℝ) w)
      (g := fun w => M * ‖(φ : Phase → ℝ) w‖) (hφ.norm.const_mul M)
      (ae_of_all _ fun w => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hKb' z w) (norm_nonneg _))
    simpa only [integral_const_mul] using this
  have hGmem : MemLp Gf 2 μ :=
    MemLp.of_bound hGc.aestronglyMeasurable _ (ae_of_all _ fun z => hGb z)
  set GLp : Lp ℝ 2 μ := hGmem.toLp Gf with hGLp
  have hψint : ∀ ψ : Lp ℝ 2 μ, Integrable (ψ : Phase → ℝ) μ := fun ψ =>
    (Lp.memLp ψ).integrable one_le_two
  have hmain : (∫ r in a..b, Op r) φ = GLp := by
    refine ext_inner_left ℝ (fun ψ => ?_)
    have hR : ∀ r, ⟪ψ, Op r φ⟫_ℝ = ∫ z, (ψ : Phase → ℝ) z *
        ∫ w, K r z w * (φ : Phase → ℝ) w ∂μ ∂μ := by
      intro r
      rw [bq_inner_eq]
      refine integral_congr_ae ((hrep r φ).mono fun z hz => ?_)
      simp only [hz]
    have hG : ⟪ψ, GLp⟫_ℝ = ∫ z, (ψ : Phase → ℝ) z * Gf z ∂μ := by
      rw [bq_inner_eq]
      exact integral_congr_ae ((MemLp.coeFn_toLp hGmem).mono fun z hz => by
        change (ψ : Phase → ℝ) z * (GLp : Phase → ℝ) z = _
        rw [show (GLp : Phase → ℝ) z = Gf z from hz])
    rw [bq_inner_integral hOp a b ψ φ, hG]
    simp_rw [hR]
    have hIc := bq_I_cont (μ := μ) hK hKb φ
    set I : ℝ → Phase → ℝ := fun r z => ∫ w, K r z w * (φ : Phase → ℝ) w ∂μ with hI
    have hIb : ∀ r z, ‖I r z‖ ≤ C * ∫ w, ‖(φ : Phase → ℝ) w‖ ∂μ := by
      intro r z
      have := norm_integral_le_of_norm_le (μ := μ) (f := fun w => K r z w * (φ : Phase → ℝ) w)
        (g := fun w => C * ‖(φ : Phase → ℝ) w‖) (hφ.norm.const_mul C)
        (ae_of_all _ fun w => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact hKb r z w)
            (norm_nonneg _))
      simpa only [integral_const_mul] using this
    set B : ℝ := C * ∫ w, ‖(φ : Phase → ℝ) w‖ ∂μ with hB
    have hψn : ∀ ψ : Lp ℝ 2 μ, Integrable (fun z => ‖(ψ : Phase → ℝ) z‖) μ := fun ψ =>
      (hψint ψ).norm
    have hIm : Continuous fun p : ℝ × Phase => I p.1 p.2 := hIc
    -- first swap: `(r, z)`
    have hsw1 : Integrable (Function.uncurry fun (r : ℝ) (z : Phase) =>
        (ψ : Phase → ℝ) z * I r z) ((volume.restrict (Set.Ioc a b)).prod μ) := by
      refine Integrable.mono' (((hψn ψ).comp_snd (volume.restrict (Set.Ioc a b))).const_mul B)
        ((((Lp.aestronglyMeasurable ψ).comp_snd).mul (hIm.aestronglyMeasurable))) ?_
      refine ae_of_all _ fun p => ?_
      show ‖(ψ : Phase → ℝ) p.2 * I p.1 p.2‖ ≤ B * ‖(ψ : Phase → ℝ) p.2‖
      rw [norm_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hIb p.1 p.2) (norm_nonneg _)
    have key : ∫ r in Set.Ioc a b, ∫ z, (ψ : Phase → ℝ) z * I r z ∂μ =
        ∫ z, (ψ : Phase → ℝ) z * Gf z ∂μ := by
      rw [integral_integral_swap hsw1]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show ∫ r in Set.Ioc a b, (ψ : Phase → ℝ) z * I r z ∂volume =
        (ψ : Phase → ℝ) z * Gf z
      rw [integral_const_mul]
      congr 1
      have hsw2 : Integrable (Function.uncurry fun (r : ℝ) (w : Phase) =>
          K r z w * (φ : Phase → ℝ) w) ((volume.restrict (Set.Ioc a b)).prod μ) := by
        refine Integrable.mono' (((hφ.norm.comp_snd (volume.restrict (Set.Ioc a b))).const_mul C))
          ((((hK.comp (by fun_prop : Continuous fun p : ℝ × Phase => (p.1, z, p.2))).aestronglyMeasurable).mul
            (Lp.aestronglyMeasurable φ).comp_snd)) ?_
        refine ae_of_all _ fun p => ?_
        show ‖K p.1 z p.2 * (φ : Phase → ℝ) p.2‖ ≤ C * ‖(φ : Phase → ℝ) p.2‖
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hKb _ _ _) (norm_nonneg _)
      show ∫ r in Set.Ioc a b, ∫ w, K r z w * (φ : Phase → ℝ) w ∂μ =
        ∫ w, Kint z w * (φ : Phase → ℝ) w ∂μ
      rw [integral_integral_swap hsw2]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      show ∫ r in Set.Ioc a b, K r z w * (φ : Phase → ℝ) w = (∫ r in a..b, K r z w) * (φ : Phase → ℝ) w
      rw [intervalIntegral.integral_of_le hab, integral_mul_const]
    rw [intervalIntegral.integral_of_le hab]
    exact key
  have := MemLp.coeFn_toLp hGmem
  rw [← hGLp] at this
  rw [hmain]
  exact this

end RieszChaos.Proofs
