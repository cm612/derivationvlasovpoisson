module

public import RieszChaos.Proofs.BackwardTraceLog
public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.Proofs.RegBackward1

/-!
# Backward trace-log identity, part 3: integrability and final assembly

* `bp_prod_integrable`, `bp_row_of_bound`: Schur/Tonelli integrability on the product measure;
* `bp_pairing`, `bp_true`, `bp_quad`: the three integrability predicates of `eq:backward`;
* `lemma_backward_traceLog_proof`: the conjunction of `lemma_backward_traceLog`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}

theorem bp_enorm_eq_ofReal (x : ℝ) : ‖x‖ₑ = ENNReal.ofReal ‖x‖ := by
  rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]

/-- Schur–Tonelli integrability on the product of a finite measure, from a finite row bound. -/
theorem bp_prod_integrable {μ : Measure Phase} [IsFiniteMeasure μ] {F : Phase → Phase → ℝ}
    (hF : Measurable (fun p : Phase × Phase => F p.1 p.2)) {CR : ENNReal} (hCR : CR < ⊤)
    (hrow : ∀ z : Phase, ∫⁻ z', ‖F z z'‖ₑ ∂μ ≤ CR) :
    Integrable (fun p : Phase × Phase => F p.1 p.2) (μ.prod μ) := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  show ∫⁻ p, ‖F p.1 p.2‖ₑ ∂(μ.prod μ) < ⊤
  rw [lintegral_prod _ hF.enorm.aemeasurable]
  calc ∫⁻ z, ∫⁻ z', ‖F z z'‖ₑ ∂μ ∂μ ≤ ∫⁻ _z, CR ∂μ := lintegral_mono hrow
    _ = CR * μ univ := lintegral_const CR
    _ < ⊤ := ENNReal.mul_lt_top hCR (measure_lt_top _ _)

/-- A uniform bound gives a uniform row bound on a probability measure. -/
theorem bp_row_of_bound {μ : Measure Phase} [IsProbabilityMeasure μ] {F : Phase → Phase → ℝ}
    {K : ℝ} (hb : ∀ z z' : Phase, ‖F z z'‖ ≤ K) (z : Phase) :
    ∫⁻ z', ‖F z z'‖ₑ ∂μ ≤ ENNReal.ofReal K := by
  calc ∫⁻ z', ‖F z z'‖ₑ ∂μ ≤ ∫⁻ _z', ENNReal.ofReal K ∂μ :=
        lintegral_mono fun z' => by
          rw [bp_enorm_eq_ofReal]
          exact ENNReal.ofReal_le_ofReal (hb z z')
    _ = ENNReal.ofReal K := by rw [lintegral_const, measure_univ, mul_one]

/-- Measurability of the regularised linearised kernel (same proof pattern as
`pr_reg_pulled_measurable`). -/
theorem bp_regLin_measurable {f : ℝ → Phase → ℝ} (h : BaseProfile α T f) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun p : Phase × Phase => regularisedLinearisedKernel α χ R f t p.1 p.2) := by
  have hKm := pr_regKernel_measurable (α := α) hχ hR
  have hp1 : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hp2 : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  have h1 : Measurable (fun p : Phase × Phase => regularisedKernel α χ R (p.1.1 - p.2.1)) :=
    hKm.comp (hp1.sub hp2)
  have h2 : Measurable (fun p : Phase × Phase => regularisedRieszField α χ R f t p.1.1) :=
    (pr_kernel_field_measurable h.toC2 ht hKm).comp hp1
  have hF : Measurable (fun p : Phase × Phase => regularisedForceKernel α χ R f t p.1 p.2) := by
    unfold regularisedForceKernel
    exact h1.sub h2
  unfold regularisedLinearisedKernel
  exact Measurable.inner ((pr_score_continuous h.toC2 ht).measurable.comp measurable_fst) hF

/-- Measurability of the linearised kernel in its first variable, with the second fixed. -/
theorem bp_lin_slice_measurable (h : BaseProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (c : Phase) : Measurable (fun w : Phase => linearisedKernel α f t w c) := by
  have hp : Measurable (fun w : Phase => position w) := measurable_fst
  have hF : Measurable (fun w : Phase => linearisedForceKernel α f t w c) := by
    unfold linearisedForceKernel
    exact ((pr_rieszKernel_measurable α).comp (hp.sub measurable_const)).sub
      ((pr_field_measurable h ht).comp hp)
  unfold linearisedKernel
  exact Measurable.inner (pr_score_continuous h.toC2 ht).measurable hF

/-- Measurability of the regularised linearised kernel in its first variable. -/
theorem bp_regLin_slice_measurable (h : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ profileTimeInterval T) (c : Phase) :
    Measurable (fun w : Phase => regularisedLinearisedKernel α χ R f t w c) := by
  have hKm := pr_regKernel_measurable (α := α) hχ hR
  have hp : Measurable (fun w : Phase => position w) := measurable_fst
  have hF : Measurable (fun w : Phase => regularisedForceKernel α χ R f t w c) := by
    unfold regularisedForceKernel
    exact (hKm.comp (hp.sub measurable_const)).sub
      ((pr_kernel_field_measurable h.toC2 ht hKm).comp hp)
  unfold regularisedLinearisedKernel
  exact Measurable.inner (pr_score_continuous h.toC2 ht).measurable hF

/-- Integrability in one variable of the difference `Q(·, c)` of regularised and unregularised
linearised kernels at time `s`, in the measure `vlasovMeasure f s`. -/
theorem bp_Q_integrable (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (c : Phase) :
    Integrable (fun w : Phase => regularisedLinearisedKernel α χ R f s w c -
      linearisedKernel α f s w c) (vlasovMeasure f s) := by
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    D.base.frame.isProbabilityMeasure_vlasovMeasure hprob0 hs
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  obtain ⟨M, hM0, hM⟩ := pr_field_bounded hbase.toC2
  obtain ⟨CK, hCK, hK⟩ := pr_phase_row_bound hbase.toC2 hα hs
  have hKc : ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (position w - position c)‖
      ∂(vlasovMeasure f s) ≤ CK :=
    le_trans (le_of_eq (lintegral_congr fun w =>
      congrArg ENNReal.ofReal (pr_norm_riesz_sub_comm α (position w) (position c))))
      (hK (position c))
  have hmL : Measurable (fun w : Phase => linearisedKernel α f s w c) :=
    bp_lin_slice_measurable hbase hs c
  have hmR : Measurable (fun w : Phase => regularisedLinearisedKernel α χ R f s w c) :=
    bp_regLin_slice_measurable hbase hχ hR hs c
  refine ⟨(hmR.sub hmL).aestronglyMeasurable, ?_⟩
  show ∫⁻ w, ‖regularisedLinearisedKernel α χ R f s w c - linearisedKernel α f s w c‖ₑ
      ∂(vlasovMeasure f s) < ⊤
  have hpt : ∀ w : Phase, ‖regularisedLinearisedKernel α χ R f s w c -
      linearisedKernel α f s w c‖ₑ ≤
      (ENNReal.ofReal (B * (R ^ (-α) + R ^ (-α))) + ENNReal.ofReal (B * M)) +
        ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α (position w - position c)‖ := by
    intro w
    have h1 : ‖regularisedLinearisedKernel α χ R f s w c‖ₑ ≤
        ENNReal.ofReal (B * (R ^ (-α) + R ^ (-α))) := by
      rw [bp_enorm_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal
        (pr_reg_linearised_bound hbase hα hχ hR hs hB0 (hB s hs) w c)
    have h2 := pr_enorm_linK_le (α := α) (hB s hs) (hM s hs) hB0 w c
    calc ‖regularisedLinearisedKernel α χ R f s w c - linearisedKernel α f s w c‖ₑ
        ≤ ‖regularisedLinearisedKernel α χ R f s w c‖ₑ + ‖linearisedKernel α f s w c‖ₑ :=
          enorm_sub_le
      _ ≤ ENNReal.ofReal (B * (R ^ (-α) + R ^ (-α))) +
            (ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α (position w - position c)‖ +
              ENNReal.ofReal (B * M)) := add_le_add h1 h2
      _ = (ENNReal.ofReal (B * (R ^ (-α) + R ^ (-α))) + ENNReal.ofReal (B * M)) +
          ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α (position w - position c)‖ := by ring
  calc ∫⁻ w, ‖regularisedLinearisedKernel α χ R f s w c - linearisedKernel α f s w c‖ₑ
        ∂(vlasovMeasure f s)
      ≤ ∫⁻ w, ((ENNReal.ofReal (B * (R ^ (-α) + R ^ (-α))) + ENNReal.ofReal (B * M)) +
          ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α (position w - position c)‖)
          ∂(vlasovMeasure f s) := lintegral_mono hpt
    _ = (ENNReal.ofReal (B * (R ^ (-α) + R ^ (-α))) + ENNReal.ofReal (B * M)) +
          ENNReal.ofReal B * ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (position w - position c)‖
            ∂(vlasovMeasure f s) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (ENNReal.ofReal (B * (R ^ (-α) + R ^ (-α))) + ENNReal.ofReal (B * M)) +
          ENNReal.ofReal B * CK := add_le_add le_rfl (mul_le_mul' le_rfl hKc)
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCK⟩

/-- Integrability of the pairing `P · T^R` on the product: bounded times bounded. -/
theorem bp_pairing (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    BackwardPairingIntegrable D s t := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨C, hC0, hC⟩ := D.bounded
  obtain ⟨M, hM0, hM⟩ := rb_regPulled_bound hα hbase hχ hR D.base.Φ
  have hPm : Measurable (fun p : Phase × Phase => D.Pkernel s t p.1 p.2) :=
    (D.phase_contDiff s hs t ht).continuous.measurable
  have hreg : Measurable (fun p : Phase × Phase =>
      regularisedPulledBackKernel α χ R f D.base.Φ s p.1 p.2) :=
    pr_reg_pulled_measurable hbase hχ hR D.base.frame hs
  have hb : ∀ z z' : Phase,
      ‖D.Pkernel s t z z' * regularisedPulledBackKernel α χ R f D.base.Φ s z z'‖ ≤ C * M := by
    intro z z'
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC s hs t ht z z') (hM s hs z z') (abs_nonneg _) hC0
  unfold BackwardPairingIntegrable
  exact bp_prod_integrable (μ := vlasovMeasure f 0)
    (F := fun z z' => D.Pkernel s t z z' * regularisedPulledBackKernel α χ R f D.base.Φ s z z')
    (hPm.mul hreg) ENNReal.ofReal_lt_top (fun z => bp_row_of_bound hb z)

/-- Integrability of the fixed-frame pairing with the true generator: bounded times a kernel
with uniformly bounded rows (Schur). -/
theorem bp_true (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    BackwardTruePairingIntegrable D s t := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨C, hC0, hC⟩ := D.bounded
  obtain ⟨CR, hCR, hrowz, -⟩ := pr_pulled_bounds hbase hα D.base.frame hs
  have hΨ : Measurable (D.base.Φ s 0) := (D.base.frame.pushes_measure s hs).measurable
  have hpulled : Measurable (Function.uncurry (pulledBackKernel α f D.base.Φ s)) :=
    pr_uncurry_comp_measurable (K := linearisedKernel α f s) (pr_linK_measurable hbase hs) hΨ
  have hPm : Measurable (fun p : Phase × Phase => D.Pkernel s t p.1 p.2) :=
    (D.phase_contDiff s hs t ht).continuous.measurable
  have hPe : ∀ z z' : Phase, ‖D.Pkernel s t z z'‖ₑ ≤ ENNReal.ofReal C := fun z z' => by
    rw [bp_enorm_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact hC s hs t ht z z')
  have hrowF : ∀ z : Phase, ∫⁻ z', ‖D.Pkernel s t z z' *
      pulledBackKernel α f D.base.Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal C * CR := by
    intro z
    calc ∫⁻ z', ‖D.Pkernel s t z z' * pulledBackKernel α f D.base.Φ s z z'‖ₑ
          ∂(vlasovMeasure f 0)
        ≤ ∫⁻ z', ENNReal.ofReal C * ‖pulledBackKernel α f D.base.Φ s z z'‖ₑ
          ∂(vlasovMeasure f 0) :=
          lintegral_mono fun z' => by
            rw [enorm_mul]
            exact mul_le_mul' (hPe z z') le_rfl
      _ = ENNReal.ofReal C * ∫⁻ z', ‖pulledBackKernel α f D.base.Φ s z z'‖ₑ
          ∂(vlasovMeasure f 0) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C * CR := mul_le_mul' le_rfl (hrowz z)
  unfold BackwardTruePairingIntegrable
  exact bp_prod_integrable (μ := vlasovMeasure f 0)
    (F := fun z z' => D.Pkernel s t z z' * pulledBackKernel α f D.base.Φ s z z')
    (hPm.mul hpulled) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCR) hrowF

/-- Integrability of both compositions in the physical quadratic kernel. -/
theorem bp_quad (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    BackwardQuadraticIntegrable D s t := by
  obtain ⟨C, hC0, hC⟩ := D.bounded
  have hPm : Measurable (fun p : Phase × Phase => D.Pkernel s t p.1 p.2) :=
    (D.phase_contDiff s hs t ht).continuous.measurable
  have hΦ : Measurable (D.base.Φ 0 s) := (D.base.frame.pushes_measure_backward s hs).measurable
  have hbd : ∀ z w : Phase, ‖backwardPhysicalKernel D s t z w‖ ≤ C := fun z w => by
    rw [Real.norm_eq_abs]
    exact hC s hs t ht _ _
  unfold BackwardQuadraticIntegrable
  refine ⟨fun z z' => ?_, fun z z' => ?_⟩
  · have hf : Measurable (fun w : Phase => D.Pkernel s t (D.base.Φ 0 s z) (D.base.Φ 0 s w)) :=
      hPm.comp (measurable_const.prodMk hΦ)
    exact Integrable.bdd_mul (bp_Q_integrable hα hbase hχ hR D hs z') hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hbd z w)
  · have hf : Measurable (fun w : Phase => D.Pkernel s t (D.base.Φ 0 s w) (D.base.Φ 0 s z')) :=
      hPm.comp (hΦ.prodMk measurable_const)
    have h := Integrable.bdd_mul (bp_Q_integrable hα hbase hχ hR D hs z) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hbd w z')
    exact h.congr (Filter.Eventually.of_forall fun w => by simp only [transposedKernel, backwardPhysicalKernel]; ring)

/-- **Integrated pairing–trace-log identity of `lem:backward`** (proof). -/
theorem lemma_backward_traceLog_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) :
    (∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      BackwardPairingIntegrable D s t ∧ BackwardTruePairingIntegrable D s t ∧
        BackwardQuadraticIntegrable D s t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      IntervalIntegrable (fun s : ℝ => kernelPairing (vlasovMeasure f 0)
        (D.Pkernel s t) (regularisedPulledBackKernel α χ R f D.base.Φ s))
        volume 0 t ∧
      (∫ s in (0 : ℝ)..t, kernelPairing (vlasovMeasure f 0)
        (D.Pkernel s t) (regularisedPulledBackKernel α χ R f D.base.Φ s)) =
        RieszChaos.m (A_t_R D.UR t)) := by
  refine ⟨fun s hs t ht => ⟨bp_pairing hα hbase hχ hR D hs ht, bp_true hα hbase hχ hR D hs ht,
    bp_quad hα hbase hχ hR D hs ht⟩, fun t ht => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨ι, e, hc⟩ := hk_exists_countable_basis (vlasovMeasure f 0)
  haveI : Countable ι := hc
  exact bt_integral hα hbase hχ hR D
    (⟨ht.1, ht.2.trans (by linarith)⟩ : t ∈ profileTimeInterval T) ht.1 e

end RieszChaos.Proofs
