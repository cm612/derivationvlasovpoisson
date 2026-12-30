module

public import RieszChaos.ProofsB.SoftReverse.SdxInc
public import RieszChaos.ProofsB.ECM1WeakChainTime
public import RieszChaos.ProofsB.ECM1WeakChainAdjoint
public import RieszChaos.ProofsB.ECM1WeakChainDiff

/-! # Row and column bounds for the propagator kernel `kpC` (prefix `sdx_`)

Pointwise left Volterra equation `kpC t s z z' = -∫_s^t (Kx r z z' + ∫ Kx r z w * kpC r s w z') dr`, then the
row/column bounds `∫ |kpC t s z z'| ≤ C' exp(2C') |t-s|` by a Picard iteration (no Gronwall sup needed). -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}
variable {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}

/-- `w ↦ Kx r z w` is continuous. -/
lemma sdx_Kz_cont (hK : WKernel μ Kx) (r : ℝ) (z : Phase) :
    Continuous (fun w : Phase => Kx r z w) :=
  hK.cont.comp (f := fun w : Phase => (r, (z, w))) (by fun_prop)

/-- `z' ↦ ∫ Kx r z w * kpC r s w z'` is continuous. -/
lemma sdx_J_cont (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (r s : ℝ) (z : Phase) :
    Continuous (fun z' : Phase => ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ) := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM r s
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hKc : Continuous (fun p : Phase × Phase => kpC hK Tx r s p.1 p.2) :=
    (kpC_continuous hK hTc hM).comp (f := fun p : Phase × Phase => (r, s, p.1, p.2))
      (by fun_prop)
  refine continuous_of_dominated (bound := fun _ => CK * B)
    (fun z' => ((sdx_Kz_cont hK r z).mul
      ((kpC_continuous hK hTc hM).comp (f := fun w : Phase => (r, s, w, z'))
        (by fun_prop))).aestronglyMeasurable)
    (fun z' => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCK r z w) (hB w z') (abs_nonneg _) hCK0)
    (integrable_const _) (ae_of_all _ fun w => ?_)
  exact continuous_const.mul
    ((kpC_continuous hK hTc hM).comp (f := fun z' : Phase => (r, s, w, z'))
      (by fun_prop))

/-- Fubini for the composed kernel `∫ Kx r z w * kpC r s w z'` against `φ`. -/
lemma sdx_swapK (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (r s : ℝ) (z : Phase) (φ : Lp ℝ 2 μ) :
    ∫ w, Kx r z w * ∫ z', kpC hK Tx r s w z' * (φ : Phase → ℝ) z' ∂μ ∂μ
      = ∫ z', (∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ) * (φ : Phase → ℝ) z' ∂μ := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM r s
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hKc : Continuous (fun p : Phase × Phase => kpC hK Tx r s p.1 p.2) :=
    (kpC_continuous hK hTc hM).comp (f := fun p : Phase × Phase => (r, s, p.1, p.2))
      (by fun_prop)
  have hφi : Integrable (φ : Phase → ℝ) μ := (Lp.memLp φ).integrable one_le_two
  have hint : Integrable (fun p : Phase × Phase =>
      Kx r z p.1 * (kpC hK Tx r s p.1 p.2 * (φ : Phase → ℝ) p.2)) (μ.prod μ) := by
    refine Integrable.mono'
      ((((integrable_const (1 : ℝ)).mul_prod hφi.norm).const_mul (CK * B)) : Integrable
        (fun p : Phase × Phase => (CK * B) * (1 * ‖(φ : Phase → ℝ) p.2‖)) (μ.prod μ)) ?_ ?_
    · have hk1 : Continuous (fun p : Phase × Phase => Kx r z p.1) :=
        (sdx_Kz_cont hK r z).comp continuous_fst
      exact hk1.aestronglyMeasurable.mul (hKc.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))))
    · refine ae_of_all _ fun p => ?_
      have h1 := hCK r z p.1
      have h2 := hB p.1 p.2
      simp only [norm_mul, Real.norm_eq_abs, one_mul]
      calc |Kx r z p.1| * (|kpC hK Tx r s p.1 p.2| * |(φ : Phase → ℝ) p.2|)
          ≤ CK * (B * |(φ : Phase → ℝ) p.2|) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (by positivity)
              hCK0
        _ = CK * B * |(φ : Phase → ℝ) p.2| := by ring
  calc ∫ w, Kx r z w * ∫ z', kpC hK Tx r s w z' * (φ : Phase → ℝ) z' ∂μ ∂μ
      = ∫ w, ∫ z', Kx r z w * (kpC hK Tx r s w z' * (φ : Phase → ℝ) z') ∂μ ∂μ := by
        congr 1
        funext w
        rw [integral_const_mul]
    _ = ∫ z', ∫ w, Kx r z w * (kpC hK Tx r s w z' * (φ : Phase → ℝ) z') ∂μ ∂μ :=
        integral_integral_swap hint
    _ = ∫ z', (∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ) * (φ : Phase → ℝ) z' ∂μ := by
        congr 1
        funext z'
        rw [← integral_mul_const]
        congr 1
        funext w
        ring

/-- Continuity of `w ↦ ∫ kpC r s w z' * φ z'` (dominated by `B |φ|`). -/
lemma sdx_I_cont (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (r s : ℝ) (φ : Lp ℝ 2 μ) :
    Continuous (fun w : Phase => ∫ z', kpC hK Tx r s w z' * (φ : Phase → ℝ) z' ∂μ) := by
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM r s
  have hφi : Integrable (fun z' : Phase => ‖(φ : Phase → ℝ) z'‖) μ :=
    (Lp.memLp φ).integrable one_le_two |>.norm
  refine continuous_of_dominated (bound := fun z' => B * ‖(φ : Phase → ℝ) z'‖)
    (fun w => ((kpC_continuous hK hTc hM).comp (f := fun z' : Phase => (r, s, w, z'))
      (by fun_prop)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ))
    (fun w => ae_of_all _ fun z' => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB w z') (norm_nonneg _))
    (hφi.const_mul B) (ae_of_all _ fun z' => ?_)
  exact ((kpC_continuous hK hTc hM).comp (f := fun w : Phase => (r, s, w, z'))
    (by fun_prop)).mul continuous_const

/-- Pointwise bound `‖∫ kpC r s w z' * φ z'‖ ≤ B ∫ |φ|`. -/
lemma sdx_I_bound (hK : WKernel μ Kx) {B : ℝ} (r s : ℝ) (φ : Lp ℝ 2 μ) (w : Phase)
    (hB : ∀ z z' : Phase, |kpC hK Tx r s z z'| ≤ B) :
    ‖∫ z', kpC hK Tx r s w z' * (φ : Phase → ℝ) z' ∂μ‖
      ≤ B * ∫ z', ‖(φ : Phase → ℝ) z'‖ ∂μ := by
  have hφi : Integrable (fun z' : Phase => ‖(φ : Phase → ℝ) z'‖) μ :=
    (Lp.memLp φ).integrable one_le_two |>.norm
  have h := norm_integral_le_of_norm_le (μ := μ)
    (f := fun z' => kpC hK Tx r s w z' * (φ : Phase → ℝ) z')
    (g := fun z' => B * ‖(φ : Phase → ℝ) z'‖) (hφi.const_mul B)
    (ae_of_all _ fun z' => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB w z') (norm_nonneg _))
  rw [integral_const_mul] at h
  exact h

/-- Bound `|∫ Kx r z w * kpC r s w z'| ≤ CK B` from pointwise bounds. -/
lemma sdx_J_bound {CK B : ℝ} (hK : WKernel μ Kx) (r s : ℝ) (z z' : Phase)
    (hCK : ∀ w, |Kx r z w| ≤ CK) (hB : ∀ w, |kpC hK Tx r s w z'| ≤ B) :
    |∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ≤ CK * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z)
  have hCK0 : 0 ≤ CK := (abs_nonneg _).trans (hCK z)
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun w => Kx r z w * kpC hK Tx r s w z') (C := CK * B)
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCK w) (hB w) (abs_nonneg _) hCK0)
  simpa [measure_univ] using h

/-- **Inner step.** `⟪kpSec r z, U(r,s) φ⟫ = ∫ z' (Kx r z z' + ∫ Kx r z w kpC r s w z') φ z'`. -/
lemma sdx_inner_step (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r)) (r s : ℝ) (z : Phase)
    (φ : Lp ℝ 2 μ) :
    inner ℝ (kpSec hK r z) (pr_U Tx r s φ)
      = ∫ z', (Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ) * (φ : Phase → ℝ) z' ∂μ := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM r s
  rw [RieszChaos.ProofsB.M6.kp_inner_sec]
  have hrepC := kpC_represents hK hTc hM hR r s
  have hU : pr_U Tx r s φ = φ + (pr_U Tx r s - 1) φ := by
    show _ = φ + (pr_U Tx r s φ - φ); abel
  have hsum : (pr_U Tx r s φ : Phase → ℝ) =ᵐ[μ]
      (φ : Phase → ℝ) + ((pr_U Tx r s - 1) φ : Phase → ℝ) := by
    rw [hU]; exact Lp.coeFn_add _ _
  have e1 : ∫ w, Kx r z w * (pr_U Tx r s φ : Phase → ℝ) w ∂μ
      = ∫ w, Kx r z w * ((φ : Phase → ℝ) w + ∫ z', kpC hK Tx r s w z' * (φ : Phase → ℝ) z' ∂μ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hsum, hrepC φ] with w h1 h2
    rw [h1, Pi.add_apply, h2]
  rw [e1]
  simp_rw [mul_add]
  have hφi : Integrable (fun z' : Phase => ‖(φ : Phase → ℝ) z'‖) μ :=
    (Lp.memLp φ).integrable one_le_two |>.norm
  have hI1 : Integrable (fun w => Kx r z w * (φ : Phase → ℝ) w) μ :=
    RieszChaos.ProofsB.M6.kp10_int_right (μ := μ) (sdx_Kz_cont hK r z) (fun w => hCK r z w) φ
  have hI2 : Integrable (fun w => Kx r z w * ∫ z', kpC hK Tx r s w z' * (φ : Phase → ℝ) z' ∂μ) μ := by
    refine Integrable.mono' (integrable_const (CK * (B * ∫ z', ‖(φ : Phase → ℝ) z'‖ ∂μ))) ?_ ?_
    · exact (sdx_Kz_cont hK r z).aestronglyMeasurable.mul
        (sdx_I_cont hK hTc hM r s φ).aestronglyMeasurable
    · refine ae_of_all _ fun w => ?_
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hCK r z w) (sdx_I_bound hK r s φ w hB) (norm_nonneg _) hCK0
  rw [integral_add hI1 hI2, sdx_swapK hK hTc hM r s z φ]
  have hJc := sdx_J_cont hK hTc hM r s z
  have hJb : ∀ z', |∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ≤ CK * B := fun z' =>
    sdx_J_bound hK r s z z' (fun w => hCK r z w) (fun w => hB w z')
  simp_rw [add_mul]
  have hKz : Continuous (fun z' : Phase => Kx r z z') :=
    hK.cont.comp (f := fun z' : Phase => (r, (z, z'))) (by fun_prop)
  have hA : Integrable (fun z' : Phase => Kx r z z' * (φ : Phase → ℝ) z') μ :=
    RieszChaos.ProofsB.M6.kp10_int_right (μ := μ) hKz (fun z' => hCK r z z') φ
  have hBint : Integrable (fun z' : Phase => (∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ)
      * (φ : Phase → ℝ) z') μ :=
    RieszChaos.ProofsB.M6.kp10_int_right (μ := μ) hJc hJb φ
  rw [integral_add hA hBint]

/-- Joint continuity of `(r,z') ↦ ∫ Kx r z w * kpC r s w z'`. -/
lemma sdx_H_cont (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (z : Phase) (s : ℝ) :
    Continuous (fun q : ℝ × Phase => ∫ w, Kx q.1 z w * kpC hK Tx q.1 s w q.2 ∂μ) := by
  refine continuous_iff_continuousAt.2 fun q0 => ?_
  set R : ℝ := |q0.1| + |s| + 1 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR0
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hl : -R < q0.1 := by linarith [neg_abs_le q0.1, abs_nonneg s, hRdef]
  have hu : q0.1 < R := by linarith [le_abs_self q0.1, abs_nonneg s, hRdef]
  have hsR : s ∈ Icc (-R) R := ⟨by linarith [neg_abs_le s, abs_nonneg q0.1, hRdef],
    by linarith [le_abs_self s, abs_nonneg q0.1, hRdef]⟩
  have hr : ∀ᶠ q : ℝ × Phase in 𝓝 q0, q.1 ∈ Icc (-R) R :=
    (continuous_fst.continuousAt).eventually_mem (Icc_mem_nhds hl hu)
  refine continuousAt_of_dominated (bound := fun _ => CK * B) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hr] with q hq
    refine (((hK.cont.comp (f := fun w : Phase => (q.1, (z, w))) (by fun_prop)).mul
      ((kpC_continuous hK hTc hM).comp (f := fun w : Phase => (q.1, s, w, q.2))
        (by fun_prop)))).aestronglyMeasurable
  · filter_upwards [hr] with q hq
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCK q.1 z w) (hB q.1 hq s hsR w q.2) (abs_nonneg _) hCK0
  · refine ae_of_all _ fun w => ?_
    exact (((hK.cont.comp (f := fun q : ℝ × Phase => (q.1, (z, w))) (by fun_prop)).mul
      ((kpC_continuous hK hTc hM).comp (f := fun q : ℝ × Phase => (q.1, s, w, q.2))
        (by fun_prop)))).continuousAt

/-- Joint continuity of the kernel `G r z z' = Kx r z z' + ∫ Kx r z w kpC r s w z'` in `(r,z')`. -/
lemma sdx_G_cont (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (z : Phase) (s : ℝ) :
    Continuous (fun q : ℝ × Phase => Kx q.1 z q.2 + ∫ w, Kx q.1 z w * kpC hK Tx q.1 s w q.2 ∂μ) :=
  (hK.cont.comp (f := fun q : ℝ × Phase => (q.1, (z, q.2))) (by fun_prop)).add
    (sdx_H_cont hK hTc hM z s)

/-- Joint continuity of `(r,z,z') ↦ ∫ Kx r z w * kpC r s w z'` (all variables). -/
lemma sdx_H2_cont (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (s : ℝ) :
    Continuous (fun q : ℝ × (Phase × Phase) => ∫ w, Kx q.1 q.2.1 w * kpC hK Tx q.1 s w q.2.2 ∂μ) := by
  refine continuous_iff_continuousAt.2 fun q0 => ?_
  set R : ℝ := |q0.1| + |s| + 1 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR0
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hl : -R < q0.1 := by linarith [neg_abs_le q0.1, abs_nonneg s, hRdef]
  have hu : q0.1 < R := by linarith [le_abs_self q0.1, abs_nonneg s, hRdef]
  have hsR : s ∈ Icc (-R) R := ⟨by linarith [neg_abs_le s, abs_nonneg q0.1, hRdef],
    by linarith [le_abs_self s, abs_nonneg q0.1, hRdef]⟩
  have hr : ∀ᶠ q : ℝ × (Phase × Phase) in 𝓝 q0, q.1 ∈ Icc (-R) R :=
    (continuous_fst.continuousAt).eventually_mem (Icc_mem_nhds hl hu)
  refine continuousAt_of_dominated (bound := fun _ => CK * B) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hr] with q hq
    exact (((hK.cont.comp (f := fun w : Phase => (q.1, (q.2.1, w))) (by fun_prop)).mul
      ((kpC_continuous hK hTc hM).comp (f := fun w : Phase => (q.1, s, w, q.2.2))
        (by fun_prop)))).aestronglyMeasurable
  · filter_upwards [hr] with q hq
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCK q.1 q.2.1 w) (hB q.1 hq s hsR w q.2.2) (abs_nonneg _) hCK0
  · refine ae_of_all _ fun w => ?_
    exact (((hK.cont.comp (f := fun q : ℝ × (Phase × Phase) => (q.1, (q.2.1, w)))
      (by fun_prop)).mul
      ((kpC_continuous hK hTc hM).comp (f := fun q : ℝ × (Phase × Phase) => (q.1, s, w, q.2.2))
        (by fun_prop)))).continuousAt

/-- Fubini on `uIoc a b`: swap the interval integral with the `μ`-integral against `φ`. -/
lemma sdx_fub {g : ℝ → Phase → ℝ} (hg : Continuous (fun q : ℝ × Phase => g q.1 q.2))
    {a b MG : ℝ} (hMG : 0 ≤ MG) (hbd : ∀ r ∈ uIcc a b, ∀ z', |g r z'| ≤ MG)
    (φ : Lp ℝ 2 μ) :
    ∫ r in a..b, ∫ z', g r z' * (φ : Phase → ℝ) z' ∂μ
      = ∫ z', (∫ r in a..b, g r z') * (φ : Phase → ℝ) z' ∂μ := by
  have hφi : Integrable (φ : Phase → ℝ) μ := (Lp.memLp φ).integrable one_le_two
  have hφn : Integrable (fun z' : Phase => ‖(φ : Phase → ℝ) z'‖) μ := hφi.norm
  have hfin : IsFiniteMeasure (volume.restrict (uIoc a b)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    unfold uIoc
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have := hfin
  have hS : (volume.restrict (uIoc a b)).prod μ
      = (volume.prod μ).restrict (uIoc a b ×ˢ (univ : Set Phase)) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := μ)]
    rw [Measure.prod_restrict]
  have hbound_int : Integrable (fun p : ℝ × Phase => MG * (1 * ‖(φ : Phase → ℝ) p.2‖))
      ((volume.restrict (uIoc a b)).prod μ) :=
    (((integrable_const (1 : ℝ)).mul_prod hφn).const_mul MG)
  have hint : Integrable (fun p : ℝ × Phase => g p.1 p.2 * (φ : Phase → ℝ) p.2)
      ((volume.restrict (uIoc a b)).prod μ) := by
    refine Integrable.mono' hbound_int ?_ ?_
    · exact (hg.aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (uIoc a b)) (ν := μ)))
    · rw [hS]
      refine (ae_restrict_mem (measurableSet_uIoc.prod MeasurableSet.univ)).mono ?_
      rintro p hp
      have hb := hbd p.1 (uIoc_subset_uIcc hp.1) p.2
      simp only [norm_mul, Real.norm_eq_abs, one_mul]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have := intervalIntegral_integral_swap (μ := μ) (f := fun r z' => g r z' * (φ : Phase → ℝ) z')
    hint
  rw [this]
  congr 1
  funext z'
  rw [intervalIntegral.integral_mul_const]

/-- Uniform bound of the left-Volterra integrand on `uIcc s t`. -/
lemma sdx_G_bound (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    {s t : ℝ} {R : ℝ} (hR0 : 0 ≤ R) (hsR : s ∈ Icc (-R) R) (htR : t ∈ Icc (-R) R) :
    ∃ MG : ℝ, 0 ≤ MG ∧ ∀ r ∈ uIcc s t, ∀ z z' : Phase,
      |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ≤ MG := by
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR0
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  refine ⟨CK + CK * B, by positivity, fun r hr z z' => ?_⟩
  have hrR : r ∈ Icc (-R) R := by
    rcases Set.mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [hsR.1, htR.1], by linarith [hsR.2, htR.2]⟩
    · exact ⟨by linarith [hsR.1, htR.1], by linarith [hsR.2, htR.2]⟩
  refine (abs_add_le _ _).trans (add_le_add (hCK r z z') ?_)
  exact sdx_J_bound hK r s z z' (fun w => hCK r z w)
    (fun w => hB r hrR s hsR w z')

/-- The kernel of `pr_U t s - 1` is the explicit Volterra kernel, a.e. in `z`, for every `φ`. -/
lemma sdx_volterra_ae (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r)) (t s : ℝ) (φ : Lp ℝ 2 μ) :
    ∀ᵐ z ∂μ, ((pr_U Tx t s - 1) φ : Phase → ℝ) z
      = ∫ z', (-∫ r in s..t, (Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ))
          * (φ : Phase → ℝ) z' ∂μ := by
  have hgc : Continuous (fun r => pr_U Tx r s φ) :=
    ((kp_pr_U_cont hTc hM).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const
  have hA := RieszChaos.ProofsB.M6.kp9_pointwise_interval hK hTc hR hgc s t
  have hB : (pr_U Tx t s - 1) φ = -(∫ r in s..t, Tx r (pr_U Tx r s φ)) := by
    have h := RieszChaos.ProofsB.M6.kp9_integral_eq hTc hM t s φ
    show pr_U Tx t s φ - φ = _
    rw [h]; abel
  have hneg := Lp.coeFn_neg (∫ r in s..t, Tx r (pr_U Tx r s φ))
  filter_upwards [hA, hneg] with z hz hnz
  rw [hB, hnz, Pi.neg_apply, hz]
  have e1 : ∫ r in s..t, inner ℝ (kpSec hK r z) (pr_U Tx r s φ)
      = ∫ r in s..t, ∫ z', (Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ)
          * (φ : Phase → ℝ) z' ∂μ :=
    intervalIntegral.integral_congr (fun r _ => sdx_inner_step hK hTc hM hR r s z φ)
  simp_rw [neg_mul]
  rw [integral_neg, e1]
  congr 1
  obtain ⟨R, hR0, hRb⟩ : ∃ R : ℝ, 0 ≤ R ∧ s ∈ Icc (-R) R ∧ t ∈ Icc (-R) R :=
    ⟨|s| + |t|, by positivity, ⟨by linarith [neg_abs_le s, abs_nonneg t],
      by linarith [le_abs_self s, abs_nonneg t]⟩,
      ⟨by linarith [neg_abs_le t, abs_nonneg s], by linarith [le_abs_self t, abs_nonneg s]⟩⟩
  obtain ⟨MG, hMG0, hMG⟩ := sdx_G_bound hK hTc hM hR0 hRb.1 hRb.2
  exact sdx_fub (g := fun r z' => Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ)
    (sdx_G_cont hK hTc hM z s) hMG0 (fun r hr z' => hMG r hr z z') φ

/-- **Left Volterra equation (pointwise).** `kpC t s z z' = -∫_s^t (Kx r z z' + ∫ Kx r z w kpC r s w z') dr`. -/
theorem sdx_volterra_left [μ.IsOpenPosMeasure] (hK : WKernel μ Kx) {M : ℝ}
    (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r)) (t s : ℝ) (z z' : Phase) :
    kpC hK Tx t s z z' = -∫ r in s..t, (Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ) := by
  have hK1c : Continuous (fun p : Phase × Phase => kpC hK Tx t s p.1 p.2) :=
    (kpC_continuous hK hTc hM).comp (f := fun p : Phase × Phase => (t, s, p.1, p.2))
      (by fun_prop)
  obtain ⟨R, hR0, hRb⟩ : ∃ R : ℝ, 0 ≤ R ∧ s ∈ Icc (-R) R ∧ t ∈ Icc (-R) R :=
    ⟨|s| + |t|, by positivity, ⟨by linarith [neg_abs_le s, abs_nonneg t],
      by linarith [le_abs_self s, abs_nonneg t]⟩,
      ⟨by linarith [neg_abs_le t, abs_nonneg s], by linarith [le_abs_self t, abs_nonneg s]⟩⟩
  obtain ⟨MG, hMG0, hMG⟩ := sdx_G_bound hK hTc hM hR0 hRb.1 hRb.2
  have hK2c : Continuous (fun p : Phase × Phase =>
      -∫ r in s..t, (Kx r p.1 p.2 + ∫ w, Kx r p.1 w * kpC hK Tx r s w p.2 ∂μ)) := by
    have hF : Continuous (fun q : (Phase × Phase) × ℝ =>
        Kx q.2 q.1.1 q.1.2 + ∫ w, Kx q.2 q.1.1 w * kpC hK Tx q.2 s w q.1.2 ∂μ) :=
      (hK.cont.comp (f := fun q : (Phase × Phase) × ℝ => (q.2, (q.1.1, q.1.2))) (by fun_prop)).add
        ((sdx_H2_cont hK hTc hM s).comp (f := fun q : (Phase × Phase) × ℝ =>
          (q.2, (q.1.1, q.1.2))) (by fun_prop))
    exact (RieszChaos.ProofsB.M6.kp7_cont_var (F := fun (y : Phase × Phase) (r : ℝ) =>
      Kx r y.1 y.2 + ∫ w, Kx r y.1 w * kpC hK Tx r s w y.2 ∂μ) hF
      (a := fun _ => s) (b := fun _ => t) continuous_const continuous_const).neg
  have hK2b : ∃ C : ℝ, ∀ z z' : Phase,
      |-∫ r in s..t, (Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ)| ≤ C := by
    refine ⟨MG * |t - s|, fun z z' => ?_⟩
    rw [abs_neg]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := MG)
      (f := fun r => Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ)
      (fun r hr => by rw [Real.norm_eq_abs]; exact hMG r (uIoc_subset_uIcc hr) z z')
    simpa [Real.norm_eq_abs] using h
  have hrep2 : RepresentsIntegralOperator
      (fun z z' => -∫ r in s..t, (Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ))
      (pr_U Tx t s - 1) :=
    fun φ => sdx_volterra_ae hK hTc hM hR t s φ
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM t s
  have hfin := bq_unique (μ := μ) hK1c hK2c ⟨B, hB⟩ hK2b
    (kpC_represents hK hTc hM hR t s) hrep2
  exact hfin z z'

end RieszChaos.ProofsB
