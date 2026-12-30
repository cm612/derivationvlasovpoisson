module

public import RieszChaos.ProofsB.SoftReverse.SdxRow

/-! # Right Volterra equation for the propagator kernel `kpC` (prefix `sdx_`)

`kpC t s z z' = -∫_s^t (Kx r z z' + ∫ kpC t r z w * Kx r w z' dw) dr`: the second mark is put on the right.
Proof: backward equation `pr_U t s φ = φ - ∫_s^t pr_U t r (Tx r φ) dr`, pointwise kernel of the integrand,
interval Fubini, then uniqueness of kernels (`bq_unique`). -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}
variable {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}

/-- `z' ↦ ∫ kpC t r z w * Kx r w z' dw` is continuous. -/
lemma sdx_Jc (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (t r : ℝ) (z : Phase) :
    Continuous (fun z' : Phase => ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ) := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM t r
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z z)
  refine continuous_of_dominated (bound := fun _ => B * CK) (fun z' => ?_)
    (fun z' => ae_of_all _ fun w => ?_) (integrable_const _) (ae_of_all _ fun w => ?_)
  · exact (((kpC_continuous hK hTc hM).comp (f := fun w : Phase => (t, r, z, w))
      (by fun_prop)).mul ((hK.cont.comp (f := fun w : Phase => (r, (w, z')))
      (by fun_prop)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB z w) (hCK r w z') (abs_nonneg _) hB0
  · exact continuous_const.mul
      (hK.cont.comp (f := fun z' : Phase => (r, (w, z'))) (by fun_prop))

/-- Bound `|∫ kpC t r z w * Kx r w z' dw| ≤ B CK` from pointwise bounds. -/
lemma sdx_Jb (hK : WKernel μ Kx) {B CK : ℝ} (t r : ℝ) (z z' : Phase) (hB0 : 0 ≤ B) (hCK0 : 0 ≤ CK)
    (hB : ∀ w, |kpC hK Tx t r z w| ≤ B) (hCK : ∀ w, |Kx r w z'| ≤ CK) :
    |∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ| ≤ B * CK := by
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun w => kpC hK Tx t r z w * Kx r w z') (C := B * CK)
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB w) (hCK w) (abs_nonneg _) hB0)
  simpa [measure_univ] using h

/-- Joint continuity of `(r,z,z') ↦ Kx r z z' + ∫ kpC t r z w * Kx r w z' dw`. -/
lemma sdx_Rcont (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M) (t : ℝ) :
    Continuous (fun q : ℝ × (Phase × Phase) =>
      Kx q.1 q.2.1 q.2.2 + ∫ w, kpC hK Tx t q.1 q.2.1 w * Kx q.1 w q.2.2 ∂μ) := by
  refine continuous_iff_continuousAt.2 fun q0 => ?_
  set R : ℝ := |q0.1| + |t| + 1 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR0
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hl : -R < q0.1 := by linarith [neg_abs_le q0.1, abs_nonneg t, hRdef]
  have hu : q0.1 < R := by linarith [le_abs_self q0.1, abs_nonneg t, hRdef]
  have htR : t ∈ Icc (-R) R := ⟨by linarith [neg_abs_le t, abs_nonneg q0.1, hRdef],
    by linarith [le_abs_self t, abs_nonneg q0.1, hRdef]⟩
  have hr : ∀ᶠ q : ℝ × (Phase × Phase) in 𝓝 q0, q.1 ∈ Icc (-R) R :=
    (continuous_fst.continuousAt).eventually_mem (Icc_mem_nhds hl hu)
  have hJ : ContinuousAt (fun q : ℝ × (Phase × Phase) =>
      ∫ w, kpC hK Tx t q.1 q.2.1 w * Kx q.1 w q.2.2 ∂μ) q0 := by
    refine continuousAt_of_dominated (bound := fun _ => B * CK) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hr] with q hq
      exact ((kpC_continuous hK hTc hM).comp (f := fun w : Phase => (t, q.1, q.2.1, w))
        (by fun_prop)).aestronglyMeasurable.mul
        ((hK.cont.comp (f := fun w : Phase => (q.1, (w, q.2.2))) (by fun_prop)).aestronglyMeasurable)
    · filter_upwards [hr] with q hq
      refine ae_of_all _ fun w => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB t htR q.1 hq q.2.1 w) (hCK q.1 w q.2.2) (abs_nonneg _) hB0
    · refine ae_of_all _ fun w => ?_
      exact (((kpC_continuous hK hTc hM).comp (f := fun q : ℝ × (Phase × Phase) => (t, q.1, q.2.1, w))
        (by fun_prop)).mul
        (hK.cont.comp (f := fun q : ℝ × (Phase × Phase) => (q.1, (w, q.2.2))) (by fun_prop))).continuousAt
  exact hK.cont.continuousAt.add hJ

/-- Uniform bound of `Kx r z z' + ∫ kpC t r z w * Kx r w z' dw` for `r ∈ [-R,R]`. -/
lemma sdx_R_bound (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    {R : ℝ} (hR0 : 0 ≤ R) {t : ℝ} (ht : t ∈ Icc (-R) R) :
    ∃ MG : ℝ, 0 ≤ MG ∧ ∀ r ∈ Icc (-R) R, ∀ z z' : Phase,
      |Kx r z z' + ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ| ≤ MG := by
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR0
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  refine ⟨CK + B * CK, add_nonneg hCK0 (mul_nonneg hB0 hCK0), fun r hr z z' => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add (hCK r z z') ?_)
  exact sdx_Jb hK t r z z' hB0 hCK0 (fun w => hB t ht r hr z w) (fun w => hCK r w z')

/-- Swap of the two `μ`-integrals in `∫ kpC t r z w * ∫ Kx r w z' φ z' dz' dw`. -/
lemma sdx_swapR (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (t r : ℝ) (z : Phase) (φ : Lp ℝ 2 μ) :
    ∫ w, kpC hK Tx t r z w * ∫ z', Kx r w z' * (φ : Phase → ℝ) z' ∂μ ∂μ
      = ∫ z', (∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ) * (φ : Phase → ℝ) z' ∂μ := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM t r
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z z)
  have hφi : Integrable (φ : Phase → ℝ) μ := (Lp.memLp φ).integrable one_le_two
  have hint : Integrable (fun p : Phase × Phase =>
      kpC hK Tx t r z p.1 * (Kx r p.1 p.2 * (φ : Phase → ℝ) p.2)) (μ.prod μ) := by
    refine Integrable.mono'
      ((((integrable_const (1 : ℝ)).mul_prod hφi.norm).const_mul (B * CK)) : Integrable
        (fun p : Phase × Phase => (B * CK) * (1 * ‖(φ : Phase → ℝ) p.2‖)) (μ.prod μ)) ?_ ?_
    · have h1 : Continuous (fun p : Phase × Phase => kpC hK Tx t r z p.1) :=
        (kpC_continuous hK hTc hM).comp (f := fun p : Phase × Phase => (t, r, z, p.1)) (by fun_prop)
      have h2 : Continuous (fun p : Phase × Phase => Kx r p.1 p.2) :=
        hK.cont.comp (f := fun p : Phase × Phase => (r, (p.1, p.2))) (by fun_prop)
      exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))))
    · refine ae_of_all _ fun p => ?_
      simp only [norm_mul, Real.norm_eq_abs, one_mul]
      exact (mul_le_mul (hB z p.1) (mul_le_mul_of_nonneg_right (hCK r p.1 p.2) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB0).trans_eq (by ring)
  calc ∫ w, kpC hK Tx t r z w * ∫ z', Kx r w z' * (φ : Phase → ℝ) z' ∂μ ∂μ
      = ∫ w, ∫ z', kpC hK Tx t r z w * (Kx r w z' * (φ : Phase → ℝ) z') ∂μ ∂μ := by
        congr 1
        funext w
        rw [integral_const_mul]
    _ = ∫ z', ∫ w, kpC hK Tx t r z w * (Kx r w z' * (φ : Phase → ℝ) z') ∂μ ∂μ :=
        integral_integral_swap hint
    _ = ∫ z', (∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ) * (φ : Phase → ℝ) z' ∂μ := by
        congr 1
        funext z'
        rw [← integral_mul_const]
        congr 1
        funext w
        ring

/-- Pointwise (in `z`) kernel of `pr_U t r (Tx r φ)`. -/
lemma sdx_R_step (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r)) (t r : ℝ) (φ : Lp ℝ 2 μ) :
    ∀ᵐ z ∂μ, ((pr_U Tx t r (Tx r φ) : Lp ℝ 2 μ) : Phase → ℝ) z
      = ∫ z', (Kx r z z' + ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ) * (φ : Phase → ℝ) z' ∂μ := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM t r
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  set ψ : Lp ℝ 2 μ := Tx r φ with hψdef
  have hU : pr_U Tx t r ψ = ψ + (pr_U Tx t r - 1) ψ := by
    show _ = ψ + (pr_U Tx t r ψ - ψ); abel
  have hsum : (pr_U Tx t r ψ : Phase → ℝ) =ᵐ[μ]
      (ψ : Phase → ℝ) + ((pr_U Tx t r - 1) ψ : Phase → ℝ) := by
    rw [hU]; exact Lp.coeFn_add _ _
  have hψ1 : ∀ᵐ z ∂μ, (ψ : Phase → ℝ) z = ∫ z', Kx r z z' * (φ : Phase → ℝ) z' ∂μ := hR r φ
  have hψ2 : ∀ᵐ w ∂μ, (ψ : Phase → ℝ) w = ∫ z', Kx r w z' * (φ : Phase → ℝ) z' ∂μ := hR r φ
  have hC : ∀ᵐ z ∂μ, ((pr_U Tx t r - 1) ψ : Phase → ℝ) z
      = ∫ w, kpC hK Tx t r z w * (ψ : Phase → ℝ) w ∂μ := kpC_represents hK hTc hM hR t r ψ
  have hKz : ∀ z : Phase, Continuous (fun z' : Phase => Kx r z z') := fun z =>
    hK.cont.comp (f := fun z' : Phase => (r, (z, z'))) (by fun_prop)
  filter_upwards [hsum, hψ1, hC] with z hz1 hz2 hz3
  rw [Pi.add_apply] at hz1
  have e1 : ∫ w, kpC hK Tx t r z w * (ψ : Phase → ℝ) w ∂μ
      = ∫ w, kpC hK Tx t r z w * ∫ z', Kx r w z' * (φ : Phase → ℝ) z' ∂μ ∂μ :=
    integral_congr_ae (hψ2.mono fun w hw => by simp only [hw])
  have hI1 : Integrable (fun z' : Phase => Kx r z z' * (φ : Phase → ℝ) z') μ :=
    RieszChaos.ProofsB.M6.kp10_int_right (μ := μ) (X := fun z' => Kx r z z') (hKz z) (fun z' => hCK r z z') φ
  have hI2 : Integrable (fun z' : Phase =>
      (∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ) * (φ : Phase → ℝ) z') μ :=
    RieszChaos.ProofsB.M6.kp10_int_right (μ := μ) (X := fun z' => ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ)
      (sdx_Jc hK hTc hM t r z) (fun z' => sdx_Jb hK t r z z' hB0 hCK0 (fun w => hB z w)
        (fun w => hCK r w z')) φ
  rw [hz1, hz2, hz3, e1, sdx_swapR hK hTc hM t r z φ]
  simp only [add_mul]
  rw [integral_add hI1 hI2]

/-- Phase continuity of the first-order kernel integral `(r,z) ↦ ∫ (Kx r z z' + …) φ z' dz'`. -/
lemma sdx_Phi_cont (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (t : ℝ) (φ : Lp ℝ 2 μ) :
    Continuous (fun p : ℝ × Phase => ∫ z', (Kx p.1 p.2 z'
      + ∫ w, kpC hK Tx t p.1 p.2 w * Kx p.1 w z' ∂μ) * (φ : Phase → ℝ) z' ∂μ) := by
  refine continuous_iff_continuousAt.2 fun p0 => ?_
  set R : ℝ := |p0.1| + |t| + 1 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  have hl : -R < p0.1 := by linarith [neg_abs_le p0.1, abs_nonneg t, hRdef]
  have hu : p0.1 < R := by linarith [le_abs_self p0.1, abs_nonneg t, hRdef]
  have htR : t ∈ Icc (-R) R := ⟨by linarith [neg_abs_le t, abs_nonneg p0.1, hRdef],
    by linarith [le_abs_self t, abs_nonneg p0.1, hRdef]⟩
  have hr : ∀ᶠ p : ℝ × Phase in 𝓝 p0, p.1 ∈ Icc (-R) R :=
    (continuous_fst.continuousAt).eventually_mem (Icc_mem_nhds hl hu)
  obtain ⟨MG, hMG0, hMG⟩ := sdx_R_bound hK hTc hM hR0 htR
  have hG := sdx_Rcont hK hTc hM t
  have hφi : Integrable (fun z' : Phase => ‖(φ : Phase → ℝ) z'‖) μ :=
    ((Lp.memLp φ).integrable one_le_two).norm
  refine continuousAt_of_dominated (bound := fun z' => MG * ‖(φ : Phase → ℝ) z'‖) ?_ ?_
    (hφi.const_mul MG) ?_
  · filter_upwards [hr] with p hp
    exact ((hG.comp (f := fun z' : Phase => (p.1, (p.2, z'))) (by fun_prop)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable φ))
  · filter_upwards [hr] with p hp
    refine ae_of_all _ fun z' => ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact hMG p.1 hp p.2 z'
  · refine ae_of_all _ fun z' => ?_
    exact ((hG.comp (f := fun q : ℝ × Phase => (q.1, (q.2, z'))) (by fun_prop)).mul
      continuous_const).continuousAt

/-- `|∫ g z' φ z' dz'| ≤ M ∫ |φ|` if `|g| ≤ M`. -/
lemma sdx_phi_bound {g : Phase → ℝ} {M : ℝ} (hg : ∀ z', |g z'| ≤ M) (φ : Lp ℝ 2 μ) :
    |∫ z', g z' * (φ : Phase → ℝ) z' ∂μ| ≤ M * ∫ z', ‖(φ : Phase → ℝ) z'‖ ∂μ := by
  rw [← Real.norm_eq_abs]
  have hφi : Integrable (fun z' : Phase => ‖(φ : Phase → ℝ) z'‖) μ :=
    ((Lp.memLp φ).integrable one_le_two).norm
  have h := norm_integral_le_of_norm_le (μ := μ)
    (f := fun z' => g z' * (φ : Phase → ℝ) z') (g := fun z' => M * ‖(φ : Phase → ℝ) z'‖)
    (hφi.const_mul M) (ae_of_all _ fun z' => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hg z') (norm_nonneg _))
  rw [integral_const_mul] at h
  exact h

/-- Coefficients of an interval integral of a continuous `Lp`-valued family, given the pointwise
(in `r`) kernel `Φ r z`, which is jointly continuous and bounded on `uIcc a b`. -/
lemma sdx_coeff {F : ℝ → Lp ℝ 2 μ} (hFc : Continuous F) (Φ : ℝ → Phase → ℝ)
    (hΦc : Continuous (fun p : ℝ × Phase => Φ p.1 p.2)) {a b MΦ : ℝ}
    (hΦb : ∀ r ∈ uIcc a b, ∀ z, |Φ r z| ≤ MΦ)
    (hFΦ : ∀ r ∈ uIcc a b, ∀ᵐ z ∂μ, (F r : Phase → ℝ) z = Φ r z) :
    ∀ᵐ z ∂μ, ((∫ r in a..b, F r : Lp ℝ 2 μ) : Phase → ℝ) z = ∫ r in a..b, Φ r z := by
  set Ψ : Phase → ℝ := fun z => ∫ r in a..b, Φ r z with hΨ
  have hΨc : Continuous Ψ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun z r => Φ r z)
      (hΦc.comp (continuous_snd.prodMk continuous_fst)) a b
  have hΨb : ∀ z, ‖Ψ z‖ ≤ MΦ * |b - a| := fun z =>
    intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => by
      rw [Real.norm_eq_abs]; exact hΦb r (uIoc_subset_uIcc hr) z)
  have hΨL : MemLp Ψ 2 μ := MemLp.of_bound hΨc.aestronglyMeasurable _ (ae_of_all _ fun z => hΨb z)
  have hF_int : IntervalIntegrable F volume a b := hFc.intervalIntegrable a b
  have hYeq : (∫ r in a..b, F r) = hΨL.toLp Ψ := by
    apply ext_inner_left ℝ
    intro h
    have e1 : inner ℝ h (∫ r in a..b, F r) = ∫ r in a..b, inner ℝ h (F r) := by
      have := (innerSL ℝ h).intervalIntegral_comp_comm hF_int
      simpa using this.symm
    have e2 : ∀ r ∈ uIcc a b, inner ℝ h (F r) = ∫ z, (h : Phase → ℝ) z * Φ r z ∂μ := by
      intro r hr
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hFΦ r hr] with z hz
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hz, mul_comm]
    have hm : AEStronglyMeasurable (fun p : ℝ × Phase => (h : Phase → ℝ) p.2 * Φ p.1 p.2)
        ((volume.restrict (uIoc a b)).prod μ) :=
      ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (uIoc a b)) (ν := μ))).mul
        hΦc.aestronglyMeasurable
    have hg0 : Integrable (fun z => MΦ * |(h : Phase → ℝ) z|) μ :=
      ((Lp.memLp h).integrable one_le_two).abs.const_mul MΦ
    have hb : ∀ x ∈ uIoc a b, ∀ z, |(h : Phase → ℝ) z * Φ x z| ≤ MΦ * |(h : Phase → ℝ) z| := by
      intro x hx z
      rw [abs_mul, mul_comm MΦ]
      exact mul_le_mul_of_nonneg_left (hΦb x (uIoc_subset_uIcc hx) z) (abs_nonneg _)
    have hfub := RieszChaos.ProofsB.M6.kp9_fubini (μ := μ) (F := fun r z => (h : Phase → ℝ) z * Φ r z) hm hg0 hb
    have e3 : ∫ r in a..b, inner ℝ h (F r) = ∫ r in a..b, ∫ z, (h : Phase → ℝ) z * Φ r z ∂μ :=
      intervalIntegral.integral_congr (fun r hr => e2 r hr)
    rw [e1, e3, hfub]
    have e4 : ∀ z, ∫ r in a..b, (h : Phase → ℝ) z * Φ r z = (h : Phase → ℝ) z * Ψ z :=
      fun z => intervalIntegral.integral_const_mul _ _
    simp_rw [e4]
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hΨL] with z hz
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hz]
    ring
  filter_upwards [MemLp.coeFn_toLp hΨL] with z hz
  rw [hYeq]
  exact hz

/-- **Right Volterra integral kernel.** The kernel of `∫_s^t pr_U t r (Tx r ·) dr`. -/
lemma sdx_R_coeff (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r)) (t s : ℝ) (φ : Lp ℝ 2 μ) :
    ∀ᵐ z ∂μ, ((∫ r in s..t, pr_U Tx t r (Tx r φ) : Lp ℝ 2 μ) : Phase → ℝ) z
      = ∫ z', (∫ r in s..t, (Kx r z z' + ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ)) *
          (φ : Phase → ℝ) z' ∂μ := by
  obtain ⟨R, hR0, hRb⟩ : ∃ R : ℝ, 0 ≤ R ∧ s ∈ Icc (-R) R ∧ t ∈ Icc (-R) R :=
    ⟨|s| + |t|, by positivity, ⟨by linarith [neg_abs_le s, abs_nonneg t],
      by linarith [le_abs_self s, abs_nonneg t]⟩,
      ⟨by linarith [neg_abs_le t, abs_nonneg s], by linarith [le_abs_self t, abs_nonneg s]⟩⟩
  obtain ⟨MG, hMG0, hMG⟩ := sdx_R_bound hK hTc hM hR0 hRb.2
  have huI : uIcc s t ⊆ Icc (-R) R := uIcc_subset_Icc hRb.1 hRb.2
  have hFc : Continuous (fun r => pr_U Tx t r (Tx r φ)) :=
    ((kp_pr_U_cont hTc hM).comp (continuous_const.prodMk continuous_id)).clm_apply
      (hTc.clm_apply continuous_const)
  have hΦb : ∀ r ∈ uIcc s t, ∀ z, |∫ z', (Kx r z z' + ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ)
      * (φ : Phase → ℝ) z' ∂μ| ≤ MG * ∫ z', ‖(φ : Phase → ℝ) z'‖ ∂μ := fun r hr z =>
    sdx_phi_bound (g := fun z' => Kx r z z' + ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ)
      (fun z' => hMG r (huI hr) z z') φ
  have hco := sdx_coeff (μ := μ) (a := s) (b := t) hFc
    (fun r z => ∫ z', (Kx r z z' + ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ) * (φ : Phase → ℝ) z' ∂μ)
    (sdx_Phi_cont hK hTc hM t φ) hΦb
    (fun r _ => sdx_R_step hK hTc hM hR t r φ)
  filter_upwards [hco] with z hz
  rw [hz]
  exact sdx_fub (g := fun r z' => Kx r z z' + ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ)
    ((sdx_Rcont hK hTc hM t).comp (f := fun q : ℝ × Phase => (q.1, (z, q.2))) (by fun_prop))
    hMG0 (fun r hr z' => hMG r (huI hr) z z') φ

/-- **Right Volterra equation (pointwise).**
`kpC t s z z' = -∫_s^t (Kx r z z' + ∫ kpC t r z w * Kx r w z' dw) dr`. -/
theorem sdx_volterra_right [μ.IsOpenPosMeasure] (hK : WKernel μ Kx) {M : ℝ}
    (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r)) (t s : ℝ) (z z' : Phase) :
    kpC hK Tx t s z z' = -∫ r in s..t, (Kx r z z' + ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ) := by
  have hK1c : Continuous (fun p : Phase × Phase => kpC hK Tx t s p.1 p.2) :=
    (kpC_continuous hK hTc hM).comp (f := fun p : Phase × Phase => (t, s, p.1, p.2))
      (by fun_prop)
  obtain ⟨R, hR0, hRb⟩ : ∃ R : ℝ, 0 ≤ R ∧ s ∈ Icc (-R) R ∧ t ∈ Icc (-R) R :=
    ⟨|s| + |t|, by positivity, ⟨by linarith [neg_abs_le s, abs_nonneg t],
      by linarith [le_abs_self s, abs_nonneg t]⟩,
      ⟨by linarith [neg_abs_le t, abs_nonneg s], by linarith [le_abs_self t, abs_nonneg s]⟩⟩
  obtain ⟨MG, hMG0, hMG⟩ := sdx_R_bound hK hTc hM hR0 hRb.2
  have huI : uIcc s t ⊆ Icc (-R) R := uIcc_subset_Icc hRb.1 hRb.2
  have hK2c : Continuous (fun p : Phase × Phase =>
      -∫ r in s..t, (Kx r p.1 p.2 + ∫ w, kpC hK Tx t r p.1 w * Kx r w p.2 ∂μ)) := by
    have hF : Continuous (fun q : (Phase × Phase) × ℝ =>
        Kx q.2 q.1.1 q.1.2 + ∫ w, kpC hK Tx t q.2 q.1.1 w * Kx q.2 w q.1.2 ∂μ) :=
      (sdx_Rcont hK hTc hM t).comp (f := fun q : (Phase × Phase) × ℝ =>
        (q.2, (q.1.1, q.1.2))) (by fun_prop)
    exact (RieszChaos.ProofsB.M6.kp7_cont_var (F := fun (y : Phase × Phase) (r : ℝ) =>
      Kx r y.1 y.2 + ∫ w, kpC hK Tx t r y.1 w * Kx r w y.2 ∂μ) hF
      (a := fun _ => s) (b := fun _ => t) continuous_const continuous_const).neg
  have hK2b : ∃ C : ℝ, ∀ z z' : Phase,
      |-∫ r in s..t, (Kx r z z' + ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ)| ≤ C := by
    refine ⟨MG * |t - s|, fun z z' => ?_⟩
    rw [abs_neg]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := MG)
      (f := fun r => Kx r z z' + ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ)
      (fun r hr => by
        rw [Real.norm_eq_abs]; exact hMG r (huI (uIoc_subset_uIcc hr)) z z')
    simpa [Real.norm_eq_abs] using h
  have hrep2 : RepresentsIntegralOperator
      (fun z z' => -∫ r in s..t, (Kx r z z' + ∫ w, kpC hK Tx t r z w * Kx r w z' ∂μ))
      (pr_U Tx t s - 1) := by
    intro φ
    have hA : (pr_U Tx t s - 1) φ = -(∫ r in s..t, pr_U Tx t r (Tx r φ)) := by
      show pr_U Tx t s φ - φ = _
      rw [RieszChaos.ProofsB.M6.kp9_back_apply hTc hM t s φ]
      abel
    have hneg := Lp.coeFn_neg (∫ r in s..t, pr_U Tx t r (Tx r φ))
    filter_upwards [sdx_R_coeff hK hTc hM hR t s φ, hneg] with z hz hnz
    rw [hA, hnz, Pi.neg_apply, hz, ← integral_neg]
    congr 1
    funext z'
    ring
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM t s
  have hfin := bq_unique (μ := μ) hK1c hK2c ⟨B, hB⟩ hK2b
    (kpC_represents hK hTc hM hR t s) hrep2
  exact hfin z z'

end RieszChaos.ProofsB
