module

public import RieszChaos.ProofsB.SoftReverse.SdxVr
public import RieszChaos.ProofsB.SoftReverse.SdxL2
public import RieszChaos.ProofsB.ECM1GradDeriv

/-! # Derivative of the propagator kernel in its second mark (prefix `sdx_`, item (B))

From the right Volterra equation `kpC t s z a = -∫_s^t (Kx r z a + ∫ kpC t r z w * Kx r w a dw) dr`, the second-mark
derivative is obtained by differentiating under the `w`- and `r`-integrals (dominated convergence; the slot
derivative of `Kx` is bounded by the uniform pair bound `WKernel.dbd`). No Gronwall is needed. -/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}
variable {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}

/-- Joint measurability of `(r,w,a) ↦ ∂_a Kx r w a` (second-slot derivative). -/
lemma sdx_m2_meas (hK : WKernel μ Kx) :
    Measurable (fun p : ℝ × Phase × Phase => m2_secL (Kx p.1) p.2.1 p.2.2) := by
  have hfd : Measurable (fun p : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun q : Phase × Phase => Kx p.1 q.1 q.2) p.2) :=
    measurable_fderiv_with_param ℝ (f := fun (r : ℝ) (q : Phase × Phase) => Kx r q.1 q.2) hK.cont
  have hg : Measurable (fun p : ℝ × Phase × Phase => (p.1, (p.2.1, p.2.2))) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)
  have hcomp : Continuous (fun L : Phase × Phase →L[ℝ] ℝ =>
      L.comp (ContinuousLinearMap.inr ℝ Phase Phase)) :=
    continuous_id.clm_comp continuous_const
  exact hcomp.measurable.comp (hfd.comp hg)

/-- Uniform bound of the second-slot derivative. -/
lemma sdx_m2_norm (hK : WKernel μ Kx) {DK : ℝ} (hDK : ∀ r (x : Phase × Phase),
    ‖fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) x‖ ≤ DK) (r : ℝ) (w a : Phase) :
    ‖m2_secL (Kx r) w a‖ ≤ DK :=
  m2_secL_norm_le (fun x => hDK r x) w a

/-- Measurability of a parametric integral with values in a normed space. -/
lemma sdx_meas_intE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {α : Type*}
    [MeasurableSpace α] {f : α → Phase → E}
    (hf : Measurable (fun p : α × Phase => f p.1 p.2)) :
    Measurable (fun x : α => ∫ y, f x y ∂μ) :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Differentiability in the second mark of `b ↦ Kx r z b + ∫ kpC t r z w * Kx r w b dw`. -/
lemma sdx_G_hasFDeriv (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (t r : ℝ) (z a : Phase) :
    HasFDerivAt (fun b : Phase => Kx r z b + ∫ w, kpC hK Tx t r z w * Kx r w b ∂μ)
      (m2_secL (Kx r) z a + ∫ w, kpC hK Tx t r z w • m2_secL (Kx r) w a ∂μ) a := by
  obtain ⟨DK, hDK0, hDK⟩ := hK.dbd
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM t r
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z z)
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have h1 : HasFDerivAt (fun b : Phase => Kx r z b) (m2_secL (Kx r) z a) a :=
    m2_hasFDerivAt_snd_slot (hK.diff r) z a
  have hmeasW : Measurable (fun w : Phase => m2_secL (Kx r) w a) :=
    (sdx_m2_meas hK).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hkW : Continuous (fun w : Phase => kpC hK Tx t r z w) :=
    (kpC_continuous hK hTc hM).comp (f := fun w : Phase => (t, r, z, w)) (by fun_prop)
  have h2 : HasFDerivAt (fun b : Phase => ∫ w, kpC hK Tx t r z w * Kx r w b ∂μ)
      (∫ w, kpC hK Tx t r z w • m2_secL (Kx r) w a ∂μ) a := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun (b : Phase) (w : Phase) => kpC hK Tx t r z w * Kx r w b)
      (F' := fun (b : Phase) (w : Phase) => kpC hK Tx t r z w • m2_secL (Kx r) w b)
      (bound := fun _ => B * DK) (s := univ) Filter.univ_mem ?_ ?_ ?_ ?_ (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun b => (hkW.mul
        (hK.cont.comp (f := fun w : Phase => (r, (w, b))) (by fun_prop))).aestronglyMeasurable
    · refine sdx_bdd_int (hkW.mul
        (hK.cont.comp (f := fun w : Phase => (r, (w, a))) (by fun_prop))).measurable
        (D := B * CK) (fun w => ?_)
      rw [abs_mul]
      exact mul_le_mul (hB z w) (hCK r w a) (abs_nonneg _) hB0
    · exact (hkW.measurable.smul hmeasW).aestronglyMeasurable
    · refine ae_of_all _ fun w b _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hB z w) (sdx_m2_norm hK hDK r w b) (norm_nonneg _) hB0
    · refine ae_of_all _ fun w b _ => ?_
      exact (m2_hasFDerivAt_snd_slot (hK.diff r) w b).const_mul (kpC hK Tx t r z w)
  exact h1.add h2


/-- Slot derivative of `Kx` in the second variable, as a `fderiv`. -/
lemma sdx_slot_fderiv (hK : WKernel μ Kx) (r : ℝ) (w a : Phase) :
    fderiv ℝ (fun b : Phase => Kx r w b) a = m2_secL (Kx r) w a :=
  (m2_hasFDerivAt_snd_slot (hK.diff r) w a).fderiv

/-- **Derivative of the propagator kernel in its second mark.** -/
theorem sdx_dkpC [μ.IsOpenPosMeasure] (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx)
    (hM : ∀ r, ‖Tx r‖ ≤ M) (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    (t s : ℝ) (z z' : Phase) :
    fderiv ℝ (fun a => kpC hK Tx t s z a) z'
      = -∫ r in s..t, (fderiv ℝ (fun b => Kx r z b) z'
          + ∫ w, kpC hK Tx t r z w • fderiv ℝ (fun b => Kx r w b) z' ∂μ) := by
  have hfun : (fun a => kpC hK Tx t s z a)
      = fun a => -∫ r in s..t, (Kx r z a + ∫ w, kpC hK Tx t r z w * Kx r w a ∂μ) :=
    funext fun a => sdx_volterra_right hK hTc hM hR t s z a
  simp_rw [sdx_slot_fderiv hK]
  obtain ⟨DK, hDK0, hDK⟩ := hK.dbd
  set R : ℝ := |s| + |t| with hRdef
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR0
  have hsR : -R ≤ s ∧ s ≤ R := by
    constructor <;> linarith [neg_abs_le s, le_abs_self s, abs_nonneg t]
  have htR : -R ≤ t ∧ t ≤ R := by
    constructor <;> linarith [neg_abs_le t, le_abs_self t, abs_nonneg s]
  have hmemI : ∀ r ∈ Set.uIoc s t, r ∈ Icc (-R) R := by
    intro r hr
    rw [Set.mem_uIoc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hsR.1, hsR.2, htR.1, htR.2]
  -- continuity of the r-integrand in the first slot
  have hFc : ∀ x : Phase, Continuous (fun r : ℝ => Kx r z x + ∫ w, kpC hK Tx t r z w * Kx r w x ∂μ) :=
    fun x => (sdx_Rcont hK hTc hM t).comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hm1 : Measurable (fun r : ℝ => m2_secL (Kx r) z z') :=
    (sdx_m2_meas hK).comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hJ : Measurable (fun p : ℝ × Phase => kpC hK Tx t p.1 z p.2 • m2_secL (Kx p.1) p.2 z') :=
    ((kpC_continuous hK hTc hM).measurable.comp
        (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).smul
      ((sdx_m2_meas hK).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hm2 : Measurable (fun r : ℝ => ∫ w, kpC hK Tx t r z w • m2_secL (Kx r) w z' ∂μ) :=
    sdx_meas_intE (f := fun (r : ℝ) (w : Phase) => kpC hK Tx t r z w • m2_secL (Kx r) w z') hJ
  have htI : t ∈ Icc (-R) R := htR
  have hbd : ∀ r ∈ Set.uIoc s t, ∀ x : Phase,
      ‖m2_secL (Kx r) z x + ∫ w, kpC hK Tx t r z w • m2_secL (Kx r) w x ∂μ‖ ≤ DK + B * DK := by
    intro r hr x
    have hrI := hmemI r hr
    have h1 : ‖m2_secL (Kx r) z x‖ ≤ DK := sdx_m2_norm hK hDK r z x
    have hpt : ∀ w, ‖kpC hK Tx t r z w • m2_secL (Kx r) w x‖ ≤ B * DK := fun w => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hB t htI r hrI z w) (sdx_m2_norm hK hDK r w x) (norm_nonneg _) hB0
    have h2 : ‖∫ w, kpC hK Tx t r z w • m2_secL (Kx r) w x ∂μ‖ ≤ B * DK := by
      have hc := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hpt)
      simpa using hc
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hd : HasFDerivAt (fun a => ∫ r in s..t, (Kx r z a + ∫ w, kpC hK Tx t r z w * Kx r w a ∂μ))
      (∫ r in s..t, (m2_secL (Kx r) z z' + ∫ w, kpC hK Tx t r z w • m2_secL (Kx r) w z' ∂μ)) z' := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (μ := volume)
      (F := fun (a : Phase) (r : ℝ) => Kx r z a + ∫ w, kpC hK Tx t r z w * Kx r w a ∂μ)
      (F' := fun (a : Phase) (r : ℝ) =>
        m2_secL (Kx r) z a + ∫ w, kpC hK Tx t r z w • m2_secL (Kx r) w a ∂μ)
      (bound := fun _ => DK + B * DK) (s := univ) univ_mem
      (Filter.Eventually.of_forall fun x => (hFc x).aestronglyMeasurable)
      ((hFc z').intervalIntegrable s t)
      ((hm1.add hm2).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_uIoc).mono fun r hr x _ => hbd r hr x)
      intervalIntegrable_const
      (ae_of_all _ fun r x _ => sdx_G_hasFDeriv hK hTc hM t r z x)
  rw [hfun]
  exact hd.neg.fderiv

end RieszChaos.ProofsB
