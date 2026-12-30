module

public import RieszChaos.ProofsB.SoftReverse.SdxGron

/-! # Column bound for `kpC` (prefix `sdx_`): `∫ z |kpC t s z z'| ≤ K exp(2K) |t-s|`, the first slot integrated. -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}
variable {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}

/-- One Picard step for the column: the `z`-integral of `|Kx + ∫_w Kx kpC|` in the first slot. -/
lemma sdx_col_step (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    {K : ℝ} (hK0 : 0 ≤ K) (hcol : ∀ r w, ∫ z, |Kx r z w| ∂μ ≤ K) (r s : ℝ) (z' : Phase)
    {B E : ℝ} (hB : ∀ w, |kpC hK Tx r s w z'| ≤ B) (hE : 0 ≤ E)
    (hIH : ∫ w, |kpC hK Tx r s w z'| ∂μ ≤ E) :
    ∫ z, |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂μ ≤ K + K * E := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hKc2 : Continuous (fun p : Phase × Phase => kpC hK Tx r s p.1 p.2) :=
    (kpC_continuous hK hTc hM).comp (f := fun p : Phase × Phase => (r, s, p.1, p.2))
      (by fun_prop)
  have hKw : Continuous (fun w : Phase => kpC hK Tx r s w z') :=
    hKc2.comp (f := fun w : Phase => (w, z')) (by fun_prop)
  have hKz : Continuous (fun z : Phase => Kx r z z') :=
    hK.cont.comp (f := fun z : Phase => (r, (z, z'))) (by fun_prop)
  have hKabs : Integrable (fun z : Phase => |Kx r z z'|) μ :=
    Integrable.of_bound hKz.abs.aestronglyMeasurable CK
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_abs]; exact hCK r z z')
  have hF : Integrable (fun p : Phase × Phase => |Kx r p.1 p.2| * |kpC hK Tx r s p.2 z'|) (μ.prod μ) :=
    sdx_int_prod (f := fun a b => |Kx r a b| * |kpC hK Tx r s b z'|)
      ((((hK.cont.comp (f := fun p : Phase × Phase => (r, (p.1, p.2))) (by fun_prop)).abs).mul
        (hKw.comp continuous_snd).abs)) (C := CK * B)
      (fun a b => by
        rw [abs_mul, abs_abs, abs_abs]
        exact mul_le_mul (hCK r a b) (hB b) (abs_nonneg _) hCK0)
  have hJc : Continuous (fun z : Phase => ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ) :=
    (sdx_H2_cont hK hTc hM s).comp (f := fun z : Phase => (r, (z, z'))) (by fun_prop)
  have hJle : ∀ z, |∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ|
      ≤ ∫ w, |Kx r z w| * |kpC hK Tx r s w z'| ∂μ := fun z => by
    have := norm_integral_le_integral_norm (μ := μ) (fun w => Kx r z w * kpC hK Tx r s w z')
    simpa [Real.norm_eq_abs, abs_mul] using this
  have hJint : Integrable (fun z : Phase => |∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ|) μ :=
    Integrable.of_bound hJc.abs.aestronglyMeasurable (CK * B)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_abs]
        exact sdx_J_bound hK r s z z' (fun w => hCK r z w) hB)
  have h1 : ∫ z, |∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂μ
      ≤ ∫ z, ∫ w, |Kx r z w| * |kpC hK Tx r s w z'| ∂μ ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) hF.integral_prod_left
      (ae_of_all _ hJle)
  have hswap : ∫ z, ∫ w, |Kx r z w| * |kpC hK Tx r s w z'| ∂μ ∂μ
      = ∫ w, ∫ z, |Kx r z w| * |kpC hK Tx r s w z'| ∂μ ∂μ :=
    integral_integral_swap (f := fun z w => |Kx r z w| * |kpC hK Tx r s w z'|) hF
  have hRHSint : Integrable (fun w : Phase => K * |kpC hK Tx r s w z'|) μ :=
    Integrable.of_bound (hKw.abs.const_mul K).aestronglyMeasurable (K * B)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hB w) hK0)
  have h2 : ∫ w, ∫ z, |Kx r z w| * |kpC hK Tx r s w z'| ∂μ ∂μ
      ≤ ∫ w, K * |kpC hK Tx r s w z'| ∂μ :=
    integral_mono_of_nonneg
      (ae_of_all _ fun w => integral_nonneg fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      hRHSint
      (ae_of_all _ fun w => by
        dsimp only
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hcol r w) (abs_nonneg _))
  have h3 : ∫ w, K * |kpC hK Tx r s w z'| ∂μ = K * ∫ w, |kpC hK Tx r s w z'| ∂μ :=
    integral_const_mul K _
  have h4 : K * ∫ w, |kpC hK Tx r s w z'| ∂μ ≤ K * E := mul_le_mul_of_nonneg_left hIH hK0
  have h5 : ∫ z, |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂μ
      ≤ ∫ z, (|Kx r z z'| + |∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ|) ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) (hKabs.add hJint)
      (ae_of_all _ fun z => abs_add_le _ _)
  rw [integral_add hKabs hJint] at h5
  have h6 := hcol r z'
  linarith

/-- Column Picard iterate bound on the box `[-R,R]`. -/
lemma sdx_col_iter [μ.IsOpenPosMeasure] (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx)
    (hM : ∀ r, ‖Tx r‖ ≤ M) (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    {K : ℝ} (hK0 : 0 ≤ K) (hcol : ∀ r w, ∫ z, |Kx r z w| ∂μ ≤ K)
    {R B : ℝ} (hR0 : 0 ≤ R) (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Icc (-R) R, ∀ s ∈ Icc (-R) R, ∀ z z', |kpC hK Tx t s z z'| ≤ B) (n : ℕ) :
    ∀ t ∈ Icc (-R) R, ∀ s ∈ Icc (-R) R, ∀ z' : Phase,
      ∫ z, |kpC hK Tx t s z z'| ∂μ ≤ sdxE K B n |t - s| := by
  induction n with
  | zero =>
    intro t ht s hs z'
    have hb : ∫ z, |kpC hK Tx t s z z'| ∂μ ≤ B := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => |kpC hK Tx t s z z'|)
        (C := B) (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_abs]; exact hB t ht s hs z z')
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at this
      simpa using this
    have h1 := Real.one_le_exp (mul_nonneg hK0 (abs_nonneg (t - s)))
    unfold sdxE
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    linarith
  | succ n ih =>
    intro t ht s hs z'
    obtain ⟨MG, hMG0, hMG⟩ := sdx_G_bound hK hTc hM hR0 hs ht
    have hGc : Continuous (fun q : ℝ × Phase =>
        |Kx q.1 q.2 z' + ∫ w, Kx q.1 q.2 w * kpC hK Tx q.1 s w z' ∂μ|) :=
      ((hK.cont.comp (f := fun q : ℝ × Phase => (q.1, (q.2, z'))) (by fun_prop)).add
        ((sdx_H2_cont hK hTc hM s).comp (f := fun q : ℝ × Phase => (q.1, (q.2, z')))
          (by fun_prop))).abs
    have hGint : Integrable (fun p : ℝ × Phase =>
        |Kx p.1 p.2 z' + ∫ w, Kx p.1 p.2 w * kpC hK Tx p.1 s w z' ∂μ|)
        ((volume.restrict (uIoc s t)).prod μ) :=
      sdx_int_uIoc hGc (a := s) (b := t) (MG := MG)
        (fun r hr z => by rw [abs_abs]; exact hMG r hr z z')
    have hs1 : ∫ z, |kpC hK Tx t s z z'| ∂μ
        ≤ ∫ z, (∫ r : ℝ in uIoc s t, |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂volume) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) hGint.integral_prod_right
        (ae_of_all _ fun z => by
          dsimp only
          rw [sdx_volterra_left hK hTc hM hR t s z z', abs_neg]
          exact sdx_abs_int_le s t _)
    have hs2 : ∫ z, (∫ r : ℝ in uIoc s t, |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂volume) ∂μ
        = ∫ r : ℝ in uIoc s t, (∫ z, |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂μ) ∂volume :=
      integral_integral_swap (f := fun z (r : ℝ) =>
        |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ|) hGint.swap
    have hs3 : ∫ r : ℝ in uIoc s t, (∫ z, |Kx r z z' + ∫ w, Kx r z w * kpC hK Tx r s w z' ∂μ| ∂μ) ∂volume
        ≤ ∫ r : ℝ in uIoc s t, (K + K * sdxE K B n |r - s|) ∂volume := by
      have hc : Continuous (fun r : ℝ => K + K * sdxE K B n |r - s|) := by
        unfold sdxE; fun_prop
      refine setIntegral_mono_on hGint.integral_prod_left hc.integrableOn_uIoc
        measurableSet_uIoc ?_
      intro r hr
      have hrR : r ∈ Icc (-R) R := uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)
      exact sdx_col_step hK hTc hM hK0 hcol r s z' (fun w => hB r hrR s hs w z')
          (sdxE_nonneg n hK0 hB0 (abs_nonneg _))
          (ih r hrR s hs z')
    have hs4 : ∫ r : ℝ in uIoc s t, (K + K * sdxE K B n |r - s|) ∂volume
        = sdxE K B (n + 1) |t - s| := by
      have hc : Continuous (fun r : ℝ => sdxE K B n |r - s|) := by
        unfold sdxE; fun_prop
      have hI1 : IntegrableOn (fun _ : ℝ => K) (uIoc s t) volume :=
        continuous_const.integrableOn_uIoc
      have hI2 : IntegrableOn (fun r : ℝ => K * sdxE K B n |r - s|) (uIoc s t) volume :=
        (continuous_const.mul hc).integrableOn_uIoc
      have hlen : volume.real (uIoc s t) = |t - s| := by
        simp only [Measure.real, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
      rw [integral_add hI1 hI2, integral_const_mul, setIntegral_const,
        sdx_uIoc_change s t (sdxE K B n), hlen, smul_eq_mul, sdx_iter_identity]
      ring
    calc ∫ z, |kpC hK Tx t s z z'| ∂μ
        ≤ _ := hs1
      _ = _ := hs2
      _ ≤ _ := hs3
      _ = sdxE K B (n + 1) |t - s| := hs4

/-- **Column bound for `kpC`.** If every column of `Kx` has `∫ |Kx r · w| ≤ K`, then for `|t-s| ≤ 1`
in a box, `∫ z |kpC t s z z'| ≤ K exp(2K) |t-s|`. The constant depends only on `K`. -/
theorem sdx_col_bound [μ.IsOpenPosMeasure] (hK : WKernel μ Kx) {M : ℝ} (hTc : Continuous Tx)
    (hM : ∀ r, ‖Tx r‖ ≤ M) (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    {K : ℝ} (hK0 : 0 ≤ K) (hcol : ∀ r w, ∫ z, |Kx r z w| ∂μ ≤ K)
    {R : ℝ} (hR0 : 0 ≤ R) {t s : ℝ} (ht : t ∈ Icc (-R) R) (hs : s ∈ Icc (-R) R)
    (hts : |t - s| ≤ 1) (z' : Phase) :
    ∫ z, |kpC hK Tx t s z z'| ∂μ ≤ K * Real.exp (2 * K) * |t - s| := by
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR0
  have hn := sdx_col_iter hK hTc hM hR hK0 hcol hR0 hB0 (fun t ht s hs z z' => hB t ht s hs z z')
  have hτ : 0 ≤ |t - s| := abs_nonneg _
  have hv : Tendsto (fun n : ℕ => sdxE K B n |t - s|) atTop
      (𝓝 (Real.exp (K * |t - s|) - 1 + B * 0)) := by
    unfold sdxE
    simp only [mul_div_assoc]
    exact tendsto_const_nhds.add ((FloorSemiring.tendsto_pow_div_factorial_atTop (K * |t - s|)).const_mul B)
  have hlim : ∫ z, |kpC hK Tx t s z z'| ∂μ ≤ Real.exp (K * |t - s|) - 1 + B * 0 :=
    ge_of_tendsto hv (Eventually.of_forall fun n => hn n t ht s hs z')
  rw [mul_zero, add_zero] at hlim
  have hexp := sdx_expo_le hK0 hτ hts
  have hK2 : Real.exp K ≤ Real.exp (2 * K) := Real.exp_le_exp.2 (by linarith)
  have h3 := mul_le_mul_of_nonneg_left hK2 (mul_nonneg hK0 hτ)
  calc ∫ z, |kpC hK Tx t s z z'| ∂μ ≤ Real.exp (K * |t - s|) - 1 := hlim
    _ ≤ K * |t - s| * Real.exp K := hexp
    _ ≤ K * |t - s| * Real.exp (2 * K) := h3
    _ = K * Real.exp (2 * K) * |t - s| := by ring

end RieszChaos.ProofsB
