module

public import ChaosF.Final.Proofs.TrjFarD0
public import ChaosF.Final.Proofs.TrjFarB0
public import ChaosF.Final.Proofs.TrjFarG
public import ChaosF.Final.Proofs.TrjFarE1
public import ChaosF.Final.Proofs.TbaA

/-! # Part F, `F3`, helper file E: the kernel bounds of the centred pair kernel (prefix `trf_`)

`trf_ker`: for the mark law `μ_t = markLaw f t` and the centred kernel `Φ = trfPhi f t N`, the hypotheses
`TrfKer` hold with `β = 2 N^{-1/3}`, `v = B = C N^{-5/3}`, `M = C N^{-2}`.
Helpers in `TrjFarE1`: majorants of `‖K_D‖`, `‖K_D‖²`, the marginal of `markLaw`, the bound of `m_t`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

/-- The uniform bound of the cutoff mean `‖m_t‖ ≤ A1`. -/
noncomputable def trfA1 (Cf cf : ℝ) : ℝ := RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1

/-- The bound of the second moments: `2 q² (R ∫ trfGs + A1²)`. -/
noncomputable def trfVsq (Cf cf : ℝ) (N : ℕ) : ℝ :=
  2 * ChaosF.charge N ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (trfC4 * (trfD N)⁻¹) + trfA1 Cf cf ^ 2)

/-- The constant of the statement. -/
noncomputable def trfCc (Cf cf : ℝ) : ℝ := 2 * |RepulsiveChaos.rhoBound Cf cf * trfC4| + 2 * trfA1 Cf cf ^ 2 + 1

lemma trf_charge_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ ChaosF.charge N := by
  rw [(trf_rates hN).1]
  exact pow_nonneg (trfD_pos hN).le 3

lemma trfK_norm_comm {N : ℕ} (hN : 1 ≤ N) (a b : ChaosF.Pos) :
    ‖trfK N (a - b)‖ = ‖trfK N (b - a)‖ := by
  rw [trfK_norm_eq hN, trfK_norm_eq hN, norm_sub_rev]

lemma trf_Phi_meas (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) (N : ℕ) :
    Measurable (Function.uncurry (trfPhi f t N)) := by
  have hm := trfM_measurable T pad Cf cf f hf htw N
  have hΦ : Function.uncurry (trfPhi f t N) = fun p : ChaosF.Phase × ChaosF.Phase =>
      ChaosF.charge N • (trfK N (p.1.1 - p.2.1) - trfM f t N p.1.1) := rfl
  rw [hΦ]
  exact (((trf_K_measurable N).comp (measurable_fst.fst.sub measurable_snd.fst)).sub
    (hm.comp measurable_fst.fst)).const_smul (ChaosF.charge N)

lemma trf_Phi_meas_left {f : ℝ → ChaosF.Phase → ℝ} {t : ℝ} {N : ℕ}
    (hΦm : Measurable (Function.uncurry (trfPhi f t N))) (z' : ChaosF.Phase) :
    Measurable (fun z => trfPhi f t N z z') :=
  Measurable.of_uncurry_right (y := z') hΦm

lemma trf_Phi_meas_right {f : ℝ → ChaosF.Phase → ℝ} {t : ℝ} {N : ℕ}
    (hΦm : Measurable (Function.uncurry (trfPhi f t N))) (z : ChaosF.Phase) :
    Measurable (fun z' => trfPhi f t N z z') :=
  Measurable.of_uncurry_left (x := z) hΦm

lemma trf_Phi_cap (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (ht : t ∈ Icc 0 T) {N : ℕ} (hN : 1 ≤ N) (z z' : ChaosF.Phase) :
    ‖trfPhi f t N z z'‖ ≤ 2 * trfD N := by
  unfold trfPhi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (trf_charge_nonneg hN)]
  have h1 := trfK_norm_le hN (z.1 - z'.1)
  have h2 := trf_mass_le T pad Cf cf f hf ht hN z.1
  have h3 := norm_sub_le (trfK N (z.1 - z'.1)) (trfM f t N z.1)
  have hr := trf_charge_mul hN
  calc ChaosF.charge N * ‖trfK N (z.1 - z'.1) - trfM f t N z.1‖
      ≤ ChaosF.charge N * ((trfD N ^ 2)⁻¹ + (trfD N ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2)) (trf_charge_nonneg hN)
    _ = 2 * trfD N := by linear_combination 2 * hr

lemma trf_Phi_norm_le (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N) (z z' : ChaosF.Phase) :
    ‖trfPhi f t N z z'‖ ≤ ChaosF.charge N * (‖trfK N (z.1 - z'.1)‖ + trfA1 Cf cf) := by
  unfold trfPhi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (trf_charge_nonneg hN)]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (by
      have h := trf_M_bound T pad Cf cf f hf htw hN z.1
      have hA : trfA1 Cf cf = RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 := rfl
      linarith))
    (trf_charge_nonneg hN)

lemma trf_Phi_sq_le (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N) (z z' : ChaosF.Phase) :
    ‖trfPhi f t N z z'‖ ^ 2 ≤ 2 * ChaosF.charge N ^ 2 * (trfGs N (z.1 - z'.1) + trfA1 Cf cf ^ 2) := by
  unfold trfPhi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (trf_charge_nonneg hN), mul_pow]
  have hK := trfK_sq_le hN (z.1 - z'.1)
  have hm := trf_M_bound T pad Cf cf f hf htw hN z.1
  have hm0 := norm_nonneg (trfM f t N z.1)
  have hm2 : ‖trfM f t N z.1‖ ^ 2 ≤ trfA1 Cf cf ^ 2 := pow_le_pow_left₀ hm0 hm 2
  have hsub : ‖trfK N (z.1 - z'.1) - trfM f t N z.1‖ ^ 2 ≤
      2 * (‖trfK N (z.1 - z'.1)‖ ^ 2 + ‖trfM f t N z.1‖ ^ 2) := by
    have h1 := norm_sub_le (trfK N (z.1 - z'.1)) (trfM f t N z.1)
    have h2 := mul_self_le_mul_self (norm_nonneg _) h1
    nlinarith [sq_nonneg (‖trfK N (z.1 - z'.1)‖ - ‖trfM f t N z.1‖)]
  calc ChaosF.charge N ^ 2 * ‖trfK N (z.1 - z'.1) - trfM f t N z.1‖ ^ 2
      ≤ ChaosF.charge N ^ 2 * (2 * (‖trfK N (z.1 - z'.1)‖ ^ 2 + ‖trfM f t N z.1‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
    _ ≤ ChaosF.charge N ^ 2 * (2 * (trfGs N (z.1 - z'.1) + trfA1 Cf cf ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 2 * ChaosF.charge N ^ 2 * (trfGs N (z.1 - z'.1) + trfA1 Cf cf ^ 2) := by ring

/-- Integrability of a bounded measurable function under the mark law. -/
lemma trf_int_mark {T pad : ℝ} {f : ℝ → ChaosF.Phase → ℝ} {t : ℝ}
    (htw : t ∈ paddedWindow T pad) [IsProbabilityMeasure (ChaosF.markLaw f t)]
    {g : ChaosF.Phase → ℝ} (hg : Measurable g) (C : ℝ) (h : ∀ z, ‖g z‖ ≤ C) :
    Integrable g (ChaosF.markLaw f t) :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ h)

lemma trf_row_sq (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (ChaosF.markLaw f t)]
    (z : ChaosF.Phase) :
    ∫ z', ‖trfPhi f t N z z'‖ ^ 2 ∂(ChaosF.markLaw f t) ≤ trfVsq Cf cf N := by
  obtain ⟨hm, hi, hnn, hle⟩ := trf_rho_facts T pad Cf cf f hf htw
  have hgi : Integrable (fun z' : ChaosF.Phase => trfGs N (z.1 - z'.1)) (ChaosF.markLaw f t) :=
    trf_int_mark htw ((trfGs_measurable N).comp (measurable_const.sub measurable_fst)) _
      (fun z' => by rw [Real.norm_of_nonneg (trfGs_nonneg _ _)]; exact trfGs_le hN _)
  have hUi : Integrable (fun z' : ChaosF.Phase => 2 * ChaosF.charge N ^ 2 *
      (trfGs N (z.1 - z'.1) + trfA1 Cf cf ^ 2)) (ChaosF.markLaw f t) :=
    (hgi.add (integrable_const _)).const_mul _
  have h1 : ∫ z', ‖trfPhi f t N z z'‖ ^ 2 ∂(ChaosF.markLaw f t) ≤
      ∫ z', 2 * ChaosF.charge N ^ 2 * (trfGs N (z.1 - z'.1) + trfA1 Cf cf ^ 2) ∂(ChaosF.markLaw f t) :=
    integral_mono_of_nonneg (ae_of_all _ fun z' => sq_nonneg _) hUi
      (ae_of_all _ fun z' => trf_Phi_sq_le T pad Cf cf f hf htw hN z z')
  have h2 : ∫ z', 2 * ChaosF.charge N ^ 2 * (trfGs N (z.1 - z'.1) + trfA1 Cf cf ^ 2)
      ∂(ChaosF.markLaw f t) =
      2 * ChaosF.charge N ^ 2 * ((∫ z', trfGs N (z.1 - z'.1) ∂(ChaosF.markLaw f t)) + trfA1 Cf cf ^ 2) := by
    rw [integral_const_mul, integral_add hgi (integrable_const _), integral_const]
    simp
  have h3 : ∫ z', trfGs N (z.1 - z'.1) ∂(ChaosF.markLaw f t) ≤
      RepulsiveChaos.rhoBound Cf cf * (trfC4 * (trfD N)⁻¹) := by
    have hmk : ∫ z', trfGs N (z.1 - z'.1) ∂(ChaosF.markLaw f t) =
        ∫ y, CoulombCutoff.spatialDensity f t y * trfGs N (z.1 - y) := by
      have := trfE_marg hf htw (fun y => trfGs N (z.1 - y))
        ((trfGs_measurable N).comp (measurable_const.sub measurable_id)) _
        (fun y => by rw [Real.norm_of_nonneg (trfGs_nonneg _ _)]; exact trfGs_le hN _)
      simpa only [smul_eq_mul] using this
    rw [hmk]
    have hc := (trf_conv_le hm hnn hle hi (trfGs_measurable N) (trfGs_nonneg N)
      (trfGs_integrable hN) z.1).2
    rw [trfGs_integral hN] at hc
    exact hc
  have h4 : 2 * ChaosF.charge N ^ 2 * ((∫ z', trfGs N (z.1 - z'.1) ∂(ChaosF.markLaw f t)) + trfA1 Cf cf ^ 2)
      ≤ trfVsq Cf cf N := by
    unfold trfVsq
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [h2] at h1
  exact h1.trans h4

lemma trf_col_sq (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (ChaosF.markLaw f t)]
    (z' : ChaosF.Phase) :
    ∫ z, ‖trfPhi f t N z z'‖ ^ 2 ∂(ChaosF.markLaw f t) ≤ trfVsq Cf cf N := by
  obtain ⟨hm, hi, hnn, hle⟩ := trf_rho_facts T pad Cf cf f hf htw
  have hgi : Integrable (fun z : ChaosF.Phase => trfGs N (z.1 - z'.1)) (ChaosF.markLaw f t) :=
    trf_int_mark htw ((trfGs_measurable N).comp (measurable_fst.sub measurable_const)) _
      (fun z => by rw [Real.norm_of_nonneg (trfGs_nonneg _ _)]; exact trfGs_le hN _)
  have hUi : Integrable (fun z : ChaosF.Phase => 2 * ChaosF.charge N ^ 2 *
      (trfGs N (z.1 - z'.1) + trfA1 Cf cf ^ 2)) (ChaosF.markLaw f t) :=
    (hgi.add (integrable_const _)).const_mul _
  have h1 : ∫ z, ‖trfPhi f t N z z'‖ ^ 2 ∂(ChaosF.markLaw f t) ≤
      ∫ z, 2 * ChaosF.charge N ^ 2 * (trfGs N (z.1 - z'.1) + trfA1 Cf cf ^ 2) ∂(ChaosF.markLaw f t) :=
    integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hUi
      (ae_of_all _ fun z => trf_Phi_sq_le T pad Cf cf f hf htw hN z z')
  have h2 : ∫ z, 2 * ChaosF.charge N ^ 2 * (trfGs N (z.1 - z'.1) + trfA1 Cf cf ^ 2)
      ∂(ChaosF.markLaw f t) =
      2 * ChaosF.charge N ^ 2 * ((∫ z, trfGs N (z.1 - z'.1) ∂(ChaosF.markLaw f t)) + trfA1 Cf cf ^ 2) := by
    rw [integral_const_mul, integral_add hgi (integrable_const _), integral_const]
    simp
  have h3 : ∫ z, trfGs N (z.1 - z'.1) ∂(ChaosF.markLaw f t) ≤
      RepulsiveChaos.rhoBound Cf cf * (trfC4 * (trfD N)⁻¹) := by
    have hmk := trfE_marg hf htw (fun y => trfGs N (y - z'.1))
      ((trfGs_measurable N).comp (measurable_id.sub measurable_const)) _
      (fun y => by rw [Real.norm_of_nonneg (trfGs_nonneg _ _)]; exact trfGs_le hN _)
    simp only [smul_eq_mul] at hmk
    have hcomm : ∫ y, CoulombCutoff.spatialDensity f t y * trfGs N (y - z'.1) =
        ∫ y, CoulombCutoff.spatialDensity f t y * trfGs N (z'.1 - y) := by
      congr 1
      funext y
      rw [trfGs_comm]
    rw [hmk, hcomm]
    have hc := (trf_conv_le hm hnn hle hi (trfGs_measurable N) (trfGs_nonneg N)
      (trfGs_integrable hN) z'.1).2
    rw [trfGs_integral hN] at hc
    exact hc
  have h4 : 2 * ChaosF.charge N ^ 2 * ((∫ z, trfGs N (z.1 - z'.1) ∂(ChaosF.markLaw f t)) + trfA1 Cf cf ^ 2)
      ≤ trfVsq Cf cf N := by
    unfold trfVsq
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [h2] at h1
  exact h1.trans h4

lemma trf_cen (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (ChaosF.markLaw f t)] (z : ChaosF.Phase) :
    ∫ z', trfPhi f t N z z' ∂(ChaosF.markLaw f t) = 0 := by
  have hKi : Integrable (fun z' : ChaosF.Phase => trfK N (z.1 - z'.1)) (ChaosF.markLaw f t) :=
    Integrable.of_bound ((trf_K_measurable N).comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
      ((trfD N ^ 2)⁻¹) (ae_of_all _ fun z' => trfK_norm_le hN _)
  have hK : ∫ z', trfK N (z.1 - z'.1) ∂(ChaosF.markLaw f t) = trfM f t N z.1 :=
    trfE_marg hf htw (fun y => trfK N (z.1 - y)) ((trf_K_measurable N).comp (measurable_const.sub measurable_id))
      _ (fun y => trfK_norm_le hN _)
  show ∫ z', ChaosF.charge N • (trfK N (z.1 - z'.1) - trfM f t N z.1) ∂(ChaosF.markLaw f t) = 0
  rw [integral_smul, integral_sub hKi (integrable_const _), integral_const, hK]
  simp

lemma trf_row_L1 (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (ChaosF.markLaw f t)] (z : ChaosF.Phase) :
    ∫ z', ‖trfPhi f t N z z'‖ ∂(ChaosF.markLaw f t) ≤ 2 * ChaosF.charge N * trfA1 Cf cf := by
  have hgi : Integrable (fun z' : ChaosF.Phase => ‖trfK N (z.1 - z'.1)‖) (ChaosF.markLaw f t) :=
    trf_int_mark htw (((trf_K_measurable N).comp (measurable_const.sub measurable_fst)).norm) _
      (fun z' => by rw [norm_norm]; exact trfK_norm_le hN _)
  have hUi : Integrable (fun z' : ChaosF.Phase => ChaosF.charge N * (‖trfK N (z.1 - z'.1)‖ + trfA1 Cf cf))
      (ChaosF.markLaw f t) :=
    (hgi.add (integrable_const _)).const_mul _
  have h1 : ∫ z', ‖trfPhi f t N z z'‖ ∂(ChaosF.markLaw f t) ≤
      ∫ z', ChaosF.charge N * (‖trfK N (z.1 - z'.1)‖ + trfA1 Cf cf) ∂(ChaosF.markLaw f t) :=
    integral_mono_of_nonneg (ae_of_all _ fun z' => norm_nonneg _) hUi
      (ae_of_all _ fun z' => trf_Phi_norm_le T pad Cf cf f hf htw hN z z')
  have h2 : ∫ z', ChaosF.charge N * (‖trfK N (z.1 - z'.1)‖ + trfA1 Cf cf) ∂(ChaosF.markLaw f t) =
      ChaosF.charge N * ((∫ z', ‖trfK N (z.1 - z'.1)‖ ∂(ChaosF.markLaw f t)) + trfA1 Cf cf) := by
    rw [integral_const_mul, integral_add hgi (integrable_const _), integral_const]
    simp
  have h3 : ∫ z', ‖trfK N (z.1 - z'.1)‖ ∂(ChaosF.markLaw f t) ≤ trfA1 Cf cf := by
    have hmk := trfE_marg hf htw (fun y => ‖trfK N (z.1 - y)‖)
      (((trf_K_measurable N).comp (measurable_const.sub measurable_id)).norm) _
      (fun y => by rw [norm_norm]; exact trfK_norm_le hN _)
    simp only [smul_eq_mul] at hmk
    rw [hmk]
    exact trf_L1_bound T pad Cf cf f hf htw hN z.1
  have h4 : ChaosF.charge N * ((∫ z', ‖trfK N (z.1 - z'.1)‖ ∂(ChaosF.markLaw f t)) + trfA1 Cf cf) ≤
      ChaosF.charge N * (trfA1 Cf cf + trfA1 Cf cf) :=
    mul_le_mul_of_nonneg_left (by linarith) (trf_charge_nonneg hN)
  rw [h2] at h1
  calc _ ≤ _ := h1
    _ ≤ _ := h4
    _ = _ := by ring

lemma trf_col_L1 (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (ChaosF.markLaw f t)] (z' : ChaosF.Phase) :
    ∫ z, ‖trfPhi f t N z z'‖ ∂(ChaosF.markLaw f t) ≤ 2 * ChaosF.charge N * trfA1 Cf cf := by
  have hgi : Integrable (fun z : ChaosF.Phase => ‖trfK N (z.1 - z'.1)‖) (ChaosF.markLaw f t) :=
    trf_int_mark htw (((trf_K_measurable N).comp (measurable_fst.sub measurable_const)).norm) _
      (fun z => by rw [norm_norm]; exact trfK_norm_le hN _)
  have hUi : Integrable (fun z : ChaosF.Phase => ChaosF.charge N * (‖trfK N (z.1 - z'.1)‖ + trfA1 Cf cf))
      (ChaosF.markLaw f t) :=
    (hgi.add (integrable_const _)).const_mul _
  have h1 : ∫ z, ‖trfPhi f t N z z'‖ ∂(ChaosF.markLaw f t) ≤
      ∫ z, ChaosF.charge N * (‖trfK N (z.1 - z'.1)‖ + trfA1 Cf cf) ∂(ChaosF.markLaw f t) :=
    integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _) hUi
      (ae_of_all _ fun z => trf_Phi_norm_le T pad Cf cf f hf htw hN z z')
  have h2 : ∫ z, ChaosF.charge N * (‖trfK N (z.1 - z'.1)‖ + trfA1 Cf cf) ∂(ChaosF.markLaw f t) =
      ChaosF.charge N * ((∫ z, ‖trfK N (z.1 - z'.1)‖ ∂(ChaosF.markLaw f t)) + trfA1 Cf cf) := by
    rw [integral_const_mul, integral_add hgi (integrable_const _), integral_const]
    simp
  have h3 : ∫ z, ‖trfK N (z.1 - z'.1)‖ ∂(ChaosF.markLaw f t) ≤ trfA1 Cf cf := by
    have hmk := trfE_marg hf htw (fun y => ‖trfK N (y - z'.1)‖)
      (((trf_K_measurable N).comp (measurable_id.sub measurable_const)).norm) _
      (fun y => by rw [norm_norm]; exact trfK_norm_le hN _)
    simp only [smul_eq_mul] at hmk
    have hcomm : ∫ y, CoulombCutoff.spatialDensity f t y * ‖trfK N (y - z'.1)‖ =
        ∫ y, CoulombCutoff.spatialDensity f t y * ‖trfK N (z'.1 - y)‖ := by
      congr 1
      funext y
      rw [trfK_norm_comm hN]
    rw [hmk, hcomm]
    exact trf_L1_bound T pad Cf cf f hf htw hN z'.1
  have h4 : ChaosF.charge N * ((∫ z, ‖trfK N (z.1 - z'.1)‖ ∂(ChaosF.markLaw f t)) + trfA1 Cf cf) ≤
      ChaosF.charge N * (trfA1 Cf cf + trfA1 Cf cf) :=
    mul_le_mul_of_nonneg_left (by linarith) (trf_charge_nonneg hN)
  rw [h2] at h1
  calc _ ≤ _ := h1
    _ ≤ _ := h4
    _ = _ := by ring

lemma trf_gram (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (ht : t ∈ Icc 0 T) (htw : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (ChaosF.markLaw f t)] (z' z'' : ChaosF.Phase) :
    |trfG2 (ChaosF.markLaw f t) (trfPhi f t N) z' z''| ≤ trfVsq Cf cf N := by
  have hΦm := trf_Phi_meas T pad Cf cf f hf htw N
  have hsqb : ∀ w : ChaosF.Phase, Integrable (fun z => ‖trfPhi f t N z w‖ ^ 2) (ChaosF.markLaw f t) := by
    intro w
    refine trf_int_mark htw ((trf_Phi_meas_left hΦm w).norm.pow_const 2) ((2 * trfD N) ^ 2) (fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (trf_Phi_cap T pad Cf cf f hf ht hN z w) 2
  have hA := hsqb z'
  have hB := hsqb z''
  have hpt : ∀ z, |inner ℝ (trfPhi f t N z z') (trfPhi f t N z z'')| ≤
      (‖trfPhi f t N z z'‖ ^ 2 + ‖trfPhi f t N z z''‖ ^ 2) / 2 := fun z => by
    have h1 := abs_real_inner_le_norm (trfPhi f t N z z') (trfPhi f t N z z'')
    nlinarith [sq_nonneg (‖trfPhi f t N z z'‖ - ‖trfPhi f t N z z''‖)]
  unfold trfG2
  calc |∫ z, inner ℝ (trfPhi f t N z z') (trfPhi f t N z z'') ∂(ChaosF.markLaw f t)|
      ≤ ∫ z, |inner ℝ (trfPhi f t N z z') (trfPhi f t N z z'')| ∂(ChaosF.markLaw f t) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, (‖trfPhi f t N z z'‖ ^ 2 + ‖trfPhi f t N z z''‖ ^ 2) / 2 ∂(ChaosF.markLaw f t) :=
        integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) ((hA.add hB).div_const 2)
          (ae_of_all _ hpt)
    _ = ((∫ z, ‖trfPhi f t N z z'‖ ^ 2 ∂(ChaosF.markLaw f t)) +
          ∫ z, ‖trfPhi f t N z z''‖ ^ 2 ∂(ChaosF.markLaw f t)) / 2 := by
        rw [integral_div, integral_add hA hB]
    _ ≤ trfVsq Cf cf N := by
        have h1 := trf_col_sq T pad Cf cf f hf htw hN z'
        have h2 := trf_col_sq T pad Cf cf f hf htw hN z''
        linarith

lemma trf_gram1 (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (ht : t ∈ Icc 0 T) (htw : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (ChaosF.markLaw f t)] (z' : ChaosF.Phase) :
    ∫ z'', |trfG2 (ChaosF.markLaw f t) (trfPhi f t N) z' z''| ∂(ChaosF.markLaw f t) ≤
      4 * ChaosF.charge N ^ 2 * trfA1 Cf cf ^ 2 := by
  have hΦm := trf_Phi_meas T pad Cf cf f hf htw N
  have hA1 : 0 ≤ trfA1 Cf cf := by
    have := le_trans (norm_nonneg (trfM f t N 0)) (trf_M_bound T pad Cf cf f hf htw hN 0)
    exact this
  have hΦz' := trf_Phi_meas_left hΦm z'
  set μ := ChaosF.markLaw f t with hμ
  let G2 : ChaosF.Phase × ChaosF.Phase → ℝ := fun p => ‖trfPhi f t N p.1 z'‖ * ‖trfPhi f t N p.1 p.2‖
  have hG2m : Measurable G2 := (((hΦz'.comp measurable_fst).norm).mul hΦm.norm)
  have hbd : ∀ p, ‖G2 p‖ ≤ (2 * trfD N) * (2 * trfD N) := fun p => by
    have h1 := trf_Phi_cap T pad Cf cf f hf ht hN p.1 z'
    have h2 := trf_Phi_cap T pad Cf cf f hf ht hN p.1 p.2
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith [trfD_pos hN])
  have hGi : Integrable G2 (μ.prod μ) :=
    Integrable.of_bound hG2m.aestronglyMeasurable _ (ae_of_all _ hbd)
  have hsec : ∀ w : ChaosF.Phase, Integrable (fun z => G2 (z, w)) μ := fun w =>
    trf_int_mark htw ((hG2m.comp (measurable_id.prodMk measurable_const))) _
      (fun z => (hbd (z, w)))
  have hpt : ∀ z'', |trfG2 μ (trfPhi f t N) z' z''| ≤ ∫ z, G2 (z, z'') ∂μ := fun z'' => by
    unfold trfG2
    calc |∫ z, inner ℝ (trfPhi f t N z z') (trfPhi f t N z z'') ∂μ|
        ≤ ∫ z, |inner ℝ (trfPhi f t N z z') (trfPhi f t N z z'')| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ z, G2 (z, z'') ∂μ := integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) (hsec z'')
          (ae_of_all _ fun z => abs_real_inner_le_norm _ _)
  have hfi : Integrable (fun z => ‖trfPhi f t N z z'‖) μ :=
    trf_int_mark htw (hΦz'.norm) _ (fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact trf_Phi_cap T pad Cf cf f hf ht hN z z')
  calc ∫ z'', |trfG2 μ (trfPhi f t N) z' z''| ∂μ
      ≤ ∫ z'', ∫ z, G2 (z, z'') ∂μ ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hGi.integral_prod_right) (ae_of_all _ hpt)
    _ = ∫ z, ∫ z'', G2 (z, z'') ∂μ ∂μ :=
        integral_integral_swap (f := fun x y => G2 (y, x)) hGi.swap
    _ = ∫ z, ‖trfPhi f t N z z'‖ * ∫ z'', ‖trfPhi f t N z z''‖ ∂μ ∂μ := by
        congr 1
        funext z
        exact integral_const_mul (‖trfPhi f t N z z'‖) (fun z'' => ‖trfPhi f t N z z''‖)
    _ ≤ ∫ z, ‖trfPhi f t N z z'‖ * (2 * ChaosF.charge N * trfA1 Cf cf) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
          (hfi.mul_const _)
          (ae_of_all _ fun z => mul_le_mul_of_nonneg_left (trf_row_L1 T pad Cf cf f hf htw hN z) (norm_nonneg _))
    _ = (2 * ChaosF.charge N * trfA1 Cf cf) * ∫ z, ‖trfPhi f t N z z'‖ ∂μ := by
        rw [integral_mul_const, mul_comm]
    _ ≤ (2 * ChaosF.charge N * trfA1 Cf cf) * (2 * ChaosF.charge N * trfA1 Cf cf) :=
        mul_le_mul_of_nonneg_left (trf_col_L1 T pad Cf cf f hf htw hN z')
          (mul_nonneg (mul_nonneg (by norm_num) (trf_charge_nonneg hN)) hA1)
    _ = 4 * ChaosF.charge N ^ 2 * trfA1 Cf cf ^ 2 := by ring

lemma trf_numeric {N : ℕ} (hN : 1 ≤ N) (Cf cf : ℝ) :
    trfVsq Cf cf N ≤ trfCc Cf cf * (N : ℝ) ^ (-(5 / 3 : ℝ)) ∧
      4 * ChaosF.charge N ^ 2 * trfA1 Cf cf ^ 2 ≤ 8 * (trfCc Cf cf * (N : ℝ) ^ (-2 : ℝ)) := by
  obtain ⟨hq, h5, h6⟩ := trf_rates hN
  have hD0 := trfD_pos hN
  have hD1 := trfD_le_one hN
  rw [← h5, ← h6]
  have e1 : trfVsq Cf cf N = 2 * (RepulsiveChaos.rhoBound Cf cf * trfC4) * trfD N ^ 5 +
      2 * trfA1 Cf cf ^ 2 * trfD N ^ 6 := by
    unfold trfVsq
    rw [hq]
    field_simp
  have e2 : 4 * ChaosF.charge N ^ 2 * trfA1 Cf cf ^ 2 = 4 * trfA1 Cf cf ^ 2 * trfD N ^ 6 := by
    rw [hq]; ring
  have hD5 : 0 ≤ trfD N ^ 5 := by positivity
  have hD6 : trfD N ^ 6 ≤ trfD N ^ 5 := by
    have : trfD N ^ 6 = trfD N ^ 5 * trfD N := by ring
    rw [this]
    exact mul_le_of_le_one_right hD5 hD1
  have hD6' : 0 ≤ trfD N ^ 6 := by positivity
  have hcc : trfCc Cf cf * trfD N ^ 5 = 2 * |RepulsiveChaos.rhoBound Cf cf * trfC4| * trfD N ^ 5 +
      2 * trfA1 Cf cf ^ 2 * trfD N ^ 5 + trfD N ^ 5 := by
    unfold trfCc; ring
  have hcc2 : trfCc Cf cf * trfD N ^ 6 = 2 * |RepulsiveChaos.rhoBound Cf cf * trfC4| * trfD N ^ 6 +
      2 * trfA1 Cf cf ^ 2 * trfD N ^ 6 + trfD N ^ 6 := by
    unfold trfCc; ring
  constructor
  · rw [e1]
    have ha : 2 * (RepulsiveChaos.rhoBound Cf cf * trfC4) * trfD N ^ 5 ≤
        2 * |RepulsiveChaos.rhoBound Cf cf * trfC4| * trfD N ^ 5 :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self (RepulsiveChaos.rhoBound Cf cf * trfC4)]) hD5
    have hb : 2 * trfA1 Cf cf ^ 2 * trfD N ^ 6 ≤ 2 * trfA1 Cf cf ^ 2 * trfD N ^ 5 :=
      mul_le_mul_of_nonneg_left hD6 (by positivity)
    nlinarith [hcc, ha, hb, hD5]
  · rw [e2]
    have hpos : 0 ≤ (16 * |RepulsiveChaos.rhoBound Cf cf * trfC4| + 12 * trfA1 Cf cf ^ 2 + 8) * trfD N ^ 6 :=
      mul_nonneg (by positivity) hD6'
    nlinarith [hcc2, hpos]

/-- **Kernel bounds** (E1). -/
theorem trf_ker (T pad Cf cf : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ChaosF.Phase → ℝ,
    BaseData T pad Cf cf f → ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Icc 0 T,
      TrfKer (ChaosF.markLaw f t) (trfPhi f t N)
        (2 * (N : ℝ) ^ (-(1 / 3 : ℝ))) (C * (N : ℝ) ^ (-(5 / 3 : ℝ)))
        (C * (N : ℝ) ^ (-(5 / 3 : ℝ))) (C * (N : ℝ) ^ (-2 : ℝ)) := by
  refine ⟨trfCc Cf cf, ?_, ?_⟩
  · unfold trfCc
    positivity
  intro f hf N hN2 t ht
  have hN : 1 ≤ N := by omega
  have htw : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have : IsProbabilityMeasure (ChaosF.markLaw f t) :=
    (ChaosF.Tba.tba_markLaw_facts hf.toDensData t htw).1
  obtain ⟨hnum1, hnum2⟩ := trf_numeric hN Cf cf
  have hpos5 : 0 ≤ (N : ℝ) ^ (-(5 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hCc : 0 < trfCc Cf cf := by
    unfold trfCc
    positivity
  have hX := mul_nonneg hCc.le hpos5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact trf_Phi_meas T pad Cf cf f hf htw N
  · intro z z'
    exact trf_Phi_cap T pad Cf cf f hf ht hN z z'
  · intro z
    exact trf_cen T pad Cf cf f hf htw hN z
  · intro z
    exact (trf_row_sq T pad Cf cf f hf htw hN z).trans hnum1
  · intro z'
    exact (trf_col_sq T pad Cf cf f hf htw hN z').trans hnum1
  · intro z' z''
    exact (trf_gram T pad Cf cf f hf ht htw hN z' z'').trans (hnum1.trans (by linarith))
  · intro z'
    exact (trf_gram1 T pad Cf cf f hf ht htw hN z').trans hnum2

end ChaosF.Proofs
