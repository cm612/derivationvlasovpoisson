module

public import ChaosF.Final.Proofs.SgaRB
public import ChaosF.Final.Proofs.SgaRC

/-! # Job A-R: the remainder bound `sga_R2` (prefix `sga_`)

Pathwise: `|R_t(Z)| <= A1 + B1 S(Z) + E1 N^2` with `S(Z) = N^{-1} sum |v_i|`, from `|phi| <= K`
and the flow bound `sga_fl_bd`. Then `R^2 <= 3 (A1^2 + B1^2 S^2 + (E1 N^2)^2)`, and `int S^2 <= int |v|^2 f_0`
under `productLaw` (`sga_pi_avg`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set
open scoped ENNReal

noncomputable def sga_A1 (K T C₀ c₀ : ℝ) : ℝ := 4 * K + T * (2 * sga_aL K C₀ c₀ + K * (C₀ * sga_W c₀))

noncomputable def sga_B1 (T K : ℝ) : ℝ := T * K

noncomputable def sga_E1 (K T : ℝ) : ℝ := 3 * K * T ^ 2

theorem sga_W_nonneg (c : ℝ) : 0 ≤ sga_W c :=
  integral_nonneg fun z => by unfold sga_w; positivity

theorem sga_aL_nonneg {K C c : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) : 0 ≤ sga_aL K C c := by
  unfold sga_aL
  have hI := sga_I_nonneg c
  have h1 : 0 ≤ C * K := mul_nonneg hC hK
  have h2 : 0 ≤ K * C * sga_I c * (4 * Real.pi + sga_I c) :=
    mul_nonneg (mul_nonneg (mul_nonneg hK hC) hI) (by linarith [Real.pi_pos])
  linarith

theorem sga_phi_abs {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) : |φ t z| ≤ K := by
  have h := hφ.bounded t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h

theorem sga_sq_bd (z : Phase) : |‖z.2‖ ^ 2| ≤ (1 + ‖z.2‖) ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg z.2]

theorem sga_three_sq (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

/-- The fluctuation pairing of `phi_t` is bounded by `2K` (for `N >= 1`). -/
theorem sga_fl_phi {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) (hT : 0 < T) (hpad : 0 < pad) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (Z : Config N) : |fluctuationPairing f t (φ t) Z| ≤ 2 * K := by
  have hw := sga_win_mem hT hpad t ht
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 : |(N : ℝ)⁻¹ * ∑ i, φ t (Z i)| ≤ K := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
    calc (N : ℝ)⁻¹ * |∑ i, φ t (Z i)| ≤ (N : ℝ)⁻¹ * ∑ i, |φ t (Z i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, K :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => sga_phi_abs hφ hw (Z i)) (by positivity)
      _ = K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hI := (hf.probability t hw).1.const_mul K
  have hpt : ∀ z : Phase, ‖φ t z * f t z‖ ≤ K * f t z := by
    intro z
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf.positive t hw z).le]
    exact mul_le_mul_of_nonneg_right (sga_phi_abs hφ hw z) (hf.positive t hw z).le
  have h2 : |∫ z, φ t z * f t z| ≤ K := by
    have hle := norm_integral_le_of_norm_le hI (ae_of_all _ hpt)
    rw [MeasureTheory.integral_const_mul, (hf.probability t hw).2, mul_one] at hle
    rw [← Real.norm_eq_abs]
    exact hle
  unfold fluctuationPairing
  have e := abs_sub ((N : ℝ)⁻¹ * ∑ i, φ t (Z i)) (∫ z, φ t z * f t z)
  linarith

/-- Pathwise bound on the remainder. -/
theorem sga_rem_bd {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {β : ℝ} (hβ : BetaRange β) {T pad C₀ c₀ K : ℝ}
    {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ) (hT : 0 < T)
    (hpad : 0 < pad) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) (Z : Config N) :
    |sgaRem ζ β f φ t Z| ≤ sga_A1 K T C₀ c₀ + sga_B1 T K * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) +
      sga_E1 K T * (N : ℝ) ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have hK : 0 ≤ K := hφ.K_pos.le
  have hC : 0 ≤ C₀ := hf.C_pos.le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hFs := sga_fl_phi hf hφ hT hpad hN1 ht (particleFlow ζ β t Z)
  have hF0 := sga_fl_phi hf hφ hT hpad hN1 (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Icc 0 T) Z
  have hS0 : 0 ≤ K * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) :=
    mul_nonneg hK (mul_nonneg (inv_nonneg.2 hN0.le) (Finset.sum_nonneg fun i _ => norm_nonneg _))
  have hCfl0 : 0 ≤ 2 * sga_aL K C₀ c₀ + K * (C₀ * sga_W c₀) + K * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) +
      3 * K * (N : ℝ) ^ 2 * T := by
    have h1 := sga_aL_nonneg (c := c₀) hK hC
    have h2 : 0 ≤ K * (C₀ * sga_W c₀) := mul_nonneg hK (mul_nonneg hC (sga_W_nonneg c₀))
    have h4 : 0 ≤ 3 * K * (N : ℝ) ^ 2 * T :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) (sq_nonneg _)) hT.le
    linarith
  have hI : ‖∫ u in (0 : ℝ)..t, fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z)‖ ≤
      (2 * sga_aL K C₀ c₀ + K * (C₀ * sga_W c₀) + K * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) +
        3 * K * (N : ℝ) ^ 2 * T) * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => ?_)
    rw [Set.uIoc_of_le ht.1] at hu
    rw [Real.norm_eq_abs]
    exact sga_fl_bd hζ hβ hf hφ hT hpad hN Z ⟨hu.1.le, hu.2.trans ht.2⟩
  rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at hI
  have hmul := mul_le_mul_of_nonneg_left ht.2 hCfl0
  have hexp : (2 * sga_aL K C₀ c₀ + K * (C₀ * sga_W c₀) + K * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) +
      3 * K * (N : ℝ) ^ 2 * T) * T = (sga_A1 K T C₀ c₀ - 4 * K) +
        sga_B1 T K * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) + sga_E1 K T * (N : ℝ) ^ 2 := by
    unfold sga_A1 sga_B1 sga_E1
    ring
  have e1 := abs_sub (fluctuationPairing f t (φ t) (particleFlow ζ β t Z) -
    fluctuationPairing f 0 (φ 0) Z)
    (∫ u in (0 : ℝ)..t, fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z))
  have e2 := abs_sub (fluctuationPairing f t (φ t) (particleFlow ζ β t Z)) (fluctuationPairing f 0 (φ 0) Z)
  unfold sgaRem
  linarith [e1, e2, hI, hmul, hexp, hFs, hF0]

theorem sga_R2 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK : 0 < K) (hM : sgaFlxMain ζ β T pad C₀ c₀) :
    ∃ CR : ℝ, 0 < CR ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K φ →
      ∀ (N : ℕ) (hN : 2 ≤ N), ∀ t ∈ Icc 0 T,
        Integrable (fun Z₀ : Config N => sgaRem ζ β f φ t Z₀) (productLaw f 0 N) ∧
        Integrable (fun Z₀ : Config N => (sgaRem ζ β f φ t Z₀) ^ 2) (productLaw f 0 N) ∧
        ∫ Z₀, (sgaRem ζ β f φ t Z₀) ^ 2 ∂(productLaw f 0 N) ≤ CR * (N : ℝ) ^ 4 := by
  have hQC : 0 ≤ C₀ * sga_W c₀ := mul_nonneg hC.le (sga_W_nonneg c₀)
  have hB0 : 0 ≤ sga_A1 K T C₀ c₀ ^ 2 + sga_B1 T K ^ 2 * (C₀ * sga_W c₀) + sga_E1 K T ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hQC)) (sq_nonneg _)
  refine ⟨3 * (sga_A1 K T C₀ c₀ ^ 2 + sga_B1 T K ^ 2 * (C₀ * sga_W c₀) + sga_E1 K T ^ 2) + 1, by linarith, ?_⟩
  intro f hf φ hφ N hN t ht
  have hN1 : 1 ≤ N := by omega
  have hN0 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hw0 : (0 : ℝ) ∈ paddedWindow T pad := sga_win_mem hT hpad 0 ⟨le_rfl, hT.le⟩
  haveI hprob : IsProbabilityMeasure (productLaw f 0 N) := by
    show IsProbabilityMeasure (Measure.pi (fun _ : Fin N => volume.withDensity (fun z => ENNReal.ofReal (f 0 z))))
    haveI := sga_mu0_prob hf hT hpad
    infer_instance
  have hRm : Measurable (fun Z : Config N => sgaRem ζ β f φ t Z) :=
    sga_F_meas hζ β hf hφ hT hpad hN1 ht
  have hQI : Integrable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2) (productLaw f 0 N) :=
    (sga_pi_avg hf hT hpad hN1 (fun z : Phase => ‖z.2‖ ^ 2) (by fun_prop) sga_sq_bd).1
  have hQeq : ∫ Z : Config N, (N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 ∂(productLaw f 0 N) =
      ∫ z, ‖z.2‖ ^ 2 * f 0 z :=
    (sga_pi_avg hf hT hpad hN1 (fun z : Phase => ‖z.2‖ ^ 2) (by fun_prop) sga_sq_bd).2
  have hQint : ∫ z, ‖z.2‖ ^ 2 * f 0 z ≤ C₀ * sga_W c₀ :=
    (Real.le_norm_self _).trans (sga_mom hf hw0 (fun z : Phase => ‖z.2‖ ^ 2) (by fun_prop) sga_sq_bd).2
  have hSm : Measurable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) := by fun_prop
  have hSq : ∀ Z : Config N, ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 := fun Z =>
    sga_avg_sq_le hN1 (fun i => ‖(Z i).2‖)
  have hSI : Integrable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) (productLaw f 0 N) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hQI) hSm.aestronglyMeasurable
      (ae_of_all _ fun Z => ?_)
    have hS0 : 0 ≤ (N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖ :=
      mul_nonneg (inv_nonneg.2 (by linarith)) (Finset.sum_nonneg fun i _ => norm_nonneg _)
    rw [Real.norm_of_nonneg hS0]
    show _ ≤ 1 + (N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2
    nlinarith [hSq Z, sq_nonneg ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖ - 1 / 2)]
  have hS2I : Integrable (fun Z : Config N => ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) ^ 2) (productLaw f 0 N) := by
    refine Integrable.mono' hQI (hSm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun Z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hSq Z
  have hS2int : ∫ Z : Config N, ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) ^ 2 ∂(productLaw f 0 N) ≤ C₀ * sga_W c₀ := by
    have h := integral_mono hS2I hQI (fun Z => hSq Z)
    rw [hQeq] at h
    linarith
  have hd0 : 0 ≤ 3 * sga_B1 T K ^ 2 := by positivity
  have hpt : ∀ Z : Config N, (sgaRem ζ β f φ t Z) ^ 2 ≤
      (3 * sga_A1 K T C₀ c₀ ^ 2 + 3 * (sga_E1 K T * (N : ℝ) ^ 2) ^ 2) +
        3 * sga_B1 T K ^ 2 * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) ^ 2 := by
    intro Z
    have hb := sga_rem_bd hζ hβ hf hφ hT hpad hN ht Z
    have h0 : |sgaRem ζ β f φ t Z| ^ 2 ≤ (sga_A1 K T C₀ c₀ + sga_B1 T K * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) +
        sga_E1 K T * (N : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at h0
    have h3 := sga_three_sq (sga_A1 K T C₀ c₀) (sga_B1 T K * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖))
      (sga_E1 K T * (N : ℝ) ^ 2)
    nlinarith [h0, h3]
  have hU_int : Integrable (fun Z : Config N => (3 * sga_A1 K T C₀ c₀ ^ 2 + 3 * (sga_E1 K T * (N : ℝ) ^ 2) ^ 2) +
      3 * sga_B1 T K ^ 2 * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) ^ 2) (productLaw f 0 N) :=
    (integrable_const _).add (hS2I.const_mul _)
  have hU_eq : ∫ Z : Config N, ((3 * sga_A1 K T C₀ c₀ ^ 2 + 3 * (sga_E1 K T * (N : ℝ) ^ 2) ^ 2) +
      3 * sga_B1 T K ^ 2 * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) ^ 2) ∂(productLaw f 0 N) =
      (3 * sga_A1 K T C₀ c₀ ^ 2 + 3 * (sga_E1 K T * (N : ℝ) ^ 2) ^ 2) +
        3 * sga_B1 T K ^ 2 * ∫ Z : Config N, ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) ^ 2 ∂(productLaw f 0 N) := by
    rw [integral_add (integrable_const _) (hS2I.const_mul _), integral_const, integral_const_mul]
    simp
  have hRint2 : Integrable (fun Z : Config N => (sgaRem ζ β f φ t Z) ^ 2) (productLaw f 0 N) :=
    Integrable.mono' hU_int (hRm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun Z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt Z)
  have hgI : Integrable (fun Z : Config N => sga_A1 K T C₀ c₀ + sga_B1 T K * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) +
      sga_E1 K T * (N : ℝ) ^ 2) (productLaw f 0 N) :=
    ((integrable_const _).add (hSI.const_mul _)).add (integrable_const _)
  have hRint1 : Integrable (fun Z : Config N => sgaRem ζ β f φ t Z) (productLaw f 0 N) :=
    Integrable.mono' hgI hRm.aestronglyMeasurable
      (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact sga_rem_bd hζ hβ hf hφ hT hpad hN ht Z)
  have hR2int : ∫ Z : Config N, (sgaRem ζ β f φ t Z) ^ 2 ∂(productLaw f 0 N) ≤
      (3 * sga_A1 K T C₀ c₀ ^ 2 + 3 * (sga_E1 K T * (N : ℝ) ^ 2) ^ 2) +
        3 * sga_B1 T K ^ 2 * (C₀ * sga_W c₀) := by
    calc ∫ Z : Config N, (sgaRem ζ β f φ t Z) ^ 2 ∂(productLaw f 0 N)
        ≤ ∫ Z : Config N, ((3 * sga_A1 K T C₀ c₀ ^ 2 + 3 * (sga_E1 K T * (N : ℝ) ^ 2) ^ 2) +
            3 * sga_B1 T K ^ 2 * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) ^ 2) ∂(productLaw f 0 N) :=
          integral_mono hRint2 hU_int hpt
      _ = (3 * sga_A1 K T C₀ c₀ ^ 2 + 3 * (sga_E1 K T * (N : ℝ) ^ 2) ^ 2) +
          3 * sga_B1 T K ^ 2 * ∫ Z : Config N, ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) ^ 2 ∂(productLaw f 0 N) := hU_eq
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hS2int hd0]
  have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN0
  have hid : (sga_E1 K T * (N : ℝ) ^ 2) ^ 2 = sga_E1 K T ^ 2 * (N : ℝ) ^ 4 := by ring
  have h1 : 3 * sga_A1 K T C₀ c₀ ^ 2 ≤ 3 * sga_A1 K T C₀ c₀ ^ 2 * (N : ℝ) ^ 4 :=
    le_mul_of_one_le_right (by positivity) hN4
  have h2 : 3 * sga_B1 T K ^ 2 * (C₀ * sga_W c₀) ≤ 3 * sga_B1 T K ^ 2 * (C₀ * sga_W c₀) * (N : ℝ) ^ 4 :=
    le_mul_of_one_le_right (mul_nonneg (by positivity) hQC) hN4
  have hexp : (3 * (sga_A1 K T C₀ c₀ ^ 2 + sga_B1 T K ^ 2 * (C₀ * sga_W c₀) + sga_E1 K T ^ 2) + 1) *
      (N : ℝ) ^ 4 = 3 * sga_A1 K T C₀ c₀ ^ 2 * (N : ℝ) ^ 4 + 3 * sga_B1 T K ^ 2 * (C₀ * sga_W c₀) * (N : ℝ) ^ 4 +
        3 * sga_E1 K T ^ 2 * (N : ℝ) ^ 4 + (N : ℝ) ^ 4 := by ring
  refine ⟨hRint1, hRint2, hR2int.trans ?_⟩
  rw [hexp]
  nlinarith [h1, h2, hid, hN4]

end ChaosF.Proofs
