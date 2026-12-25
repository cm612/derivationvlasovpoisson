module

public import ChaosF.Final.Proofs.WeaC1
public import ChaosF.Final.Proofs.WeaC2
public import ChaosF.Final.Proofs.WeaC4

/-! # Part W2: `wea_rem`, the pathwise remainder `O(eps^2 + q)` (prefix `wrm_`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

theorem wrm_int_v {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : Pos => (1 + ‖v‖) * Real.exp (-(c * ‖v‖))) volume := by
  have hI : Integrable (fun v : Pos => Real.exp (-((c / 2) * ‖v‖))) volume :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm (by linarith)
  refine Integrable.mono' (hI.const_mul (1 + 2 / c)) ?_ (Filter.Eventually.of_forall fun v => ?_)
  · exact (by fun_prop : Continuous fun v : Pos => (1 + ‖v‖) * Real.exp (-(c * ‖v‖))).aestronglyMeasurable
  · have hr : 0 ≤ ‖v‖ := norm_nonneg v
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : 1 + ‖v‖ ≤ (1 + 2 / c) * Real.exp ((c / 2) * ‖v‖) := by
      have e1 := Real.add_one_le_exp ((c / 2) * ‖v‖)
      have h2 : 0 ≤ 1 + 2 / c := by positivity
      have h3 := mul_le_mul_of_nonneg_left e1 h2
      have h4 : (1 + 2 / c) * ((c / 2) * ‖v‖ + 1) = 1 + ‖v‖ + (c / 2) * ‖v‖ + 2 / c := by
        field_simp
        ring
      have h5 : 0 ≤ (c / 2) * ‖v‖ := by positivity
      have h6 : 0 < 2 / c := by positivity
      linarith
    calc (1 + ‖v‖) * Real.exp (-(c * ‖v‖))
        ≤ (1 + 2 / c) * Real.exp ((c / 2) * ‖v‖) * Real.exp (-(c * ‖v‖)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (1 + 2 / c) * Real.exp (-((c / 2) * ‖v‖)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

theorem wrm_E_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) : ‖E f t x‖ ≤ C := by
  have h := hf.field_score_derivatives t ht (x, 0) 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at h
  exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h

theorem wrm_E_meas {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Measurable (fun x : Pos => E f t x) := by
  have hG : Measurable (fun p : Pos × Pos =>
      (∫ v : Pos, f t (p.2, v)) • CoulombCutoff.coulombKernel 1 (p.1 - p.2)) :=
    ((wc2b_rho_meas hf ht).comp measurable_snd).smul (wc2_K_meas.comp (measurable_fst.sub measurable_snd))
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem wrm_tT_cont {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Continuous (fun z : Phase => timeTransport φ t z) := by
  have hS : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hD : ContinuousOn (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2))
      (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hφ.time_C1.continuousOn_fderiv_of_isOpen hS le_rfl
  have hm : MapsTo (fun z : Phase => (t, z)) univ (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun z _ => ⟨ht, mem_univ _⟩
  have h1 : Continuous (fun z : Phase => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (t, z)) :=
    continuousOn_univ.1 (hD.comp (continuous_const.prodMk continuous_id).continuousOn hm)
  have hvec : Continuous (fun z : Phase => ((1 : ℝ), (z.2, (0 : Pos)))) :=
    continuous_const.prodMk (continuous_snd.prodMk continuous_const)
  exact h1.clm_apply hvec

theorem wrm_g1_int {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Integrable (fun z : Phase => (timeTransport φ t z + inner ℝ (E f t z.1) (velocityGrad φ t z)) * f t z) := by
  have hc : 0 < c := hf.c_pos
  have hK : 0 ≤ K := hφ.K_pos.le
  have hC : 0 ≤ C := hf.C_pos.le
  have hI := wrm_int_v hc
  have hE : Integrable (fun x : Pos => Real.exp (-(c * ‖x‖))) := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hV : Integrable (fun v : Pos => (C * K) * ((1 + ‖v‖) * Real.exp (-(c * ‖v‖))) +
      (C * C * K) * Real.exp (-(c * ‖v‖))) :=
    (hI.const_mul (C * K)).add (hE.const_mul (C * C * K))
  have hBint : Integrable (fun z : Phase => Real.exp (-(c * ‖z.1‖)) * ((C * K) * ((1 + ‖z.2‖) *
      Real.exp (-(c * ‖z.2‖))) + (C * C * K) * Real.exp (-(c * ‖z.2‖)))) := by
    rw [Measure.volume_eq_prod]
    exact Integrable.mul_prod hE hV
  have hm1 : Measurable (fun z : Phase => timeTransport φ t z + inner ℝ (E f t z.1) (velocityGrad φ t z)) :=
    (wrm_tT_cont hφ ht).measurable.add
      (Measurable.inner (𝕜 := ℝ) ((wrm_E_meas hf ht).comp measurable_fst) (wc3_cont_vg hφ ht).measurable)
  refine Integrable.mono' hBint ((hm1.mul (wc3_cont_f hf ht).measurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  have hg : ‖timeTransport φ t z + inner ℝ (E f t z.1) (velocityGrad φ t z)‖ ≤ K * (1 + ‖z.2‖) + C * K := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_eq_abs]
      exact hφ.D0_bound t ht z
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul (wrm_E_bound hf ht z.1) (wcb_vel_bound hφ ht z)
        (norm_nonneg _) hC)
  have hf' := wcb_rho_pt hf ht z
  calc ‖timeTransport φ t z + inner ℝ (E f t z.1) (velocityGrad φ t z)‖ * ‖f t z‖
      ≤ (K * (1 + ‖z.2‖) + C * K) * (C * (Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖)))) :=
        mul_le_mul hg hf' (norm_nonneg _)
          (add_nonneg (mul_nonneg hK (by positivity)) (mul_nonneg hC hK))
    _ = Real.exp (-(c * ‖z.1‖)) * ((C * K) * ((1 + ‖z.2‖) * Real.exp (-(c * ‖z.2‖))) +
          (C * C * K) * Real.exp (-(c * ‖z.2‖))) := by ring

theorem wrm_conv_meas {k : Pos → Pos} (hkm : Measurable k) {J : Pos → Pos} (hJm : Measurable J) :
    Measurable (fun x : Pos => ∫ y : Pos, inner ℝ (k (x - y)) (J y)) := by
  have hG : Measurable (fun p : Pos × Pos => inner ℝ (k (p.1 - p.2)) (J p.2)) :=
    Measurable.inner (𝕜 := ℝ) (hkm.comp (measurable_fst.sub measurable_snd)) (hJm.comp measurable_snd)
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem wrm_bdd_int {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {h : Pos → ℝ} (hh : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    Integrable (fun z : Phase => h z.1 * f t z) := by
  refine Integrable.mono' ((hf.probability t ht).1.const_mul B) ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact ((hh.comp measurable_fst).mul (wc3_cont_f hf ht).measurable).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)]
    exact mul_le_mul_of_nonneg_right (hB z.1) (hf.positive t ht z).le

theorem wrm_fl_sub {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {N : ℕ} (Z : Config N) (h1 h2 : Phase → ℝ)
    (i1 : Integrable (fun z : Phase => h1 z * f t z)) (i2 : Integrable (fun z : Phase => h2 z * f t z)) :
    fluctuationPairing f t (fun z => h1 z - h2 z) Z =
      fluctuationPairing f t h1 Z - fluctuationPairing f t h2 Z := by
  unfold fluctuationPairing
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [integral_sub i1 i2]
  ring

/-- The pathwise remainder: `Rem = Ia - Ib - <nu,L> - q Q` is `O(eps^2 + q)` for every configuration `Z`. -/
theorem wea_rem (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K φ →
      ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ Z : Config N,
        abs ((N : ℝ)⁻¹ * ∑ i, (timeTransport φ t (Z i) + inner ℝ (velocityGrad φ t (Z i)) (newtonForce ζ β Z i))
          - (∫ z : Phase, (timeTransport φ t z + inner ℝ (E f t z.1) (velocityGrad φ t z)) * f t z)
          - fluctuationPairing f t (linearisedGenerator f φ t) Z - (N : ℝ)⁻¹ * weaQ ζ β f φ t Z)
          ≤ C * (coreRadius β N ^ 2 + (N : ℝ)⁻¹) := by
  obtain ⟨C2, hC2, hc2⟩ := wea_c2 ζ hζ β hβ T pad C₀ c₀ K hT hpad hK
  obtain ⟨C4, hC4, hc4⟩ := wea_c4 ζ hζ T pad C₀ c₀ K hT hpad
  refine ⟨K * C4 + 2 * C4 + C2, add_nonneg (add_nonneg (mul_nonneg hK.le hC4) (mul_nonneg two_pos.le hC4)) hC2, ?_⟩
  intro f hf φ hφ N hN t ht Z
  have hc0 : 0 < c₀ := hf.c_pos
  have htw : t ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hqN : (N : ℝ)⁻¹ * N = 1 := inv_mul_cancel₀ hNpos.ne'
  have hq2 : (N : ℝ)⁻¹ ^ 2 * N = (N : ℝ)⁻¹ := by
    rw [sq, mul_assoc, hqN, mul_one]
  have hε : 0 < coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos hNpos _
  have hε1 : coreRadius β N ≤ 1 := by
    unfold coreRadius
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith [hβ.1])
  have hI0 : 0 ≤ ∫ v : Pos, Real.exp (-(c₀ * ‖v‖)) := integral_nonneg (fun v => (Real.exp_pos _).le)
  have hM : 0 ≤ K * C₀ * (∫ v : Pos, Real.exp (-(c₀ * ‖v‖))) :=
    mul_nonneg (mul_nonneg hK.le hf.C_pos.le) hI0
  -- integrability of the three z-integrands
  have i1 := wrm_g1_int hf hφ htw
  have hKJb : ∀ x : Pos, |kernelConvolution (testCurrent f φ t) x| ≤
      (K * C₀ * (∫ v : Pos, Real.exp (-(c₀ * ‖v‖)))) * (4 * Real.pi + ∫ v : Pos, Real.exp (-(c₀ * ‖v‖))) := by
    intro x
    rw [← Real.norm_eq_abs]
    exact (wc2_kint hc0 wc2_K_meas (fun u => le_of_eq (wc2_coul_norm u)) (wc3_J_meas hf hφ htw) hM
      (fun y => wcb_J_bound hf hφ htw y) x).2
  have i2 : Integrable (fun z : Phase => kernelConvolution (testCurrent f φ t) z.1 * f t z) :=
    wrm_bdd_int hf htw (h := fun x => kernelConvolution (testCurrent f φ t) x)
      (wrm_conv_meas wc2_K_meas (wc3_J_meas hf hφ htw)) hKJb
  have i3 : Integrable (fun z : Phase => weaCutConv ζ (coreRadius β N) (testCurrent f φ t) z.1 * f t z) :=
    wrm_bdd_int hf htw (h := fun x => weaCutConv ζ (coreRadius β N) (testCurrent f φ t) x)
      (wrm_conv_meas (ChaosF.Proofs.cp_core_continuous hζ hε).measurable (wc3_J_meas hf hφ htw))
      (fun x => (hc4 f hf φ hφ (coreRadius β N) hε hε1 t ht x).2)
  -- the algebraic decomposition of the remainder
  have hc1 := wea_c1 ζ hζ β hβ T pad C₀ c₀ K f φ hf hφ t ht hN Z
  have E2 : fluctuationPairing f t (fun z => kernelConvolution (testCurrent f φ t) z.1 -
      weaCutConv ζ (coreRadius β N) (testCurrent f φ t) z.1) Z =
      fluctuationPairing f t (fun z => kernelConvolution (testCurrent f φ t) z.1) Z -
        fluctuationPairing f t (fun z => weaCutConv ζ (coreRadius β N) (testCurrent f φ t) z.1) Z :=
    wrm_fl_sub hf htw Z _ _ i2 i3
  have E3 : fluctuationPairing f t (linearisedGenerator f φ t) Z =
      fluctuationPairing f t (fun z => timeTransport φ t z + inner ℝ (E f t z.1) (velocityGrad φ t z)) Z -
        fluctuationPairing f t (fun z => kernelConvolution (testCurrent f φ t) z.1) Z :=
    wrm_fl_sub hf htw Z _ _ i1 i2
  have E4 : fluctuationPairing f t (fun z => timeTransport φ t z + inner ℝ (E f t z.1) (velocityGrad φ t z)) Z =
      (N : ℝ)⁻¹ * ∑ i, (timeTransport φ t (Z i) + inner ℝ (E f t (Z i).1) (velocityGrad φ t (Z i))) -
        ∫ z : Phase, (timeTransport φ t z + inner ℝ (E f t z.1) (velocityGrad φ t z)) * f t z := rfl
  have hEA : ∑ i : Fin N, inner ℝ (E f t (Z i).1) (velocityGrad φ t (Z i)) =
      ∑ i : Fin N, inner ℝ (velocityGrad φ t (Z i)) (E f t (Z i).1) :=
    Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  have E7 : (N : ℝ)⁻¹ * ∑ i, (timeTransport φ t (Z i) + inner ℝ (velocityGrad φ t (Z i)) (newtonForce ζ β Z i)) =
      (N : ℝ)⁻¹ * ∑ i, timeTransport φ t (Z i) + (N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (newtonForce ζ β Z i) := by
    rw [Finset.sum_add_distrib, mul_add]
  have E8 : (N : ℝ)⁻¹ * ∑ i, (timeTransport φ t (Z i) + inner ℝ (E f t (Z i).1) (velocityGrad φ t (Z i))) =
      (N : ℝ)⁻¹ * ∑ i, timeTransport φ t (Z i) + (N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (E f t (Z i).1) := by
    rw [Finset.sum_add_distrib, mul_add, hEA]
  have E9 : (N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ t (Z i))
      (newtonForce ζ β Z i - weaCutField ζ (coreRadius β N) f t (Z i).1) =
      (N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (newtonForce ζ β Z i) -
        (N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1) := by
    simp only [inner_sub_right, Finset.sum_sub_distrib, mul_sub]
  have E10 : (N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ t (Z i))
      (weaCutField ζ (coreRadius β N) f t (Z i).1 - E f t (Z i).1) =
      (N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1) -
        (N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (E f t (Z i).1) := by
    simp only [inner_sub_right, Finset.sum_sub_distrib, mul_sub]
  -- the bounds of the four pieces
  have hpt : ∀ i : Fin N, |inner ℝ (velocityGrad φ t (Z i))
      (weaCutField ζ (coreRadius β N) f t (Z i).1)| ≤ K * C4 := fun i =>
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (wcb_vel_bound hφ htw (Z i)) ((hc4 f hf φ hφ _ hε hε1 t ht _).1) (norm_nonneg _) hK.le)
  have hSA : |∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1)| ≤
      (N : ℝ) * (K * C4) := by
    calc |∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1)|
        ≤ ∑ i, |inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, K * C4 := Finset.sum_le_sum fun i _ => hpt i
      _ = (N : ℝ) * (K * C4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA : |(N : ℝ)⁻¹ ^ 2 * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1)| ≤
      (N : ℝ)⁻¹ * (K * C4) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (N : ℝ)⁻¹ ^ 2 * |∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1)|
        ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (K * C4)) := mul_le_mul_of_nonneg_left hSA (sq_nonneg _)
      _ = ((N : ℝ)⁻¹ ^ 2 * N) * (K * C4) := by ring
      _ = (N : ℝ)⁻¹ * (K * C4) := by rw [hq2]
  have hF : |fluctuationPairing f t (fun z => weaCutConv ζ (coreRadius β N) (testCurrent f φ t) z.1) Z| ≤
      2 * C4 :=
    wc2_fl_bound hf htw hN1 Z (h := fun z => weaCutConv ζ (coreRadius β N) (testCurrent f φ t) z.1)
      (fun z => (hc4 f hf φ hφ _ hε hε1 t ht z.1).2)
  have hP := hc2 f hf φ hφ N hN t ht Z
  -- the identity `Rem = -q^2 Sum A.E_eps + q Fc + P1 + P2`
  have hG : (N : ℝ)⁻¹ * ∑ i, (timeTransport φ t (Z i) + inner ℝ (velocityGrad φ t (Z i)) (newtonForce ζ β Z i))
      - (∫ z : Phase, (timeTransport φ t z + inner ℝ (E f t z.1) (velocityGrad φ t z)) * f t z)
      - fluctuationPairing f t (linearisedGenerator f φ t) Z - (N : ℝ)⁻¹ * weaQ ζ β f φ t Z =
      -((N : ℝ)⁻¹ ^ 2 * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1)) +
        (N : ℝ)⁻¹ * fluctuationPairing f t (fun z => weaCutConv ζ (coreRadius β N) (testCurrent f φ t) z.1) Z +
        (N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1 - E f t (Z i).1) +
        fluctuationPairing f t (fun z => kernelConvolution (testCurrent f φ t) z.1 -
          weaCutConv ζ (coreRadius β N) (testCurrent f φ t) z.1) Z := by
    linear_combination E7 - E3 - E4 - E8 - E2 - E9 + hc1 - E10
  have hFc : |(N : ℝ)⁻¹ * fluctuationPairing f t (fun z => weaCutConv ζ (coreRadius β N) (testCurrent f φ t) z.1) Z| ≤
      (N : ℝ)⁻¹ * (2 * C4) := by
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left hF hq
  have h4 : ∀ x y z w : ℝ, |x + y + z + w| ≤ |x| + |y| + |z| + |w| := by
    intro x y z w
    calc |x + y + z + w| ≤ |x + y + z| + |w| := abs_add_le _ _
      _ ≤ |x + y| + |z| + |w| := by gcongr; exact abs_add_le _ _
      _ ≤ |x| + |y| + |z| + |w| := by gcongr; exact abs_add_le _ _
  rw [hG]
  have hε2 : 0 ≤ coreRadius β N ^ 2 := sq_nonneg _
  have hneg := abs_neg ((N : ℝ)⁻¹ ^ 2 * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1))
  have hm1 : 0 ≤ (K * C4 + 2 * C4) * coreRadius β N ^ 2 := mul_nonneg (by positivity) hε2
  have hm2 : 0 ≤ C2 * (N : ℝ)⁻¹ := mul_nonneg hC2 hq
  have hr : |-((N : ℝ)⁻¹ ^ 2 * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1)) +
        (N : ℝ)⁻¹ * fluctuationPairing f t (fun z => weaCutConv ζ (coreRadius β N) (testCurrent f φ t) z.1) Z +
      (N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1 - E f t (Z i).1) +
      fluctuationPairing f t (fun z => kernelConvolution (testCurrent f φ t) z.1 -
          weaCutConv ζ (coreRadius β N) (testCurrent f φ t) z.1) Z| ≤
      (K * C4 + 2 * C4 + C2) * (coreRadius β N ^ 2 + (N : ℝ)⁻¹) := by
    refine (h4 _ _ _ _).trans ?_
    rw [hneg]
    nlinarith [hA, hFc, hP, hm1, hm2, hq]
  exact hr

end ChaosF
