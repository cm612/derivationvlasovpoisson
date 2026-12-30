module

public import RieszChaos.ProofsB.IndEAbsA

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

set_option maxHeartbeats 800000 in
/-- **IND-E(a).** Abstract bound for the distinct-triple sum of a bounded centred kernel. -/
theorem inde_abs {N : ℕ} (hN : 2 ≤ N) (μ : Measure X) [IsProbabilityMeasure μ]
    (m₀ : X → X → X → ℝ) (M : ℝ)
    (hm : Measurable (fun p : X × X × X => m₀ p.1 p.2.1 p.2.2))
    (hM : ∀ x y z, |m₀ x y z| ≤ M)
    (hc1 : ∀ x z, ∫ y, m₀ x y z ∂μ = 0) (hc2 : ∀ x y, ∫ z, m₀ x y z ∂μ = 0) :
    ∫ W : Fin N → X,
        |((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then m₀ (W i) (W j) (W k) else 0|
      ∂(Measure.pi fun _ : Fin N => μ) ≤
      Real.sqrt (2 * ∫ p : X × X, inde_q μ m₀ p.1 p.2 ^ 2 ∂(μ.prod μ)) +
        Real.sqrt (6 * (N : ℝ)⁻¹ * ∫ x : Fin 3 → X, m₀ (x 0) (x 1) (x 2) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => μ)) := by
  classical
  have hqm : Measurable (Function.uncurry (inde_q μ m₀)) := inde_q_meas μ m₀ hm
  have hqM : ∀ y z, |inde_q μ m₀ y z| ≤ M := inde_q_bdd μ m₀ M hM
  have hF1 : ∀ z, ∫ y, inde_q μ m₀ y z ∂μ = 0 := inde_F1 μ m₀ hm M hM hc1
  have hF2 : ∀ y, ∫ z, inde_q μ m₀ y z ∂μ = 0 := inde_F2 μ m₀ hm M hM hc2
  set q := inde_q μ m₀ with hq
  clear_value q
  set m : X → X → X → ℝ := fun x y z => m₀ x y z - q y z with hm_def
  clear_value m
  have hmm : Measurable (fun p : X × X × X => m p.1 p.2.1 p.2.2) := by
    simp only [hm_def]
    exact hm.sub (hqm.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
  have hmM : ∀ x y z, |m x y z| ≤ 2 * M := fun x y z => by
    simp only [hm_def]
    have := abs_sub (m₀ x y z) (q y z)
    linarith [hM x y z, hqM y z]
  have hqz : ∀ z, Measurable (fun y => q y z) := fun z =>
    hqm.comp (measurable_id.prodMk measurable_const)
  have hqy : ∀ y, Measurable (fun z => q y z) := fun y =>
    hqm.comp (measurable_const.prodMk measurable_id)
  have hm0x : ∀ y z, Measurable (fun x => m₀ x y z) := fun y z =>
    hm.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hm0y : ∀ x z, Measurable (fun y => m₀ x y z) := fun x z =>
    hm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hm0z : ∀ x y, Measurable (fun z => m₀ x y z) := fun x y =>
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  -- centring of m in each variable
  have hc0m : ∀ y z, ∫ x, m x y z ∂μ = 0 := by
    intro y z
    simp only [hm_def]
    rw [integral_sub (inde_int_bdd μ _ (hm0x y z) M (fun x => hM x y z)) (integrable_const _)]
    have e : ∫ x, m₀ x y z ∂μ = q y z := by rw [hq]; rfl
    rw [e]
    simp [probReal_univ]
  have hc1m : ∀ x z, ∫ y, m x y z ∂μ = 0 := by
    intro x z
    simp only [hm_def]
    rw [integral_sub (inde_int_bdd μ _ (hm0y x z) M (fun y => hM x y z))
      (inde_int_bdd μ _ (hqz z) M (fun y => hqM y z)), hc1 x z, hF1 z]
    simp
  have hc2m : ∀ x y, ∫ z, m x y z ∂μ = 0 := by
    intro x y
    simp only [hm_def]
    rw [integral_sub (inde_int_bdd μ _ (hm0z x y) M (fun z => hM x y z))
      (inde_int_bdd μ _ (hqy y) M (fun z => hqM y z)), hc2 x y, hF2 y]
    simp
  -- Fin 3 facts
  have hmm3 : Measurable (fun W : Fin 3 → X => m (W 0) (W 1) (W 2)) :=
    inde_meas_tri (N := 3) hmm 0 1 2
  have hqm3 : Measurable (fun W : Fin 3 → X => q (W 1) (W 2)) :=
    inde_meas_pair (N := 3) hqm 1 2
  have hfac : ∀ x y z, m₀ x y z = m x y z + q y z := fun x y z => by
    simp only [hm_def]; ring
  have hI_m2 : Integrable (fun W : Fin 3 → X => m (W 0) (W 1) (W 2) ^ 2)
      (Measure.pi fun _ : Fin 3 => μ) :=
    inde_int_bdd _ (fun W : Fin 3 → X => m (W 0) (W 1) (W 2) ^ 2) (hmm3.pow_const 2) ((2 * M) ^ 2)
      (fun W => inde_sq_abs_le (hmM _ _ _))
  have hI_q2 : Integrable (fun W : Fin 3 → X => q (W 1) (W 2) ^ 2)
      (Measure.pi fun _ : Fin 3 => μ) :=
    inde_int_bdd _ (fun W : Fin 3 → X => q (W 1) (W 2) ^ 2) (hqm3.pow_const 2) (M ^ 2)
      (fun W => inde_sq_abs_le (hqM _ _))
  have hI_mq : Integrable (fun W : Fin 3 → X => m (W 0) (W 1) (W 2) * q (W 1) (W 2))
      (Measure.pi fun _ : Fin 3 => μ) :=
    inde_int_bdd _ _ (hmm3.mul hqm3) (2 * M * M)
      (fun W => inde_mul_abs_le (hmM _ _ _) (hqM _ _))
  -- the cross term vanishes: m is centred in its first slot
  have hcross : ∫ W : Fin 3 → X, m (W 0) (W 1) (W 2) * q (W 1) (W 2)
      ∂(Measure.pi fun _ : Fin 3 => μ) = 0 := by
    refine inda_pi_integral_zero μ 0
      (F := fun W : Fin 3 → X => m (W 0) (W 1) (W 2) * q (W 1) (W 2)) (hmm3.mul hqm3) hI_mq ?_
    intro W
    have e : ∀ y : X, m (Function.update W 0 y 0) (Function.update W 0 y 1)
        (Function.update W 0 y 2) * q (Function.update W 0 y 1) (Function.update W 0 y 2)
        = m y (W 1) (W 2) * q (W 1) (W 2) := by
      intro y
      simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
    simp only [e]
    rw [integral_mul_const, hc0m, zero_mul]
  -- the marginal of q(W 1, W 2)^2 on Fin 3 is the product law of μ ⊗ μ
  have hmarg : ∫ W : Fin 3 → X, q (W 1) (W 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ)
      = ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) := by
    have h1 := inda_integral_marginal μ (fun j : Fin 2 => (Fin.succ j : Fin 3))
      (Fin.succ_injective _) (fun x : Fin 2 → X => q (x 0) (x 1) ^ 2)
      ((inde_meas_pair (N := 2) hqm 0 1).pow_const 2)
    have h2 := inda_two_integral μ (fun p : X × X => q p.1 p.2 ^ 2)
    exact h1.trans h2
  -- ∫ m₀² = ∫ m² + ∫ q² on Fin 3
  have hsq_rel : ∫ W : Fin 3 → X, m₀ (W 0) (W 1) (W 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ)
      = ∫ W : Fin 3 → X, m (W 0) (W 1) (W 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ)
        + ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) := by
    have e1 : ∫ W : Fin 3 → X, m₀ (W 0) (W 1) (W 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ)
        = ∫ W : Fin 3 → X, (m (W 0) (W 1) (W 2) ^ 2
            + (2 * (m (W 0) (W 1) (W 2) * q (W 1) (W 2)) + q (W 1) (W 2) ^ 2))
          ∂(Measure.pi fun _ : Fin 3 => μ) :=
      integral_congr_ae (Eventually.of_forall fun W => by dsimp only; rw [hfac]; ring)
    have hA : Integrable (fun W : Fin 3 → X => 2 * (m (W 0) (W 1) (W 2) * q (W 1) (W 2)))
        (Measure.pi fun _ : Fin 3 => μ) := hI_mq.const_mul 2
    have hB : Integrable (fun W : Fin 3 → X =>
        2 * (m (W 0) (W 1) (W 2) * q (W 1) (W 2)) + q (W 1) (W 2) ^ 2)
        (Measure.pi fun _ : Fin 3 => μ) := hA.add hI_q2
    rw [e1, integral_add hI_m2 hB, integral_add hA hI_q2, integral_const_mul, hcross, mul_zero,
      zero_add, hmarg]
  have hle3 : ∫ W : Fin 3 → X, m (W 0) (W 1) (W 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ)
      ≤ ∫ x : Fin 3 → X, m₀ (x 0) (x 1) (x 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ) := by
    rw [hsq_rel]
    have : 0 ≤ ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) := integral_nonneg fun p => sq_nonneg _
    linarith
  -- pair integrability
  have hI_q2N : Integrable (fun p : X × X => q p.1 p.2 ^ 2) (μ.prod μ) :=
    inde_int_bdd _ (fun p : X × X => q p.1 p.2 ^ 2) (hqm.pow_const 2) (M ^ 2)
      (fun p => inde_sq_abs_le (hqM _ _))
  have hcL : ∀ y, ∫ x, q x y ∂μ = 0 := fun y => hF1 y
  have hcR : ∀ x, ∫ y, q x y ∂μ = 0 := fun x => hF2 x
  -- Fin N level
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hsplit : ∀ W : Fin N → X, ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m₀ (W i) (W j) (W k) else 0)
      = indeA m N W + indeB q N W := by
    intro W
    have e : ∀ i j k : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m₀ (W i) (W j) (W k) else 0)
        = (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m (W i) (W j) (W k) else 0)
          + (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q (W j) (W k) else 0) := by
      intro i j k
      split_ifs
      · exact hfac _ _ _
      · simp
    simp only [indeA, indeB, e, Finset.sum_add_distrib, mul_add]
  have hBT : ∀ W : Fin N → X, indeB q N W = ((N : ℝ)⁻¹ * ((N : ℝ) - 2)) * indeT q N W := by
    intro W
    have h := inde_sum_swap hN (fun j k => q (W j) (W k))
    unfold indeB indeT
    rw [h]
    ring
  have hc0 : 0 ≤ (N : ℝ)⁻¹ * ((N : ℝ) - 2) :=
    mul_nonneg (inv_nonneg.2 hNpos.le) (by linarith)
  have hc1 : (N : ℝ)⁻¹ * ((N : ℝ) - 2) ≤ 1 := by
    rw [inv_mul_le_iff₀ hNpos]
    linarith
  have hT_bd : ∀ W : Fin N → X, |indeT q N W| ≤ (N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * |M|) := by
    intro W
    unfold indeT
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hNpos.le)]
    exact mul_le_mul_of_nonneg_left (inde_double_bdd (fun j k => q (W j) (W k)) M
      (fun j k => hqM _ _)) (inv_nonneg.2 hNpos.le)
  have hB_bd : ∀ W : Fin N → X, |indeB q N W| ≤ (N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * |M|) := by
    intro W
    have h1 := hT_bd W
    have h2 := abs_nonneg (indeT q N W)
    rw [hBT W, abs_mul, abs_of_nonneg hc0]
    nlinarith
  have hA_bd : ∀ W : Fin N → X, |indeA m N W| ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) ^ 3 * |2 * M|) := by
    intro W
    unfold indeA
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ)⁻¹) ^ 2)]
    exact mul_le_mul_of_nonneg_left (inde_triple_bdd (fun i j k => m (W i) (W j) (W k)) (2 * M)
      (fun i j k => hmM _ _ _)) (by positivity)
  have hA_meas : Measurable (indeA m N) := inde_meas_indeA hmm
  have hB_meas : Measurable (indeB q N) := inde_meas_indeB hqm
  have hT_meas : Measurable (indeT q N) := inde_meas_indeT hqm
  -- integrability of the Fin N quantities
  have hA_int : Integrable (fun W : Fin N → X => indeA m N W ^ 2) (Measure.pi fun _ : Fin N => μ) :=
    inde_int_bdd _ _ (hA_meas.pow_const 2) ((((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) ^ 3 * |2 * M|)) ^ 2)
      (fun W => inde_sq_abs_le (hA_bd W))
  have hA_abs : Integrable (fun W : Fin N → X => |indeA m N W|) (Measure.pi fun _ : Fin N => μ) :=
    inde_int_bdd _ _ (continuous_abs.measurable.comp hA_meas)
      (((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) ^ 3 * |2 * M|)) (fun W => by rw [abs_abs]; exact hA_bd W)
  have hB_abs : Integrable (fun W : Fin N → X => |indeB q N W|) (Measure.pi fun _ : Fin N => μ) :=
    inde_int_bdd _ _ (continuous_abs.measurable.comp hB_meas)
      ((N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * |M|)) (fun W => by rw [abs_abs]; exact hB_bd W)
  have hT2 : Integrable (fun W : Fin N → X => indeT q N W ^ 2) (Measure.pi fun _ : Fin N => μ) :=
    inde_int_bdd _ _ (hT_meas.pow_const 2) (((N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * |M|)) ^ 2)
      (fun W => inde_sq_abs_le (hT_bd W))
  have hB2 : Integrable (fun W : Fin N → X => indeB q N W ^ 2) (Measure.pi fun _ : Fin N => μ) :=
    inde_int_bdd _ _ (hB_meas.pow_const 2) (((N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * |M|)) ^ 2)
      (fun W => inde_sq_abs_le (hB_bd W))
  -- the L² bounds
  have hA3 : ∫ W : Fin N → X, indeA m N W ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 6 * (N : ℝ)⁻¹ * ∫ x : Fin 3 → X, m (x 0) (x 1) (x 2) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => μ) :=
    inda_A3 μ m hmm3 hI_m2 hc0m hc1m hc2m
  have hA3' : ∫ W : Fin N → X, indeA m N W ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 6 * (N : ℝ)⁻¹ * ∫ x : Fin 3 → X, m₀ (x 0) (x 1) (x 2) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => μ) :=
    hA3.trans (mul_le_mul_of_nonneg_left hle3 (by positivity))
  have hA2 : ∫ W : Fin N → X, indeT q N W ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 2 * ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) :=
    inda_A2 μ q hqm hI_q2N hcL hcR
  have hc2 : ((N : ℝ)⁻¹ * ((N : ℝ) - 2)) ^ 2 ≤ 1 := by nlinarith
  have hBT2 : ∫ W : Fin N → X, indeB q N W ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∫ W : Fin N → X, indeT q N W ^ 2 ∂(Measure.pi fun _ : Fin N => μ) := by
    refine integral_mono hB2 hT2 (fun W => ?_)
    rw [hBT W]
    calc (((N : ℝ)⁻¹ * ((N : ℝ) - 2)) * indeT q N W) ^ 2
        = ((N : ℝ)⁻¹ * ((N : ℝ) - 2)) ^ 2 * indeT q N W ^ 2 := by ring
      _ ≤ 1 * indeT q N W ^ 2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
      _ = indeT q N W ^ 2 := one_mul _
  -- splitting and the L¹ bounds
  have hF_le : ∫ W : Fin N → X, |((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m₀ (W i) (W j) (W k) else 0)|
        ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∫ W : Fin N → X, |indeA m N W| ∂(Measure.pi fun _ : Fin N => μ)
        + ∫ W : Fin N → X, |indeB q N W| ∂(Measure.pi fun _ : Fin N => μ) := by
    rw [← integral_add hA_abs hB_abs]
    refine integral_mono_of_nonneg (Eventually.of_forall fun W => abs_nonneg _)
      (hA_abs.add hB_abs) (Eventually.of_forall fun W => ?_)
    dsimp only
    rw [hsplit W]
    exact abs_add_le _ _
  have hL1A := inde_L1_le_sqrt (Measure.pi fun _ : Fin N => μ) (indeA m N) hA_meas hA_int
  have hL1B := inde_L1_le_sqrt (Measure.pi fun _ : Fin N => μ) (indeB q N) hB_meas hB2
  have hsA := hL1A.trans (Real.sqrt_le_sqrt hA3')
  have hsB := hL1B.trans (Real.sqrt_le_sqrt (hBT2.trans hA2))
  linarith [hF_le, hsA, hsB]

end RieszChaos.ProofsB
