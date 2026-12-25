module

public import RieszChaos.ProofsB.IndEAbs
public import RieszChaos.ProofsB.M2L2Minkowski

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

/-- **Second-moment triple decomposition.**  If `m₀` is measurable, bounded, and
centred in its second and third variables under a probability measure `μ`, then
its normalized distinct-triple sum splits into the pair projection
`q(y,z) = ∫ x, m₀(x,y,z) ∂μ` and a fully centred triple kernel.  The squared
`L²` norm of the triple sum is bounded by the sum of the residual term
`(6/N) ∫ m₀²` and the pair-projection term `2 ∫ q²`. -/
theorem inde_l2_decomp {N : ℕ} (hN : 2 ≤ N) (μ : Measure X) [IsProbabilityMeasure μ]
    (m₀ : X → X → X → ℝ) (M : ℝ)
    (hm : Measurable (fun p : X × X × X => m₀ p.1 p.2.1 p.2.2))
    (hM : ∀ x y z, |m₀ x y z| ≤ M)
    (hc1 : ∀ x z, ∫ y, m₀ x y z ∂μ = 0)
    (hc2 : ∀ x y, ∫ z, m₀ x y z ∂μ = 0) :
    ∫ W : Fin N → X, (indeA m₀ N W) ^ 2 ∂(Measure.pi fun _ : Fin N => μ) ≤
      (Real.sqrt (6 * (N : ℝ)⁻¹ *
          ∫ x : Fin 3 → X, m₀ (x 0) (x 1) (x 2) ^ 2
            ∂(Measure.pi fun _ : Fin 3 => μ)) +
        Real.sqrt (2 * ∫ p : X × X, inde_q μ m₀ p.1 p.2 ^ 2 ∂(μ.prod μ))) ^ 2 := by
  classical
  let νN : Measure (Fin N → X) := Measure.pi fun _ : Fin N => μ
  let ν3 : Measure (Fin 3 → X) := Measure.pi fun _ : Fin 3 => μ
  have hqm : Measurable (Function.uncurry (inde_q μ m₀)) := inde_q_meas μ m₀ hm
  have hqM : ∀ y z, |inde_q μ m₀ y z| ≤ M := inde_q_bdd μ m₀ M hM
  have hF1 : ∀ z, ∫ y, inde_q μ m₀ y z ∂μ = 0 := inde_F1 μ m₀ hm M hM hc1
  have hF2 : ∀ y, ∫ z, inde_q μ m₀ y z ∂μ = 0 := inde_F2 μ m₀ hm M hM hc2
  set q : X → X → ℝ := inde_q μ m₀ with hq
  set m : X → X → X → ℝ := fun x y z => m₀ x y z - q y z with hm_def
  have hmm : Measurable (fun p : X × X × X => m p.1 p.2.1 p.2.2) := by
    simp only [hm_def]
    exact hm.sub (hqm.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd)))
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
  have hc0m : ∀ y z, ∫ x, m x y z ∂μ = 0 := by
    intro y z
    simp only [hm_def]
    rw [integral_sub (inde_int_bdd μ _ (hm0x y z) M (fun x => hM x y z))
      (integrable_const _)]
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
  have hmm3 : Measurable (fun W : Fin 3 → X => m (W 0) (W 1) (W 2)) :=
    inde_meas_tri (N := 3) hmm 0 1 2
  have hqm3 : Measurable (fun W : Fin 3 → X => q (W 1) (W 2)) :=
    inde_meas_pair (N := 3) hqm 1 2
  have hfac : ∀ x y z, m₀ x y z = m x y z + q y z := fun x y z => by
    simp only [hm_def]; ring
  have hI_m2 : Integrable (fun W : Fin 3 → X => m (W 0) (W 1) (W 2) ^ 2) ν3 :=
    inde_int_bdd _ (fun W : Fin 3 → X => m (W 0) (W 1) (W 2) ^ 2)
      (hmm3.pow_const 2) ((2 * M) ^ 2)
      (fun W => inde_sq_abs_le (hmM _ _ _))
  have hI_q2_3 : Integrable (fun W : Fin 3 → X => q (W 1) (W 2) ^ 2) ν3 :=
    inde_int_bdd _ (fun W : Fin 3 → X => q (W 1) (W 2) ^ 2)
      (hqm3.pow_const 2) (M ^ 2)
      (fun W => inde_sq_abs_le (hqM _ _))
  have hI_mq : Integrable (fun W : Fin 3 → X => m (W 0) (W 1) (W 2) * q (W 1) (W 2))
      ν3 :=
    inde_int_bdd _ _ (hmm3.mul hqm3) (2 * M * M)
      (fun W => inde_mul_abs_le (hmM _ _ _) (hqM _ _))
  have hcross : ∫ W : Fin 3 → X, m (W 0) (W 1) (W 2) * q (W 1) (W 2) ∂ν3 = 0 := by
    refine inda_pi_integral_zero μ 0
      (F := fun W : Fin 3 → X => m (W 0) (W 1) (W 2) * q (W 1) (W 2))
      (hmm3.mul hqm3) hI_mq ?_
    intro W
    have e : ∀ y : X, m (Function.update W 0 y 0) (Function.update W 0 y 1)
        (Function.update W 0 y 2) * q (Function.update W 0 y 1)
          (Function.update W 0 y 2) = m y (W 1) (W 2) * q (W 1) (W 2) := by
      intro y
      simp only [Function.update_self,
        Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
    simp only [e]
    rw [integral_mul_const, hc0m, zero_mul]
  have hmarg : ∫ W : Fin 3 → X, q (W 1) (W 2) ^ 2 ∂ν3 =
      ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) := by
    have h1 := inda_integral_marginal μ (fun j : Fin 2 => (Fin.succ j : Fin 3))
      (Fin.succ_injective _) (fun x : Fin 2 → X => q (x 0) (x 1) ^ 2)
      ((inde_meas_pair (N := 2) hqm 0 1).pow_const 2)
    have h2 := inda_two_integral μ (fun p : X × X => q p.1 p.2 ^ 2)
    exact h1.trans h2
  have hsq_rel : ∫ W : Fin 3 → X, m₀ (W 0) (W 1) (W 2) ^ 2 ∂ν3 =
      ∫ W : Fin 3 → X, m (W 0) (W 1) (W 2) ^ 2 ∂ν3
        + ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) := by
    have e1 : ∫ W : Fin 3 → X, m₀ (W 0) (W 1) (W 2) ^ 2 ∂ν3 =
        ∫ W : Fin 3 → X, (m (W 0) (W 1) (W 2) ^ 2 +
            (2 * (m (W 0) (W 1) (W 2) * q (W 1) (W 2)) + q (W 1) (W 2) ^ 2))
          ∂ν3 :=
      integral_congr_ae (Eventually.of_forall fun W => by dsimp only; rw [hfac]; ring)
    have hA : Integrable (fun W : Fin 3 → X =>
        2 * (m (W 0) (W 1) (W 2) * q (W 1) (W 2))) ν3 := hI_mq.const_mul 2
    have hB : Integrable (fun W : Fin 3 → X =>
        2 * (m (W 0) (W 1) (W 2) * q (W 1) (W 2)) + q (W 1) (W 2) ^ 2) ν3 :=
      hA.add hI_q2_3
    rw [e1, integral_add hI_m2 hB, integral_add hA hI_q2_3, integral_const_mul,
      hcross, mul_zero, zero_add, hmarg]
  have hle3 : ∫ W : Fin 3 → X, m (W 0) (W 1) (W 2) ^ 2 ∂ν3 ≤
      ∫ W : Fin 3 → X, m₀ (W 0) (W 1) (W 2) ^ 2 ∂ν3 := by
    rw [hsq_rel]
    have : 0 ≤ ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) :=
      integral_nonneg fun p => sq_nonneg _
    linarith
  have hI_q2 : Integrable (fun p : X × X => q p.1 p.2 ^ 2) (μ.prod μ) :=
    inde_int_bdd _ (fun p : X × X => q p.1 p.2 ^ 2)
      (hqm.pow_const 2) (M ^ 2) (fun p => inde_sq_abs_le (hqM _ _))
  have hcL : ∀ y, ∫ x, q x y ∂μ = 0 := fun y => hF1 y
  have hcR : ∀ x, ∫ y, q x y ∂μ = 0 := fun x => hF2 x
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsplit : ∀ W : Fin N → X, indeA m₀ N W = indeA m N W + indeB q N W := by
    intro W
    have hinner : ∀ i j k : Fin N,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m₀ (W i) (W j) (W k) else 0) =
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m (W i) (W j) (W k) else 0) +
            (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q (W j) (W k) else 0) := by
      intro i j k
      rw [hfac]
      split_ifs <;> simp
    simp only [indeA, indeB, hinner, Finset.sum_add_distrib, mul_add]
  have hBT : ∀ W : Fin N → X,
      indeB q N W = ((N : ℝ)⁻¹ * ((N : ℝ) - 2)) * indeT q N W := by
    intro W
    have h := inde_sum_swap hN (fun j k => q (W j) (W k))
    unfold indeB indeT
    rw [show (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q (W j) (W k) else 0)) =
        ((N : ℝ) - 2) * ∑ j : Fin N, ∑ k : Fin N,
          (if j ≠ k then q (W j) (W k) else 0) from h]
    ring
  have hc0 : 0 ≤ (N : ℝ)⁻¹ * ((N : ℝ) - 2) :=
    mul_nonneg (inv_nonneg.2 hNpos.le) (by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
  have hc1 : ((N : ℝ)⁻¹ * ((N : ℝ) - 2)) ^ 2 ≤ 1 := by
    have hle1 : (N : ℝ)⁻¹ * ((N : ℝ) - 2) ≤ 1 := by
      rw [inv_mul_le_iff₀ hNpos]
      linarith
    nlinarith [sq_nonneg ((N : ℝ)⁻¹ * ((N : ℝ) - 2))]
  have hT_bd : ∀ W : Fin N → X, |indeT q N W| ≤ (N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * |M|) := by
    intro W
    unfold indeT
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hNpos.le)]
    exact mul_le_mul_of_nonneg_left (inde_double_bdd (fun j k => q (W j) (W k)) M
      (fun j k => hqM _ _)) (inv_nonneg.2 hNpos.le)
  have hB_bd : ∀ W : Fin N → X, |indeB q N W| ≤ (N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * |M|) := by
    intro W
    have h1 := hT_bd W
    rw [hBT W, abs_mul, abs_of_nonneg hc0]
    have hcoef_le1 : (N : ℝ)⁻¹ * ((N : ℝ) - 2) ≤ 1 := by
      rw [inv_mul_le_iff₀ hNpos]
      linarith
    calc ((N : ℝ)⁻¹ * ((N : ℝ) - 2)) * |indeT q N W|
        ≤ 1 * ((N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * |M|)) :=
          mul_le_mul hcoef_le1 h1 (abs_nonneg _) zero_le_one
      _ = (N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * |M|) := one_mul _
  have hA_bd : ∀ W : Fin N → X, |indeA m N W| ≤
      ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) ^ 3 * |2 * M|) := by
    intro W
    unfold indeA
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ)⁻¹) ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (inde_triple_bdd (fun i j k => m (W i) (W j) (W k)) (2 * M)
        (fun i j k => hmM _ _ _)) (by positivity)
  have hA_meas : Measurable (indeA m N) := inde_meas_indeA hmm
  have hB_meas : Measurable (indeB q N) := inde_meas_indeB hqm
  have hT_meas : Measurable (indeT q N) := inde_meas_indeT hqm
  have hA2_int : Integrable (fun W : Fin N → X => indeA m N W ^ 2) νN :=
    inde_int_bdd _ _ (hA_meas.pow_const 2)
      ((((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) ^ 3 * |2 * M|)) ^ 2)
      (fun W => inde_sq_abs_le (hA_bd W))
  have hT2_int : Integrable (fun W : Fin N → X => indeT q N W ^ 2) νN :=
    inde_int_bdd _ _ (hT_meas.pow_const 2)
      (((N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * |M|)) ^ 2)
      (fun W => inde_sq_abs_le (hT_bd W))
  have hB2_int : Integrable (fun W : Fin N → X => indeB q N W ^ 2) νN :=
    inde_int_bdd _ _ (hB_meas.pow_const 2)
      (((N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * |M|)) ^ 2)
      (fun W => inde_sq_abs_le (hB_bd W))
  have hA3 : ∫ W : Fin N → X, indeA m N W ^ 2 ∂νN ≤
      6 * (N : ℝ)⁻¹ * ∫ x : Fin 3 → X, m (x 0) (x 1) (x 2) ^ 2 ∂ν3 :=
    inda_A3 μ m hmm3 hI_m2 hc0m hc1m hc2m
  have hA3' : ∫ W : Fin N → X, indeA m N W ^ 2 ∂νN ≤
      6 * (N : ℝ)⁻¹ * ∫ x : Fin 3 → X, m₀ (x 0) (x 1) (x 2) ^ 2 ∂ν3 :=
    hA3.trans (mul_le_mul_of_nonneg_left hle3 (by positivity))
  have hA2 : ∫ W : Fin N → X, indeT q N W ^ 2 ∂νN ≤
      2 * ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) :=
    inda_A2 μ q hqm hI_q2 hcL hcR
  have hBT2 : ∫ W : Fin N → X, indeB q N W ^ 2 ∂νN ≤
      ∫ W : Fin N → X, indeT q N W ^ 2 ∂νN := by
    have hEq : (fun W : Fin N → X => indeB q N W ^ 2) =
        fun W => ((N : ℝ)⁻¹ * ((N : ℝ) - 2)) ^ 2 * indeT q N W ^ 2 := by
      funext W
      rw [hBT W, mul_pow]
    rw [hEq, integral_const_mul]
    have hTint_nonneg : 0 ≤ ∫ W : Fin N → X, indeT q N W ^ 2 ∂νN :=
      integral_nonneg fun W => sq_nonneg _
    nlinarith [hc1, hTint_nonneg]
  let R0 : ℝ := ∫ x : Fin 3 → X, m₀ (x 0) (x 1) (x 2) ^ 2 ∂ν3
  let Q0 : ℝ := ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ)
  have hR0_nonneg : 0 ≤ R0 := integral_nonneg fun x => sq_nonneg _
  have hQ0_nonneg : 0 ≤ Q0 := integral_nonneg fun p => sq_nonneg _
  let A : ℝ := Real.sqrt (6 * (N : ℝ)⁻¹ * R0)
  let B : ℝ := Real.sqrt (2 * Q0)
  have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  have hIA_real : ∫ W : Fin N → X, indeA m N W ^ 2 ∂νN ≤ A ^ 2 := by
    have hbase : 0 ≤ 6 * (N : ℝ)⁻¹ * R0 := by positivity
    rw [show A ^ 2 = 6 * (N : ℝ)⁻¹ * R0 by
      dsimp [A]; rw [Real.sq_sqrt hbase]]
    exact hA3'
  have hIB_real : ∫ W : Fin N → X, indeB q N W ^ 2 ∂νN ≤ B ^ 2 := by
    have hbase : 0 ≤ 2 * Q0 := by positivity
    rw [show B ^ 2 = 2 * Q0 by dsimp [B]; rw [Real.sq_sqrt hbase]]
    exact hBT2.trans hA2
  have hIA_lint : ∫⁻ W : Fin N → X, ENNReal.ofReal (|indeA m N W| ^ 2) ∂νN ≤
      ENNReal.ofReal (A ^ 2) := by
    have hsq : (fun W : Fin N → X => ENNReal.ofReal (|indeA m N W| ^ 2)) =
        fun W => ENNReal.ofReal (indeA m N W ^ 2) := by
      funext W
      rw [sq_abs]
    rw [hsq, ← ofReal_integral_eq_lintegral_ofReal hA2_int
      (Eventually.of_forall fun W => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hIA_real
  have hIB_lint : ∫⁻ W : Fin N → X, ENNReal.ofReal (|indeB q N W| ^ 2) ∂νN ≤
      ENNReal.ofReal (B ^ 2) := by
    have hsq : (fun W : Fin N → X => ENNReal.ofReal (|indeB q N W| ^ 2)) =
        fun W => ENNReal.ofReal (indeB q N W ^ 2) := by
      funext W
      rw [sq_abs]
    rw [hsq, ← ofReal_integral_eq_lintegral_ofReal hB2_int
      (Eventually.of_forall fun W => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hIB_real
  have hAB := lintegral_add_sq_le (μ := νN)
    (f := fun W : Fin N → X => |indeA m N W|)
    (g := fun W : Fin N → X => |indeB q N W|)
    (fun W => abs_nonneg _) (fun W => abs_nonneg _)
    ((continuous_abs.measurable.comp hA_meas).aemeasurable)
    ((continuous_abs.measurable.comp hB_meas).aemeasurable)
    hA_nonneg hB_nonneg hIA_lint hIB_lint
  have hA0_bd : ∀ W : Fin N → X, |indeA m₀ N W| ≤
      ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) ^ 3 * |2 * M|) := by
    intro W
    unfold indeA
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ)⁻¹) ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (inde_triple_bdd (fun i j k => m₀ (W i) (W j) (W k)) (2 * M)
        (fun i j k => by
          have h1 := hM (W i) (W j) (W k)
          have h0 : 0 ≤ M := le_trans (abs_nonneg _) h1
          nlinarith [abs_nonneg (m₀ (W i) (W j) (W k))])) (by positivity)
  have hA0_meas : Measurable (indeA m₀ N) := inde_meas_indeA hm
  have hA0_int : Integrable (fun W : Fin N → X => indeA m₀ N W ^ 2) νN :=
    inde_int_bdd _ _ (hA0_meas.pow_const 2)
      ((((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) ^ 3 * |2 * M|)) ^ 2)
      (fun W => inde_sq_abs_le (hA0_bd W))
  have hpt : ∀ W : Fin N → X,
      (indeA m₀ N W) ^ 2 ≤ (|indeA m N W| + |indeB q N W|) ^ 2 := by
    intro W
    have h := hsplit W
    have habs : |indeA m₀ N W| ≤ |indeA m N W| + |indeB q N W| := by
      rw [h]; exact abs_add_le _ _
    have h1 : 0 ≤ |indeA m₀ N W| := abs_nonneg _
    have h2 : 0 ≤ |indeA m N W| + |indeB q N W| := by positivity
    nlinarith [sq_abs (indeA m₀ N W)]
  have hmono : ∫⁻ W : Fin N → X, ENNReal.ofReal (indeA m₀ N W ^ 2) ∂νN ≤
      ∫⁻ W : Fin N → X, ENNReal.ofReal ((|indeA m N W| + |indeB q N W|) ^ 2) ∂νN :=
    lintegral_mono fun W => ENNReal.ofReal_le_ofReal (hpt W)
  have hfinal_lint : ∫⁻ W : Fin N → X, ENNReal.ofReal (indeA m₀ N W ^ 2) ∂νN ≤
      ENNReal.ofReal ((A + B) ^ 2) := hmono.trans hAB
  rw [← ofReal_integral_eq_lintegral_ofReal hA0_int
    (Eventually.of_forall fun W => sq_nonneg _)] at hfinal_lint
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (A + B))).mp hfinal_lint

end RieszChaos.ProofsB
