module

public import RieszChaos.ProofsB.E4Disc.ChainingOscSq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal BigOperators
namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {X : Type*} [MeasurableSpace X]

/-- Weighted `L¹` bound for a single dyadic oscillation level. -/
theorem weighted_dyadOsc_le {N : ℕ} (hN : 3 ≤ N) {μ : Measure X}
    [IsProbabilityMeasure μ]
    {L s A d : ℝ} (hL : 0 < L) (hd : 0 < d) (hA : 0 ≤ A)
    (g : ℝ → X → X → Pos)
    (hg_meas : ∀ t, Measurable (Function.uncurry (g t)))
    {Mg : ℝ} (hMg0 : 0 ≤ Mg) (hg_bd : ∀ t x y, ‖g t x y‖ ≤ Mg)
    (hcent : ∀ t x, ∫ y, g t x y ∂μ = 0)
    (hinc : ∀ t t', s ≤ t → t ≤ t' → t' ≤ s + L →
      ∫ x : X, ∫ y : X, ‖g t' x y - g t x y‖ ^ 2 ∂μ ∂μ ≤
        (A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2)
    (h : X → X → ℝ) (hh : Measurable (Function.uncurry h))
    (hh_nonneg : ∀ x y, 0 ≤ h x y) {Mh AL : ℝ} (hMh0 : 0 ≤ Mh)
    (hh_bd : ∀ x y, h x y ≤ Mh) (hAL0 : 0 ≤ AL) (hrow : ∀ x, ∫ y, h x y ∂μ ≤ AL)
    {i k : Fin N} (hik : i ≠ k) (n : ℕ) :
    (∫⁻ W : Fin N → X,
        ENNReal.ofReal (dyadOsc (fun (W : Fin N → X) t =>
          ‖∑ j ∈ (Finset.univ.erase i).erase k, g t (W i) (W j)‖) L s n W) *
        ENNReal.ofReal (h (W i) (W k)) ∂(Measure.pi fun _ : Fin N => μ)) ≤
      ENNReal.ofReal (Real.sqrt (N : ℝ) * AL *
        (A * Real.sqrt (2 * (2 : ℝ) ^ n) *
          min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d))) := by
  classical
  let ν : Measure (Fin N → X) := Measure.pi fun _ : Fin N => μ
  haveI hν : IsProbabilityMeasure ν := by infer_instance
  let S : Finset (Fin N) := (Finset.univ.erase i).erase k
  let E : (Fin N → X) → ℝ → ℝ := fun W t =>
    ‖∑ j ∈ S, g t (W i) (W j)‖
  let w : ℝ := A * Real.sqrt (2 * (2 : ℝ) ^ n) *
    min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)
  have hw0 : 0 ≤ w := by
    have hΘ : 0 ≤ min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d) :=
      le_min (Real.sqrt_nonneg _) (div_nonneg (dyadLen_pos hL n).le (Real.sqrt_nonneg d))
    exact mul_nonneg (mul_nonneg hA (Real.sqrt_nonneg _)) hΘ
  have hEmeas : ∀ t : ℝ, Measurable (fun W : Fin N → X => E W t) := by
    intro t
    have hsum : Measurable (fun W : Fin N → X => ∑ j ∈ S, g t (W i) (W j)) := by
      refine Finset.measurable_fun_sum S (fun j _ => ?_)
      have hp : Measurable (fun W : Fin N → X => ((W i, W j) : X × X)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      simpa [Function.comp_def, Function.uncurry] using (hg_meas t).comp hp
    exact hsum.norm
  have hEbd : ∀ (W : Fin N → X) (t : ℝ), |E W t| ≤ (N : ℝ) * Mg := by
    intro W t
    rw [abs_of_nonneg (norm_nonneg _)]
    calc E W t = ‖∑ j ∈ S, g t (W i) (W j)‖ := rfl
      _ ≤ ∑ j ∈ S, ‖g t (W i) (W j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ S, Mg := Finset.sum_le_sum (fun j _ => hg_bd t _ _)
      _ = (S.card : ℝ) * Mg := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * Mg := by
          apply mul_le_mul_of_nonneg_right _ hMg0
          have hc : S.card ≤ N := by
            have h2 : S.card ≤ (Finset.univ.erase i).card := Finset.card_erase_le
            have h3 : (Finset.univ.erase i).card ≤ N := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin]
              omega
            omega
          exact_mod_cast hc
  have hosc_meas : AEMeasurable (dyadOsc E L s n) ν :=
    aemeasurable_dyadOsc (μ := ν) (E := E) (fun t => (hEmeas t).aemeasurable) L s n
  have hh_meas : Measurable (fun W : Fin N → X => h (W i) (W k)) := by
    have hp : Measurable (fun W : Fin N → X => ((W i, W k) : X × X)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    simpa [Function.comp_def, Function.uncurry] using hh.comp hp
  have hosc_bd : ∀ W : Fin N → X,
      (dyadOsc E L s n W) ^ 2 ≤ 2 * (2 : ℝ) ^ n * (2 * ((N : ℝ) * Mg)) ^ 2 := by
    intro W
    rw [dyadOsc_sq]
    calc ∑ j : Fin (2 ^ n),
          ((E W (s + (j : ℝ) * dyadLen L n + dyadLen L (n + 1)) -
              E W (s + (j : ℝ) * dyadLen L n)) ^ 2 +
            (E W (s + (j : ℝ) * dyadLen L n + 2 * dyadLen L (n + 1)) -
              E W (s + (j : ℝ) * dyadLen L n)) ^ 2)
        ≤ ∑ _j : Fin (2 ^ n), (2 * (2 * ((N : ℝ) * Mg)) ^ 2) := by
          apply Finset.sum_le_sum
          intro j _
          have h1 : |E W (s + (j : ℝ) * dyadLen L n + dyadLen L (n + 1)) -
              E W (s + (j : ℝ) * dyadLen L n)| ≤ 2 * ((N : ℝ) * Mg) := by
            calc |E W (s + (j : ℝ) * dyadLen L n + dyadLen L (n + 1)) -
                  E W (s + (j : ℝ) * dyadLen L n)|
                ≤ |E W (s + (j : ℝ) * dyadLen L n + dyadLen L (n + 1))| +
                    |E W (s + (j : ℝ) * dyadLen L n)| := abs_sub _ _
              _ ≤ (N : ℝ) * Mg + (N : ℝ) * Mg := add_le_add (hEbd W _) (hEbd W _)
              _ = 2 * ((N : ℝ) * Mg) := by ring
          have h2 : |E W (s + (j : ℝ) * dyadLen L n + 2 * dyadLen L (n + 1)) -
              E W (s + (j : ℝ) * dyadLen L n)| ≤ 2 * ((N : ℝ) * Mg) := by
            calc |E W (s + (j : ℝ) * dyadLen L n + 2 * dyadLen L (n + 1)) -
                  E W (s + (j : ℝ) * dyadLen L n)|
                ≤ |E W (s + (j : ℝ) * dyadLen L n + 2 * dyadLen L (n + 1))| +
                    |E W (s + (j : ℝ) * dyadLen L n)| := abs_sub _ _
              _ ≤ (N : ℝ) * Mg + (N : ℝ) * Mg := add_le_add (hEbd W _) (hEbd W _)
              _ = 2 * ((N : ℝ) * Mg) := by ring
          have ha := pow_le_pow_left₀ (abs_nonneg _) h1 2
          have hb := pow_le_pow_left₀ (abs_nonneg _) h2 2
          rw [sq_abs] at ha hb
          nlinarith
      _ = (2 : ℝ) ^ n * (2 * (2 * ((N : ℝ) * Mg)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ = 2 * (2 : ℝ) ^ n * (2 * ((N : ℝ) * Mg)) ^ 2 := by ring
  have hosc2_int : Integrable (fun W : Fin N → X =>
      (dyadOsc E L s n W) ^ 2 * h (W i) (W k)) ν := by
    have hm : AEMeasurable (fun W : Fin N → X =>
        (dyadOsc E L s n W) ^ 2 * h (W i) (W k)) ν :=
      (hosc_meas.pow_const 2).mul hh_meas.aemeasurable
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((2 * (2 : ℝ) ^ n * (2 * ((N : ℝ) * Mg)) ^ 2) * Mh) (Filter.Eventually.of_forall fun W => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hh_nonneg _ _))]
    exact mul_le_mul (hosc_bd W) (hh_bd _ _) (hh_nonneg _ _) (by positivity)
  have hH_int : Integrable (fun W : Fin N → X => h (W i) (W k)) ν :=
    integrable_bdd_prob hh_meas (fun W => by
      rw [abs_of_nonneg (hh_nonneg _ _)]; exact hh_bd _ _)
  have hsq_le := weighted_dyadOsc_sq_le (N := N) hN (μ := μ) hL hd hA g hg_meas
    hMg0 hg_bd hcent hinc h hh hh_nonneg hMh0 hh_bd hAL0 hrow hik n
  -- Cauchy–Schwarz
  let F : (Fin N → X) → ℝ := fun W => dyadOsc E L s n W * Real.sqrt (h (W i) (W k))
  have hsqrtH_meas : AEMeasurable (fun W : Fin N → X => Real.sqrt (h (W i) (W k))) ν :=
    Real.continuous_sqrt.measurable.comp_aemeasurable hh_meas.aemeasurable
  have hF_meas : AEMeasurable F ν :=
    hosc_meas.mul hsqrtH_meas
  have hsqF : (fun W : Fin N → X => (F W) ^ 2) =
      fun W => (dyadOsc E L s n W) ^ 2 * h (W i) (W k) := by
    funext W
    simp only [F]
    rw [mul_pow, Real.sq_sqrt (hh_nonneg _ _)]
  have hsqg : (fun W : Fin N → X => (Real.sqrt (h (W i) (W k))) ^ 2) =
      fun W => h (W i) (W k) := by
    funext W; rw [Real.sq_sqrt (hh_nonneg _ _)]
  have hF2_int : Integrable (fun W : Fin N → X => (F W) ^ 2) ν := by
    rw [hsqF]; exact hosc2_int
  have hH2_int : Integrable (fun W : Fin N → X => (Real.sqrt (h (W i) (W k))) ^ 2) ν := by
    rw [hsqg]; exact hH_int
  have hCS := real_abs_integral_mul_le_prob (μ := ν) (f := F)
    (g := fun W : Fin N → X => Real.sqrt (h (W i) (W k)))
    hF_meas hsqrtH_meas hF2_int hH2_int
  have hFg : (fun W : Fin N → X => F W * Real.sqrt (h (W i) (W k))) =
      fun W => dyadOsc E L s n W * h (W i) (W k) := by
    funext W
    simp only [F]
    rw [mul_assoc, Real.mul_self_sqrt (hh_nonneg _ _)]
  have hnonneg_prod : ∀ W : Fin N → X, 0 ≤ dyadOsc E L s n W * h (W i) (W k) :=
    fun W => mul_nonneg (dyadOsc_nonneg E L s n W) (hh_nonneg _ _)
  rw [hFg] at hCS
  rw [abs_of_nonneg (integral_nonneg hnonneg_prod)] at hCS
  have hle_sq : ∫ W : Fin N → X, (dyadOsc E L s n W) ^ 2 * h (W i) (W k) ∂ν ≤
      (N : ℝ) * AL * w ^ 2 := by
    have := hsq_le
    simpa [w, E, S, ν] using this
  have hHle : ∫ W : Fin N → X, h (W i) (W k) ∂ν ≤ AL := by
    have hFint : Integrable (Function.uncurry h) (μ.prod μ) :=
      integrable_bdd_prob hh (fun p => by
        change |h p.1 p.2| ≤ Mh
        rw [abs_of_nonneg (hh_nonneg _ _)]; exact hh_bd _ _)
    have hmarg := marginal_two_integral hik h hh hFint
    rw [show (fun W : Fin N → X => h (W i) (W k)) = fun W => h (W i) (W k) from rfl, hmarg]
    have hf_int : Integrable (fun x : X => ∫ y : X, h x y ∂μ) μ := by
      simpa [Function.uncurry] using hFint.integral_prod_left
    calc ∫ x : X, ∫ y : X, h x y ∂μ ∂μ ≤ ∫ _x : X, AL ∂μ :=
          integral_mono hf_int (integrable_const AL) (fun x => hrow x)
      _ = AL := by simp
  have h1 : Real.sqrt (∫ W : Fin N → X, (F W) ^ 2 ∂ν) ≤
      Real.sqrt ((N : ℝ) * AL * w ^ 2) := by
    rw [hsqF]; exact Real.sqrt_le_sqrt hle_sq
  have h2 : Real.sqrt (∫ W : Fin N → X, (Real.sqrt (h (W i) (W k))) ^ 2 ∂ν) ≤
      Real.sqrt AL := by
    rw [hsqg]; exact Real.sqrt_le_sqrt hHle
  have hprod : Real.sqrt ((N : ℝ) * AL * w ^ 2) * Real.sqrt AL =
      Real.sqrt (N : ℝ) * AL * w := by
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hs1 : Real.sqrt ((N : ℝ) * AL * w ^ 2) =
        Real.sqrt (N : ℝ) * Real.sqrt AL * w := by
      have e1 : (N : ℝ) * AL * w ^ 2 = ((N : ℝ) * AL) * w ^ 2 := by ring
      rw [e1, Real.sqrt_mul (by positivity : (0:ℝ) ≤ (N:ℝ)*AL),
        Real.sqrt_mul hN0, Real.sqrt_sq hw0]
    calc Real.sqrt ((N : ℝ) * AL * w ^ 2) * Real.sqrt AL
        = (Real.sqrt (N : ℝ) * Real.sqrt AL * w) * Real.sqrt AL := by rw [hs1]
      _ = Real.sqrt (N : ℝ) * (Real.sqrt AL * Real.sqrt AL) * w := by ring
      _ = Real.sqrt (N : ℝ) * AL * w := by rw [Real.mul_self_sqrt hAL0]
  have hreal : ∫ W : Fin N → X, dyadOsc E L s n W * h (W i) (W k) ∂ν ≤
      Real.sqrt (N : ℝ) * AL * w := by
    calc ∫ W : Fin N → X, dyadOsc E L s n W * h (W i) (W k) ∂ν
        ≤ Real.sqrt (∫ W : Fin N → X, (F W) ^ 2 ∂ν) *
            Real.sqrt (∫ W : Fin N → X, (Real.sqrt (h (W i) (W k))) ^ 2 ∂ν) := hCS
      _ ≤ Real.sqrt ((N : ℝ) * AL * w ^ 2) * Real.sqrt AL :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (N : ℝ) * AL * w := hprod
  -- convert to lintegral
  have hofReal : (∫⁻ W : Fin N → X,
        ENNReal.ofReal (dyadOsc E L s n W) * ENNReal.ofReal (h (W i) (W k)) ∂ν) =
      ENNReal.ofReal (∫ W : Fin N → X, dyadOsc E L s n W * h (W i) (W k) ∂ν) := by
    have hprodfun : (fun W : Fin N → X =>
        ENNReal.ofReal (dyadOsc E L s n W) * ENNReal.ofReal (h (W i) (W k))) =
        fun W => ENNReal.ofReal (dyadOsc E L s n W * h (W i) (W k)) := by
      funext W
      exact (ENNReal.ofReal_mul (dyadOsc_nonneg E L s n W)).symm
    rw [hprodfun]
    have hnonnegW : ∀ W : Fin N → X, 0 ≤ dyadOsc E L s n W * h (W i) (W k) :=
      fun W => mul_nonneg (dyadOsc_nonneg E L s n W) (hh_nonneg _ _)
    have hint : Integrable (fun W : Fin N → X =>
        dyadOsc E L s n W * h (W i) (W k)) ν := by
      have hm : AEMeasurable (fun W : Fin N → X =>
          dyadOsc E L s n W * h (W i) (W k)) ν := hosc_meas.mul hh_meas.aemeasurable
      refine Integrable.of_bound hm.aestronglyMeasurable
        ((Real.sqrt (2 * (2 : ℝ) ^ n) * (2 * ((N : ℝ) * Mg))) * Mh)
        (Filter.Eventually.of_forall fun W => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonnegW W)]
      have hosc_le : dyadOsc E L s n W ≤
          Real.sqrt (2 * (2 : ℝ) ^ n) * (2 * ((N : ℝ) * Mg)) := by
        have hsq := hosc_bd W
        have h0 : 0 ≤ dyadOsc E L s n W := dyadOsc_nonneg E L s n W
        have hrhs : 0 ≤ Real.sqrt (2 * (2 : ℝ) ^ n) * (2 * ((N : ℝ) * Mg)) := by positivity
        have hsq2 : (dyadOsc E L s n W) ^ 2 ≤
            (Real.sqrt (2 * (2 : ℝ) ^ n) * (2 * ((N : ℝ) * Mg))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          exact hsq
        have hle := Real.sqrt_le_sqrt hsq2
        rwa [Real.sqrt_sq h0, Real.sqrt_sq hrhs] at hle
      exact mul_le_mul hosc_le (hh_bd _ _) (hh_nonneg _ _) (by positivity)
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun W => hnonnegW W)).symm
  rw [hofReal]
  exact ENNReal.ofReal_le_ofReal hreal

end RieszChaos.ProofsB.E4Disc
