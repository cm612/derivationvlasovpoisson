module

public import RieszChaos.ProofsB.E4Disc.ProductCentre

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

/-- Two-coordinate marginal integral. -/
lemma marginal_two_integral {N : ℕ} {μ : Measure X} [IsProbabilityMeasure μ]
    {i k : Fin N} (hik : i ≠ k) (F : X → X → ℝ)
    (hFm : Measurable (Function.uncurry F))
    (hFint : Integrable (Function.uncurry F) (μ.prod μ)) :
    ∫ W : Fin N → X, F (W i) (W k) ∂(Measure.pi fun _ : Fin N => μ) =
      ∫ x : X, ∫ y : X, F x y ∂μ ∂μ := by
  let g : Fin 2 → Fin N := ![i, k]
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [g] at hab ⊢
    · exact hik hab
    · exact hik hab.symm
  have hm2 : Measurable (fun x : Fin 2 → X => F (x 0) (x 1)) := by
    have hp : Measurable (fun x : Fin 2 → X => ((x 0, x 1) : X × X)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    exact hFm.comp hp
  have hfun : (fun W : Fin N → X => F (W i) (W k)) =
      fun W : Fin N → X => (fun x : Fin 2 → X => F (x 0) (x 1))
        (fun t : Fin 2 => W (g t)) := by
    funext W
    simp [g]
  rw [hfun, inda_integral_marginal μ g hg (fun x : Fin 2 → X => F (x 0) (x 1)) hm2]
  have h := (measurePreserving_finTwoArrow μ).integral_comp'
    (fun p : X × X => F p.1 p.2)
  have h' : ∫ x : Fin 2 → X, F (x 0) (x 1) ∂(Measure.pi fun _ : Fin 2 => μ) =
      ∫ p : X × X, F p.1 p.2 ∂(μ.prod μ) := by
    simpa [MeasurableEquiv.finTwoArrow_apply] using h
  rw [h']
  simpa [Function.uncurry] using integral_prod (Function.uncurry F) hFint

/-- **Weighted `L¹` bound for a centred sum.** -/
theorem weighted_centred_sum_abs_le {N : ℕ} (hN : 3 ≤ N)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (A : X → X → Pos) (hA : Measurable (Function.uncurry A))
    {MA : ℝ} (hMA0 : 0 ≤ MA) (hA_bd : ∀ x y, ‖A x y‖ ≤ MA)
    (hcent : ∀ x, ∫ y, A x y ∂μ = 0)
    (h : X → X → ℝ) (hh : Measurable (Function.uncurry h))
    (hh_nonneg : ∀ x y, 0 ≤ h x y)
    {Mh AL : ℝ} (hMh0 : 0 ≤ Mh) (hh_bd : ∀ x y, h x y ≤ Mh)
    (hAL0 : 0 ≤ AL) (hrow : ∀ x, ∫ y, h x y ∂μ ≤ AL)
    {i k : Fin N} (hik : i ≠ k) :
    ∫ W : Fin N → X,
        ‖∑ j ∈ (Finset.univ.erase i).erase k, A (W i) (W j)‖ * h (W i) (W k)
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      Real.sqrt (N : ℝ) * AL *
        Real.sqrt (∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ) := by
  classical
  let ν : Measure (Fin N → X) := Measure.pi fun _ : Fin N => μ
  haveI hν : IsProbabilityMeasure ν := by infer_instance
  let S : Finset (Fin N) := (Finset.univ.erase i).erase k
  let G : (Fin N → X) → ℝ := fun W => ‖∑ j ∈ S, A (W i) (W j)‖
  let H : (Fin N → X) → ℝ := fun W => h (W i) (W k)
  have hHm : Measurable H := by
    have hp : Measurable (fun W : Fin N → X => ((W i, W k) : X × X)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    exact hh.comp hp
  have hH0 : ∀ W, 0 ≤ H W := fun W => hh_nonneg _ _
  have hHb : ∀ W, |H W| ≤ Mh := fun W => by
    rw [abs_of_nonneg (hH0 W)]
    exact hh_bd _ _
  have hH_int : Integrable H ν := integrable_bdd_prob hHm hHb
  have hRg0 : 0 ≤ ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ :=
    integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  -- the weighted square bound
  have hG2H_int : Integrable (fun W : Fin N → X => (G W) ^ 2 * H W) ν := by
    have h1 : Measurable (fun W : Fin N → X => ∑ j ∈ S, A (W i) (W j)) := by
      refine Finset.measurable_fun_sum S (fun j _ => ?_)
      have hp : Measurable (fun W : Fin N → X => ((W i, W j) : X × X)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      simpa [Function.comp_def, Function.uncurry] using hA.comp hp
    have hm : Measurable (fun W : Fin N → X => (G W) ^ 2 * H W) :=
      ((h1.norm).pow_const 2).mul hHm
    refine integrable_bdd_prob hm (C := ((N : ℝ) * MA) ^ 2 * Mh) (fun W => ?_)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hH0 W))]
    have hGb : G W ≤ (N : ℝ) * MA := by
      have h1' : ∑ j ∈ S, ‖A (W i) (W j)‖ ≤ (S.card : ℝ) * MA := by
        calc ∑ j ∈ S, ‖A (W i) (W j)‖ ≤ ∑ _j ∈ S, MA :=
              Finset.sum_le_sum (fun j _ => hA_bd _ _)
          _ = (S.card : ℝ) * MA := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.card : ℝ) ≤ (N : ℝ) := by
        have h1c : S.card ≤ N := by
          have h2 : S.card ≤ (Finset.univ.erase i).card := Finset.card_erase_le
          have h3 : (Finset.univ.erase i).card ≤ N := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin]
            omega
          omega
        exact_mod_cast h1c
      calc G W = ‖∑ j ∈ S, A (W i) (W j)‖ := rfl
        _ ≤ ∑ j ∈ S, ‖A (W i) (W j)‖ := norm_sum_le _ _
        _ ≤ (S.card : ℝ) * MA := h1'
        _ ≤ (N : ℝ) * MA := mul_le_mul_of_nonneg_right hcard hMA0
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hGb 2)
      (le_of_abs_le (hHb W)) (hH0 W) (sq_nonneg _)
  have hbase := weighted_centred_sum_sq_eq (N := N) hN (μ := μ) A hA hMA0 hA_bd
    hcent h hh (Mh := Mh) (fun x y => by
      rw [abs_of_nonneg (hh_nonneg x y)]; exact hh_bd x y) hik
  have hG2H_eq : (∫ W : Fin N → X, (G W) ^ 2 * H W ∂ν) =
      ∫ W : Fin N → X,
        ‖∑ j ∈ S, A (W i) (W j)‖ ^ 2 * h (W i) (W k) ∂ν := by
    congr 1
  have hH_le : ∫ W : Fin N → X, H W ∂ν ≤ AL := by
    have hFint : Integrable (Function.uncurry h) (μ.prod μ) :=
      integrable_bdd_prob hh (fun p => by
        change |h p.1 p.2| ≤ Mh
        rw [abs_of_nonneg (hh_nonneg _ _)]
        exact hh_bd _ _)
    rw [show H = fun W : Fin N → X => h (W i) (W k) from rfl]
    rw [marginal_two_integral hik h hh hFint]
    calc ∫ x : X, ∫ y : X, h x y ∂μ ∂μ ≤ ∫ _x : X, AL ∂μ := by
          have hf_int : Integrable (fun x : X => ∫ y : X, h x y ∂μ) μ := by
            simpa [Function.uncurry] using hFint.integral_prod_left
          exact integral_mono hf_int (integrable_const AL) (fun x => hrow x)
      _ = AL := by simp
  have hHsqrt_int : Integrable (fun W : Fin N → X => (Real.sqrt (H W)) ^ 2) ν := by
    have hm : Measurable (fun W : Fin N → X => (Real.sqrt (H W)) ^ 2) :=
      (Real.continuous_sqrt.measurable.comp hHm).pow_const 2
    have hfun : (fun W : Fin N → X => (Real.sqrt (H W)) ^ 2) = fun W => H W := by
      funext W; rw [Real.sq_sqrt (hH0 W)]
    rw [hfun]
    exact hH_int
  have hA2_meas : Measurable (fun p : X × X => ‖A p.1 p.2‖ ^ 2) := by
    have hid : Measurable (fun p : X × X => ((p.1, p.2) : X × X)) := measurable_id
    exact ((hA.comp hid).norm).pow_const 2
  have ha1_meas : Measurable (fun x : X => ∫ y : X, ‖A x y‖ ^ 2 ∂μ) :=
    hA2_meas.stronglyMeasurable.integral_prod_right'.measurable
  have ha2_meas : Measurable (fun x : X => ∫ z : X, h x z ∂μ) :=
    hh.stronglyMeasurable.integral_prod_right'.measurable
  have ha1_int : Integrable (fun x : X => ∫ y : X, ‖A x y‖ ^ 2 ∂μ) μ := by
    refine integrable_bdd_prob ha1_meas (C := MA ^ 2) (fun x => ?_)
    rw [abs_of_nonneg (integral_nonneg fun y => sq_nonneg _)]
    have hslice : Integrable (fun y : X => ‖A x y‖ ^ 2) μ := by
      have hm : Measurable (fun y : X => ‖A x y‖ ^ 2) := by
        have hp : Measurable (fun y : X => ((x, y) : X × X)) :=
          measurable_const.prodMk measurable_id
        exact ((hA.comp hp).norm).pow_const 2
      refine integrable_bdd_prob hm (C := MA ^ 2) (fun y => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hA_bd _ _) 2
    calc ∫ y : X, ‖A x y‖ ^ 2 ∂μ ≤ ∫ _y : X, MA ^ 2 ∂μ :=
          integral_mono hslice (integrable_const _)
            (fun y => pow_le_pow_left₀ (norm_nonneg _) (hA_bd _ _) 2)
      _ = MA ^ 2 := by simp
  have ha2_int : Integrable (fun x : X => ∫ z : X, h x z ∂μ) μ := by
    refine integrable_bdd_prob ha2_meas (C := Mh) (fun x => ?_)
    rw [abs_of_nonneg (integral_nonneg fun z => hh_nonneg _ _)]
    have hslice : Integrable (fun z : X => h x z) μ := by
      have hm : Measurable (fun z : X => h x z) := by
        have hp : Measurable (fun z : X => ((x, z) : X × X)) :=
          measurable_const.prodMk measurable_id
        exact hh.comp hp
      exact integrable_bdd_prob hm (fun z => by
        rw [abs_of_nonneg (hh_nonneg _ _)]
        exact hh_bd x z)
    calc ∫ z : X, h x z ∂μ ≤ ∫ _z : X, Mh ∂μ :=
          integral_mono hslice (integrable_const _) (fun z => hh_bd x z)
      _ = Mh := by simp
  have hf1_int : Integrable (fun x : X =>
      (∫ y : X, ‖A x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ)) μ := by
    refine integrable_bdd_prob (ha1_meas.mul ha2_meas) (C := MA ^ 2 * Mh) (fun x => ?_)
    rw [abs_of_nonneg (mul_nonneg (integral_nonneg fun y => sq_nonneg _)
      (integral_nonneg fun z => hh_nonneg _ _))]
    have h1 : ∫ y : X, ‖A x y‖ ^ 2 ∂μ ≤ MA ^ 2 := by
      have hslice : Integrable (fun y : X => ‖A x y‖ ^ 2) μ := by
        have hm : Measurable (fun y : X => ‖A x y‖ ^ 2) := by
          have hp : Measurable (fun y : X => ((x, y) : X × X)) :=
            measurable_const.prodMk measurable_id
          exact ((hA.comp hp).norm).pow_const 2
        refine integrable_bdd_prob hm (C := MA ^ 2) (fun y => ?_)
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hA_bd _ _) 2
      calc ∫ y : X, ‖A x y‖ ^ 2 ∂μ ≤ ∫ _y : X, MA ^ 2 ∂μ :=
            integral_mono hslice (integrable_const _)
              (fun y => pow_le_pow_left₀ (norm_nonneg _) (hA_bd _ _) 2)
        _ = MA ^ 2 := by simp
    have h2 : ∫ z : X, h x z ∂μ ≤ Mh := by
      have hslice : Integrable (fun z : X => h x z) μ := by
        have hm : Measurable (fun z : X => h x z) := by
          have hp : Measurable (fun z : X => ((x, z) : X × X)) :=
            measurable_const.prodMk measurable_id
          exact hh.comp hp
        exact integrable_bdd_prob hm (fun z => by
          rw [abs_of_nonneg (hh_nonneg _ _)]
          exact hh_bd x z)
      calc ∫ z : X, h x z ∂μ ≤ ∫ _z : X, Mh ∂μ :=
            integral_mono hslice (integrable_const _) (fun z => hh_bd x z)
        _ = Mh := by simp
    exact mul_le_mul h1 h2 (integral_nonneg fun z => hh_nonneg _ _) (sq_nonneg MA)
  have hf2_int : Integrable (fun x : X => AL * ∫ y : X, ‖A x y‖ ^ 2 ∂μ) μ :=
    ha1_int.const_mul AL
  have hpt : ∀ x : X, (∫ y : X, ‖A x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ) ≤
      AL * (∫ y : X, ‖A x y‖ ^ 2 ∂μ) := by
    intro x
    rw [mul_comm (AL : ℝ)]
    exact mul_le_mul_of_nonneg_left (hrow x) (integral_nonneg fun y => sq_nonneg _)
  have hG2H_le : ∫ W : Fin N → X, (G W) ^ 2 * H W ∂ν ≤
      (N : ℝ) * AL * ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ := by
    rw [hG2H_eq, hbase]
    have hint_le : (∫ x : X, (∫ y : X, ‖A x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ) ∂μ) ≤
        AL * ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ := by
      calc ∫ x : X, (∫ y : X, ‖A x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ) ∂μ
          ≤ ∫ x : X, AL * (∫ y : X, ‖A x y‖ ^ 2 ∂μ) ∂μ :=
            integral_mono hf1_int hf2_int hpt
        _ = AL * ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ := by
            rw [integral_const_mul]
    calc ((N : ℝ) - 2) *
          ∫ x : X, (∫ y : X, ‖A x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ) ∂μ
        ≤ ((N : ℝ) - 2) * (AL * ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ) :=
          mul_le_mul_of_nonneg_left hint_le (by
            have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
            linarith)
      _ ≤ (N : ℝ) * (AL * ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hAL0 hRg0)
          have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
          linarith
      _ = (N : ℝ) * AL * ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ := by ring
  -- Cauchy–Schwarz
  let F : (Fin N → X) → ℝ := fun W => G W * Real.sqrt (H W)
  have hGm : Measurable G := by
    have h1 : Measurable (fun W : Fin N → X => ∑ j ∈ S, A (W i) (W j)) := by
      refine Finset.measurable_fun_sum S (fun j _ => ?_)
      have hp : Measurable (fun W : Fin N → X => ((W i, W j) : X × X)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      simpa [Function.comp_def, Function.uncurry] using hA.comp hp
    exact h1.norm
  have hsqrtH_m : Measurable (fun W : Fin N → X => Real.sqrt (H W)) :=
    Real.continuous_sqrt.measurable.comp hHm
  have hF_m : Measurable F := hGm.mul hsqrtH_m
  have hF2_int : Integrable (fun W : Fin N → X => (F W) ^ 2) ν := by
    have hfun : (fun W : Fin N → X => (F W) ^ 2) = fun W => (G W) ^ 2 * H W := by
      funext W
      simp only [F]
      rw [mul_pow, Real.sq_sqrt (hH0 W)]
    rw [hfun]
    exact hG2H_int
  have hCS := real_abs_integral_mul_le_prob (μ := ν)
    (f := F) (g := fun W => Real.sqrt (H W))
    hF_m.aemeasurable hsqrtH_m.aemeasurable hF2_int hHsqrt_int
  have hFg : (fun W : Fin N → X => F W * Real.sqrt (H W)) =
      fun W => G W * H W := by
    funext W
    simp only [F]
    rw [mul_assoc, Real.mul_self_sqrt (hH0 W)]
  have hGH_nonneg : ∀ W, 0 ≤ G W * H W :=
    fun W => mul_nonneg (norm_nonneg _) (hH0 W)
  rw [hFg] at hCS
  rw [abs_of_nonneg (integral_nonneg hGH_nonneg)] at hCS
  have hsqF : (fun W : Fin N → X => (F W) ^ 2) = fun W => (G W) ^ 2 * H W := by
    funext W
    simp only [F]
    rw [mul_pow, Real.sq_sqrt (hH0 W)]
  have hsqg : (fun W : Fin N → X => (Real.sqrt (H W)) ^ 2) = fun W => H W := by
    funext W; rw [Real.sq_sqrt (hH0 W)]
  rw [hsqF, hsqg] at hCS
  have h1 : Real.sqrt (∫ W : Fin N → X, (G W) ^ 2 * H W ∂ν) ≤
      Real.sqrt ((N : ℝ) * AL * ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ) :=
    Real.sqrt_le_sqrt hG2H_le
  have h2 : Real.sqrt (∫ W : Fin N → X, H W ∂ν) ≤ Real.sqrt AL :=
    Real.sqrt_le_sqrt hH_le
  have hprod : Real.sqrt ((N : ℝ) * AL * ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ) *
      Real.sqrt AL = Real.sqrt (N : ℝ) * AL *
        Real.sqrt (∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ) := by
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hs1 : Real.sqrt ((N : ℝ) * AL * ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ) =
        Real.sqrt (N : ℝ) * Real.sqrt AL *
          Real.sqrt (∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ) := by
      rw [Real.sqrt_mul (mul_nonneg hN0 hAL0), Real.sqrt_mul hN0]
    rw [hs1]
    have hsAL : Real.sqrt AL * Real.sqrt AL = AL := Real.mul_self_sqrt hAL0
    calc (Real.sqrt (N : ℝ) * Real.sqrt AL *
            Real.sqrt (∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ)) * Real.sqrt AL
        = Real.sqrt (N : ℝ) * (Real.sqrt AL * Real.sqrt AL) *
            Real.sqrt (∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ) := by ring
      _ = Real.sqrt (N : ℝ) * AL *
            Real.sqrt (∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ) := by rw [hsAL]
  calc ∫ W : Fin N → X, G W * H W ∂ν
      ≤ Real.sqrt (∫ W : Fin N → X, (G W) ^ 2 * H W ∂ν) *
          Real.sqrt (∫ W : Fin N → X, H W ∂ν) := hCS
    _ ≤ Real.sqrt ((N : ℝ) * AL * ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ) *
          Real.sqrt AL :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (N : ℝ) * AL *
          Real.sqrt (∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ) := hprod

end RieszChaos.ProofsB.E4Disc
