module

public import RieszChaos.ProofsB.Lead.CltMain3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

/-- Quantitative bound for one finite `n`, with `N = n + 1` particles. -/
lemma clt_main_bound {n : ℕ} {μ : Measure X} [IsProbabilityMeasure μ] {H : X → X → ℝ}
    {L t v : ℝ} (hm : Measurable (Function.uncurry H)) (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (hv : 0 ≤ v) (hc1 : ∀ z, ∫ z', H z z' ∂μ = 0) :
    ‖(∫ Z, Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1), cltXk H k Z : ℝ) : ℂ))
        ∂(Measure.pi fun _ : Fin (n + 1) => μ))
        - ((Real.exp (-(t ^ 2 * v / 4)) : ℝ) : ℂ)‖
      ≤ 2 * (∫ Z, (∑ k : Fin (n + 1), cltVk μ H k Z - v / 2) ^ 2
            ∂(Measure.pi fun _ : Fin (n + 1) => μ))
        + Real.exp (t ^ 2 * (v / 2 + 1) / 2) * (t ^ 2 / 2 *
            (Real.sqrt (∫ Z, (∑ k : Fin (n + 1), cltVk μ H k Z - v / 2) ^ 2
              ∂(Measure.pi fun _ : Fin (n + 1) => μ))
              + (v + 1) * ∫ Z, (∑ k : Fin (n + 1), cltVk μ H k Z - v / 2) ^ 2
                ∂(Measure.pi fun _ : Fin (n + 1) => μ)))
        + Real.exp (t ^ 2 * (v / 2 + 1) / 2) * Real.exp (t ^ 2 * (v / 2 + 1) / 2) *
            (t ^ 4 / 2 * (∑ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 4
                ∂(Measure.pi fun _ : Fin (n + 1) => μ))
              + 4 * |t| ^ 3 * (∑ k : Fin (n + 1), ∫ Z, |cltXk H k Z| ^ 3
                ∂(Measure.pi fun _ : Fin (n + 1) => μ))) := by
  set P := Measure.pi fun _ : Fin (n + 1) => μ with hP
  set c : ℝ := v / 2 + 1 with hc_def
  have hc0 : 0 ≤ c := by rw [hc_def]; linarith
  have hVnn : ∀ (k : Fin (n + 1)) (Z : Fin (n + 1) → X), 0 ≤ cltVk μ H k Z :=
    fun k Z => clt_vk_nonneg H k Z
  have hXm : ∀ k : Fin (n + 1), Measurable (cltXk H k) := fun k => clt_xk_meas hm k
  have hVm : ∀ k : Fin (n + 1), Measurable (cltVk μ H k) := fun k => clt_vk_meas hm k
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  -- the total variance and its bounds
  have hVt_m : Measurable (fun Z : Fin (n + 1) → X => ∑ k : Fin (n + 1), cltVk μ H k Z) :=
    Finset.measurable_sum _ fun k _ => hVm k
  have hVt_b := clt_vt_bdd (n := n) (μ := μ) hb hL0
  have hVtc : ∀ Z : Fin (n + 1) → X,
      |(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2| ≤ ((n : ℝ) + 1) * L ^ 2 + v / 2 := fun Z => by
    have h1 := abs_le.mp (hVt_b Z)
    exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hVt0 : ∀ Z : Fin (n + 1) → X, 0 ≤ ∑ k : Fin (n + 1), cltVk μ H k Z :=
    fun Z => Finset.sum_nonneg fun k _ => hVnn k Z
  have hDint : Integrable (fun Z : Fin (n + 1) → X =>
      (∑ k : Fin (n + 1), cltVk μ H k Z - v / 2) ^ 2) P := by
    refine clt_integrable_bdd ((hVt_m.sub measurable_const).pow_const 2)
      (C := (((n : ℝ) + 1) * L ^ 2 + v / 2) ^ 2) (fun Z => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    have := pow_le_pow_left₀ (abs_nonneg _) (hVtc Z) 2
    rw [sq_abs] at this
    exact this
  -- measurability and bounds of the exponentials
  have hexp1 : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := fun x => by
    rw [Complex.norm_exp]
    simp
  have hEf_m : Measurable (fun Z : Fin (n + 1) → X =>
      Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1), cltXk H k Z : ℝ) : ℂ))) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_const.mul (Finset.measurable_sum _ fun k _ => hXm k))))
  have hES_m : Measurable (fun Z : Fin (n + 1) → X =>
      Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1),
        cltXp c (cltXk H) (cltVk μ H) k Z : ℝ) : ℂ))) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        (clt_S_meas hVm k).mul (hXm k)))))
  have hEfi : Integrable (fun Z : Fin (n + 1) → X =>
      Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1), cltXk H k Z : ℝ) : ℂ))) P :=
    clt_cint_bdd hEf_m (C := 1) (fun Z => (hexp1 _).le)
  have hESi : Integrable (fun Z : Fin (n + 1) → X =>
      Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1),
        cltXp c (cltXk H) (cltVk μ H) k Z : ℝ) : ℂ))) P :=
    clt_cint_bdd hES_m (C := 1) (fun Z => (hexp1 _).le)
  -- step 1: the full and the stopped exponentials
  have hstep1 : ‖(∫ Z, Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1), cltXk H k Z : ℝ) : ℂ)) ∂P)
      - (∫ Z, Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1),
          cltXp c (cltXk H) (cltVk μ H) k Z : ℝ) : ℂ)) ∂P)‖
      ≤ 2 * (∫ Z, (∑ k : Fin (n + 1), cltVk μ H k Z - v / 2) ^ 2 ∂P) := by
    rw [← integral_sub hEfi hESi]
    have := norm_integral_le_of_norm_le (μ := P) (hDint.const_mul 2)
      (ae_of_all _ fun Z => clt_pw_full (n := n) (μ := μ) (H := H) (v := v) t Z)
    rw [integral_const_mul] at this
    exact this
  -- the stopped product and the stopped variance
  let Q : (Fin (n + 1) → X) → ℝ := fun Z => ∑ k : Fin (n + 1), cltVp c (cltVk μ H) k Z
  have hQm : Measurable Q := Finset.measurable_sum _ fun k _ =>
    (clt_S_meas hVm k).mul (hVm k)
  have hQ0 : ∀ Z, 0 ≤ Q Z := fun Z => Finset.sum_nonneg fun k _ =>
    mul_nonneg (cltS_nonneg c _ k Z) (hVnn k Z)
  have hQc : ∀ Z, Q Z ≤ v / 2 + 1 := fun Z => by
    have h1 := (cltStop hc0 hVnn (n + 1) le_rfl Z).1
    rw [clt_ps_full] at h1
    exact h1
  have hWb : ∀ Z, ‖cltWf c t (cltXk H) (cltVk μ H) (n + 1) Z‖ ≤ Real.exp (t ^ 2 * c / 2) :=
    fun Z => cltWf_norm hc0 t hVnn (n + 1) le_rfl Z
  have hWE : ∀ Z, cltWf c t (cltXk H) (cltVk μ H) (n + 1) Z
      * ((Real.exp (-(t ^ 2 * Q Z / 2)) : ℝ) : ℂ)
      = Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1),
          cltXp c (cltXk H) (cltVk μ H) k Z : ℝ) : ℂ)) := by
    intro Z
    unfold cltWf
    rw [clt_ps_full, clt_ps_full]
    show Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1),
          cltXp c (cltXk H) (cltVk μ H) k Z : ℝ) : ℂ))
        * ((Real.exp (t ^ 2 * (∑ k : Fin (n + 1), cltVp c (cltVk μ H) k Z) / 2) : ℝ) : ℂ)
        * ((Real.exp (-(t ^ 2 * (∑ k : Fin (n + 1), cltVp c (cltVk μ H) k Z) / 2)) : ℝ) : ℂ)
        = Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1),
          cltXp c (cltXk H) (cltVk μ H) k Z : ℝ) : ℂ))
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, mul_one]
  have hlip := clt_exp_lip_abs (P := P) (E := fun Z : Fin (n + 1) → X =>
      Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1),
        cltXp c (cltXk H) (cltVk μ H) k Z : ℝ) : ℂ)))
    (W := cltWf c t (cltXk H) (cltVk μ H) (n + 1)) (Q := Q) (t := t) (v := v)
    (K := Real.exp (t ^ 2 * c / 2)) hv (Real.exp_pos _).le hES_m (fun Z => (hexp1 _).le)
    (clt_wf_meas hXm hVm (n + 1)) hWb hQm hQ0 hQc hWE
  -- step 2: the telescoping bound on the stopped product
  have htele := clt_tele_partial (μ := μ) (n := n) (c := c) (t := t) hc0 (Xf := cltXk H) (Vk := cltVk μ H)
    hXm (CX := L) hL0 (fun k Z => clt_xk_bdd hb hL0 k Z) hVm (CV := L ^ 2)
    (fun k Z => clt_vk_bdd hb hL0 k Z) (fun k Z => rfl)
    (fun k Z => clt_xk_centre hc1 hm hb hL0 k Z)
    (fun k j Z x h => clt_xk_lowk k j h Z x) (fun k j Z x h => clt_vk_lowj k j h Z x)
    (n + 1) le_rfl
  have hif : ∀ j : Fin (n + 1), ((j : ℕ) < n + 1) := fun j => j.isLt
  rw [Finset.sum_congr rfl (fun j _ => if_pos (hif j))] at htele
  rw [← hP] at htele
  have hjen : ∀ j : Fin (n + 1), ∫ Z, cltVk μ H j Z ^ 2 ∂P ≤ ∫ Z, cltXk H j Z ^ 4 ∂P :=
    fun j => clt_jensen_k hm hL0 hb j
  have hKK : (0 : ℝ) ≤ Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) := by positivity
  have hsum_le : ∑ j : Fin (n + 1), (Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
      (t ^ 4 / 2 * ∫ Z, cltVk μ H j Z ^ 2 ∂P + 4 * |t| ^ 3 * ∫ Z, |cltXk H j Z| ^ 3 ∂P))
      ≤ Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
        (t ^ 4 / 2 * ∑ j : Fin (n + 1), ∫ Z, cltXk H j Z ^ 4 ∂P
          + 4 * |t| ^ 3 * ∑ j : Fin (n + 1), ∫ Z, |cltXk H j Z| ^ 3 ∂P) := by
    calc ∑ j : Fin (n + 1), (Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
          (t ^ 4 / 2 * ∫ Z, cltVk μ H j Z ^ 2 ∂P + 4 * |t| ^ 3 * ∫ Z, |cltXk H j Z| ^ 3 ∂P))
        ≤ ∑ j : Fin (n + 1), (Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
          (t ^ 4 / 2 * ∫ Z, cltXk H j Z ^ 4 ∂P + 4 * |t| ^ 3 * ∫ Z, |cltXk H j Z| ^ 3 ∂P)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left (hjen j) (by positivity)) le_rfl) hKK
      _ = Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
        (t ^ 4 / 2 * ∑ j : Fin (n + 1), ∫ Z, cltXk H j Z ^ 4 ∂P
          + 4 * |t| ^ 3 * ∑ j : Fin (n + 1), ∫ Z, |cltXk H j Z| ^ 3 ∂P) := by
          simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have hwb := htele.trans hsum_le
  -- step 3: the variance terms
  have hgm : Measurable (fun Z : Fin (n + 1) → X =>
      (∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) := hVt_m.sub measurable_const
  have hgb : ∀ Z : Fin (n + 1) → X,
      |(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2| ≤ ((n : ℝ) + 1) * L ^ 2 + v / 2 := hVtc
  have hgi : Integrable (fun Z : Fin (n + 1) → X =>
      |(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2|) P :=
    clt_integrable_bdd (continuous_abs.measurable.comp hgm)
      (C := ((n : ℝ) + 1) * L ^ 2 + v / 2) (fun Z => by rw [abs_abs]; exact hgb Z)
  have hQ_i : Integrable (fun Z => |Q Z - v / 2|) P :=
    clt_integrable_bdd (continuous_abs.measurable.comp (hQm.sub measurable_const))
      (C := v + 1) (fun Z => by
        rw [abs_abs]
        exact abs_le.mpr ⟨by linarith [hQ0 Z], by linarith [hQc Z, hc_def]⟩)
  have hD_i : Integrable (fun Z : Fin (n + 1) → X =>
      (v + 1) * ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2) P :=
    hDint.const_mul (v + 1)
  have hpt : ∀ Z : Fin (n + 1) → X, |Q Z - v / 2| ≤
      |(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2|
        + (v + 1) * ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2 := by
    intro Z
    refine clt_Q_vs_Vt hv (hQ0 Z) (by linarith [hQc Z, hc_def]) ?_ (hVt0 Z)
    intro h
    have h' : ∑ k : Fin (n + 1), cltVk μ H k Z ≤ c := by linarith [hc_def]
    show ∑ k : Fin (n + 1), cltVp c (cltVk μ H) k Z = ∑ k : Fin (n + 1), cltVk μ H k Z
    exact Finset.sum_congr rfl fun k _ => by simp only [cltVp, clt_S_one hVnn k Z h', one_mul]
  have hL1 : ∫ Z, |Q Z - v / 2| ∂P ≤ ∫ Z, |(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2| ∂P
      + (v + 1) * ∫ Z, ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_add hgi hD_i]
    exact integral_mono hQ_i (hgi.add hD_i) (fun Z => hpt Z)
  have hsq : ∫ Z, |(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2| ∂P
      ≤ Real.sqrt (∫ Z, ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2 ∂P) := by
    have h := clt_mean_abs_sq (ν := P) hgm hgb
    calc ∫ Z, |(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2| ∂P
        = Real.sqrt ((∫ Z, |(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2| ∂P) ^ 2) :=
          (Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt h
  have hQfin : ∫ Z, |Q Z - v / 2| ∂P ≤ Real.sqrt (∫ Z, ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2 ∂P)
      + (v + 1) * ∫ Z, ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2 ∂P := by linarith
  -- step 4: assembling the three estimates
  have hC := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQfin
    (by positivity : (0 : ℝ) ≤ t ^ 2 / 2)) (Real.exp_pos (t ^ 2 * c / 2)).le
  have hsplitN := norm_sub_le_norm_sub_add_norm_sub
    (∫ Z, Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1), cltXk H k Z : ℝ) : ℂ)) ∂P)
    (∫ Z, Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1),
        cltXp c (cltXk H) (cltVk μ H) k Z : ℝ) : ℂ)) ∂P)
    ((Real.exp (-(t ^ 2 * v / 4)) : ℝ) : ℂ)
  beta_reduce at hlip
  linarith [hsplitN, hstep1, hlip, hC, hwb]

end RieszChaos.ProofsB
