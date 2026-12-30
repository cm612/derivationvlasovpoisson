module

public import RieszChaos.ProofsB.Lead.CltMain7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

theorem lead_degenerate_pair_clt {μ : Measure Phase} [IsProbabilityMeasure μ]
    (H : ℕ → Phase → Phase → ℝ) (L : ℕ → ℝ) (v R : ℝ)
    (hm : ∀ N, Measurable (Function.uncurry (H N))) (hs : ∀ N x y, H N x y = H N y x)
    (hc : ∀ N, IsSeparatelyCentredKernel μ (H N))
    (hb : ∀ N x y, |H N x y| ≤ L N) (hrow : ∀ᶠ N in atTop, ∀ x, ∫ y, H N x y ^ 2 ∂μ ≤ R)
    (hHS : Tendsto (fun N => ∫ x, ∫ y, H N x y ^ 2 ∂μ ∂μ) atTop (𝓝 v))
    (hG : Tendsto (fun N => ∫ x, ∫ y, (∫ w, H N x w * H N w y ∂μ) ^ 2 ∂μ ∂μ) atTop (𝓝 0))
    (hL : Tendsto (fun N => L N ^ 2 / N) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun N => ∫ Z, Complex.exp (Complex.I * t * pairKernelAverage (H N) Z)
        ∂(Measure.pi fun _ : Fin N => μ))
      atTop (𝓝 (Complex.exp (-(t ^ 2 * v / 4)))) := by
  have hL0 : ∀ N, 0 ≤ L N := fun N => (abs_nonneg _).trans (hb N 0 0)
  have hv : 0 ≤ v := ge_of_tendsto hHS
    (Filter.Eventually.of_forall fun N => integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _)
  -- the shifted sequences
  have hrowS : ∀ᶠ n in atTop, ∀ x, ∫ y, H (n + 1) x y ^ 2 ∂μ ≤ R :=
    (tendsto_add_atTop_nat 1).eventually hrow
  have hHS' : Tendsto (fun n => ∫ x, ∫ y, H (n + 1) x y ^ 2 ∂μ ∂μ) atTop (𝓝 v) :=
    (tendsto_add_atTop_iff_nat 1).mpr hHS
  have hG' : Tendsto (fun n => ∫ x, ∫ y, (∫ w, H (n + 1) x w * H (n + 1) w y ∂μ) ^ 2 ∂μ ∂μ)
      atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mpr hG
  have hL' : Tendsto (fun n : ℕ => L (n + 1) ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    refine Filter.Tendsto.congr (fun n => ?_) ((tendsto_add_atTop_iff_nat 1).mpr hL)
    push_cast
    ring
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    Filter.Tendsto.congr (fun n => one_div _) tendsto_one_div_add_atTop_nhds_zero_nat
  have hR : Tendsto (fun n : ℕ => R ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R ^ 2)
    rw [mul_zero] at this
    exact Filter.Tendsto.congr (fun n => by ring) this
  have hR3 : Tendsto (fun n : ℕ => 3 * R ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 * R ^ 2)
    rw [mul_zero] at this
    exact Filter.Tendsto.congr (fun n => by ring) this
  -- the centred pair term
  have hG2 : ∀ N, cltG2 μ (H N) = ∫ x, ∫ y, (∫ w, H N x w * H N w y ∂μ) ^ 2 ∂μ ∂μ := by
    intro N
    simp only [cltG2, clt_cltG_alt (hs N)]
  have hcW : Tendsto (fun n : ℕ => cltG2 μ (H (n + 1))) atTop (𝓝 0) :=
    Filter.Tendsto.congr (fun n => (hG2 (n + 1)).symm) hG'
  -- the diagonal term
  have hVN : Tendsto (fun n : ℕ => cltVN μ (H (n + 1))) atTop (𝓝 v) :=
    Filter.Tendsto.congr (fun n => (clt_cltVN_alt (μ := μ) (H := H (n + 1))).symm) hHS'
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at this
    refine Filter.Tendsto.congr (fun n => ?_) this
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hmn : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2 * (∑ a : Fin (n + 1), cltW a a)
      * cltVN μ (H (n + 1)) - v / 2) atTop (𝓝 0) := by
    have h2 := ((hratio.mul (hVN.div_const 2)).sub_const (v / 2))
    rw [one_mul, sub_self] at h2
    refine Filter.Tendsto.congr (fun n => ?_) h2
    rw [clt_sum_diag]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  -- the three sequences of the bound
  have hD : Tendsto (fun n => cltDn μ (H (n + 1)) R v n) atTop (𝓝 0) := by
    have h := ((hR.add (hcW.const_mul 2)).const_mul 2).add ((hmn.pow 2).const_mul 2)
    have h0 : (2 * (0 + 2 * 0) + 2 * (0 : ℝ) ^ 2) = 0 := by norm_num
    rw [h0] at h
    exact h
  have hsqD : Tendsto (fun n => Real.sqrt (cltDn μ (H (n + 1)) R v n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hD
    rw [Real.sqrt_zero] at this
    exact this
  have hRN : Tendsto (fun n : ℕ => R / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul R
    rw [mul_zero] at this
    exact Filter.Tendsto.congr (fun n => by ring) this
  have hFn : Tendsto (fun n => cltFn (L (n + 1)) R n) atTop (𝓝 0) := by
    have h := (hL'.mul hRN).add hR3
    have h0 : (0 : ℝ) * 0 + 0 = 0 := by norm_num
    rw [h0] at h
    refine Filter.Tendsto.congr (fun n => ?_) h
    unfold cltFn
    rw [div_mul_div_comm, show ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) * ((n : ℝ) + 1) from sq _]
  have hs0 : Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hinv
    rw [Real.sqrt_zero] at this
    exact this
  have hLRN : Tendsto (fun n : ℕ => L (n + 1) ^ 2 * R / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := hL'.mul_const R
    rw [zero_mul] at this
    exact Filter.Tendsto.congr (fun n => by ring) this
  have hSn : Tendsto (fun n => cltSn μ (H (n + 1)) (L (n + 1)) R v n) atTop (𝓝 0) := by
    have h1 := hs0.mul (tendsto_const_nhds.add hsqD : Tendsto (fun n : ℕ =>
      v / 2 + Real.sqrt (cltDn μ (H (n + 1)) R v n)) atTop (𝓝 (v / 2 + 0)))
    have h2 := ((hs0.mul (hLRN.add (tendsto_const_nhds (x := 3 * R ^ 2)))).div_const 4)
    have h := h1.add h2
    have h0 : (0 : ℝ) * (v / 2 + 0) + 0 * (0 + 3 * R ^ 2) / 4 = 0 := by ring
    rw [h0] at h
    exact h
  -- the bound tends to zero
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ => cltG3 t v p.1 p.2.1 p.2.2) := by
    unfold cltG3
    fun_prop
  have hpair := hD.prodMk_nhds (hFn.prodMk_nhds hSn)
  have hB : Tendsto (fun n => cltG3 t v (cltDn μ (H (n + 1)) R v n) (cltFn (L (n + 1)) R n)
      (cltSn μ (H (n + 1)) (L (n + 1)) R v n)) atTop (𝓝 0) := by
    have := (hcont.tendsto _).comp hpair
    convert this using 2 <;> simp [cltG3]
  -- squeeze the error
  have hE : Tendsto (fun n => ‖(∫ Z, Complex.exp (Complex.I * t * pairKernelAverage (H (n + 1)) Z)
        ∂(Measure.pi fun _ : Fin (n + 1) => μ))
        - ((Real.exp (-(t ^ 2 * v / 4)) : ℝ) : ℂ)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_ hB
    filter_upwards [hrowS] with n hrn
    have hR0 : 0 ≤ R := (integral_nonneg fun y => sq_nonneg _).trans (hrn 0)
    have key := clt_err_bound (n := n) (μ := μ) (H := H (n + 1)) (L := L (n + 1)) (R := R)
      (v := v) (t := t) (hm (n + 1)) (hs (n + 1)) (hc (n + 1)).1 (hc (n + 1)).2 (hL0 (n + 1))
      hR0 (hb (n + 1)) hrn hv
    have hconv : ∀ Z : Fin (n + 1) → Phase,
        Complex.exp (Complex.I * t * pairKernelAverage (H (n + 1)) Z)
          = Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1), cltXk (H (n + 1)) k Z : ℝ) : ℂ)) :=
      fun Z => by
        rw [clt_pke_eq]
        congr 1
        push_cast
        ring
    simp only [hconv]
    exact key
  have hlim : Tendsto (fun n => ∫ Z, Complex.exp (Complex.I * t * pairKernelAverage (H (n + 1)) Z)
      ∂(Measure.pi fun _ : Fin (n + 1) => μ)) atTop (𝓝 ((Real.exp (-(t ^ 2 * v / 4)) : ℝ) : ℂ)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hE
  have hev : Complex.exp (-(t ^ 2 * v / 4)) = ((Real.exp (-(t ^ 2 * v / 4)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hev]
  exact (tendsto_add_atTop_iff_nat 1).mp hlim

end RieszChaos.ProofsB
