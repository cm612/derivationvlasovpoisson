module

public import RieszChaos.ProofsB.ZeroSub.ZscBackwardHS
public import RieszChaos.ProofsB.ZeroSub.ZsbWeight
public import RieszChaos.ProofsB.Lead.KrnHS
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform bounds and terminal-time increments of the mixture kernels -/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

private theorem zsc_kernel_weighted_hs_bound {μ : Measure Phase} [SFinite μ]
    {K : Phase → Phase → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    {w : Phase → ℝ} (hw : MemLp w 2 μ)
    {C W : ℝ} (hC : 0 ≤ C) (hWb : ‖hw.toLp w‖ ≤ W)
    (hKw : ∀ x y, |K x y| ≤ C * w x * w y) :
    kernelHSNorm μ K ≤ C * W^2 := by
  have hi : Integrable (fun p : Phase × Phase => C^2 * (w p.1 ^ 2 * w p.2 ^ 2)) (μ.prod μ) :=
    (hw.integrable_sq.mul_prod hw.integrable_sq).const_mul _
  have hle : kernelHSNormSq μ K ≤ C^2 * (∫ x, w x ^ 2 ∂μ)^2 := by
    unfold kernelHSNormSq
    calc
      _ ≤ ∫ p, C^2 * (w p.1 ^ 2 * w p.2 ^ 2) ∂μ.prod μ := by
        apply integral_mono hK.integrable_sq hi
        intro p
        change K p.1 p.2 ^ 2 ≤ _
        rw [← sq_abs (K p.1 p.2)]
        calc
          _ ≤ (C * w p.1 * w p.2)^2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hKw _ _) 2
          _ = _ := by ring
      _ = _ := by
        rw [integral_const_mul, integral_prod_mul (fun x => w x ^ 2) (fun x => w x ^ 2)]
        ring
  have hw2 : (∫ x, w x ^ 2 ∂μ) = ‖hw.toLp w‖ ^ 2 :=
    (krn_norm_section (K := fun (_ : Phase) y => w y) (x := 0) hw).symm
  have hnorm : (∫ x, w x ^ 2 ∂μ) ≤ W^2 :=
    hw2.trans_le (pow_le_pow_left₀ (norm_nonneg _) hWb 2)
  have hnorm₀ : 0 ≤ (∫ x, w x ^ 2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
  change Real.sqrt (kernelHSNormSq μ K) ≤ C * W^2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hle.trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnorm₀ hnorm 2) (sq_nonneg C)

/-- The kernel and its terminal derivative have the same row-weight
majorant, hence one constant controls both HS bounds. -/
theorem zsc_trace_row_bounds {α T : ℝ} {f : ℝ → Phase → ℝ}
    {F : ℕ → ℝ → Phase → ℝ}
    (H : ZsbFamily α T f F (rieszField α f)) {D : LinearisedData α T f} {χ : ℝ → ℝ}
    {P : ZsbArray D F χ} (hP : ZsbRegular P) {R : ℝ} (hR : 0 < R) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      (∀ n hn (t : processTimeInterval T),
        kernelHSNorm (vlasovMeasure (F n) 0) ((P R hR n hn).P 0 t) ≤ B) ∧
      ∀ n hn (t u : processTimeInterval T),
        kernelHSNorm (vlasovMeasure (F n) 0) ((P R hR n hn).P 0 t - (P R hR n hn).P 0 u) ≤
          L * |(t : ℝ)-u| := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [H.hT]⟩
  obtain ⟨W,hW,hwb⟩ := zsb_weight_norm H (l := 1/16) (by norm_num) (by norm_num)
  obtain ⟨C,hC,hCb⟩ := hP.2.1 R hR (1/16) (by norm_num) (by norm_num)
  have hBd (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : t ∈ profileTimeInterval T)
      (z y : Phase) :
      let Q := P R hR n hn
      let w := fun x => F n 0 x ^ (-(2*(1/16 : ℝ)))
      |Q.P 0 t z y| ≤ C * w z * w y ∧
      DifferentiableWithinAt ℝ (fun v => Q.P 0 v z y) (profileTimeInterval T) t ∧
      |derivWithin (fun v => Q.P 0 v z y) (profileTimeInterval T) t| ≤ C * w z * w y := by
    obtain ⟨_,hd,h⟩ := (hCb n hn 0 h0 t ht).2.2 z y
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans h)), hd,
      (le_add_of_nonneg_left (by positivity)).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans h)⟩
  refine ⟨C*W^2, C*W^2, by positivity, by positivity, ?_, ?_⟩
  · intro n hn t
    let μ := vlasovMeasure (F n) 0
    let _ : IsProbabilityMeasure μ := zer_oneParticle_isProb _ (H.prob n 0 h0)
    obtain ⟨hw,hWw⟩ := hwb n hn 0 h0
    have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
    exact zsc_kernel_weighted_hs_bound (zsc_backward_hs H hP hR hn h0 ht).2
      hw hC hWw (fun z y => (hBd n hn t ht z y).1)
  · intro n hn t u
    let μ := vlasovMeasure (F n) 0
    let _ : IsProbabilityMeasure μ := zer_oneParticle_isProb _ (H.prob n 0 h0)
    let w (z : Phase) : ℝ := F n 0 z ^ (-(2*(1/16 : ℝ)))
    obtain ⟨hw,hWw⟩ := hwb n hn 0 h0
    have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
    have hu := mem_profileTimeInterval_of_mem_processTimeInterval u.2
    have h2 : IsHilbertSchmidtKernel μ ((P R hR n hn).P 0 t - (P R hR n hn).P 0 u) :=
      (zsc_backward_hs H hP hR hn h0 ht).2.sub (zsc_backward_hs H hP hR hn h0 hu).2
    have hdiff (z y : Phase) :
        |((P R hR n hn).P 0 t - (P R hR n hn).P 0 u) z y| ≤
          (C * |(t : ℝ)-u|) * w z * w y := by
      have hder : DifferentiableOn ℝ (fun v => (P R hR n hn).P 0 v z y)
          (profileTimeInterval T) := fun v hv => (hBd n hn v hv z y).2.1
      have hnorm (v : ℝ) (hv : v ∈ profileTimeInterval T) : ‖derivWithin (fun v => (P R hR n hn).P 0 v z y)
          (profileTimeInterval T) v‖ ≤ C * w z * w y := by
        simpa only [Real.norm_eq_abs] using (hBd n hn v hv z y).2.2
      have he := (convex_Icc 0 (T+1)).norm_image_sub_le_of_norm_derivWithin_le
        hder hnorm hu ht
      simpa only [Real.norm_eq_abs, Pi.sub_apply, mul_assoc, mul_left_comm, mul_comm] using he
    have h := zsc_kernel_weighted_hs_bound h2 hw
      (mul_nonneg hC (abs_nonneg ((t : ℝ)-u))) hWw hdiff
    exact h.trans_eq (by ring)

#print axioms zsc_kernel_weighted_hs_bound
#print axioms zsc_trace_row_bounds

end RieszChaos.ProofsB
