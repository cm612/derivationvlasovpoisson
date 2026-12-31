module

public import RieszChaos.ProofsB.ZeroSub.ZsbReference
public import RieszChaos.ProofsB.ZeroSub.ZscTraceRows

/-! # Fixed-radius scalar comparison on the extended profile interval

The joint limit uses [0,T], while the backward comparison in ZsbKernelLimit
also includes the extra unit of terminal times. We use the profile estimates
throughout this version of the trace comparison. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {D : LinearisedData α T f} {χ : ℝ → ℝ}

theorem zsb_trace_profile (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) {P : ZsbArray D F χ}
    (hP : ZsbRegular P) (hQ : ZsbReference D χ)
    {R : ℝ} (hR : 0 < R) {M B : ℝ}
    (hInv : ∀ t : profileTimeInterval T, ‖(hQ.Q R hR).UR 0 t‖ ≤ M)
    (hInvRows : ∀ n hn (t : profileTimeInterval T), ‖(P R hR n hn).UR 0 t‖ ≤ M)
    (hBound : ∀ t : profileTimeInterval T,
      kernelHSNorm (vlasovMeasure f 0) ((hQ.Q R hR).P 0 t) ≤ B)
    (hBoundRows : ∀ n hn (t : profileTimeInterval T),
      kernelHSNorm (vlasovMeasure (F n) 0) ((P R hR n hn).P 0 t) ≤ B)
    (hLift : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, ∀ t ∈ profileTimeInterval T,
      eLpNorm (zsbLift (F n 0) ((P R hR n hn).P 0 t) -
        zsbLift (f 0) ((hQ.Q R hR).P 0 t)) 2 volume ≤ ENNReal.ofReal r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, ∀ t ∈ profileTimeInterval T,
      |m (A_t_R (P R hR n hn).UR t) - m (A_t_R (hQ.Q R hR).UR t)| ≤ ε := by
  let Q := hQ.Q R hR
  let c := (1 / max M 1)^2
  have hc : 0 < c := (zsc_trace_gap_pos_le_one M).1
  have hc₁ : c ≤ 1 := (zsc_trace_gap_pos_le_one M).2
  let t₀ : profileTimeInterval T := ⟨0,FlatM4.pr_zero_mem_interval hf⟩
  have hB₀ : 0 ≤ B := (kernelHSNorm_nonneg _ _).trans (hBound t₀)
  intro ε hε
  let r := ε / ((2*B) / (2*c) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  filter_upwards [hLift r hr] with n hn hN t ht
  let t' : profileTimeInterval T := ⟨t, ht⟩
  let P' := P R hR n hN
  have h0 := zov_zero_mem hf.hT
  have ht' := ht
  let a := P'.spectral t ht'
  let b := Q.spectral t ht'
  let A := A_t_R P'.UR t
  let B' := A_t_R Q.UR t
  obtain ⟨hmP,hmemP⟩ := zsc_backward_hs H hP hR hN h0 ht'
  have hmemQ := (hQ.hs R hR 0 h0 t ht).2
  have hmQ := (hQ.hs R hR 0 h0 t ht).1
  have hPA : RepresentsIntegralOperator (fun x y => -P'.P 0 t x y) A :=
    krn_represents_neg (P'.represents 0 h0 t ht')
  have hQB : RepresentsIntegralOperator (fun x y => -Q.P 0 t x y) B' :=
    krn_represents_neg (Q.represents 0 h0 t ht')
  have hgapA (i : a.ι) : c ≤ 1 + a.lam i :=
    zsc_trace_regular_gap P'.prop h0 ht' (hInvRows n hN t') a i
  have hgapB (i : b.ι) : c ≤ 1 + b.lam i :=
    zsc_trace_regular_gap Q.prop h0 ht' (hInv t') b i
  let _ : IsProbabilityMeasure (vlasovMeasure (F n) 0) :=
    zer_oneParticle_isProb _ (H.prob n 0 h0)
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := hf.isProbabilityMeasure_vlasovMeasure_zero
  have hab : hsNorm A (I1.isHilbertSchmidt_of_hasSpectralResolution a) +
      hsNorm B' (I1.isHilbertSchmidt_of_hasSpectralResolution b) ≤ 2*B := by
    have ha := zsc_trace_regular_hsNorm P' h0 ht' hmemP
    have hb := zsc_trace_regular_hsNorm Q h0 ht' hmemQ
    exact (add_le_add (ha.trans_le (hBoundRows n hN t'))
      (hb.trans_le (hBound t'))).trans_eq (by ring)
  have hnear : eLpNorm (zsbLift (F n 0) (fun x y => -P'.P 0 t x y) -
      zsbLift (f 0) (fun x y => -Q.P 0 t x y)) 2 volume ≤ ENNReal.ofReal r := by
    have he : zsbLift (F n 0) (fun x y => -P'.P 0 t x y) -
        zsbLift (f 0) (fun x y => -Q.P 0 t x y) =
        -(zsbLift (F n 0) (P'.P 0 t) - zsbLift (f 0) (Q.P 0 t)) := by
      funext p
      simp only [zsbLift, Pi.sub_apply, Pi.neg_apply]
      ring
    rw [he, eLpNorm_neg]
    exact hn hN t ht
  have hcmp := zsc_trace_lift_compare (u := F n) (v := f) (t := 0) (s := 0)
    (K := fun x y => -P'.P 0 t x y) (L := fun x y => -Q.P 0 t x y)
    (H.meas n 0 h0) (H.prob n 0 h0).1
    (hf.schwartz.contDiff 0 h0).continuous.measurable (hf.nonnegative 0 h0)
    hmP.neg hmQ.neg hmemP.neg hmemQ.neg hPA hQB a b hc hc₁ hr.le hgapA hgapB hab hnear
  refine hcmp.trans ?_
  calc
    (2*B)/(2*c) * r ≤ ((2*B)/(2*c) + 1) * r := by
      exact mul_le_mul_of_nonneg_right (by linarith) hr.le
    _ = ε := by
      change ((2*B)/(2*c) + 1) * (ε / ((2*B)/(2*c) + 1)) = ε
      field_simp

private theorem zsb_profile_weighted_bound {μ : Measure Phase} [SFinite μ]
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

theorem zsb_profile_row_bounds {α T : ℝ} {f : ℝ → Phase → ℝ}
    {F : ℕ → ℝ → Phase → ℝ}
    (H : ZsbFamily α T f F (rieszField α f)) {D : LinearisedData α T f} {χ : ℝ → ℝ}
    {P : ZsbArray D F χ} (hP : ZsbRegular P) {R : ℝ} (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n hn (t : profileTimeInterval T),
      kernelHSNorm (vlasovMeasure (F n) 0) ((P R hR n hn).P 0 t) ≤ B := by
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
  refine ⟨C*W^2, by positivity, ?_⟩
  · intro n hn t
    let μ := vlasovMeasure (F n) 0
    let _ : IsProbabilityMeasure μ := zer_oneParticle_isProb _ (H.prob n 0 h0)
    obtain ⟨hw,hWw⟩ := hwb n hn 0 h0
    have ht := t.2
    exact zsb_profile_weighted_bound (zsc_backward_hs H hP hR hn h0 ht).2
      hw hC hWw (fun z y => (hBd n hn t ht z y).1)

#print axioms zsb_trace_profile
#print axioms zsb_profile_weighted_bound
#print axioms zsb_profile_row_bounds

end RieszChaos.ProofsB

