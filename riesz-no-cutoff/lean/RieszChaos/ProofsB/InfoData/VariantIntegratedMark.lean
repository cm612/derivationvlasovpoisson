module
public import RieszChaos.ProofsB.InfoData.VariantEncounterError

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped Interval

/-- Perturbing encounter marks by delta costs C delta r^(-alpha) in
the actual integrated variant force, including nonzero cutoffs.
This is exactly the pre-rescaling error in the manuscript. -/
theorem w1_variant_integrated_mark_error {α ρ r t σ δ H : ℝ} {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (hr : 0<r) (ht : 0≤t) (hδ : 0≤δ) (hH : 1≤H)
    (hsmall : δ≤r/(2*H)) (hcut : 2*ρ≤r/(2*H))
    (Y Z : ℝ→Pos)
    (hYc : ContinuousOn Y (Icc 0 t)) (hZc : ContinuousOn Z (Icc 0 t))
    (hY : ∀ s∈Icc 0 t,(r+|s-σ|)/H≤‖Y s‖)
    (hYZ : ∀ s∈Icc 0 t,‖Y s-Z s‖≤δ) :
    ‖∫ s in 0..t,(variantKernel α ρ χ (Y s)-variantKernel α ρ χ (Z s))‖≤
      64*H^3*δ*r^(-α) := by
  have hH0 : 0<H := by linarith
  have hbound (s : ℝ) (hs : s∈Icc 0 t) :
      ‖variantKernel α ρ χ (Y s)-variantKernel α ρ χ (Z s)‖≤
        (32*H^3*δ)*(r+|s-σ|)^(-(1+α)) := by
    let b := (r+|s-σ|)/H
    have hb : 0<b := div_pos (by linarith [abs_nonneg (s-σ)]) hH0
    have hb' : r/(2*H)≤b/2 := by
      unfold b
      rw [div_div,show H*2=2*H by ring]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
    have h := w1_variant_far_mark_error hχ hα hρ hb (hcut.trans hb') (hY s hs)
      ((hYZ s hs).trans (hsmall.trans hb'))
    have he : b^(-(1+α))=H^(1+α)*(r+|s-σ|)^(-(1+α)) := by
      unfold b
      rw [Real.div_rpow (by linarith [abs_nonneg (s-σ)]) hH0.le,div_eq_mul_inv,mul_comm,
        ←Real.rpow_neg hH0.le]
      congr 1
      ring
    have hpow : H^(1+α)≤H^3 := by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num; linarith [hα.2])
    refine h.trans ?_
    rw [he]
    calc
      _ ≤ 32*(H^3*(r+|s-σ|)^(-(1+α)))*δ :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by linarith [abs_nonneg (s-σ)]) _)) (by norm_num))
          (hYZ s hs) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hcont : ContinuousOn (fun s=>variantKernel α ρ χ (Y s)-variantKernel α ρ χ (Z s)) (Icc 0 t) := by
    have hfarY (s : ℝ) (hs : s∈Icc 0 t) : r/(2*H)≤‖Y s‖ := by
      have H' : r/H≤(r+|s-σ|)/H := div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hH0.le
      have H'' : r/(2*H)≤r/H := by rw [show 2*H=H*2 by ring,←div_div]; exact div_le_self (by positivity) (by norm_num)
      exact H''.trans (H'.trans (hY s hs))
    have hfarZ (s : ℝ) (hs : s∈Icc 0 t) : r/(2*H)≤‖Z s‖ := by
      have H' : r/H≤(r+|s-σ|)/H := div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hH0.le
      have hy := H'.trans (hY s hs)
      have hn := norm_sub_norm_le (Y s) (Z s)
      have hratio : r/H=2*(r/(2*H)) := by field_simp
      linarith [hn,hYZ s hs,hsmall,hy]
    have hfar (z : Pos) (hz : r/(2*H)≤‖z‖) : variantKernel α ρ χ z=rieszKernel α z := by
      by_cases he : ρ=0
      · rw [he,variantKernel_of_zero_cutoff]
      · exact variantKernel_eq_rieszKernel_of_two_mul_le hχ (lt_of_le_of_ne hρ (Ne.symm he)) (hcut.trans hz)
    have hfY : ContinuousOn (fun s=>rieszKernel α (Y s)) (Icc 0 t) := by
      intro s hs
      exact (hasFDerivAt_rieszKernel (norm_pos_iff.mp ((div_pos hr (by positivity)).trans_le (hfarY s hs)))).continuousAt.comp_continuousWithinAt (hYc s hs)
    have hfZ : ContinuousOn (fun s=>rieszKernel α (Z s)) (Icc 0 t) := by
      intro s hs
      exact (hasFDerivAt_rieszKernel (norm_pos_iff.mp ((div_pos hr (by positivity)).trans_le (hfarZ s hs)))).continuousAt.comp_continuousWithinAt (hZc s hs)
    exact (hfY.sub hfZ).congr (fun s hs=>by rw [hfar _ (hfarY s hs),hfar _ (hfarZ s hs)]; rfl)
  have hscalar : ContinuousOn (fun s=>(r+|s-σ|)^(-(1+α))) (Icc 0 t) := by
    have Hc : Continuous (fun s : ℝ=>r+|s-σ|) := continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const))
    exact (Hc.rpow_const (fun s=>Or.inl (by linarith [abs_nonneg (s-σ)]))).continuousOn
  have hi : IntervalIntegrable (fun s=>variantKernel α ρ χ (Y s)-variantKernel α ρ χ (Z s)) volume 0 t :=
    hcont.intervalIntegrable_of_Icc ht
  have hI : IntervalIntegrable (fun s : ℝ=>(r+|s-σ|)^(-(1+α))) volume 0 t := hscalar.intervalIntegrable_of_Icc ht
  calc
    _ ≤ ∫ s in 0..t,‖variantKernel α ρ χ (Y s)-variantKernel α ρ χ (Z s)‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in 0..t,(32*H^3*δ)*(r+|s-σ|)^(-(1+α)) :=
      intervalIntegral.integral_mono_on ht hi.norm (hI.const_mul _) hbound
    _ = (32*H^3*δ)*(∫ s in 0..t,(r+|s-σ|)^(-(1+α))) := intervalIntegral.integral_const_mul _ _
    _ ≤ (32*H^3*δ)*(2*r^(-α)) := mul_le_mul_of_nonneg_left (w1_variant_tube_error_integral hα.1 hr ht) (by positivity)
    _ = _ := by ring

end RieszChaos.ProofsB
