module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.Proofs
open MeasureTheory Set
open scoped RealInnerProductSpace

private theorem line_right_bound (k p a b : ℝ) (hk : 0 < k) (ha : p ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, (1+k*|s-p|)^(-(2:ℝ))  ≤  1/k := by
  have hfun : EqOn (fun s=> (1+k*|s-p|)^(-(2:ℝ))) (fun s=> ((1+k*(s-p))^2)⁻¹) (uIcc a b) := by
    intro s hs
    dsimp
    rw [uIcc_of_le hab] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr (ha.trans hs.1))]
    norm_num [Real.rpow_neg (show 0≤1+k*(s-p) by have := mul_nonneg hk.le (sub_nonneg.mpr (ha.trans hs.1)); linarith)]
  rw [intervalIntegral.integral_congr hfun]
  have hpos (s:ℝ) (hs:s ∈ uIcc a b) : 0<1+k*(s-p) := by
    rw [uIcc_of_le hab] at hs
    have h : 0≤s-p := sub_nonneg.mpr (ha.trans hs.1)
    positivity
  have hd (s:ℝ) (hs:s ∈ uIcc a b) :
      HasDerivAt (fun z=> -(1+k*(z-p))⁻¹/k) (((1+k*(s-p))^2)⁻¹) s := by
    have h := (((hasDerivAt_id s).sub_const p).const_mul k).const_add 1
    have h' := ((h.inv (hpos s hs).ne').neg).div_const k
    have he : -(-(k*1)/(1+k*(s-p))^2)/k = ((1+k*(s-p))^2)⁻¹ := by
      field_simp [hk.ne', (hpos s hs).ne']
    have hh := h'
    simp only [id_def,mul_one] at hh
    have he' : -(-k/(1+k*(s-p))^2)/k = ((1+k*(s-p))^2)⁻¹ := by field_simp [hk.ne',(hpos s hs).ne']
    rwa [he'] at hh 
  have hcont : ContinuousOn (fun s=> ((1+k*(s-p))^2)⁻¹) (uIcc a b) :=
    (by fun_prop : Continuous (fun s : ℝ=> (1+k*(s-p))^2)).continuousOn.inv₀ (fun s hs=>pow_ne_zero _ (hpos s hs).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  have hb0 : 0 ≤ (1+k*(b-p))⁻¹ := inv_nonneg.mpr (hpos b (by rw [uIcc_of_le hab]; exact ⟨hab,le_rfl⟩)).le
  have ha1 : (1+k*(a-p))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr ha)])
  have h1 := div_le_div_of_nonneg_right ha1 hk.le
  have h2 := div_nonneg hb0 hk.le
  rw [neg_div,neg_div]; linarith

private theorem line_left_bound (k p a b : ℝ) (hk : 0 < k) (hb : b ≤ p) (hab : a ≤ b) :
    ∫ s in a..b, (1+k*|s-p|)^(-(2:ℝ))  ≤  1/k := by
  have hfun : EqOn (fun s=> (1+k*|s-p|)^(-(2:ℝ))) (fun s=> ((1+k*(p-s))^2)⁻¹) (uIcc a b) := by
    intro s hs
    dsimp
    rw [uIcc_of_le hab] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr (hs.2.trans hb)),neg_sub]
    norm_num [Real.rpow_neg (show 0≤1+k*(p-s) by have := mul_nonneg hk.le (sub_nonneg.mpr (hs.2.trans hb)); linarith)]
  rw [intervalIntegral.integral_congr hfun]
  have hpos (s:ℝ) (hs:s ∈ uIcc a b) : 0<1+k*(p-s) := by
    rw [uIcc_of_le hab] at hs
    have h : 0≤p-s := sub_nonneg.mpr (hs.2.trans hb)
    positivity
  have hd (s:ℝ) (hs:s ∈ uIcc a b) :
      HasDerivAt (fun z=> (1+k*(p-z))⁻¹/k) (((1+k*(p-s))^2)⁻¹) s := by
    have h := (((hasDerivAt_const s p).sub (hasDerivAt_id s)).const_mul k).const_add 1
    have h' := (h.inv (hpos s hs).ne').div_const k
    have he : -(k*(0-1))/(1+k*(p-s))^2/k = ((1+k*(p-s))^2)⁻¹ := by
      field_simp [hk.ne', (hpos s hs).ne']
      ring
    have hh := h'
    simp only [id_def,Pi.sub_apply,zero_sub,mul_neg,neg_neg,mul_one] at hh
    have he' : k/(1+k*(p-s))^2/k = ((1+k*(p-s))^2)⁻¹ := by field_simp [hk.ne',(hpos s hs).ne']
    rwa [he'] at hh 
  have hcont : ContinuousOn (fun s=> ((1+k*(p-s))^2)⁻¹) (uIcc a b) :=
    (by fun_prop : Continuous (fun s : ℝ=> (1+k*(p-s))^2)).continuousOn.inv₀ (fun s hs=>pow_ne_zero _ (hpos s hs).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  have ha0 : 0 ≤ (1+k*(p-a))⁻¹ := inv_nonneg.mpr (hpos a (by rw [uIcc_of_le hab]; exact ⟨le_rfl,hab⟩)).le
  have hb1 : (1+k*(p-b))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hb)])
  have h1 := div_le_div_of_nonneg_right hb1 hk.le
  have h2 := div_nonneg ha0 hk.le
  linarith

theorem line_occupation_integral_proof {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (a w : E) (hw : w ≠ 0) (lo hi : ℝ) :
    ∫ s in Icc lo hi, (1 + ‖a + s • w‖ / ε) ^ (-(2 : ℝ))  ≤  2 * ε / ‖w‖ := by
  have hw0 : 0<‖w‖ := norm_pos_iff.mpr hw
  by_cases hlo : lo ≤ hi
  · let p := -inner ℝ w a/(‖w‖^2)
    let k := ‖w‖/ε
    have hk : 0<k := by positivity
    have hproj (s:ℝ) : ‖w‖*|s-p| ≤ ‖a+s•w‖ := by
      have hinner : inner ℝ w (a+s•w)=‖w‖^2*(s-p) := by
        rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
        unfold p
        field_simp
        ring
      have h := abs_real_inner_le_norm w (a+s•w)
      rw [hinner,abs_mul,abs_of_nonneg (sq_nonneg _),pow_two, mul_assoc] at h
      exact le_of_mul_le_mul_left h hw0
    let f := fun s : ℝ => (1+k*|s-p|)^(-(2:ℝ))
    have hf : Continuous f := by
      apply Continuous.rpow_const (by fun_prop)
      intro s
      left
      have : 0<1+k*|s-p| := by positivity
      exact this.ne'
    have hF : Continuous (fun s : ℝ=> (1+‖a+s•w‖/ε)^(-(2:ℝ))) := by
      apply Continuous.rpow_const (by fun_prop)
      intro s
      left
      positivity
    have hle (s:ℝ) : (1+‖a+s•w‖/ε)^(-(2:ℝ)) ≤ f s := by
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
      unfold k
      have hh := div_le_div_of_nonneg_right (hproj s) hε.le
      have ee : ‖w‖/ε*|s-p|=‖w‖*|s-p|/ε := by ring
      rw [ee]
      linarith
    have hmono := integral_mono (μ:=volume.restrict (Icc lo hi)) (hF.integrableOn_Icc) (hf.integrableOn_Icc) hle
    apply hmono.trans
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hlo]
    have hh : ∫ s in lo..hi, f s ≤ 2/k := by
      by_cases h1 : hi ≤ p
      · exact (line_left_bound k p lo hi hk h1 hlo).trans (by gcongr; norm_num)
      by_cases h2 : p ≤ lo
      · exact (line_right_bound k p lo hi hk h2 hlo).trans (by gcongr; norm_num)
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ:=volume) lo p) (hf.intervalIntegrable (μ:=volume) p hi)
        rw [←hsplit]
        have hleft : (∫ s in lo..p, f s)≤1/k := line_left_bound k p lo p hk le_rfl (le_of_not_ge h2)
        have hright : (∫ s in p..hi, f s)≤1/k := line_right_bound k p p hi hk le_rfl (le_of_not_ge h1)
        exact (add_le_add hleft hright).trans_eq (by ring)
    exact hh.trans_eq (by unfold k; field_simp)
  · rw [Icc_eq_empty hlo,setIntegral_empty]
    positivity

end ChaosF.Proofs
