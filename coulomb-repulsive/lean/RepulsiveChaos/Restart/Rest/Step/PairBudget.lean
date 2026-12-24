module
public import RepulsiveChaos.Setting.Basic

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

/-- RT2 implies the truncated normalized error is paid by coefficient
and remainder, including when a source impulse was clipped. -/
theorem normalized_error_control (ell : ℝ) (hell : 0<ell) (e : Phase) (c : Phase × ℝ)
    (R : ℝ) (hR : 0≤R) (hkeep : c.2=0 → ‖e-c.1‖≤R) (hflag : c.2≠0 → ell≤‖c‖) :
    min (‖e‖/ell) 1 ≤ ‖c‖/ell+R/ell := by
  by_cases h : c.2=0
  · have htri : ‖e‖≤‖c‖+R := by
      have h₁ := norm_add_le (e-c.1) c.1
      rw [sub_add_cancel] at h₁
      have h₂ : ‖c.1‖≤‖c‖ := le_max_left _ _
      linarith [hkeep h]
    refine (min_le_left _ _).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right htri hell.le
  · have h1 := (one_le_div hell).mpr (hflag h)
    have h2 := div_nonneg hR hell.le
    exact (min_le_right _ _).trans (by linarith)

/-- A large normalized error pays the whole primitive visit bound. This
is applied separately on the two endpoint arrays. -/
theorem large_visit_paid (J ℓ α K : ℝ) (hJ : 0≤J) (hℓ : 0<ℓ) (hα : 0<α) (hα1 : α≤1)
    (hK : 0<K) (hKα : 2≤K*α) (M : ℝ→ℝ)
    (hM0 : ∀ w,0≤w→0≤M w) (hMlo : ∀ w,0≤w→J*w*min w 1≤M w)
    (e e' : Phase) (c c' : Phase × ℝ) (R R' : ℝ) (hR : 0≤R) (hR' : 0≤R')
    (hkeep : c.2=0→‖e-c.1‖≤R) (hflag : c.2≠0→ℓ≤‖c‖)
    (hkeep' : c'.2=0→‖e'-c'.1‖≤R') (hflag' : c'.2≠0→ℓ≤‖c'‖)
    (hlarge : α≤(‖e‖+‖e'‖)/ℓ) :
    J≤M (2*K*‖c‖/ℓ)+M (2*K*‖c'‖/ℓ)+2*K*(J/ℓ)*(R+R') := by
  have hpay (x : Phase) (v : Phase × ℝ) (r : ℝ) (hr : 0≤r)
      (hk : v.2=0→‖x-v.1‖≤r) (hf : v.2≠0→ℓ≤‖v‖) (hx : α/2≤‖x‖/ℓ) :
      J≤M (2*K*‖v‖/ℓ)+2*K*(J/ℓ)*r := by
    have hh := normalized_error_control ℓ hℓ x v r hr hk hf
    have hmin : α/2≤min (‖x‖/ℓ) 1 := le_min hx (by linarith)
    by_cases hv : α/4≤‖v‖/ℓ
    · have hbig : 1≤2*K*‖v‖/ℓ := by
        rw [mul_div_assoc]
        nlinarith only [mul_le_mul_of_nonneg_left hv (show 0≤2*K by positivity),hKα]
      have h := hMlo (2*K*‖v‖/ℓ) (by positivity)
      rw [min_eq_right hbig] at h
      nlinarith only [h,mul_le_mul_of_nonneg_left hbig hJ,show 0≤2*K*(J/ℓ)*r by positivity]
    · have hr' : α/4≤r/ℓ := by linarith [hmin.trans hh]
      have hbig : 1≤2*K*(r/ℓ) := by nlinarith only [mul_le_mul_of_nonneg_left hr' (show 0≤2*K by positivity),hKα]
      have h := mul_le_mul_of_nonneg_left hbig hJ
      have h0 := hM0 (2*K*‖v‖/ℓ) (by positivity)
      simp only [div_eq_mul_inv] at h h0 ⊢
      nlinarith only [h,h0]
  rw [add_div] at hlarge
  by_cases h : α/2≤‖e‖/ℓ
  · have hh := hpay e c R hR hkeep hflag h
    nlinarith only [hh,hM0 (2*K*‖c'‖/ℓ) (by positivity),show 0≤2*K*(J/ℓ)*R' by positivity]
  · have hh := hpay e' c' R' hR' hkeep' hflag' (by linarith)
    nlinarith only [hh,hM0 (2*K*‖c‖/ℓ) (by positivity),show 0≤2*K*(J/ℓ)*R by positivity]

/-- If a small combined increment is paid by the two coefficients and
remainders, the monotone Taylor cost is paid by amplified coefficient
costs or the linear remainder budget. -/
theorem small_cost_paid (J ℓ B C₁ : ℝ) (hJ : 0≤J) (hℓ : 0<ℓ) (hB : 0≤B) (hC : 4≤C₁)
    (M : ℝ→ℝ) (hM0 : ∀ w,0≤w→0≤M w) (hMup : ∀ w,0≤w→M w≤B*J*w)
    (hmono : MonotoneOn M (Ici 0)) (w x x' r r' : ℝ)
    (hw : 0≤w) (hx : 0≤x) (hx' : 0≤x') (hr : 0≤r) (hr' : 0≤r')
    (h : w≤(x+x'+r+r')/ℓ) :
    M w≤M (C₁*x/ℓ)+M (C₁*x'/ℓ)+4*B*(J/ℓ)*(r+r') := by
  have hC0 : 0≤C₁ := by linarith
  have h1 : w≤4*x/ℓ ∨ w≤4*x'/ℓ ∨ w≤4*r/ℓ ∨ w≤4*r'/ℓ := by
    by_contra! h'
    have hh := h
    rw [add_div,add_div,add_div] at hh
    simp only [div_eq_mul_inv] at hh h'
    nlinarith only [hh,h'.1,h'.2.1,h'.2.2.1,h'.2.2.2]
  rcases h1 with h1|h1|h1|h1
  · have hh := hmono hw (by positivity : 0≤C₁*x/ℓ) (h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hx) hℓ.le))
    nlinarith only [hh,hM0 (C₁*x'/ℓ) (by positivity),show 0≤4*B*(J/ℓ)*(r+r') by positivity]
  · have hh := hmono hw (by positivity : 0≤C₁*x'/ℓ) (h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hx') hℓ.le))
    nlinarith only [hh,hM0 (C₁*x/ℓ) (by positivity),show 0≤4*B*(J/ℓ)*(r+r') by positivity]
  · have hh := mul_le_mul_of_nonneg_left h1 (show 0≤B*J by positivity)
    have h2 := hMup w hw
    have h3 := hM0 (C₁*x/ℓ) (by positivity)
    have h4 := hM0 (C₁*x'/ℓ) (by positivity)
    have h5 : 0≤4*B*(J/ℓ)*r' := by positivity
    simp only [div_eq_mul_inv] at hh h2 h3 h4 h5 ⊢
    nlinarith only [hh,h2,h3,h4,h5]
  · have hh := mul_le_mul_of_nonneg_left h1 (show 0≤B*J by positivity)
    have h2 := hMup w hw
    have h3 := hM0 (C₁*x/ℓ) (by positivity)
    have h4 := hM0 (C₁*x'/ℓ) (by positivity)
    have h5 : 0≤4*B*(J/ℓ)*r := by positivity
    simp only [div_eq_mul_inv] at hh h2 h3 h4 h5 ⊢
    nlinarith only [hh,h2,h3,h4,h5]

end RepulsiveChaos.RestartRest
