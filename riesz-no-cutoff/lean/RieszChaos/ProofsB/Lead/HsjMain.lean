module

public import RieszChaos.ProofsB.Lead.HsjTri
public import RieszChaos.ProofsB.Lead.HsjLog
public import RieszChaos.ProofsB.Lead.HsjJ

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

lemma hsj_ae_ne (t : ℝ) : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := by
  rw [ae_iff]
  simp

lemma hsj_L_pt {d s : ℝ} (hd : 0 < d) (hd1 : d < 1) (hs : 0 < s) :
    |max (Real.log (s / d)) 0 - Real.log (1 / d)| ≤ |Real.log s| := by
  rcases le_total d s with hds | hsd
  · have hL : max (Real.log (s / d)) 0 = Real.log (s / d) :=
      max_eq_left (Real.log_nonneg ((one_le_div hd).mpr hds))
    rw [hL, Real.log_div hs.ne' hd.ne', one_div, Real.log_inv]
    have e : Real.log s - Real.log d - -Real.log d = Real.log s := by ring
    rw [e]
  · have h2 : Real.log d ≤ 0 := Real.log_nonpos hd.le hd1.le
    have h1 : Real.log s ≤ Real.log d := Real.log_le_log hs hsd
    have hL : max (Real.log (s / d)) 0 = 0 :=
      max_eq_right (Real.log_nonpos (div_nonneg hs.le hd.le) ((div_le_one hd).mpr hsd))
    rw [hL, zero_sub, one_div, Real.log_inv, neg_neg, abs_of_nonpos h2,
      abs_of_nonpos (h1.trans h2)]
    linarith

lemma hsj_L_abs {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) :
    |max (Real.log (s / d)) 0| ≤ |Real.log s| + |Real.log d| := by
  rcases eq_or_lt_of_le hs with h0 | hpos
  · subst h0
    simp
  · have hL : max (Real.log (s / d)) 0 ≤ |Real.log s| + |Real.log d| := by
      rw [Real.log_div hpos.ne' hd.ne']
      refine max_le ?_ (by positivity)
      have := abs_sub (Real.log s) (Real.log d)
      linarith [le_abs_self (Real.log s - Real.log d)]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact hL

lemma hsj_X_pt {T C : ℝ} {G : ℝ → ℝ → ℝ} (hGc : Continuous (Function.uncurry G))
    (hT : 0 < T) (hC : 0 ≤ C)
    (hGh : ∀ r h : ℝ, 0 ≤ r → 0 < h → r + h ≤ T → |G r (r + h)| ≤ C / h)
    {t u r : ℝ} (hr0 : 0 ≤ r) (hrt : r < t) (htu : t ≤ u) (hu : u ≤ T) :
    ‖∫ x in t..u, G r x‖ ≤ C * (|Real.log T| + |Real.log (t - r)|) := by
  have hpt : ∀ x ∈ Ioc t u, ‖G r x‖ ≤ C * (x - r)⁻¹ := by
    intro x hx
    have hxpos : 0 < x - r := by linarith [hx.1]
    have hh := hGh r (x - r) hr0 hxpos (by linarith [hx.2])
    have e : r + (x - r) = x := by ring
    rw [e] at hh
    rw [Real.norm_eq_abs, ← div_eq_mul_inv]
    exact hh
  have hint : IntervalIntegrable (fun x : ℝ => C * (x - r)⁻¹) volume t u := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
    intro x hx
    rw [Set.uIcc_of_le htu] at hx
    exact (sub_pos.mpr (lt_of_lt_of_le hrt hx.1)).ne'
  have hb := intervalIntegral.norm_integral_le_of_norm_le (f := fun x => G r x)
    (g := fun x => C * (x - r)⁻¹) htu
    (Filter.Eventually.of_forall (fun x => fun hx => hpt x hx)) hint
  have h1 : 0 < t - r := by linarith
  have h2 : 0 < u - r := by linarith
  have hlog : ∫ x in t..u, C * (x - r)⁻¹ = C * Real.log ((u - r) / (t - r)) := by
    rw [intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_comp_sub_right (fun y : ℝ => y⁻¹) (a := t) (b := u) r
    rw [h, integral_inv_of_pos h1 h2]
  rw [hlog] at hb
  have hl : Real.log ((u - r) / (t - r)) ≤ |Real.log T| + |Real.log (t - r)| := by
    rw [Real.log_div h2.ne' h1.ne']
    have := Real.log_le_log h2 (show u - r ≤ T by linarith)
    linarith [le_abs_self (Real.log T), neg_le_abs (Real.log (t - r))]
  have hm := mul_le_mul_of_nonneg_left hl hC
  calc ‖∫ x in t..u, G r x‖ ≤ C * Real.log ((u - r) / (t - r)) := hb
    _ ≤ C * (|Real.log T| + |Real.log (t - r)|) := hm

end RieszChaos.ProofsB
