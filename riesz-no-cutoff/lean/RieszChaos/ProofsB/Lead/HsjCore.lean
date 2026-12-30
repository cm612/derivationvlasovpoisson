module

public import RieszChaos.ProofsB.Lead.HsjMain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

lemma hsj_L_int {t d : ℝ} (hd : 0 < d) (ht : 0 < t) :
    IntervalIntegrable (fun r : ℝ => max (Real.log ((t - r) / d)) 0) volume 0 t := by
  have hm : Measurable (fun r : ℝ => max (Real.log ((t - r) / d)) 0) := by
    fun_prop
  refine IntervalIntegrable.mono_fun' (g := fun r : ℝ => |Real.log (t - r)| + |Real.log d|)
    ((hsj_log_abs_sub_int t).add intervalIntegrable_const) hm.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono (fun r hr => ?_)
  rw [uIoc_of_le ht.le] at hr
  show ‖max (Real.log ((t - r) / d)) 0‖ ≤ |Real.log (t - r)| + |Real.log d|
  rw [Real.norm_eq_abs]
  exact hsj_L_abs hd (by linarith [hr.2])

lemma hsj_core {T C CI d t u : ℝ} {G : ℝ → ℝ → ℝ} {I : ℝ → ℝ}
    (hG : Continuous (Function.uncurry G)) (hI : Continuous I)
    (hsym : ∀ r r', G r r' = G r' r) (hT0 : 0 < T) (hC : 0 ≤ C) (hCI : 0 ≤ CI)
    (hIb : ∀ r ∈ Icc (0:ℝ) T, |I r| ≤ CI)
    (hGd : ∀ r ∈ Icc (0:ℝ) T, ∀ r' ∈ Icc (0:ℝ) T, |G r r'| ≤ C / d)
    (hGh : ∀ r h : ℝ, 0 ≤ r → 0 < h → r + h ≤ T → |G r (r + h)| ≤ C / h)
    (hGe : ∀ r h : ℝ, 0 ≤ r → 0 < h → r + h ≤ T →
      |h * G r (r + h) - 2 * Real.pi * I r| ≤ C * (h ^ (1/12 : ℝ) + d / h))
    (hd : 0 < d) (hd1 : d < 1) (ht : 0 < t) (htu : t ≤ u) (huT : u ≤ T) :
    |(∫ r in (0:ℝ)..t, ∫ r' in (0:ℝ)..u, G r r')
        - 4 * Real.log (1/d) * (Real.pi * ∫ r in (0:ℝ)..t, I r)|
      ≤ (2 * (C + C * (12 * T ^ (1/12 : ℝ) + 1)) + 4 * Real.pi * CI + C * (|Real.log T| + 1))
          * (t * (1 + |Real.log t|)) := by
  have htT : t ≤ T := htu.trans huT
  have ht0 : 0 ≤ t := ht.le
  have hGc : ∀ r : ℝ, Continuous (fun r' => G r r') :=
    fun r => hG.comp (continuous_const.prodMk continuous_id)
  have hGc2 : ∀ r' : ℝ, Continuous (fun r => G r r') :=
    fun r' => hG.comp (continuous_id.prodMk continuous_const)
  -- splitting the inner integral at t
  have hsplit : ∀ r : ℝ, (∫ r' in (0:ℝ)..u, G r r')
      = (∫ r' in (0:ℝ)..t, G r r') + ∫ r' in t..u, G r r' := fun r =>
    (intervalIntegral.integral_add_adjacent_intervals ((hGc r).intervalIntegrable _ _)
      ((hGc r).intervalIntegrable _ _)).symm
  have hPc : Continuous (fun r : ℝ => ∫ r' in (0:ℝ)..t, G r r') :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG 0 t
  have hQc : Continuous (fun r : ℝ => ∫ r' in t..u, G r r') :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG t u
  have e1 : (∫ r in (0:ℝ)..t, ∫ r' in (0:ℝ)..u, G r r')
      = (∫ r in (0:ℝ)..t, ∫ r' in (0:ℝ)..t, G r r') + ∫ r in (0:ℝ)..t, ∫ r' in t..u, G r r' := by
    rw [← intervalIntegral.integral_add (hPc.intervalIntegrable _ _) (hQc.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun r _ => hsplit r)
  -- square part: splitting at a and using the triangle identity
  have hsplitS : ∀ a : ℝ, (∫ b in (0:ℝ)..t, G a b)
      = (∫ b in (0:ℝ)..a, G a b) + ∫ b in a..t, G a b := fun a =>
    (intervalIntegral.integral_add_adjacent_intervals ((hGc a).intervalIntegrable _ _)
      ((hGc a).intervalIntegrable _ _)).symm
  have hA1 : Continuous (fun a : ℝ => ∫ b in (0:ℝ)..a, G a b) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0) hG continuous_id
  have hA2 : Continuous (fun a : ℝ => ∫ b in a..t, G a b) :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := t) hG
      continuous_id).neg).congr (fun a => (intervalIntegral.integral_symm t a).symm)
  have eS : (∫ a in (0:ℝ)..t, ∫ b in (0:ℝ)..t, G a b)
      = (∫ a in (0:ℝ)..t, ∫ b in (0:ℝ)..a, G a b) + ∫ a in (0:ℝ)..t, ∫ b in a..t, G a b := by
    rw [← intervalIntegral.integral_add (hA1.intervalIntegrable _ _) (hA2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun a _ => hsplitS a)
  have eT : (∫ a in (0:ℝ)..t, ∫ b in (0:ℝ)..a, G a b)
      = ∫ x in (0:ℝ)..t, ∫ y in x..t, G x y := by
    rw [hsj_tri G hG ht0]
    exact intervalIntegral.integral_congr
      (fun x _ => intervalIntegral.integral_congr (fun y _ => hsym y x))
  have hS : (∫ a in (0:ℝ)..t, ∫ b in (0:ℝ)..t, G a b)
      = 2 * ∫ r in (0:ℝ)..t, ∫ y in r..t, G r y := by
    rw [eS, eT]; ring
  -- the inner integral over (r, t) equals the one over (0, t - r) after shifting
  have hJF : ∀ r : ℝ, (∫ h in (0:ℝ)..(t - r), G r (r + h)) = ∫ y in r..t, G r y := by
    intro r
    have h := intervalIntegral.integral_comp_add_left (fun y => G r y) (a := 0) (b := t - r) r
    simp only [add_zero, show r + (t - r) = t by ring] at h
    exact h
  have hJb : ∀ r ∈ Ioc (0:ℝ) t,
      ‖(∫ y in r..t, G r y) - 2 * Real.pi * I r * max (Real.log ((t - r) / d)) 0‖
        ≤ C + C * (12 * T ^ (1/12 : ℝ) + 1) := by
    intro r hr
    rw [← hJF r, Real.norm_eq_abs]
    exact hsj_J_bound hG hC hd hT0 hGd hGe hr.1.le hr.2 htT
  have hLi := hsj_L_int hd ht
  have hILi : IntervalIntegrable (fun r => I r * max (Real.log ((t - r) / d)) 0) volume 0 t :=
    hLi.continuousOn_mul hI.continuousOn
  have hIi : IntervalIntegrable I volume 0 t := hI.intervalIntegrable _ _
  have hFi : IntervalIntegrable (fun r : ℝ => ∫ y in r..t, G r y) volume 0 t :=
    hA2.intervalIntegrable _ _
  have hE1 : ‖(∫ r in (0:ℝ)..t, ((∫ y in r..t, G r y)
      - 2 * Real.pi * (I r * max (Real.log ((t - r) / d)) 0)))‖
      ≤ (C + C * (12 * T ^ (1/12 : ℝ) + 1)) * t := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := C + C * (12 * T ^ (1/12 : ℝ) + 1))
      (f := fun r => (∫ y in r..t, G r y) - 2 * Real.pi * (I r * max (Real.log ((t - r) / d)) 0))
      (fun r hr => by
        have hr' : r ∈ Ioc (0:ℝ) t := by rwa [uIoc_of_le ht0] at hr
        have := hJb r hr'
        rwa [mul_assoc] at this)
    rw [sub_zero, abs_of_nonneg ht0] at h
    exact h
  have hae : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioc (0:ℝ) t →
      ‖I r * max (Real.log ((t - r) / d)) 0 - Real.log (1/d) * I r‖
        ≤ CI * |Real.log (t - r)| := by
    filter_upwards [hsj_ae_ne t] with r hr hrI
    have hrt : r < t := lt_of_le_of_ne hrI.2 hr
    have hIr : |I r| ≤ CI := hIb r ⟨hrI.1.le, by linarith [hrI.2]⟩
    have hLr := hsj_L_pt hd hd1 (show 0 < t - r by linarith)
    rw [Real.norm_eq_abs, show I r * max (Real.log ((t - r) / d)) 0 - Real.log (1/d) * I r
      = I r * (max (Real.log ((t - r) / d)) 0 - Real.log (1/d)) by ring, abs_mul]
    exact mul_le_mul hIr hLr (abs_nonneg _) hCI
  have hE2 : ‖∫ r in (0:ℝ)..t, (I r * max (Real.log ((t - r) / d)) 0 - Real.log (1/d) * I r)‖
      ≤ CI * (t * (1 + |Real.log t|)) := by
    have hbd : IntervalIntegrable (fun r : ℝ => CI * |Real.log (t - r)|) volume 0 t :=
      (hsj_log_abs_sub_int t).const_mul CI
    have hmain := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun r => I r * max (Real.log ((t - r) / d)) 0 - Real.log (1/d) * I r)
      (g := fun r => CI * |Real.log (t - r)|) ht0 hae hbd
    rw [intervalIntegral.integral_const_mul] at hmain
    exact hmain.trans (mul_le_mul_of_nonneg_left (hsj_log_abs_int_sub t ht) hCI)
  have hQ : ‖∫ r in (0:ℝ)..t, ∫ r' in t..u, G r r'‖
      ≤ C * (|Real.log T| * t) + C * (t * (1 + |Real.log t|)) := by
    have hbd : IntervalIntegrable (fun r : ℝ => C * (|Real.log T| + |Real.log (t - r)|))
        volume 0 t :=
      (intervalIntegrable_const.add (hsj_log_abs_sub_int t)).const_mul C
    have hae' : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioc (0:ℝ) t →
        ‖∫ r' in t..u, G r r'‖ ≤ C * (|Real.log T| + |Real.log (t - r)|) := by
      filter_upwards [hsj_ae_ne t] with r hr hrI
      exact hsj_X_pt hG hT0 hC hGh hrI.1.le (lt_of_le_of_ne hrI.2 hr) htu huT
    have hmain := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun r => ∫ r' in t..u, G r r')
      (g := fun r => C * (|Real.log T| + |Real.log (t - r)|)) ht0 hae' hbd
    have hcalc : (∫ r in (0:ℝ)..t, C * (|Real.log T| + |Real.log (t - r)|))
        = C * (|Real.log T| * t) + C * ∫ r in (0:ℝ)..t, |Real.log (t - r)| := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const (hsj_log_abs_sub_int t),
        mul_add]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    rw [hcalc] at hmain
    have hl := mul_le_mul_of_nonneg_left (hsj_log_abs_int_sub t ht) hC
    linarith
  have hILi' := hILi
  have hE1eq := intervalIntegral.integral_sub hFi (hILi.const_mul (2 * Real.pi))
  rw [intervalIntegral.integral_const_mul] at hE1eq
  have hE2eq := intervalIntegral.integral_sub hILi (hIi.const_mul (Real.log (1/d)))
  rw [intervalIntegral.integral_const_mul] at hE2eq
  have htot : (∫ r in (0:ℝ)..t, ∫ r' in (0:ℝ)..u, G r r')
      - 4 * Real.log (1/d) * (Real.pi * ∫ r in (0:ℝ)..t, I r)
      = 2 * (∫ r in (0:ℝ)..t, ((∫ y in r..t, G r y)
          - 2 * Real.pi * (I r * max (Real.log ((t - r) / d)) 0)))
        + 4 * Real.pi * (∫ r in (0:ℝ)..t, (I r * max (Real.log ((t - r) / d)) 0
          - Real.log (1/d) * I r))
        + ∫ r in (0:ℝ)..t, ∫ r' in t..u, G r r' := by
    rw [e1, hS, hE1eq, hE2eq]
    ring
  rw [htot]
  -- numeric assembly
  have hP : t ≤ t * (1 + |Real.log t|) :=
    le_mul_of_one_le_right ht0 (by linarith [abs_nonneg (Real.log t)])
  have h12 : 0 ≤ T ^ (1/12 : ℝ) := Real.rpow_nonneg hT0.le _
  have hC1 : 0 ≤ C + C * (12 * T ^ (1/12 : ℝ) + 1) := by
    nlinarith [mul_nonneg hC h12]
  have hLg : 0 ≤ |Real.log T| := abs_nonneg _
  have hE1' : |∫ r in (0:ℝ)..t, ((∫ y in r..t, G r y)
      - 2 * Real.pi * (I r * max (Real.log ((t - r) / d)) 0))|
      ≤ (C + C * (12 * T ^ (1/12 : ℝ) + 1)) * t := by
    rw [← Real.norm_eq_abs]; exact hE1
  have hE2' : |∫ r in (0:ℝ)..t, (I r * max (Real.log ((t - r) / d)) 0
      - Real.log (1/d) * I r)| ≤ CI * (t * (1 + |Real.log t|)) := by
    rw [← Real.norm_eq_abs]; exact hE2
  have hQ' : |∫ r in (0:ℝ)..t, ∫ r' in t..u, G r r'|
      ≤ C * (|Real.log T| * t) + C * (t * (1 + |Real.log t|)) := by
    rw [← Real.norm_eq_abs]; exact hQ
  have tri := abs_add_three (2 * (∫ r in (0:ℝ)..t, ((∫ y in r..t, G r y)
          - 2 * Real.pi * (I r * max (Real.log ((t - r) / d)) 0))))
        (4 * Real.pi * (∫ r in (0:ℝ)..t, (I r * max (Real.log ((t - r) / d)) 0
          - Real.log (1/d) * I r)))
        (∫ r in (0:ℝ)..t, ∫ r' in t..u, G r r')
  have h2 := abs_mul (2:ℝ) (∫ r in (0:ℝ)..t, ((∫ y in r..t, G r y)
          - 2 * Real.pi * (I r * max (Real.log ((t - r) / d)) 0)))
  have h4 := abs_mul (4 * Real.pi) (∫ r in (0:ℝ)..t, (I r * max (Real.log ((t - r) / d)) 0
          - Real.log (1/d) * I r))
  have hpi4 : 0 ≤ 4 * Real.pi := by positivity
  rw [abs_of_nonneg hpi4] at h4
  have f1 := mul_le_mul_of_nonneg_left hP hC1
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hLg) hC
  have f3 := mul_le_mul_of_nonneg_left hE2' hpi4
  linarith [tri, h2, h4, hE1', hE2', hQ', f1, f2, f3]

end RieszChaos.ProofsB
