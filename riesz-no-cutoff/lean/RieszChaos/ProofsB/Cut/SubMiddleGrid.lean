module

public import RieszChaos.ProofsB.Cut.SubAssemblyData
public import RieszChaos.ProofsB.Cut.CoulShellRates
public import RieszChaos.ProofsB.IndGTel
public import RieszChaos.ProofsB.Cut.CoulMixtureKernel

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Asymptotics Topology

noncomputable def cut_sub_middle_param (N k : ℕ) : ℝ :=
  if h : 2 ≤ N ∧ k ≤ cut_sub_middle_count N then
    Classical.choose (cut_sub_midpoint_window (N := N) (k := k) h.1 (by simpa only [cut_sub_middle_count,neg_div] using h.2))
  else 0

theorem cut_sub_middle_param_spec {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ cut_sub_middle_count N) :
    cut_sub_middle_param N k ∈ Icc ((17:ℝ)/100) (5612/10000) ∧
      (expScalesSubcritical (cut_sub_middle_param N k)).r N =
        cut_sub_middle_radius N / (2:ℝ)^k := by
  have hh : 2 ≤ N ∧ k ≤ cut_sub_middle_count N := ⟨hN,hk⟩
  rw [cut_sub_middle_param,dite_eq_left hh]
  have hk' : k ≤ cut_shell_count (signRstar scalesRowSubcritical N) ((N:ℝ)^(-((17:ℝ)/100))) := by
    simpa only [cut_sub_middle_count,neg_div] using hk
  obtain ⟨hK,hr⟩ := Classical.choose_spec (cut_sub_midpoint_window (N := N) (k := k) hN hk')
  exact ⟨hK,by simpa only [cut_sub_middle_radius,neg_div,expScalesSubcritical,expScales,lengthScale] using hr.symm⟩

theorem cut_sub_middle_anchor (N : ℕ) :
    cut_sub_middle_radius N / (2:ℝ)^cut_sub_middle_count N = signRstar scalesRowSubcritical N := by
  change signRstar scalesRowSubcritical N * (2:ℝ)^cut_sub_middle_count N /
    (2:ℝ)^cut_sub_middle_count N = _
  exact mul_div_cancel_right₀ _ (by positivity)

theorem cut_sub_middle_telescope (D : CutTrial) (N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hf : Integrable (spatialDensity (D.F N) s)) (z w : Phase) :
    (∑ k ∈ Finset.range (cut_sub_middle_count N), shellSymmetrisedKernel D.α D.χ
      (cut_sub_middle_radius N / (2:ℝ)^k) (D.F N) s z w) =
    cut_sub_middle_kernel D N s z w := by
  let r := cut_sub_middle_radius N
  have hr : 0 < r := by
    change 0 < signRstar scalesRowSubcritical N * (2:ℝ)^cut_sub_middle_count N
    exact mul_pos (signRstar_pos scalesRowSubcritical hN) (by positivity)
  have H (n : ℕ) :
      (∑ k ∈ Finset.range n, shellSymmetrisedKernel D.α D.χ (r / (2:ℝ)^k) (D.F N) s z w) =
        cut_sub_regular_kernel D N (r/(2:ℝ)^n) s z w - cut_sub_regular_kernel D N r s z w := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hx : 0 < r / (2:ℝ)^n := div_pos hr (by positivity)
      have hscale : (r/(2:ℝ)^n)/2 = r/(2:ℝ)^(n+1) := by rw [pow_succ,div_div]
      rw [Finset.sum_range_succ,ih,cut_coul_shell_difference_of_integrable D.hα D.hχ hx hf,hscale]
      unfold cut_sub_regular_kernel
      abel
  simpa only [r,cut_sub_middle_anchor,cut_sub_middle_kernel] using H (cut_sub_middle_count N)

theorem cut_sub_shell_count {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (cut_sub_middle_count N : ℝ) ≤
        (Real.log 2)⁻¹ * (N : ℝ)^η := by
  have hlog : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ)^η := by
    have ht := isLittleO_log_rpow_atTop hη
    have hreal : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x^η := by
      filter_upwards [ht.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx₁),
        abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx₁) η)] using hx
    exact tendsto_natCast_atTop_atTop.eventually hreal
  filter_upwards [hlog,eventually_ge_atTop (1 : ℕ)] with N hN hN₁
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN₁
  let a := signRstar scalesRowSubcritical N
  let h := (N:ℝ)^(-(17:ℝ)/100)
  let m := cut_shell_count a h
  have ha : 0 < a := signRstar_pos scalesRowSubcritical hN₁
  have hh : a ≤ h := by
    change (N : ℝ)^(-(scalesRowSubcritical.Rstar:ℝ)) ≤ (N : ℝ)^(-(17:ℝ)/100)
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [scalesRowSubcritical])
  have hp : (2:ℝ)^m ≤ h/a := by
    apply (le_div_iff₀ ha).2
    rw [mul_comm]
    exact (cut_shell_top_bounds ha hh).2.1
  have hN₂ : h/a ≤ N := by
    change (N : ℝ)^(-(17:ℝ)/100) /
      (N : ℝ)^(-(scalesRowSubcritical.Rstar:ℝ)) ≤ _
    rw [← Real.rpow_sub (zero_lt_one.trans_le hn)]
    calc
      _ ≤ (N : ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num [scalesRowSubcritical])
      _ = _ := Real.rpow_one _
  have ht := Real.log_le_log (by positivity : 0 < (2:ℝ)^m) (hp.trans hN₂)
  rw [Real.log_pow] at ht
  have hlt : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change (m:ℝ) ≤ _
  rw [← div_eq_inv_mul, le_div_iff₀ hlt]
  exact ht.trans hN

end RieszChaos.ProofsB
