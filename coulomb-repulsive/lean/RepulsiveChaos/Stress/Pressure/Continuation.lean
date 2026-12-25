module
public import RepulsiveChaos.Stress.Pressure.BudgetBScalars
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology

theorem pressure_contact_smallness (Delta delta' R C B : ℝ)
    (hDelta : 0 < Delta) (hd : delta' < Delta/2) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      2*(2*R)^2*(2*C*logScale N*(N:ℝ)^(-Delta/2)+B*(N:ℝ)^(delta'-Delta/2)) < 1 := by
  have hη : 0 < Delta/2 := by linarith
  have hη' : 0 < Delta/2-delta' := by linarith
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => (N:ℝ)^(-Delta/2)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop hη).comp hn using 1
    funext N
    congr 1
    ring
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)*(N:ℝ)^(-Delta/2)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero
    apply (h.comp hn).congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    have hN0 : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
    simp only [Function.comp_apply,div_eq_mul_inv]
    rw [← Real.rpow_neg hN0.le]
    congr 2
    ring
  have hL : Tendsto (fun N : ℕ => logScale N*(N:ℝ)^(-Delta/2)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=Real.log 2)).mul hpow |>.add hlog
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    have hN0 : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
    rw [logScale,Real.log_mul (by norm_num) hN0.ne',add_mul]
  have hd' : Tendsto (fun N : ℕ => (N:ℝ)^(delta'-Delta/2)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop hη').comp hn using 1
    funext N
    congr 1
    ring
  have h := tendsto_const_nhds (x:=2*(2*R)^2) |>.mul
    ((tendsto_const_nhds (x:=2*C)).mul hL |>.add ((tendsto_const_nhds (x:=B)).mul hd'))
  simp only [mul_zero,add_zero] at h
  apply eventually_atTop.mp
  filter_upwards [(tendsto_order.1 h).2 1 (by norm_num)] with N hN
  simpa only [mul_assoc] using hN

theorem pressure_action_real_le {n : ℕ} (p : StressParams) (a : StressPaths n) (s C : ℝ)
    (hp : p.Valid) (hC : 0 < C) (hJ : stressJ p a s < ⊤) (hk : (p.k:ℝ) ≤ stressJReal p a s)
    (hJZ : stressJ p a s ≤ ENNReal.ofReal (C*budgetZ p a s)) :
    stressJReal p a s ≤ C*budgetZ p a s := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJZ
  have hk0 : 0 < (p.k:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hp.2.1)
  have h0 : 0 < stressJReal p a s := hk0.trans_le hk
  have hZ0 : 0 ≤ C*budgetZ p a s := by
    by_contra! hneg
    rw [ENNReal.ofReal_eq_zero.mpr hneg.le, ENNReal.toReal_zero] at h
    change stressJReal p a s ≤ 0 at h
    linarith [h0]
  simpa [stressJReal,ENNReal.toReal_ofReal hZ0] using h

theorem pressure_contact_nonlinear {n : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (s R : ℝ) (hR : 1 ≤ R)
    (hJ : stressJReal p a s ≤ 2*R*(p.k:ℝ)) :
    p.lam*(stressJReal p a s)^2 ≤ (2*R)^2*(p.k:ℝ)*(p.N:ℝ)^(-p.delta/2) ∧
    Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ) ≤ (2*R)^2*(p.k:ℝ)*(p.N:ℝ)^(-p.delta/2) := by
  let J := stressJReal p a s
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  have hk : 0 ≤ (p.k:ℝ) := by positivity
  have hL := hp.2.2.2.2.2.2.2.1
  have hδ := hp.2.2.2.2.1
  have hN : 1 ≤ (p.N:ℝ) := by exact_mod_cast (Nat.le_trans (by decide : 1≤2) hp.1)
  have hN0 : 0 < (p.N:ℝ) := by linarith
  have hkl := hp.2.2.2.2.2.2.2.2.2.2
  have hz : (p.N:ℝ)^(-p.delta) ≤ (p.N:ℝ)^(-p.delta/2) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hR0 : 0 ≤ 2*R := by linarith
  constructor
  · calc
      _ ≤ p.lam*(2*R*(p.k:ℝ))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ0 hJ 2) hL.le
      _ = (2*R)^2*(p.k:ℝ)*((p.k:ℝ)*p.lam) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hkl.trans hz) (by positivity)
  · have hJpow : J^(3/2:ℝ) = J*Real.sqrt J := by
      calc
        _ = J^(1+(1/2:ℝ)) := by norm_num
        _ = J^(1:ℝ)*J^(1/2:ℝ) := Real.rpow_add_of_nonneg hJ0 (by norm_num) (by norm_num)
        _ = _ := by rw [Real.rpow_one,Real.sqrt_eq_rpow]
    have hlamJ : p.lam*J ≤ (2*R)*(p.N:ℝ)^(-p.delta) := by
      calc
        _ ≤ p.lam*(2*R*(p.k:ℝ)) := mul_le_mul_of_nonneg_left hJ hL.le
        _ = (2*R)*((p.k:ℝ)*p.lam) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hkl hR0
    have hroot : Real.sqrt (p.lam*J) ≤ 2*R*(p.N:ℝ)^(-p.delta/2) := by
      calc
        _ ≤ Real.sqrt ((2*R)*(p.N:ℝ)^(-p.delta)) := Real.sqrt_le_sqrt hlamJ
        _ = Real.sqrt (2*R)*(p.N:ℝ)^(-p.delta/2) := by
          rw [Real.sqrt_mul hR0,Real.sqrt_eq_rpow ((p.N:ℝ)^(-p.delta)),← Real.rpow_mul hN0.le]
          congr 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          apply (Real.sqrt_le_iff).2
          exact ⟨hR0,by nlinarith⟩) (by positivity)
    change Real.sqrt p.lam*J^(3/2:ℝ) ≤ _
    rw [hJpow]
    calc
      _ = J*Real.sqrt (p.lam*J) := by rw [Real.sqrt_mul hL.le]; ring
      _ ≤ (2*R*(p.k:ℝ))*(2*R*(p.N:ℝ)^(-p.delta/2)) :=
        mul_le_mul hJ hroot (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring

theorem pressure_contact_excluded {n : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (s R C B delta' : ℝ) (hR : 1 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hJ : stressJReal p a s ≤ 2*R*(p.k:ℝ))
    (hbudget : budgetB p a s ≤ C*logScale p.N*(stressJReal p a s)^2 ∧
      budgetW p a s ≤ C*logScale p.N*p.lam*(stressJReal p a s)^2 ∧
      budgetT p a s ≤ C*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ))
    (hprefix : (excursionBudget p a s).toReal ≤ B*(p.N:ℝ)^delta' *
      (Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+p.lam*(stressJReal p a s)^2))
    (hsmall : 2*(2*R)^2*(2*C*logScale p.N*(p.N:ℝ)^(-p.delta/2)+B*(p.N:ℝ)^(delta'-p.delta/2)) < 1) :
    budgetZ p a s < 2*(p.k:ℝ) := by
  have ⟨hW,hT⟩ := pressure_contact_nonlinear p a hp s R hR hJ
  let Y := (2*R)^2*(p.k:ℝ)*(p.N:ℝ)^(-p.delta/2)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hJ0 : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hL := hp.2.2.2.2.2.2.2.1
  have hk : 0 < (p.k:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hp.2.1)
  have hlog := pressure_logScale_one_le p hp
  have hlog0 : 0 ≤ logScale p.N := zero_le_one.trans hlog
  have hN0 : 0 < (p.N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hp.1)
  have hbb : p.lam*budgetB p a s ≤ C*logScale p.N*Y := by
    have hh := mul_le_mul_of_nonneg_left hbudget.1 hL.le
    have hh' := mul_le_mul_of_nonneg_left hW (mul_nonneg hC hlog0)
    unfold Y at *
    nlinarith only [hh,hh']
  have hww : budgetW p a s ≤ C*logScale p.N*Y := by
    have hh := mul_le_mul_of_nonneg_left hW (mul_nonneg hC hlog0)
    exact hbudget.2.1.trans (by nlinarith only [hh])
  have htt : budgetT p a s ≤ C*logScale p.N*Y := by
    exact hbudget.2.2.trans (by
      have h := mul_le_mul_of_nonneg_left hT hC
      have hh := mul_le_mul_of_nonneg_right hlog (mul_nonneg hC hY)
      nlinarith only [h,hh])
  have hyy : (excursionBudget p a s).toReal ≤ B*(p.N:ℝ)^delta'*(2*Y) :=
    hprefix.trans (mul_le_mul_of_nonneg_left (by linarith only [hW,hT]) (by positivity))
  have hsum : budgetZ p a s ≤ (p.k:ℝ)+(2*C*logScale p.N+B*(p.N:ℝ)^delta')*(2*Y) := by
    unfold budgetZ
    have hcl : 0 ≤ C*logScale p.N*Y := by positivity
    nlinarith only [hbb,hww,htt,hyy,hcl]
  refine hsum.trans_lt ?_
  have he : (p.N:ℝ)^delta'*(p.N:ℝ)^(-p.delta/2) = (p.N:ℝ)^(delta'-p.delta/2) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  have hh := mul_lt_mul_of_pos_right hsmall hk
  unfold Y
  rw [show (2*C*logScale p.N+B*(p.N:ℝ)^delta')*(2*((2*R)^2*(p.k:ℝ)*(p.N:ℝ)^(-p.delta/2))) =
    (2*(2*R)^2*(2*C*logScale p.N*(p.N:ℝ)^(-p.delta/2)+B*((p.N:ℝ)^delta'*(p.N:ℝ)^(-p.delta/2))))*(p.k:ℝ) by ring,he]
  linarith only [hh]

/-- IVT replaces a first-contact construction: every crossing hits the exact
threshold, where the quantitative estimate contradicts equality. -/
theorem pressure_no_contact (T k : ℝ) (hT : 0 ≤ T) (hk : 0 < k)
    (Z : ℝ → ℝ) (hZ : ContinuousOn Z (Icc 0 T)) (hZ0 : Z 0=k)
    (hcontact : ∀ t ∈ Icc 0 T, Z t = 2*k → False) :
    ∀ s ∈ Icc 0 T, Z s < 2*k := by
  intro s hs
  by_contra! hbad
  have hcont := hZ.mono (Icc_subset_Icc_right hs.2)
  have hmem : 2*k ∈ Icc (Z 0) (Z s) := ⟨by rw [hZ0]; linarith,hbad⟩
  obtain ⟨t,ht,hEq⟩ := intermediate_value_Icc hs.1 hcont hmem
  exact hcontact t ⟨ht.1,ht.2.trans hs.2⟩ hEq

end RepulsiveChaos
