module

public import RieszChaos.ProofsB.VarSup.Selection

@[expose] public section
namespace RieszChaos.ProofsB

open Filter

theorem varSup_dyadic (D : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧
      let m : ℕ := 2^j
      varSupThreshold ε N ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*varSupThreshold ε N ∧
      (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧
      (N:ℝ)^(-(1:ℝ)/100) ≤ (m:ℝ)^(-D-Real.log (2+(j:ℝ))) := by
  let ε : ℝ := 1/100000
  have hε : 0 < ε := by norm_num [ε]
  refine ⟨ε,hε,?_⟩
  let x (N : ℕ) := Real.log (N:ℝ)
  let H (N : ℕ) := Real.log (2+x N)
  let L (N : ℕ) := x N/H N
  have hx : Tendsto x atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL : Tendsto L atTop atTop := varSup_L_tendsto
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  have hlo : 0 < Real.log 2 := by linarith
  filter_upwards [eventually_ge_atTop (2:ℕ),
    hx.eventually (eventually_ge_atTop (Real.exp (max 1 D))),
    hL.eventually (eventually_ge_atTop (Real.log 2/ε))] with N hN hX hLN
  have hN₀ : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₀ : 0≤x N := (Real.exp_pos _).le.trans hX
  have hH : max 1 D ≤ H N := by
    rw [←Real.log_exp (max 1 D)]
    exact Real.log_le_log (Real.exp_pos _) (hX.trans (by linarith))
  have hH₁ : 1≤H N := (le_max_left _ _).trans hH
  have hH₀ : 0<H N := zero_lt_one.trans_le hH₁
  have hHD : D≤H N := (le_max_right _ _).trans hH
  have hLx : L N≤x N := div_le_self hx₀ hH₁
  have hεL : Real.log 2≤ε*L N := by
    have h := (div_le_iff₀ hε).mp hLN
    simpa only [mul_comm] using h
  let s := ε*L N/Real.log 2
  let j := ⌈s⌉₊
  have hs : 1 ≤ s := (le_div_iff₀ hlo).mpr (by simpa using hεL)
  have hj : (1:ℝ)≤j := hs.trans (Nat.le_ceil _)
  have hlow : ε*L N≤(j:ℝ)*Real.log 2 := (div_le_iff₀ hlo).mp (Nat.le_ceil s)
  have hceil := (Nat.ceil_lt_add_one (zero_le_one.trans hs)).le
  have hupp : (j:ℝ)*Real.log 2≤ε*L N+Real.log 2 := by
    refine (mul_le_mul_of_nonneg_right hceil hlo.le).trans_eq ?_
    unfold s
    rw [add_mul,div_mul_cancel₀ _ hlo.ne',one_mul]
  have hlogm : (j:ℝ)*Real.log 2≤2*ε*L N := by linarith only [hupp,hεL]
  have hjx : (j:ℝ)≤x N := by
    apply (le_of_mul_le_mul_right _ hlo)
    have hε₂ : 2*ε ≤ Real.log 2 := by
      change (2:ℝ)*(1/100000) ≤ Real.log 2
      linarith only [hlog2]
    exact hlogm.trans ((mul_le_mul_of_nonneg_left hLx (by positivity)).trans
      (by simpa only [mul_comm (Real.log 2)] using mul_le_mul_of_nonneg_right hε₂ hx₀))
  have hjH : Real.log (2+(j:ℝ))≤H N :=
    Real.log_le_log (by positivity) (add_le_add_right hjx _)
  have hm : ((2^j:ℕ):ℝ) = Real.exp ((j:ℝ)*Real.log 2) := by
    rw [Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_cast
  have hm₀ : 0<((2^j:ℕ):ℝ) := hm ▸ Real.exp_pos _
  refine ⟨j, by exact_mod_cast hj,?_⟩
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [hm]
    exact Real.exp_le_exp.mpr hlow
  · rw [hm]
    refine (Real.exp_le_exp.mpr hupp).trans_eq ?_
    rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2), mul_comm]
    rfl
  · rw [hm,Real.rpow_def_of_pos hN₀]
    apply Real.exp_le_exp.mpr
    change (j:ℝ)*Real.log 2≤x N*((1:ℝ)/10000)
    exact hlogm.trans ((mul_le_mul_of_nonneg_left hLx (by positivity)).trans (by
      dsimp [ε]
      nlinarith only [hx₀]))
  · rw [Real.rpow_def_of_pos hN₀,Real.rpow_def_of_pos hm₀,hm,Real.log_exp]
    apply Real.exp_le_exp.mpr
    have hjlog : 0≤(j:ℝ)*Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hlo.le
    have hab : D+Real.log (2+(j:ℝ))≤2*H N := by linarith only [hHD,hjH]
    have hsmall : (D+Real.log (2+(j:ℝ)))*((j:ℝ)*Real.log 2)≤x N*((1:ℝ)/100) := by
      calc
        _ ≤ (2*H N)*((j:ℝ)*Real.log 2) := mul_le_mul_of_nonneg_right hab hjlog
        _ ≤ (2*H N)*(2*ε*L N) := mul_le_mul_of_nonneg_left hlogm (by positivity)
        _ = 4*ε*x N := by unfold L; field_simp [hH₀.ne']; ring
        _ ≤ _ := by simpa only [mul_comm (x N)] using
          mul_le_mul_of_nonneg_right (show 4*ε ≤ (1:ℝ)/100 by norm_num [ε]) hx₀
    change x N*(-(1:ℝ)/100)≤((j:ℝ)*Real.log 2)*(-D-Real.log (2+(j:ℝ)))
    nlinarith only [hsmall]

end RieszChaos.ProofsB
