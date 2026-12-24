module
public import ThermalChaos.Chaos.Prelude.Arithmetic

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos Set Filter
open scoped Topology

/-- Uniform sum of long-time level losses, and half-mass terminal bound. -/
theorem lt_level_sum (c C A κ : ℝ) (hc : 0<c) (hC : 0<C) (hA : 0<A)
    (hκ : 0<κ) (hCκ : C*κ≤1/2) :
    ∃ B : ℝ, 0<B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N → 3≤N →
      1≤⌊κ*Real.sqrt (Real.log N)⌋₊ ∧
      C*Real.exp (-c*MstarSqrt κ N)+timeWeight C (MstarSqrt κ N) A (Tlong A N)/N≤1/2 ∧
      ∑ j ∈ Finset.Icc 1 ⌊κ*Real.sqrt (Real.log N)⌋₊,
        (C*Real.exp (-c*j)+timeWeight C j A (Tlong A N)/N)≤ B := by
  let r := Real.exp (-c)
  have hr0 : 0≤r := (Real.exp_pos _).le
  have hr1 : r<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hrsub : 0<1-r := sub_pos.mpr hr1
  let b := (2*A)⁻¹
  have hb : 0<b := by positivity
  let B := C/(1-r)+1
  have hB : 0<B := by dsimp [B]; positivity
  obtain ⟨N₁,hhalf⟩ := lt_loss_tendsto c C A κ hc hC hA hκ hCκ (1/2) (by norm_num)
  have hlog : Tendsto (fun n : ℕ=>Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun n : ℕ=>Real.sqrt (Real.log n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hlog
  have hJ : Tendsto (fun n : ℕ=>⌊κ*Real.sqrt (Real.log n)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hS.const_mul_atTop hκ)
  obtain ⟨N₂,hJ1⟩ := eventually_atTop.mp (hJ.eventually (eventually_ge_atTop (1:ℕ)))
  have hlim : Tendsto (fun n : ℕ=>C*κ*(1+b)*(Real.log n)^2*(n:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
    have hh := h.comp tendsto_natCast_atTop_atTop
    have h' : Tendsto (fun n : ℕ=>(Real.log n)^2*(n:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
      apply hh.congr'
      filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      change (Real.log n)^(2:ℝ)/(n:ℝ)^(1/2:ℝ)=_
      rw [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv,Real.rpow_two]
    simpa [mul_assoc] using h'.const_mul (C*κ*(1+b))
  obtain ⟨N₃,hsmall⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  refine ⟨B,hB,max N₁ (max N₂ N₃),fun N hN hN3=>?_⟩
  have hn1 : N₁≤N := (le_max_left _ _).trans hN
  have hn2 : N₂≤N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hn3 : N₃≤N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let J := ⌊κ*Real.sqrt (Real.log N)⌋₊
  have hN0 : 0<(N:ℝ) := by positivity
  have hl1 : 1≤Real.log N := by
    have h3 : (1:ℝ)<Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    exact h3.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hl0 : 0≤Real.log N := zero_le_one.trans hl1
  have hS0 : 0≤Real.sqrt (Real.log N) := Real.sqrt_nonneg _
  have hSle : Real.sqrt (Real.log N)≤Real.log N := by
    rw [Real.sqrt_le_left hl0]
    nlinarith
  have hJle : (J:ℝ)≤κ*Real.sqrt (Real.log N) := Nat.floor_le (by positivity)
  have hT : Tlong A N≤b*Real.log N := by
    unfold Tlong b
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0<Real.log N)
    linarith
  have hT0 := (Tlong_pos A hA N hN3).le
  have hP : (N:ℝ)^(1/2:ℝ)/(N:ℝ)=(N:ℝ)^(-(1/2:ℝ)) := by
    calc
      _ = (N:ℝ)^(1/2:ℝ)/(N:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_sub hN0];norm_num
  have hWt (j : ℕ) (hj : j≤J) :
      timeWeight C j A (Tlong A N)/N ≤ C*(1+b*Real.log N)*(N:ℝ)^(-(1/2:ℝ)) := by
    have hj' : (j:ℝ)≤J := by exact_mod_cast hj
    have hE : Real.exp (C*j*Real.exp (A*Tlong A N)) ≤ (N:ℝ)^(1/2:ℝ) := by
      rw [exp_Tlong A hA N hN3,Real.rpow_def_of_pos hN0]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ C*(κ*Real.sqrt (Real.log N))*Real.sqrt (Real.log N) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hj'.trans hJle) hC.le) hS0
        _ = C*κ*Real.log N := by rw [←mul_assoc C κ _,mul_assoc (C*κ),←pow_two,Real.sq_sqrt hl0]
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hCκ hl0]
    unfold timeWeight
    calc
      _ ≤ C*(1+b*Real.log N)*(N:ℝ)^(1/2:ℝ)/N := by
        apply div_le_div_of_nonneg_right _ hN0.le
        gcongr
      _ = _ := by rw [mul_div_assoc,hP]
  refine ⟨hJ1 N hn2,hhalf N hn1 hN3,?_⟩
  rw [Finset.sum_add_distrib]
  have hsum1 : (∑ j ∈ Finset.Icc 1 J,C*Real.exp (-c*j))≤C/(1-r) := by
    have hs := summable_geometric_of_lt_one hr0 hr1
    rw [←Finset.mul_sum,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have h := hs.sum_le_tsum (Finset.Icc 1 J) (fun j _=>pow_nonneg hr0 j)
    rw [tsum_geometric_of_lt_one hr0 hr1] at h
    calc
      _ = ∑ j ∈ Finset.Icc 1 J,r^j := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [r]
        rw [←Real.exp_natCast_mul]
        congr 1
        ring
      _ ≤ _ := h
  have hsum2 : (∑ j ∈ Finset.Icc 1 J,timeWeight C j A (Tlong A N)/N)≤1 := by
    calc
      _ ≤ ∑ _j ∈ Finset.Icc 1 J,C*(1+b*Real.log N)*(N:ℝ)^(-(1/2:ℝ)) :=
        Finset.sum_le_sum (fun j hj=>hWt j (Finset.mem_Icc.mp hj).2)
      _ = (J:ℝ)*(C*(1+b*Real.log N)*(N:ℝ)^(-(1/2:ℝ))) := by rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]; simp
      _ ≤ (κ*Real.log N)*(C*((1+b)*Real.log N)*(N:ℝ)^(-(1/2:ℝ))) := by
        gcongr
        · exact hJle.trans (mul_le_mul_of_nonneg_left hSle hκ.le)
        · linarith
      _ = C*κ*(1+b)*(Real.log N)^2*(N:ℝ)^(-(1/2:ℝ)) := by ring
      _ ≤ 1 := (hsmall N hn3).le
  exact add_le_add hsum1 hsum2

end ThermalChaos.ChaosProofs
