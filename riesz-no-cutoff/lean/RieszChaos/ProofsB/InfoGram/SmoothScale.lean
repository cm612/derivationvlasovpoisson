module

public import RieszChaos.ProofsB.InfoGram.BlockScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The dyadic scale for one smooth data law -/

@[expose] public section
namespace RieszChaos
open Filter Set
open scoped Topology

theorem infoGram_fixedLN_tendsto : Tendsto fixedLN atTop atTop := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
  apply tendsto_atTop.2
  intro B
  have hp : 0 < 1/(2*(1+|B|)) := by positivity
  have he := (hzero.comp hlog).eventually (gt_mem_nhds hp)
  filter_upwards [he,hlog.eventually_ge_atTop 2] with N hn hN
  let x := Real.log (N:ℝ)
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hN
  have hout : Real.log (2+x) ≤ 2*Real.log x := by
    have hh := Real.log_le_log (show 0<2+x by positivity) (show 2+x≤2*x by linarith only [hN])
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hx.ne'] at hh
    have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<2) hN
    linarith only [hh,h₂]
  have hupper : 2*Real.log x ≤ x/(1+|B|) := by
    have h := (div_lt_iff₀ hx).mp hn
    have hn' : (1+|B|)*(2*Real.log x) < x := by
      rw [div_mul_eq_mul_div,one_mul] at h
      have H := (lt_div_iff₀ (show 0<2*(1+|B|) by positivity)).mp h
      rw [show (1+|B|)*(2*Real.log x)=Real.log x*(2*(1+|B|)) by ring]
      exact H
    exact (le_div_iff₀ (by positivity : 0<1+|B|)).2 (by linarith only [hn'])
  have hden : 0 < Real.log (2+x) := fixedLN_denom_pos N
  change B ≤ x/Real.log (2+x)
  have hh : (1+|B|)*Real.log (2+x) ≤ x := by
    have h := (le_div_iff₀ (by positivity : 0<1+|B|)).mp (hout.trans hupper)
    rwa [mul_comm] at h
  exact (le_div_iff₀ hden).2 ((mul_le_mul_of_nonneg_right
    (by linarith only [le_abs_self B] : B≤1+|B|) hden.le).trans hh)

/-- The allowed smooth amplitudes are still wider than the posterior
cells at N; choosing near exp(ε L_N) preserves a fixed fraction of L_N. -/
theorem infoGram_smooth_block_eventually (ε D T : ℝ) (hε : 0 < ε)
    (hεsmall : ε ≤ (1:ℝ)/10000) (hD : 0 ≤ D)
    (ha : ε*(D+1) ≤ (1:ℝ)/100) (hT : 0 < T) :
    ∀ᶠ N : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧
      let m := (2^j : ℕ)
      (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧
      (N:ℝ)^(-(1:ℝ)/100) ≤ (m:ℝ)^(-(D+Real.log (2+(j:ℝ)))) ∧
      (ε/2)*fixedLN N ≤ Real.log m ∧
      ∀ t ∈ fixedMidTimeInterval T, ((Real.log m)^2)⁻¹ ≤ t := by
  let B := max (2*Real.log 2) (2*Real.sqrt (2/T))
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [infoGram_fixedLN_tendsto.eventually_ge_atTop (B/ε),
    hlog.eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (2:ℕ)] with N hbig hlarge hN
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlogN : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hB : B ≤ ε*fixedLN N := by
    have h := (div_le_iff₀ hε).mp hbig
    rwa [mul_comm] at h
  have hden : 1 ≤ Real.log (2+Real.log N) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith only [hlarge])
  have hf : fixedLN N ≤ Real.log (N:ℝ) :=
    div_le_self hlogN hden
  have htwo := (le_max_left (2*Real.log 2) (2*Real.sqrt (2/T))).trans hB
  have hsquare := (le_max_right (2*Real.log 2) (2*Real.sqrt (2/T))).trans hB
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨j,hj,hu,hl⟩ := infoGram_dyadic_block (ε*fixedLN N)
    (by linarith only [htwo,hlog2])
  let m := (2^j:ℕ)
  have hm : 2 ≤ m := show 2^1 ≤ 2^j from Nat.pow_le_pow_right (by decide : 0<2) hj
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hlow : (ε/2)*fixedLN N ≤ Real.log m := by
    change (ε/2)*fixedLN N ≤ Real.log ((2^j:ℕ):ℝ)
    linarith only [hl,htwo]
  have hjlog : (j:ℝ) ≤ Real.log N := by
    have hε₂ : ε ≤ Real.log 2 := hεsmall.trans (by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
      norm_num at h
      linarith only [h])
    have h : Real.log (m:ℝ) ≤ Real.log 2 * Real.log N :=
      hu.trans ((mul_le_mul_of_nonneg_left hf hε.le).trans
        (mul_le_mul_of_nonneg_right hε₂ hlogN))
    have hj₂ : Real.log (m:ℝ) = Real.log 2 * j := by
      simp [m,Nat.cast_pow,Real.log_pow,mul_comm]
    rw [hj₂] at h
    exact le_of_mul_le_mul_left h hlog2
  refine ⟨j,hj,?_ ,?_ ,hlow,?_⟩
  · change (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000)
    rw [Real.rpow_def_of_pos hN₀,← Real.exp_log hm₀]
    exact Real.exp_le_exp.mpr (hu.trans ((mul_le_mul_of_nonneg_left hf hε.le).trans (by
      rw [mul_comm (Real.log _)]
      exact mul_le_mul_of_nonneg_right hεsmall hlogN)))
  · exact infoGram_posterior_width_infinite (by omega) hD hε.le hden hjlog hu ha hj
  · intro t ht
    have hq : Real.sqrt (2/T) ≤ Real.log (m:ℝ) := by linarith only [hsquare,hlow]
    have hq' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2
    rw [Real.sq_sqrt (by positivity : 0≤2/T)] at hq'
    have hhalf : 0 < T/2 := by positivity
    have hinv : ((Real.log (m:ℝ))^2)⁻¹ ≤ T/2 := by
      have hs : (T/2)⁻¹ ≤ (Real.log (m:ℝ))^2 := by
        rwa [show (T/2)⁻¹ = 2/T by field_simp]
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hhalf) hs
    exact hinv.trans ht.1

end RieszChaos
