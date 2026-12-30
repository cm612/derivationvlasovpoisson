module

public import RieszChaos.ProofsB.InfoGram.BlockScale

/-! # Admissible posterior block at polynomial scale -/

@[expose] public section
namespace RieszChaos
open Filter Set
open scoped Topology

/-- A single dyadic choice works uniformly on the middle time interval.
The exponent only depends on the required perturbation regularity. -/
theorem infoGram_finite_block_eventually (ε D T : ℝ) (hε : 0 < ε)
    (hεsmall : ε ≤ (1:ℝ)/10000) (hD : 0 ≤ D) (ha : ε*D ≤ (1:ℝ)/100)
    (hT : 0 < T) :
    ∀ᶠ N : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧
      let m := (2^j : ℕ)
      (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧
      (N:ℝ)^(-(1:ℝ)/100) ≤ (m:ℝ)^(-D) ∧
      (ε/2)*Real.log N ≤ Real.log m ∧
      ∀ t ∈ fixedMidTimeInterval T, ((Real.log m)^2)⁻¹ ≤ t := by
  let B := max (2*Real.log 2) (2*Real.sqrt (2/T))
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (B/ε),eventually_ge_atTop (2:ℕ)] with N hbig hN
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlogN : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hB : B ≤ ε*Real.log (N:ℝ) := by
    have h := (div_le_iff₀ hε).mp hbig
    rwa [mul_comm] at h
  have htwo := (le_max_left (2*Real.log 2) (2*Real.sqrt (2/T))).trans hB
  have hsquare := (le_max_right (2*Real.log 2) (2*Real.sqrt (2/T))).trans hB
  obtain ⟨j,hj,hu,hl⟩ := infoGram_dyadic_block (ε*Real.log N)
    (by linarith only [htwo,Real.log_nonneg (by norm_num : (1:ℝ)≤2)])
  let m := (2^j:ℕ)
  have hm : 2 ≤ m := show 2^1 ≤ 2^j from Nat.pow_le_pow_right (by decide : 0<2) hj
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hlow : (ε/2)*Real.log N ≤ Real.log m := by
    change (ε/2)*Real.log N ≤ Real.log ((2^j:ℕ):ℝ)
    linarith only [hl,htwo]
  refine ⟨j,hj,?_ ,?_ ,hlow,?_⟩
  · change (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000)
    rw [Real.rpow_def_of_pos hN₀,← Real.exp_log hm₀]
    exact Real.exp_le_exp.mpr (hu.trans (by
      rw [mul_comm (Real.log _)]
      exact mul_le_mul_of_nonneg_right hεsmall hlogN))
  · apply infoGram_posterior_width (by omega) hm hD
    calc
      D*Real.log (m:ℝ) ≤ D*(ε*Real.log N) := mul_le_mul_of_nonneg_left hu hD
      _ = (ε*D)*Real.log N := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right ha hlogN).trans_eq (by ring)
  · intro t ht
    have hq : Real.sqrt (2/T) ≤ Real.log (m:ℝ) := by
      linarith only [hsquare,hlow]
    have hq' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2
    rw [Real.sq_sqrt (by positivity : 0≤2/T)] at hq'
    have hhalf : 0 < T/2 := by positivity
    have hinv : ((Real.log (m:ℝ))^2)⁻¹ ≤ T/2 := by
      have hs : (T/2)⁻¹ ≤ (Real.log (m:ℝ))^2 := by
        rwa [show (T/2)⁻¹ = 2/T by field_simp]
      have hs0 : 0 < (Real.log (m:ℝ))^2 := (inv_pos.mpr hhalf).trans_le hs
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hhalf) hs
    exact hinv.trans ht.1

end RieszChaos
