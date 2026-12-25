module

public import RieszChaos.ProofsB.InfoGram.SmoothScale

/-! # A geometrically spaced log mesh with all-N coverage at the smooth rate -/

@[expose] public section
namespace RieszChaos
open Filter Set
open scoped Topology

/-- The mesh has exponentially growing log size, so a width exponent
linear in the block number is compatible with the log N / log log N
rate and with all derivatives of the same initial ensemble. -/
theorem infoGram_geometric_smooth_mesh (ε D : ℝ) (hε : 0<ε)
    (hSmall : ε ≤ (1:ℝ)/10000) (hD : 0≤D)
    (hWidth : ε*(D+3) ≤ (1:ℝ)/100) :
    ∀ᶠ N : ℕ in atTop,∃ j : ℕ,
      let m := (2^(2^j:ℕ):ℕ)
      (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧
      (N:ℝ)^(-(1:ℝ)/100) ≤ (m:ℝ)^(-(D+j+1)) ∧
      (ε/4)*fixedLN N ≤ Real.log m := by
  have hLog₂ : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0<(2:ℝ))
    norm_num at h
    linarith
  have hLog₂p : 0<Real.log 2 := by linarith
  have hNatLog : Tendsto (fun N : ℕ=>Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [infoGram_fixedLN_tendsto.eventually_ge_atTop (2*Real.log 2/ε),
    hNatLog.eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (2:ℕ)] with N hBig hLog hN
  let Λ := Real.log (2+Real.log N)
  have hΛ : 1≤Λ := by
    unfold Λ
    rw [←Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hNlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hLN : fixedLN N ≤ Real.log (N:ℝ) := div_le_self hNlog hΛ
  have hBig' : 2*Real.log 2 ≤ ε*fixedLN N := by
    have h := (div_le_iff₀ hε).mp hBig
    linarith only [h]
  obtain ⟨q,hq,hqu,hql⟩ := infoGram_dyadic_block (ε*fixedLN N) (by linarith)
  let j := Nat.log 2 q
  let p : ℕ := 2^j
  let m : ℕ := 2^p
  have hp : p≤q := Nat.pow_log_le_self _ (by omega)
  have hp₀ : 0<p := by dsimp [p]; positivity
  have hqlt : q<2*p := by
    have H := Nat.lt_pow_succ_log_self (by norm_num : 1<2) q
    simpa only [p,j,pow_succ,mul_comm] using H
  have hm : 2≤m := show 2^1≤2^p from Nat.pow_le_pow_right (by norm_num) hp₀
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hm₀ : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hLogPow (x : ℕ) : Real.log ((2^x:ℕ):ℝ)=(x:ℝ)*Real.log 2 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [hLogPow] at hqu hql
  have he : Real.log (m:ℝ)=(p:ℝ)*Real.log 2 := hLogPow p
  have hu : Real.log (m:ℝ) ≤ ε*fixedLN N := by
    rw [he]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hLog₂p.le).trans hqu
  have hl : (ε/4)*fixedLN N ≤ Real.log (m:ℝ) := by
    have hs := mul_lt_mul_of_pos_right (show (q:ℝ)<2*(p:ℝ) by exact_mod_cast hqlt) hLog₂p
    rw [he]
    linarith only [hs,hBig',hql]
  have hqN : (q:ℝ) ≤ Real.log N := by
    apply le_of_mul_le_mul_right _ hLog₂p
    exact hqu.trans ((mul_le_mul_of_nonneg_left hLN hε.le).trans
      ((mul_le_mul_of_nonneg_right (show ε ≤ Real.log 2 by linarith) hNlog).trans_eq (by ring)))
  have hj : (j:ℝ) ≤ 2*Λ := by
    have hs := Real.log_le_log (show 0<(p:ℝ) by positivity)
      ((show (p:ℝ)≤q by exact_mod_cast hp).trans (hqN.trans (show Real.log (N:ℝ) ≤ 2+Real.log (N:ℝ) by linarith)))
    change Real.log ((2^j:ℕ):ℝ) ≤ Λ at hs
    rw [hLogPow] at hs
    nlinarith [mul_le_mul_of_nonneg_left hLog₂ (Nat.cast_nonneg j : (0:ℝ)≤j)]
  have hDj : D+(j:ℝ)+1 ≤ (D+3)*Λ := by
    nlinarith [mul_le_mul_of_nonneg_left hΛ (show 0≤D+1 by positivity)]
  refine ⟨j,?_,?_,hl⟩
  · change (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000)
    rw [Real.rpow_def_of_pos hN₀,←Real.exp_log hm₀]
    exact Real.exp_le_exp.mpr (hu.trans ((mul_le_mul_of_nonneg_left hLN hε.le).trans
      ((mul_le_mul_of_nonneg_right hSmall hNlog).trans_eq (by ring))))
  · apply infoGram_posterior_width (by omega) hm (show 0≤D+(j:ℝ)+1 by positivity)
    calc
      _ ≤ ((D+3)*Λ)*(ε*fixedLN N) := mul_le_mul hDj hu (by positivity) (by positivity)
      _ = (ε*(D+3))*Real.log N := by
        unfold fixedLN
        change (D+3)*Λ*(ε*(Real.log (N:ℝ)/Λ))=_
        field_simp [show Λ≠0 by linarith]
      _ ≤ Real.log N/100 := (mul_le_mul_of_nonneg_right hWidth hNlog).trans_eq (by ring)

end RieszChaos
