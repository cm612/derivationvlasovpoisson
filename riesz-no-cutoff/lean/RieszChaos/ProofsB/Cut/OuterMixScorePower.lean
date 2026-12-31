module

public import RieszChaos.ProofsB.Cut.OuterMixTarget
public import RieszChaos.ProofsB.Cut.OuterPower
public import RieszChaos.ProofsB.IndFBase

@[expose] public section
namespace RieszChaos.ProofsB

open Set

theorem cut_outer_mix_split (z : ℝ) (hz : z ∈ Icc (0:ℝ) (17/100)) :
    let d := cut_outer_mix_d
    let ξ := midSubXi
    let y := cut_sub_independent_split z
    0 < y ∧ 1 - (2*ξ+d)*z - (1+d)*y ≤ -(1/2000) ∧
      -1/2 + (1-d-3*ξ/2)*z + (1/2-d)*y ≤ -(1/2000) := by
  intro d ξ y
  have hz₀ := hz.1
  have hz₁ := hz.2
  dsimp [d,ξ,y,cut_outer_mix_d,midSubXi,cut_sub_independent_split]
  exact ⟨by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 610000 in
theorem cut_outer_mix_shell_rate {N : ℕ} (hN : 2 ≤ N) {r : ℝ}
    (hr : (N:ℝ)^(-(17/100:ℝ)) ≤ r) (hr₁ : r ≤ 1) :
    let h := r^midSubXi
    let d := cut_outer_mix_d
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      h^(-(1/2:ℝ))*r^d+(N:ℝ)*h^2*r^d*b^(1+d)+
        (N:ℝ)^(-(1/2:ℝ))*h^(3/2:ℝ)*r^(-1+d)*b^(-1/2+d) ≤ 3*r^cut_outer_power := by
  intro h d
  have hN₁ : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp : 0 < (N:ℝ) := zero_lt_one.trans hN₁
  have hp : 0 < r := (Real.rpow_pos_of_pos hNp _).trans_le hr
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos hN₁
  let z := -Real.log r / Real.log (N:ℝ)
  have hz : Real.log r = -z * Real.log (N:ℝ) := by dsimp [z]; field_simp
  have hz₀ : 0 ≤ z := div_nonneg (by linarith [Real.log_nonpos hp.le hr₁]) hL.le
  have hz₁ : z ≤ 17/100 := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNp (-(17/100:ℝ))) hr
    rw [Real.log_rpow hNp] at hlog
    dsimp [z]
    rw [div_le_iff₀ hL]
    linarith
  obtain ⟨hy,hE₁,hE₂⟩ := cut_outer_mix_split z ⟨hz₀,hz₁⟩
  let y := cut_sub_independent_split z
  let b := (N:ℝ)^(-y)
  have hb : 0 < b := Real.rpow_pos_of_pos hNp _
  have hb₁ : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁.le (by linarith [hy])
  have hlogb : Real.log b = -y*Real.log (N:ℝ) := Real.log_rpow hNp _
  have ht₁ := indf_T1 hN₁ hp hb hz hlogb hE₁
  have ht₂ := indf_T2 hN₁ hp hb hz hlogb hE₂
  have hNpow : (N:ℝ)^(-(1/2000:ℝ)) ≤ r^cut_outer_power := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hr (by unfold cut_outer_power; norm_num))
    rw [← Real.rpow_mul hNp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN₁.le (by unfold cut_outer_power; norm_num)
  have hfirst : h^(-(1/2:ℝ))*r^d ≤ r^cut_outer_power := by
    dsimp [h,d]
    rw [← Real.rpow_mul hp.le,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp hr₁ (by norm_num [cut_outer_mix_d,cut_outer_power,midSubXi])
  refine ⟨b,hb,hb₁,?_⟩
  have H₁ : (N:ℝ)*h^2*r^d*b^(1+d) ≤ r^cut_outer_power := ht₁.trans hNpow
  have H₂ : (N:ℝ)^(-(1/2:ℝ))*h^(3/2:ℝ)*r^(-1+d)*b^(-1/2+d) ≤ r^cut_outer_power := ht₂.trans hNpow
  linarith only [hfirst,H₁,H₂]

set_option maxHeartbeats 440000 in
theorem cut_outer_mix_moment_power {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : (N:ℝ)^(-(17/100:ℝ)) ≤ r) (hr₁ : r ≤ 1) :
    r^(-(1/5000:ℝ))*(Real.sqrt (r^midSubXi)*r^((73:ℝ)/1000)+(N:ℝ)⁻¹*r^(-(1:ℝ)+73/1000))
      ≤ 2*r^(1/10:ℝ) := by
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N:ℝ) := zero_lt_one.trans_le hN₁
  have hp : 0 < r := (Real.rpow_pos_of_pos hNp _).trans_le hr
  have hinv : (N:ℝ)⁻¹ ≤ r^(100/17:ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hNp.le (-(17/100:ℝ))) hr
      (show 0 ≤ (100/17:ℝ) by norm_num)
    rwa [← Real.rpow_mul hNp.le,show -(17/100:ℝ)*(100/17) = (-1:ℝ) by norm_num,Real.rpow_neg_one] at h
  rw [mul_add]
  have hfirst : r^(-(1/5000:ℝ))*(Real.sqrt (r^midSubXi)*r^((73:ℝ)/1000)) ≤ r^(1/10:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le, ← Real.rpow_add hp (midSubXi*(1/2)) (73/1000), ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp hr₁ (by norm_num [midSubXi])
  have hsecond : r^(-(1/5000:ℝ))*((N:ℝ)⁻¹*r^(-(1:ℝ)+73/1000)) ≤ r^(1/10:ℝ) := by
    have hpos : 0 ≤ r^(-(1:ℝ)+73/1000) := by positivity
    have hfac : 0 ≤ r^(-(1/5000:ℝ)) := Real.rpow_nonneg hp.le _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hpos) hfac).trans ?_
    rw [← Real.rpow_add hp (100/17) (-1+73/1000),← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp hr₁ (by norm_num)
  linarith only [hfirst,hsecond]

end RieszChaos.ProofsB
