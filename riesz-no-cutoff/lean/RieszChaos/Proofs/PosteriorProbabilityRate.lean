module
public import RieszChaos.Proofs.PosteriorRates

@[expose] public section
namespace RieszChaos.Proofs
open Filter Asymptotics
open scoped Topology

noncomputable def pr_tau (n : ℝ) := Real.exp (-n^((9:ℝ)/1000))

theorem posterior_hoeffding_eventually (C Ch ch : ℝ) (hC : 0<C) (hCh : 0<Ch) (hch : 0<ch) :
    ∀ᶠ n : ℝ in atTop, ∀ m l : ℝ, 2≤m → 0≤l → m≤n^((1:ℝ)/10000) → l≤C*m^6 →
    Ch*l^2*Real.exp (-ch*n^((1:ℝ)/50)/m^48)≤pr_tau n := by
  have hpow := (isLittleO_rpow_exp_pos_mul_atTop (1/5) (b:=ch/2) (by positivity)).comp_tendsto
    (tendsto_rpow_atTop (show 0<(1:ℝ)/100 by norm_num))
  have hsmall := hpow.bound (show 0<1/(Ch*C^2) by positivity)
  filter_upwards [hsmall,eventually_ge_atTop (1:ℝ),
    eventual_power_dom (2/ch) ((9:ℝ)/1000) ((1:ℝ)/100) (by norm_num)] with n hn h1 hlarge
  have hn0 : 0<n := by linarith
  intro m l hm hl hmn hell
  have hm0 : 0<m := by linarith
  obtain ⟨_,_,_,hm48,hL⟩ := posterior_m_ell_bounds n m l C h1 hm0.le hC.le hmn hell
  have hl2 : l^2≤C^2*n^((2:ℝ)/1000) := by
    calc
      _ ≤ (C*n^((1:ℝ)/1000))^2 := pow_le_pow_left₀ hl hL _
      _ = _ := by rw [mul_pow,←Real.rpow_natCast (n^((1:ℝ)/1000)) 2,←Real.rpow_mul hn0.le]; congr 2 <;> norm_num
  have hmin : n^((1:ℝ)/100)≤n^((1:ℝ)/50)/m^48 := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ n^((1:ℝ)/100)*n^((1:ℝ)/100) := by gcongr
      _ = _ := by rw [←Real.rpow_add hn0]; congr 1; norm_num
  have hf : Ch*C^2*n^((2:ℝ)/1000)≤Real.exp (ch/2*n^((1:ℝ)/100)) := by
    change ‖(n^((1:ℝ)/100))^((1:ℝ)/5)‖≤1/(Ch*C^2)*‖Real.exp (ch/2*n^((1:ℝ)/100))‖ at hn
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),←Real.rpow_mul hn0.le] at hn
    have he : (1:ℝ)/100*(1/5)=2/1000 := by norm_num
    rw [he] at hn
    have hpos : 0<Ch*C^2 := by positivity
    have hh : n^((2:ℝ)/1000)≤Real.exp (ch/2*n^((1:ℝ)/100))/(Ch*C^2) := by
      simpa [div_eq_mul_inv,mul_comm] using hn
    have hh' := (le_div_iff₀ hpos).mp hh
    simpa [mul_comm] using hh' 
  have hlarge' : n^((9:ℝ)/1000)≤ch/2*n^((1:ℝ)/100) := by
    have he := mul_le_mul_of_nonneg_left hlarge (show 0≤ch/2 by positivity)
    have he' : ch/2*(2/ch*n^((9:ℝ)/1000))=n^((9:ℝ)/1000) := by field_simp
    rw [he'] at he
    exact he
  calc
    _ ≤ (Ch*C^2*n^((2:ℝ)/1000))*Real.exp (-ch*n^((1:ℝ)/100)) := by
      have hcoef : Ch*l^2≤Ch*C^2*n^((2:ℝ)/1000) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hl2 hCh.le
      have hexp : Real.exp (-ch*n^((1:ℝ)/50)/m^48)≤Real.exp (-ch*n^((1:ℝ)/100)) := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc]
        nlinarith [mul_le_mul_of_nonneg_left hmin hch.le]
      exact mul_le_mul hcoef hexp (by positivity) (by positivity)
    _ ≤ Real.exp (ch/2*n^((1:ℝ)/100))*Real.exp (-ch*n^((1:ℝ)/100)) := by gcongr
    _ = Real.exp (-(ch/2)*n^((1:ℝ)/100)) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end RieszChaos.Proofs
