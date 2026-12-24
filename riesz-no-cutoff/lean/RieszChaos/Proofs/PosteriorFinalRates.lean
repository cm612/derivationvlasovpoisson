module
public import RieszChaos.Proofs.PosteriorProbabilityRate

@[expose] public section
namespace RieszChaos.Proofs
open Filter
open scoped Topology

noncomputable def pr_R (C n : ℝ) :=
  Real.exp (C*(n^(-(439:ℝ)/1000)+2*n^(-(29:ℝ)/1000)))
noncomputable def pr_T (n : ℝ) := Real.exp (2*pr_eps n)/pr_delta n
noncomputable def pr_error (n : ℝ) := 2*Real.exp (-n^((9:ℝ)/1000)/4)

theorem exp_pow_le (s : ℝ) (k : ℕ) (hs : 0≤1+s) :
    (1+s)^k≤Real.exp ((k:ℝ)*s) := by
  calc
    _ ≤ (Real.exp s)^k := pow_le_pow_left₀ hs (by linarith [Real.add_one_le_exp s]) _
    _ = _ := by rw [Real.exp_nat_mul]

theorem posterior_volume_factors (C : ℝ) (hC : 0<C) :
    ∀ᶠ n : ℝ in atTop, ∀ ell : ℕ, ∀ a : ℝ, 0<a →
      n^(-(1:ℝ)/100)≤a → (ell:ℝ)≤C*n^((1:ℝ)/1000) →
      ((a+pr_d n)/a)^ell ≤ pr_R C n ∧
      ((a+pr_d n)/a)^ell*(pr_d n/(pr_d n-pr_b n))^ell ≤ pr_R C n := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    eventual_power_dom 2 (-(3:ℝ)/100) 0 (by norm_num)] with n hn hsmall
  have hn0 : 0<n := by positivity
  have h1 : 1<n := by linarith
  intro ell a ha ha' hell
  let d := pr_d n
  let b := pr_b n
  have hd : 0<d := by dsimp [d,pr_d]; positivity
  have hb : 0<b := by dsimp [b,pr_b]; positivity
  have hr : 0<d-b := by dsimp [d,b,pr_d,pr_b]; exact sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num))
  have hbdiv : b/d=n^(-(3:ℝ)/100) := by
    dsimp [b,d,pr_b,pr_d]
    rw [←Real.rpow_sub hn0]; congr 1; norm_num
  have hba : b≤d/2 := by
    rw [←hbdiv,Real.rpow_zero] at hsmall
    have hh : b/d≤1/2 := by linarith
    have hh' := (div_le_iff₀ hd).mp hh
    linarith
  have hx : d/a≤n^(-(44:ℝ)/100) := by
    calc
      _ ≤ d/n^(-(1:ℝ)/100) := div_le_div_of_nonneg_left hd.le (by positivity) ha'
      _ = _ := by dsimp [d,pr_d]; rw [←Real.rpow_sub hn0]; congr 1; norm_num
  have hy : b/(d-b)≤2*n^(-(3:ℝ)/100) := by
    calc
      _ ≤ b/(d/2) := div_le_div_of_nonneg_left hb.le (by positivity) (by linarith)
      _ = _ := by rw [div_div_eq_mul_div,mul_comm b 2,mul_div_assoc,hbdiv]
  have hX : ((a+d)/a)^ell≤Real.exp (C*n^(-(439:ℝ)/1000)) := by
    rw [add_div,div_self ha.ne']
    apply (exp_pow_le (d/a) ell (by positivity)).trans
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ C*n^((1:ℝ)/1000)*n^(-(44:ℝ)/100) := by gcongr
      _ = _ := by rw [mul_assoc,←Real.rpow_add hn0]; congr 2; norm_num
  have hY : (d/(d-b))^ell≤Real.exp (2*C*n^(-(29:ℝ)/1000)) := by
    rw [show d/(d-b)=1+b/(d-b) by field_simp; ring]
    apply (exp_pow_le (b/(d-b)) ell (by positivity)).trans
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ C*n^((1:ℝ)/1000)*(2*n^(-(3:ℝ)/100)) := by gcongr
      _ = _ := by
        have he : n^((1:ℝ)/1000)*n^(-(3:ℝ)/100)=n^(-(29:ℝ)/1000) := by rw [←Real.rpow_add hn0]; congr 1; norm_num
        rw [←he]; ring
  constructor
  · refine hX.trans (Real.exp_le_exp.mpr ?_)
    have hnon : 0≤C*(2*n^(-(29:ℝ)/1000)) := by positivity
    linarith
  · calc
      _ ≤ Real.exp (C*n^(-(439:ℝ)/1000))*Real.exp (2*C*n^(-(29:ℝ)/1000)) := by gcongr
      _ = _ := by unfold pr_R; rw [←Real.exp_add]; congr 1; ring

theorem posterior_error_eventually (C c' : ℝ) (hC : 0<C) (hc' : 0<c') :
    ∀ᶠ n : ℝ in atTop, ∀ e : ℝ, e≤4*C^3*n^((1:ℝ)/1000) →
      2*(pr_tau n)^((1:ℝ)/2)*Real.exp (c'*e)≤pr_error n := by
  filter_upwards [eventual_power_dom (16*c'*C^3) ((1:ℝ)/1000) ((9:ℝ)/1000) (by norm_num)] with n hn
  intro e he
  have hcoef : c'*e≤n^((9:ℝ)/1000)/4 := by
    nlinarith [mul_le_mul_of_nonneg_left he hc'.le]
  unfold pr_tau pr_error
  rw [←Real.exp_mul, mul_assoc,←Real.exp_add]
  gcongr
  nlinarith

theorem posterior_factor_tendsto_one (C : ℝ) :
    Tendsto (fun N : ℕ => pr_R C (N:ℝ)*(pr_T (N:ℝ)+pr_error (N:ℝ))) atTop (𝓝 1) := by
  have hR : Tendsto (fun N : ℕ => pr_R C (N:ℝ)) atTop (𝓝 1) := by
    have h := ((rpow_natCast_tendsto_zero (-(439:ℝ)/1000) (by norm_num)).add
      ((rpow_natCast_tendsto_zero (-(29:ℝ)/1000) (by norm_num)).const_mul 2)).const_mul C
    simpa [pr_R,Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h
  have hT : Tendsto (fun N : ℕ => pr_T (N:ℝ)) atTop (𝓝 1) := by
    have hε := (rpow_natCast_tendsto_zero (-(1:ℝ)/4) (by norm_num)).const_mul 2
    have hδ := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub
      (rpow_natCast_tendsto_zero (-(3:ℝ)/100) (by norm_num))
    have he := (Real.continuous_exp.continuousAt.tendsto.comp hε).div hδ (by norm_num)
    convert he using 1
    · funext N; rfl
    · simp
  have herror : Tendsto (fun N : ℕ => pr_error (N:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_atTop (show 0<(9:ℝ)/1000 by norm_num)).comp tendsto_natCast_atTop_atTop
    have h' := (tendsto_const_mul_atBot_of_neg (show -(1:ℝ)/4<0 by norm_num)).mpr h
    have h'' := (Real.tendsto_exp_atBot.comp h').const_mul 2
    convert h'' using 2 <;> simp [pr_error,Function.comp_def] <;> ring
  simpa using hR.mul (hT.add herror)

end RieszChaos.Proofs
