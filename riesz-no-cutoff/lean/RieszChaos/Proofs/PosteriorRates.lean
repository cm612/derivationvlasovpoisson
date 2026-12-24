module
public import RieszChaos.Proofs.PosteriorProductFit

@[expose] public section
namespace RieszChaos.Proofs
open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable def pr_d (n : ℝ) := n^(-(45:ℝ)/100)
noncomputable def pr_b (n : ℝ) := n^(-(48:ℝ)/100)
noncomputable def post_G (n : ℝ) := 2*n^((51:ℝ)/100)
noncomputable def pr_K (n : ℝ) := n^((105:ℝ)/100)
noncomputable def pr_eps (n : ℝ) := n^(-(1:ℝ)/4)
noncomputable def pr_delta (n : ℝ) := 1-n^(-(3:ℝ)/100)

theorem real_pow_le_rpow_of_le {n m p q : ℝ} {j : ℕ}
    (hn : 1≤n) (hm : 0≤m) (h : m≤n^p) (hj : p*(j:ℝ)≤q) : m^j≤n^q := by
  calc
    _ ≤ (n^p)^j := pow_le_pow_left₀ hm h _
    _ = n^(p*(j:ℝ)) := by rw [Real.rpow_mul (by linarith : 0≤n),Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn hj

theorem eventual_power_dom (A p q : ℝ) (hpq : p<q) :
    ∀ᶠ n : ℝ in atTop, A*n^p≤n^q := by
  have h := (tendsto_rpow_atTop (show 0<q-p by linarith)).eventually_ge_atTop A
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with n hn h1
  calc
    _ ≤ n^(q-p)*n^p := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [←Real.rpow_add (by linarith : 0<n)]; congr 1; ring

theorem rpow_natCast_tendsto_zero (p : ℝ) (hp : p<0) :
    Tendsto (fun N : ℕ => (N:ℝ)^p) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show 0 < -p by linarith)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

theorem posterior_m_ell_bounds (n m l C : ℝ) (hn : 1≤n) (hm : 0≤m) (hC : 0≤C)
    (hmn : m≤n^((1:ℝ)/10000)) (hl : l≤C*m^6) :
    m^9≤n^((1:ℝ)/100) ∧ m^18≤n^((1:ℝ)/100) ∧ m^27≤n^((1:ℝ)/100) ∧
    m^48≤n^((1:ℝ)/100) ∧ l≤C*n^((1:ℝ)/1000) := by
  refine ⟨real_pow_le_rpow_of_le hn hm hmn (by norm_num),real_pow_le_rpow_of_le hn hm hmn (by norm_num),
    real_pow_le_rpow_of_le hn hm hmn (by norm_num),real_pow_le_rpow_of_le hn hm hmn (by norm_num),?_⟩
  exact hl.trans (mul_le_mul_of_nonneg_left (real_pow_le_rpow_of_le hn hm hmn (by norm_num)) hC)

theorem posterior_rate_bounds (c C Cstar : ℝ) (hc : 0<c) (hC : 0<C) (hCs : 0<Cstar) :
    ∀ᶠ n : ℝ in atTop, 1≤n ∧
      2*pr_d n≤n^(-(1:ℝ)/100) ∧ 0<pr_d n-pr_b n ∧ 0<pr_delta n ∧
      post_G n/(n*c)≤pr_b n/2 ∧
      ∀ l m : ℝ, 0≤l → 0≤m → m≤n^((1:ℝ)/10000) → l≤C*m^6 →
      n*Cstar*m^27≤pr_K n ∧
      6*(post_G n+pr_K n*l^2*pr_d n)*l*(pr_d n)^2≤pr_eps n ∧
      pr_delta n≤1-l*(n*c)⁻¹/(pr_b n/2)^2 := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    eventual_power_dom 2 (-(45:ℝ)/100) (-(1:ℝ)/100) (by norm_num),
    eventual_power_dom (4/c) (-(49:ℝ)/100) (-(48:ℝ)/100) (by norm_num),
    eventual_power_dom Cstar ((101:ℝ)/100) ((105:ℝ)/100) (by norm_num),
    eventual_power_dom (12*C+6*C^3) (-(29:ℝ)/100) (-(1:ℝ)/4) (by norm_num),
    eventual_power_dom (4*C/c) (-(39:ℝ)/1000) (-(3:ℝ)/100) (by norm_num)] with n hn hd ht hK he hδ
  have hn1 : 1≤n := by linarith
  have hn0 : 0<n := by positivity
  have hn' : 1<n := by linarith
  refine ⟨hn1,hd,?_,?_,?_,?_⟩
  · unfold pr_d pr_b
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hn' (by norm_num))
  · unfold pr_delta
    exact sub_pos.mpr (by simpa using Real.rpow_lt_rpow_of_exponent_lt hn' (show -(3:ℝ)/100<0 by norm_num))
  · have h : 2*(post_G n/(n*c)) = (4/c)*n^(-(49:ℝ)/100) := by
      unfold post_G
      have hp : n^(-(49:ℝ)/100)*n=n^((51:ℝ)/100) := by
        calc
          _ = n^(-(49:ℝ)/100)*n^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hn0]; congr 1; norm_num
      field_simp [hc.ne',hn0.ne']
      nlinarith
    change post_G n/(n*c)≤n^(-(48:ℝ)/100)/2
    linarith
  · intro l m hl hm hmn hml
    obtain ⟨hm9,hm18,hm27,hm48,hl'⟩ := posterior_m_ell_bounds n m l C hn1 hm hC.le hmn hml
    refine ⟨?_,?_,?_⟩
    · calc
        _ ≤ n*Cstar*n^((1:ℝ)/100) := by gcongr
        _ = Cstar*n^((101:ℝ)/100) := by
          calc
            _ = Cstar*(n^(1:ℝ)*n^((1:ℝ)/100)) := by rw [Real.rpow_one]; ring
            _ = _ := by rw [←Real.rpow_add hn0]; congr 2 <;> norm_num
        _ ≤ _ := hK
    · calc
        _ ≤ 6*(post_G n+pr_K n*(C*n^((1:ℝ)/1000))^2*pr_d n)*(C*n^((1:ℝ)/1000))*(pr_d n)^2 := by gcongr <;> simp only [post_G,pr_K,pr_d] <;> positivity
        _ = 12*C*n^(-(389:ℝ)/1000)+6*C^3*n^(-(297:ℝ)/1000) := by
          unfold post_G pr_K pr_d
          have hp1 : n^((51:ℝ)/100)*n^((1:ℝ)/1000)*(n^(-(45:ℝ)/100))^2=n^(-(389:ℝ)/1000) := by
            rw [←Real.rpow_natCast (n^(-(45:ℝ)/100)) 2,←Real.rpow_mul hn0.le,
              ←Real.rpow_add hn0,←Real.rpow_add hn0]
            congr 1; norm_num
          have hp2 : n^((105:ℝ)/100)*(n^((1:ℝ)/1000))^3*(n^(-(45:ℝ)/100))^3=n^(-(297:ℝ)/1000) := by
            rw [←Real.rpow_natCast (n^((1:ℝ)/1000)) 3,←Real.rpow_natCast (n^(-(45:ℝ)/100)) 3,
              ←Real.rpow_mul hn0.le,←Real.rpow_mul hn0.le,←Real.rpow_add hn0,←Real.rpow_add hn0]
            congr 1; norm_num
          rw [←hp1,←hp2]; ring
        _ ≤ (12*C+6*C^3)*n^(-(29:ℝ)/100) := by
          rw [add_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : -(389:ℝ)/1000≤-(29:ℝ)/100)) (by positivity))
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : -(297:ℝ)/1000≤-(29:ℝ)/100)) (by positivity))
        _ ≤ _ := he
    · have hh : l*(n*c)⁻¹/(pr_b n/2)^2≤(4*C/c)*n^(-(39:ℝ)/1000) := by
        calc
          _ ≤ (C*n^((1:ℝ)/1000))*(n*c)⁻¹/(pr_b n/2)^2 := by gcongr
          _ = _ := by
            unfold pr_b
            have hp : n^(-(39:ℝ)/1000)*n*(n^(-(48:ℝ)/100))^2=n^((1:ℝ)/1000) := by
              calc
                _ = n^(-(39:ℝ)/1000)*n^(1:ℝ)*(n^(-(48:ℝ)/100))^2 := by rw [Real.rpow_one]
                _ = _ := by
                  rw [←Real.rpow_natCast (n^(-(48:ℝ)/100)) 2,←Real.rpow_mul hn0.le,
                    ←Real.rpow_add hn0,←Real.rpow_add hn0]
                  congr 1; norm_num
            field_simp [hc.ne',hn0.ne',Real.rpow_pos_of_pos hn0 _ |>.ne']
            nlinarith
      unfold pr_delta
      linarith

end RieszChaos.Proofs
