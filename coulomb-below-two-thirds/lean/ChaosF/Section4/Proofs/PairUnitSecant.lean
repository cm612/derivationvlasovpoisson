module
public import ChaosF.Section4.Proofs.PairRadial

@[expose] public section
namespace ChaosF.Proofs
open Set

/-- Uniform unit secant near the core, allowing the segment to cross
zero. On the crossing regime only the square-root size bound is
used, so no derivative at zero is required. -/
theorem pair_unit_secant {ζ : ℝ→ℝ} {C : ℝ} (hζ : Cutoff ζ) (hC : CutoffBound C ζ) (hC₀ : 0≤C)
    (x y : Pos) (hy : y≠0) (hy2 : ‖y‖≤2) :
    ‖coreForce ζ 1 x-coreForce ζ 1 y‖≤1000*(1+C)*‖x-y‖/Real.sqrt ‖y‖ := by
  have hyN := norm_pos_iff.mpr hy
  let d := ‖x-y‖
  let r := ‖y‖
  have hd : 0≤d := norm_nonneg _
  have hs : 0<Real.sqrt r := Real.sqrt_pos.2 hyN
  have hsr : Real.sqrt r≤2 := (Real.sqrt_le_iff).2 ⟨by norm_num,by linarith⟩
  by_cases hn : d≤r/2
  · have hxN : 0<‖x‖ := by linarith [norm_sub_norm_le y x,norm_sub_rev x y]
    by_cases hsmall : r≤1/2
    · have hxsmall : ‖x‖≤3/4 := by linarith [norm_sub_norm_le x y]
      rw [pair_unit_formula ζ x,pair_unit_formula ζ y,hζ.one_of_le _ hxN.le hxsmall,hζ.one_of_le _ hyN.le (by linarith : ‖y‖≤3/4)]
      simp only [one_smul,sub_self,zero_smul,add_zero]
      have he := pair_radial_secant (-sigmaStar) (by norm_num [sigmaStar,eta]) x y hy hn
      have hpow : (r/2)^(-sigmaStar)≤2/Real.sqrt r := by
        have he' := Real.rpow_le_rpow_of_exponent_ge (half_pos hyN) (show r/2≤1 by linarith) (show (-1/2:ℝ)≤-sigmaStar by norm_num [sigmaStar,eta])
        have hsq : Real.sqrt (r/2)=Real.sqrt r/Real.sqrt 2 := Real.sqrt_div hyN.le _
        calc
          _ ≤ (r/2)^(-1/2:ℝ) := he'
          _ = Real.sqrt 2/Real.sqrt r := by rw [neg_div,Real.rpow_neg (by positivity : 0≤r/2),←Real.sqrt_eq_rpow,hsq,inv_div]
          _ ≤ _ := div_le_div_of_nonneg_right ((Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩) hs.le
      have hσ : 1+|-sigmaStar|≤2 := by norm_num [sigmaStar,eta]
      refine he.trans ?_
      have h := mul_le_mul (mul_le_mul hσ hpow (Real.rpow_nonneg (by positivity) _) (by norm_num)) (le_refl d) hd (by positivity)
      refine h.trans ?_
      rw [show 2*(2/Real.sqrt r)*d=4*d/Real.sqrt r by ring]
      apply div_le_div_of_nonneg_right _ hs.le
      exact mul_le_mul_of_nonneg_right (by linarith) hd
    · have hrlo : 1/2≤r := le_of_not_ge hsmall
      have hσ : 1+|-sigmaStar|≤2 := by norm_num [sigmaStar,eta]
      have hpσ : (r/2)^(-sigmaStar)≤4 := by
        have h := Real.rpow_le_rpow_of_exponent_ge (half_pos hyN) (show r/2≤1 by linarith) (show (-1:ℝ)≤-sigmaStar by norm_num [sigmaStar,eta])
        rw [Real.rpow_neg_one] at h
        refine h.trans ?_
        rw [inv_eq_one_div]; exact (div_le_iff₀ (half_pos hyN)).2 (by linarith)
      have hp3 : (r/2)^(-3:ℝ)≤64 := by
        have h := Real.rpow_le_rpow_of_nonpos (show 0<(1/4:ℝ) by norm_num) (show 1/4≤r/2 by linarith) (show (-3:ℝ)≤0 by norm_num)
        exact h.trans_eq (by norm_num [Real.rpow_neg,Real.rpow_natCast])
      let F := fun z : Pos=>‖z‖^(-sigmaStar) • z
      let G := fun z : Pos=>‖z‖^(-3:ℝ) • z
      have hF : ‖F x-F y‖≤8*d := by
        refine (pair_radial_secant (-sigmaStar) (by norm_num [sigmaStar,eta]) x y hy hn).trans ?_
        have he := mul_le_mul hσ hpσ (Real.rpow_nonneg (show 0≤r/2 by positivity) (-sigmaStar)) (by norm_num : (0:ℝ)≤2)
        norm_num at he
        exact mul_le_mul_of_nonneg_right (by simpa only [abs_neg,r] using he) hd
      have hG : ‖G x-G y‖≤256*d := by
        have h := pair_radial_secant (-3) (by norm_num) x y hy hn
        have he : 1+|(-3:ℝ)|=4 := by norm_num
        rw [he] at h
        exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hd)
      have hFy : ‖F y‖≤2 := by
        unfold F
        rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hyN.le _),←Real.rpow_add_one hyN.ne']
        by_cases hh : ‖y‖≤1
        · exact (Real.rpow_le_one (by positivity) hh (by norm_num [sigmaStar,eta])).trans (by norm_num)
        · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hh) (by norm_num [sigmaStar,eta] : -sigmaStar+1≤1)).trans (by rw [Real.rpow_one]; exact hy2)
      have hGy : ‖G y‖≤4 := by
        unfold G
        rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hyN.le _),←Real.rpow_add_one hyN.ne']
        have h := Real.rpow_le_rpow_of_nonpos (show 0<(1/2:ℝ) by norm_num) hrlo (show (-3:ℝ)+1≤0 by norm_num)
        exact h.trans_eq (by norm_num [Real.rpow_neg,Real.rpow_natCast])
      have hcut : ‖ζ ‖x‖-ζ ‖y‖‖≤C*d := (pair_cutoff_secant hζ hC _ _ hxN hyN).trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hC₀)
      have hcut' : ‖(1-ζ ‖x‖)-(1-ζ ‖y‖)‖≤C*d := by
        rw [show (1-ζ ‖x‖)-(1-ζ ‖y‖)=-(ζ ‖x‖-ζ ‖y‖) by ring,norm_neg]; exact hcut
      have hχx := hζ.mem_Icc ‖x‖ hxN.le
      have hζx : ‖ζ ‖x‖‖≤1 := by rw [Real.norm_of_nonneg hχx.1]; exact hχx.2
      have hζx' : ‖1-ζ ‖x‖‖≤1 := by rw [Real.norm_of_nonneg (sub_nonneg.mpr hχx.2)]; linarith [hχx.1]
      have htrF : ‖ζ ‖x‖ • F x-ζ ‖y‖ • F y‖≤8*d+2*(C*d) := by
        rw [show ζ ‖x‖ • F x-ζ ‖y‖ • F y=ζ ‖x‖ • (F x-F y)+(ζ ‖x‖-ζ ‖y‖) • F y by rw [smul_sub,sub_smul]; abel]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul]
        have h1 := mul_le_mul hζx hF (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
        have h2 := mul_le_mul hcut hFy (norm_nonneg _) (mul_nonneg hC₀ hd)
        linarith
      have htrG : ‖(1-ζ ‖x‖) • G x-(1-ζ ‖y‖) • G y‖≤256*d+4*(C*d) := by
        rw [show (1-ζ ‖x‖) • G x-(1-ζ ‖y‖) • G y=(1-ζ ‖x‖) • (G x-G y)+((1-ζ ‖x‖)-(1-ζ ‖y‖)) • G y by
          have he (a b : ℝ) (u v : Pos) : a • u-b • v=a • (u-v)+(a-b) • v := by rw [smul_sub,sub_smul]; abel
          exact he _ _ _ _]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul]
        have h1 := mul_le_mul hζx' hG (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
        have h2 := mul_le_mul hcut' hGy (norm_nonneg _) (mul_nonneg hC₀ hd)
        linarith
      rw [pair_unit_formula ζ x,pair_unit_formula ζ y]
      change ‖ζ ‖x‖ • F x+(1-ζ ‖x‖) • G x-(ζ ‖y‖ • F y+(1-ζ ‖y‖) • G y)‖≤_
      rw [show ζ ‖x‖ • F x+(1-ζ ‖x‖) • G x-(ζ ‖y‖ • F y+(1-ζ ‖y‖) • G y)=
        (ζ ‖x‖ • F x-ζ ‖y‖ • F y)+((1-ζ ‖x‖) • G x-(1-ζ ‖y‖) • G y) by abel]
      refine (norm_add_le _ _).trans ((add_le_add htrF htrG).trans ?_)
      apply (le_div_iff₀ hs).2
      have hh := mul_le_mul_of_nonneg_left hsr (show 0≤8*d+2*(C*d)+(256*d+4*(C*d)) by positivity)
      nlinarith only [hh,mul_nonneg hC₀ hd,hd]
  · have hd' : r≤2*d := by linarith [lt_of_not_ge hn]
    have hx : ‖x‖≤3*d := by linarith [norm_sub_norm_le x y]
    have hsx : Real.sqrt ‖x‖≤2*Real.sqrt d := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity,?_⟩
      nlinarith [Real.sq_sqrt hd]
    have hsy : Real.sqrt r≤2*Real.sqrt d := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity,?_⟩
      nlinarith [Real.sq_sqrt hd]
    refine (norm_sub_le _ _).trans ((add_le_add (pair_unit_sqrt_size hζ x) (pair_unit_sqrt_size hζ y)).trans ?_)
    apply (le_div_iff₀ hs).2
    have h1 := mul_le_mul_of_nonneg_right hsx hs.le
    have h2 := mul_le_mul_of_nonneg_right hsy hs.le
    have h3 := mul_le_mul_of_nonneg_left hsy (Real.sqrt_nonneg d)
    nlinarith only [h1,h2,h3,Real.sq_sqrt hd,mul_nonneg hC₀ hd,hd]

end ChaosF.Proofs
