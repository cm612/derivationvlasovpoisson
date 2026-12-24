module
public import ChaosF.Section4.Proofs.PointwiseCutoff

@[expose] public section
namespace ChaosF.Proofs
open Set

/-- Coulomb secant with the reference separation at least d and
relative error at most d/4. -/
theorem pointwise_far_secant {ζ : ℝ→ℝ} (hζ : Cutoff ζ) {ε d : ℝ}
    (hε : 0<ε) (hd : 0<d) (hed : ε≤d/4) (x y : Pos)
    (hy : d≤‖y‖) (hxy : ‖x-y‖≤d/4) :
    ‖coreForce ζ ε x-coreForce ζ ε y‖≤32*((max d ‖y‖)^3)⁻¹*‖x-y‖ := by
  have hY : 0<‖y‖ := hd.trans_le hy
  have hx : ε≤‖x‖ := by linarith [norm_sub_norm_le y x,norm_sub_rev x y]
  have hYε : ε≤‖y‖ := by linarith
  rw [xt_coreForce_far hζ hε hx,xt_coreForce_far hζ hε hYε,max_eq_right hy]
  have he := pair_radial_secant (-3) (by norm_num) x y (norm_pos_iff.mp hY) (by linarith : ‖x-y‖≤‖y‖/2)
  simp only [Real.rpow_neg (norm_nonneg _),Real.rpow_neg (by positivity : 0≤‖y‖/2),show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at he
  refine he.trans_eq ?_
  norm_num
  field_simp [hY.ne'] <;> norm_num

/-- Uniform cutoff secants in the exterior. All derivatives of the
physical soft profile disappear here, since it is already Coulomb
where the exterior factor is nonzero. -/
theorem pointwise_exterior_secant {χ : ℝ→ℝ} (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∀ ζ : ℝ→ℝ,Cutoff ζ → ∀ ε d : ℝ,0<ε → 0<d → ε≤d/4 →
      ∀ x y : Pos,‖x-y‖≤d/4 →
        ‖outForce χ ζ ε d x-outForce χ ζ ε d y‖≤C*((max d ‖y‖)^3)⁻¹*‖x-y‖ := by
  obtain ⟨D,hD,hLip⟩ := pair_radial_cutoff_lip hχ
  let C := 8*(2048+64*D)+32
  refine ⟨C,by unfold C; positivity,?_⟩
  intro ζ hζ ε d hε hd hed x y hxy
  have hdiff : ‖χ (‖x‖/(d/4))-χ (‖y‖/(d/4))‖≤4*D/d*‖x-y‖ := by
    have he := hLip (‖x‖/(d/4)) (‖y‖/(d/4))
    rw [←sub_div,abs_div,abs_of_pos (by positivity : 0<d/4)] at he
    exact he.trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) (by positivity)) hD.le).trans_eq (by ring))
  have hχx := hχ.range (‖x‖/(d/4))
  have hχy := hχ.range (‖y‖/(d/4))
  by_cases hfar : 2*d≤‖y‖
  · have hx : d/2≤‖x‖ := by linarith [norm_sub_norm_le y x,norm_sub_rev x y]
    have hcx : χ (‖x‖/(d/4))=0 := hχ.outer _ ((le_div_iff₀ (by positivity : 0<d/4)).2 (by linarith))
    have hcy : χ (‖y‖/(d/4))=0 := hχ.outer _ ((le_div_iff₀ (by positivity : 0<d/4)).2 (by linarith))
    rw [xt_out_factor,xt_out_factor,hcx,hcy,sub_zero,one_smul,one_smul]
    exact (pointwise_far_secant hζ hε hd hed x y (by linarith) hxy).trans (by
      have hC : 32≤C := by unfold C; linarith
      gcongr)
  · have hmax : max d ‖y‖≤2*d := max_le (by linarith) (le_of_not_ge hfar)
    have hfac : d⁻¹^3≤8*((max d ‖y‖)^3)⁻¹ := by
      have hh := inv_anti₀ (pow_pos (hd.trans_le (le_max_left _ _)) 3) (pow_le_pow_left₀ (by positivity) hmax 3)
      calc
        _ = 8*((2*d)^3)⁻¹ := by field_simp [hd.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
    suffices hb : ‖outForce χ ζ ε d x-outForce χ ζ ε d y‖≤(2048+64*D)*d⁻¹^3*‖x-y‖ by
      refine hb.trans ?_
      calc
        _ ≤ (2048+64*D)*(8*((max d ‖y‖)^3)⁻¹)*‖x-y‖ := by gcongr
        _ = (8*(2048+64*D))*((max d ‖y‖)^3)⁻¹*‖x-y‖ := by ring
        _ ≤ _ := by gcongr; unfold C; linarith
    by_cases hx : ‖x‖≤d/4
    · rw [xt_out_zero hχ hd hx,zero_sub,norm_neg]
      by_cases hy : ‖y‖≤d/4
      · rw [xt_out_zero hχ hd hy,norm_zero]; positivity
      have hxχ : χ (‖x‖/(d/4))=1 := hχ.inner _ ((div_le_one (by positivity : 0<d/4)).2 hx)
      have hK : ‖coreForce ζ ε y‖≤16/d^2 := (xt_coreForce_norm hζ hε y).trans (by
        have hh := inv_anti₀ (by positivity : 0<(d/4)^2) (pow_le_pow_left₀ (by positivity) (le_of_not_ge hy) 2)
        exact hh.trans_eq (by field_simp <;> norm_num))
      rw [hxχ] at hdiff
      rw [xt_out_factor,norm_smul]
      refine (mul_le_mul hdiff hK (norm_nonneg _) (by positivity)).trans ?_
      have he : 4*D/d*‖x-y‖*(16/d^2)=64*D*d⁻¹^3*‖x-y‖ := by ring
      rw [he]
      gcongr
      linarith
    · by_cases hy : ‖y‖≤d/4
      · rw [xt_out_zero hχ hd hy,sub_zero]
        have hyχ : χ (‖y‖/(d/4))=1 := hχ.inner _ ((div_le_one (by positivity : 0<d/4)).2 hy)
        have hK : ‖coreForce ζ ε x‖≤16/d^2 := (xt_coreForce_norm hζ hε x).trans (by
          have hh := inv_anti₀ (by positivity : 0<(d/4)^2) (pow_le_pow_left₀ (by positivity) (le_of_not_ge hx) 2)
          exact hh.trans_eq (by field_simp <;> norm_num))
        rw [hyχ,←norm_neg,neg_sub] at hdiff
        rw [xt_out_factor,norm_smul]
        refine (mul_le_mul hdiff hK (norm_nonneg _) (by positivity)).trans ?_
        have he : 4*D/d*‖x-y‖*(16/d^2)=64*D*d⁻¹^3*‖x-y‖ := by ring
        rw [he]
        gcongr; linarith
      · have hx' : d/4≤‖x‖ := le_of_not_ge hx
        have hy' : d/4≤‖y‖ := le_of_not_ge hy
        have hK (z : Pos) (hz : d/4≤‖z‖) : ‖coreForce ζ ε z‖≤16/d^2 := (xt_coreForce_norm hζ hε z).trans (by
          have hh := inv_anti₀ (by positivity : 0<(d/4)^2) (pow_le_pow_left₀ (by positivity) hz 2)
          exact hh.trans_eq (by field_simp <;> norm_num))
        have hCore : ‖coreForce ζ ε x-coreForce ζ ε y‖≤2048*d⁻¹^3*‖x-y‖ := by
          by_cases hclose : ‖x-y‖≤‖y‖/2
          · rw [xt_coreForce_far hζ hε (hed.trans hx'),xt_coreForce_far hζ hε (hed.trans hy')]
            have hh := pair_radial_secant (-3) (by norm_num) x y (norm_pos_iff.mp ((show 0<d/4 by positivity).trans_le hy')) hclose
            simp only [Real.rpow_neg (norm_nonneg _),Real.rpow_neg (by positivity : 0≤‖y‖/2),show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hh
            refine hh.trans ?_
            have he := inv_anti₀ (by positivity : 0<(d/8)^3) (pow_le_pow_left₀ (by positivity) (show d/8≤‖y‖/2 by linarith) 3)
            calc
              _ ≤ (1+|(-3:ℝ)|)*((d/8)^3)⁻¹*‖x-y‖ := by
                have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : 0≤1+|(-3:ℝ)|)) (norm_nonneg (x-y))
                simpa only [Real.rpow_neg (by positivity : 0≤‖y‖/2),show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] using he'
              _ = _ := by norm_num; field_simp [hd.ne'] <;> norm_num
          · have hdist : d/8≤‖x-y‖ := by linarith [lt_of_not_ge hclose]
            refine (norm_sub_le _ _).trans ((add_le_add (hK x hx') (hK y hy')).trans ?_)
            calc
              _ = 256*d⁻¹^3*(d/8) := by field_simp [hd.ne'] <;> ring
              _ ≤ 256*d⁻¹^3*‖x-y‖ := mul_le_mul_of_nonneg_left hdist (by positivity)
              _ ≤ _ := by gcongr; norm_num
        let a := 1-χ (‖x‖/(d/4))
        let b := 1-χ (‖y‖/(d/4))
        let A := coreForce ζ ε x
        let B := coreForce ζ ε y
        have ha : 0≤a := sub_nonneg.mpr hχx.2
        have ha1 : a≤1 := by unfold a; linarith [hχx.1]
        have hab : ‖a-b‖≤4*D/d*‖x-y‖ := by
          unfold a b
          rw [show (1-χ (‖x‖/(d/4)))-(1-χ (‖y‖/(d/4)))=-(χ (‖x‖/(d/4))-χ (‖y‖/(d/4))) by ring,norm_neg]
          exact hdiff
        rw [xt_out_factor,xt_out_factor]
        change ‖a • A-b • B‖≤_
        have he (a b : ℝ) (u v : Pos) : a • u-b • v=a • (u-v)+(a-b) • v := by rw [smul_sub,sub_smul]; abel
        rw [he]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul,Real.norm_of_nonneg ha]
        have h1 := mul_le_mul ha1 hCore (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
        have h2 := mul_le_mul hab (hK y hy') (norm_nonneg _) (by positivity)
        refine (add_le_add h1 h2).trans_eq ?_
        ring

end ChaosF.Proofs
