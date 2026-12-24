module
public import ChaosF.Section4.Proofs.PairUnitSecant

@[expose] public section
namespace ChaosF.Proofs
open Set Filter
open scoped Topology ContDiff

/-- The fixed outer cutoff is Lipschitz with a constant depending
only on the given profile. -/
theorem pair_radial_cutoff_lip {χ : ℝ→ℝ} (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∀ x y : ℝ,‖χ x-χ y‖≤C*|x-y| := by
  have hc : Continuous (deriv χ) := hχ.smooth.continuous_deriv (by simp)
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=3)).exists_bound_of_continuousOn hc.continuousOn
  let C := 1+max 0 D
  refine ⟨C,by unfold C; positivity,?_⟩
  have hb (x : ℝ) : ‖deriv χ x‖≤C := by
    by_cases hx : x∈Icc (0:ℝ) 3
    · exact (hD x hx).trans (by unfold C; linarith [le_max_right 0 D])
    have he : deriv χ x=0 := by
      by_cases h : x<0
      · have hh : χ=ᶠ[𝓝 x] fun _=>1 := Filter.eventually_of_mem (Iio_mem_nhds (show x<1 by linarith)) (fun y hy=>hχ.inner y hy.le)
        rw [hh.deriv_eq,deriv_const]
      · have h' : 2<x := by simp only [mem_Icc,not_and_or] at hx; rcases hx with hx|hx <;> linarith
        have hh : χ=ᶠ[𝓝 x] fun _=>0 := Filter.eventually_of_mem (Ioi_mem_nhds h') (fun y hy=>hχ.outer y hy.le)
        rw [hh.deriv_eq,deriv_const]
    rw [he,norm_zero]; unfold C; positivity
  intro x y
  have he := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _=>(hχ.smooth.differentiable (by simp) x)) (fun x _=>hb x) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using he

theorem pair_core_scaling (ζ : ℝ→ℝ) {ε : ℝ} (hε : 0<ε) (x : Pos) :
    coreForce ζ ε x=ε^(-2:ℝ) • coreForce ζ 1 (ε⁻¹ • x) := by
  by_cases hx : x=0
  · subst x; simp [coreForce]
  have hx' : ε⁻¹ • x≠0 := smul_ne_zero (inv_ne_zero hε.ne') hx
  have hn : ‖ε⁻¹ • x‖=‖x‖/ε := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),div_eq_inv_mul]
  have hnx : ‖x‖≠0 := norm_ne_zero_iff.mpr hx
  rw [coreForce,coreForce,if_neg hx,if_neg hx',hn,div_one,Real.one_rpow,one_mul]
  simp only [smul_smul]
  congr 1
  rw [div_eq_mul_inv]
  field_simp [hε.ne',hnx] <;> ring

/-- The core and its fixed radial truncation have the same one-sided
secant envelope, uniform in the cutoff radius. Only the value at a
zero reference separation is excluded; it will be a null time set. -/
theorem pair_kernel_secant {χ : ℝ→ℝ} (hχ : RadialCutoff χ) :
    ∃ L : ℝ,0<L ∧ ∀ C≥0,∀ ζ : ℝ→ℝ,Cutoff ζ → CutoffBound C ζ →
      ∀ ε R : ℝ,0<ε → 3*ε≤R → ∀ x y : Pos,y≠0 →
      ∀ Δ : ℝ,0≤Δ → Δ≤1/2 → ‖x-y‖≤Δ*max ε ‖y‖ →
      ∀ K∈({coreForce ζ ε,radialForce χ (coreForce ζ ε) R}:Set (Pos→Pos)),
      ‖K x-K y‖≤L*(1+C)*Δ*
        (if ‖y‖≤2*ε then ε⁻¹^2*Real.sqrt (ε/‖y‖) else (‖y‖^2)⁻¹) := by
  obtain ⟨D,hD,hLip⟩ := pair_radial_cutoff_lip hχ
  let L := 2000+4*D+32
  refine ⟨L,by unfold L; positivity,?_⟩
  intro C hC ζ hζ hζC ε R hε hR x y hy Δ hΔ hΔ1 hxy K hK
  have hyN := norm_pos_iff.mpr hy
  have hRp : 0<R := (show 0<3*ε by positivity).trans_le hR
  by_cases hs : ‖y‖≤2*ε
  · rw [if_pos hs]
    have hx : ‖x‖≤3*ε := by
      have hmax : max ε ‖y‖≤2*ε := max_le (by linarith) hs
      have hd := hxy.trans (mul_le_mul_of_nonneg_left hmax hΔ)
      nlinarith only [hd,hs,norm_sub_norm_le x y,mul_le_mul_of_nonneg_right hΔ1 hε.le]
    have hχx : χ (‖x‖/R)=1 := hχ.inner _ ((div_le_one hRp).2 (hx.trans hR))
    have hχy : χ (‖y‖/R)=1 := hχ.inner _ ((div_le_one hRp).2 (by linarith))
    have heK : K x=coreForce ζ ε x ∧ K y=coreForce ζ ε y := by
      rcases hK with h|h
      · subst K; exact ⟨rfl,rfl⟩
      · have h' : K=radialForce χ (coreForce ζ ε) R := by simpa using h
        subst K; simp only [radialForce,hχx,hχy,one_smul,and_self]
    rw [heK.1,heK.2,pair_core_scaling ζ hε x,pair_core_scaling ζ hε y,←smul_sub,norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
    have hnorm (z : Pos) : ‖ε⁻¹ • z‖=‖z‖/ε := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),div_eq_inv_mul]
    have hY : ε⁻¹ • y≠0 := smul_ne_zero (inv_ne_zero hε.ne') hy
    have hY2 : ‖ε⁻¹ • y‖≤2 := by rw [hnorm]; exact (div_le_iff₀ hε).2 (by linarith)
    have hsec := pair_unit_secant hζ hζC hC (ε⁻¹ • x) (ε⁻¹ • y) hY hY2
    rw [←smul_sub,hnorm,hnorm] at hsec
    have hd : ‖x-y‖/ε≤2*Δ := by
      apply (div_le_iff₀ hε).2
      exact hxy.trans ((mul_le_mul_of_nonneg_left (max_le (by linarith : ε≤2*ε) hs) hΔ).trans_eq (by ring))
    have hsq : Real.sqrt (‖y‖/ε)=(Real.sqrt (ε/‖y‖))⁻¹ := by
      rw [←Real.sqrt_inv,inv_div]
    have hsq' : 0<Real.sqrt (‖y‖/ε) := Real.sqrt_pos.2 (div_pos hyN hε)
    refine (mul_le_mul_of_nonneg_left hsec (Real.rpow_nonneg hε.le _)).trans ?_
    calc
      _ ≤ ε^(-2:ℝ)*(1000*(1+C)*(2*Δ)/Real.sqrt (‖y‖/ε)) := by gcongr
      _ = 2000*(1+C)*Δ*(ε⁻¹^2*Real.sqrt (ε/‖y‖)) := by rw [hsq,Real.rpow_neg hε.le,Real.rpow_two,div_inv_eq_mul,inv_pow]; ring
      _ ≤ _ := by
        have hh : 2000≤L := by unfold L; linarith
        gcongr
  · rw [if_neg hs]
    have hr : 2*ε<‖y‖ := lt_of_not_ge hs
    have hmax : max ε ‖y‖=‖y‖ := max_eq_right (by linarith)
    rw [hmax] at hxy
    have hd : ‖x-y‖≤‖y‖/2 := hxy.trans (by nlinarith [mul_le_mul_of_nonneg_right hΔ1 hyN.le])
    have hxe : ε≤‖x‖ := by linarith [norm_sub_norm_le y x,norm_sub_rev x y]
    have hye : ε≤‖y‖ := by linarith
    have hCore : ‖coreForce ζ ε x-coreForce ζ ε y‖≤32*Δ*(‖y‖^2)⁻¹ := by
      rw [xt_coreForce_far hζ hε hxe,xt_coreForce_far hζ hε hye]
      have hxN : 0<‖x‖ := hε.trans_le hxe
      have he := pair_radial_secant (-3) (by norm_num) x y hy hd
      simp only [Real.rpow_neg (norm_nonneg _),Real.rpow_neg (by positivity : 0≤‖y‖/2),show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at he
      refine he.trans ?_
      have h := mul_le_mul_of_nonneg_left hxy (show 0≤(1+|(-3:ℝ)|)*((‖y‖/2)^3)⁻¹ by positivity)
      refine h.trans_eq ?_
      norm_num
      field_simp; ring
    rcases hK with h|h
    · subst K
      have hL : 32≤L*(1+C) := by unfold L; nlinarith [mul_nonneg hD.le hC]
      exact hCore.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hΔ) (inv_nonneg.mpr (sq_nonneg _)))
    · have h' : K=radialForce χ (coreForce ζ ε) R := by simpa using h
      subst K
      by_cases hFar : 4*R<‖y‖
      · have hxFar : 2*R≤‖x‖ := by linarith [norm_sub_norm_le y x,norm_sub_rev x y]
        have hχx : χ (‖x‖/R)=0 := hχ.outer _ ((le_div_iff₀ hRp).2 (by linarith))
        have hχy : χ (‖y‖/R)=0 := hχ.outer _ ((le_div_iff₀ hRp).2 (by linarith))
        simp only [radialForce,hχx,hχy,zero_smul,sub_self,norm_zero]
        positivity
      · have hχx := hχ.range (‖x‖/R)
        have hχy := hχ.range (‖y‖/R)
        have hχdiff : ‖χ (‖x‖/R)-χ (‖y‖/R)‖≤4*D*Δ := by
          have hh := hLip (‖x‖/R) (‖y‖/R)
          rw [←sub_div,abs_div,abs_of_pos hRp] at hh
          refine hh.trans ?_
          have ht : |‖x‖-‖y‖|/R≤4*Δ := by
            apply (div_le_iff₀ hRp).2
            exact (abs_norm_sub_norm_le x y).trans (hxy.trans (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hFar) hΔ]))
          exact (mul_le_mul_of_nonneg_left ht hD.le).trans_eq (by ring)
        unfold radialForce
        rw [show χ (‖x‖/R) • coreForce ζ ε x-χ (‖y‖/R) • coreForce ζ ε y=
          χ (‖x‖/R) • (coreForce ζ ε x-coreForce ζ ε y)+(χ (‖x‖/R)-χ (‖y‖/R)) • coreForce ζ ε y by rw [smul_sub,sub_smul]; abel]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul,Real.norm_of_nonneg hχx.1]
        have h1 := mul_le_mul hχx.2 hCore (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
        have h2 := mul_le_mul hχdiff (xt_coreForce_norm hζ hε y) (norm_nonneg _) (by positivity)
        refine (add_le_add h1 h2).trans ?_
        have hL : 32+4*D≤L*(1+C) := by unfold L; nlinarith [mul_nonneg hD.le hC]
        calc
          _ = (32+4*D)*Δ*(‖y‖^2)⁻¹ := by ring
          _ ≤ _ := by gcongr

end ChaosF.Proofs
