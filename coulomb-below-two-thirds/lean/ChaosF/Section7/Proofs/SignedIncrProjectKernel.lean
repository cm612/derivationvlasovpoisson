module

public import ChaosF.Section7.Proofs.SignedIncrProjectProfile
public import ChaosF.Section6.Proofs.RestoreReferenceFine

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal RealInnerProductSpace

private theorem projHalf_zero_of_nonpos {z : ℝ} (hz : z≤0) : signedIncrProjHalf z=0 := by
  unfold signedIncrProjHalf
  rw [indicator_of_notMem (show z∉Ioc (0:ℝ) 1 from fun h => h.1.not_ge hz),
    indicator_of_notMem (show z∉Ioi (1:ℝ) from fun h => (show 1<z from h).not_ge
      (hz.trans zero_le_one)),zero_add]

theorem signed_incr_proj_profile_abs {v : ℝ} (hv : v≠0) :
    signedIncrProjProfile v = ENNReal.ofReal
      (if |v|≤1 then |v|^(-sigmaStar) else |v|^(-(3:ℝ))) := by
  have hn (s : ℝ) (hs : 0<s) : signedIncrProjHalf s =
      if s≤1 then s^(-sigmaStar) else s^(-(3:ℝ)) := by
    unfold signedIncrProjHalf
    by_cases h : s≤1
    · rw [if_pos h,indicator_of_mem (show s∈Ioc (0:ℝ) 1 from ⟨hs,h⟩),
        indicator_of_notMem (show s∉Ioi (1:ℝ) from fun hk => (show 1<s from hk).not_ge h),add_zero]
    · rw [if_neg h,indicator_of_notMem (show s∉Ioc (0:ℝ) 1 from fun hk => h hk.2),
        indicator_of_mem (show s∈Ioi (1:ℝ) from lt_of_not_ge h),zero_add]
  unfold signedIncrProjProfile
  rw [if_neg hv]
  rcases lt_or_gt_of_ne hv with h|h
  · rw [abs_of_neg h,projHalf_zero_of_nonpos h.le,zero_add,hn _ (neg_pos.mpr h)]
  · rw [abs_of_pos h,projHalf_zero_of_nonpos (neg_nonpos.mpr h.le),add_zero,hn _ h]

/-- The three-dimensional derivative is controlled by an integrable
one-dimensional profile along any unit projection. -/
theorem signed_incr_project_kernel (Bs : ℕ → ℝ) {ζ : ℝ → ℝ} (hζ : Cutoff ζ) :
    ∃ K : ℝ, 0<K ∧ ∀ ε ρ : ℝ, 0<ε → ε≤ρ →
    ∀ D : Pos → Pos, ContDiff ℝ (⊤ : ℕ∞) D →
    (∀ x, ‖fderiv ℝ D x‖≤Bs 1*((ρ+‖x‖)^3)⁻¹) →
    ∀ (e x : Pos), ‖e‖=1 →
    ENNReal.ofReal ‖fderiv ℝ (fun y => coreForce ζ ε y-D y) x‖ ≤
      ENNReal.ofReal (K/ε^3)*signedIncrProjProfile (inner ℝ e x/ε) := by
  obtain ⟨C,hC,hC'⟩ := restore_ref_fine_fderiv hζ Bs
  let K := 2+max 0 (Bs 1)+3*C
  refine ⟨K,by unfold K; positivity,?_⟩
  intro ε ρ hε hρ D hD hbd e x he
  let v := inner ℝ e x/ε
  have hK : 0<K := by unfold K; positivity
  have hε3 : 0<ε^3 := by positivity
  have hρ₀ : 0 < ρ := hε.trans_le hρ
  by_cases hv : v=0
  · change _ ≤ ENNReal.ofReal (K/ε^3)*signedIncrProjProfile v
    rw [signedIncrProjProfile,if_pos hv,ENNReal.mul_top (by
      exact (ENNReal.ofReal_pos.mpr (div_pos hK hε3)).ne')]
    exact le_top
  have hx : x≠0 := by
    intro hx
    apply hv
    simp [v,hx]
  have hxn := norm_pos_iff.mpr hx
  have hp : |v|≤‖x‖/ε := by
    have hh := abs_real_inner_le_norm e x
    rw [he,one_mul] at hh
    exact (abs_div (inner ℝ e x) ε).trans_le (by
      rw [abs_of_pos hε]; exact div_le_div_of_nonneg_right hh hε.le)
  have hvp : 0 < |v| := abs_pos.mpr hv
  let H := if |v|≤1 then |v|^(-sigmaStar) else |v|^(-(3:ℝ))
  have hH : 0≤H := by unfold H; split <;> positivity
  have hs : -sigmaStar≤0 := by norm_num [sigmaStar,eta]
  change _ ≤ ENNReal.ofReal (K/ε^3)*signedIncrProjProfile v
  rw [signed_incr_proj_profile_abs hv, ← ENNReal.ofReal_mul (by positivity : 0≤K/ε^3)] 
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ K/ε^3*H
  by_cases hsmall : |v|≤1
  · have hH1 : 1≤H := by
      unfold H
      rw [if_pos hsmall]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hvp hsmall hs
    by_cases hcore : ‖x‖<3*ε/4
    · have hP : (‖x‖/ε)^(-sigmaStar) ≤ H := by
        unfold H
        rw [if_pos hsmall]
        exact Real.rpow_le_rpow_of_nonpos hvp hp hs
      have hKtd : ‖fderiv ℝ D x‖ ≤ max 0 (Bs 1)/ε^3 := by
        rw [div_eq_mul_inv]
        exact (hbd x).trans (mul_le_mul (le_max_right _ _)
          (inv_anti₀ hε3 (pow_le_pow_left₀ hε.le (by linarith [norm_nonneg x]) 3))
          (by positivity) (by positivity))
      have hCore := signed_incr_core_inner_deriv hζ ε hε x hx hcore
      rw [Real.rpow_neg hε.le] at hCore
      norm_num at hCore
      change ‖fderiv ℝ (coreForce ζ ε - D) x‖ ≤ _
      rw [fderiv_sub ((restore_core_contDiffAt hζ hε hx).differentiableAt (by simp))
        (hD.differentiable (by simp) x)]
      refine (norm_sub_le _ _).trans ((add_le_add
        (hCore.trans (mul_le_mul_of_nonneg_left hP (by positivity))) hKtd).trans ?_)
      have hh : (max 0 (Bs 1)/ε^3) ≤ (max 0 (Bs 1)/ε^3)*H := by
        exact le_mul_of_one_le_right (by positivity) hH1
      refine (add_le_add le_rfl hh).trans ?_
      calc
        _ = ((2+max 0 (Bs 1))/ε^3)*H := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (by unfold K; linarith) hε3.le) hH
    · have hxε : ε/‖x‖≤2 := (div_le_iff₀ hxn).2 (by linarith)
      have hh := (hC' ε ρ hε hρ D hD hbd x hx).2
      have hM : ((max ε ‖x‖)^3)⁻¹≤(ε^3)⁻¹ :=
        inv_anti₀ hε3 (pow_le_pow_left₀ hε.le (le_max_left _ _) 3)
      refine hh.trans ?_
      calc
        _ ≤ C*(ε^3)⁻¹*3 := by gcongr; linarith
        _ = (3*C)/ε^3 := by ring
        _ ≤ K/ε^3*H := by
          apply (div_le_div_of_nonneg_right _ hε3.le).trans (le_mul_of_one_le_right (by positivity) hH1)
          unfold K
          linarith [le_max_left 0 (Bs 1)]
  · have hvl : 1 < |v| := lt_of_not_ge hsmall
    have hmax : ε≤‖x‖ := by
      have hh := (lt_of_lt_of_le hvl hp).le
      simpa using (le_div_iff₀ hε).1 hh
    have hxε : ε/‖x‖≤1 := div_le_one_of_le₀ hmax hxn.le
    have hI : (‖x‖^3)⁻¹ ≤ (ε^3)⁻¹*H := by
      unfold H
      rw [if_neg hsmall,Real.rpow_neg (abs_nonneg _)]
      norm_num
      rw [←mul_inv,←mul_pow]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by
        have hh := mul_le_mul_of_nonneg_right hp hε.le
        rwa [div_mul_cancel₀ _ hε.ne',mul_comm |v| ε] at hh) 3
    have hh := (hC' ε ρ hε hρ D hD hbd x hx).2
    rw [max_eq_right hmax] at hh
    refine hh.trans ?_
    calc
      _ ≤ C*((ε^3)⁻¹*H)*2 := by gcongr; linarith
      _ = (2*C)/ε^3*H := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right _ hε3.le) hH
        unfold K
        linarith [le_max_left 0 (Bs 1)]

end ChaosF.S7
