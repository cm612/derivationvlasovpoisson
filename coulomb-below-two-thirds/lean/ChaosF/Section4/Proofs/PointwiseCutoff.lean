module
public import ChaosF.Section4.Proofs.PairKernelSecant

@[expose] public section
namespace ChaosF.Proofs
open Set

/-- On the region where the core force is exactly Coulomb,
multiplication by the outer cutoff is Lipschitz in the force itself.
This preserves the same missed-source term for Kε and K^R even if
an omitted source has a very large displacement. -/
theorem pointwise_radial_force_difference {χ : ℝ→ℝ} (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∀ ζ : ℝ→ℝ,Cutoff ζ → ∀ ε R : ℝ,0<ε → 0<R →
      ∀ x y : Pos,ε≤‖x‖ → ε≤‖y‖ →
      ‖radialForce χ (coreForce ζ ε) R x-radialForce χ (coreForce ζ ε) R y‖≤
        C*‖coreForce ζ ε x-coreForce ζ ε y‖ := by
  obtain ⟨D,hD,hLip⟩ := pair_radial_cutoff_lip hχ
  refine ⟨2+4*D,by positivity,?_⟩
  intro ζ hζ ε R hε hR x y hx hy
  wlog hxy : ‖y‖≤‖x‖
  · rw [norm_sub_rev,norm_sub_rev (coreForce ζ ε x)]
    exact this hχ D hD hLip ζ hζ ε R hε hR y x hy hx (le_of_not_ge hxy)
  let a := ‖x‖
  let b := ‖y‖
  let A := coreForce ζ ε x
  let B := coreForce ζ ε y
  have ha : 0<a := hε.trans_le hx
  have hb : 0<b := hε.trans_le hy
  have hAn : ‖A‖=(a^2)⁻¹ := by
    unfold A
    rw [xt_coreForce_far hζ hε hx,norm_smul,Real.norm_of_nonneg (by positivity)]
    change (a^3)⁻¹*a=_
    field_simp
  have hBn : ‖B‖=(b^2)⁻¹ := by
    unfold B
    rw [xt_coreForce_far hζ hε hy,norm_smul,Real.norm_of_nonneg (by positivity)]
    change (b^3)⁻¹*b=_
    field_simp
  have hNorm : (b^2)⁻¹-(a^2)⁻¹≤‖A-B‖ := by
    have h := norm_sub_norm_le B A
    rw [hAn,hBn,norm_sub_rev] at h
    exact h
  have hχa := hχ.range (a/R)
  have hχb := hχ.range (b/R)
  have hcd : ‖χ (a/R)-χ (b/R)‖≤1 := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [hχa.1,hχb.2],by linarith [hχa.2,hχb.1]⟩
  have hTerm : ‖χ (a/R)-χ (b/R)‖*‖A‖≤(1+4*D)*‖A-B‖ := by
    by_cases hfar : 2*b≤a
    · have he : (a^2)⁻¹≤(b^2)⁻¹-(a^2)⁻¹ := by
        have hh := inv_anti₀ (by positivity : 0<(2*b)^2) (pow_le_pow_left₀ (by positivity) hfar 2)
        rw [mul_pow,mul_inv] at hh
        norm_num at hh
        linarith [inv_nonneg.mpr (sq_nonneg b),hh]
      rw [hAn]
      have h := (mul_le_mul_of_nonneg_right hcd (inv_nonneg.mpr (sq_nonneg a))).trans (by simpa using he)
      exact (h.trans hNorm).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
    · by_cases hout : 2*R≤b
      · have houtera := hχ.outer (a/R) ((le_div_iff₀ hR).2 (hout.trans hxy))
        have houterb := hχ.outer (b/R) ((le_div_iff₀ hR).2 hout)
        rw [houtera,houterb,sub_self,norm_zero,zero_mul]
        positivity
      · have haR : a≤4*R := by linarith [lt_of_not_ge hfar,lt_of_not_ge hout]
        have hL := hLip (a/R) (b/R)
        rw [←sub_div,abs_div,abs_of_pos hR,abs_of_nonneg (sub_nonneg.mpr hxy)] at hL
        have he : (a-b)/a^3≤(b^2)⁻¹-(a^2)⁻¹ := by
          field_simp [ha.ne',hb.ne']
          nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0≤a^2+a*b-b^2 by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hxy)])]
        have hratio : (a-b)/R*(a^2)⁻¹≤4*((a-b)/a^3) := by
          field_simp [ha.ne',hR.ne']
          nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr haR)]
        rw [hAn]
        calc
          _ ≤ D*((a-b)/R)*(a^2)⁻¹ := mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr (sq_nonneg _))
          _ = D*((a-b)/R*(a^2)⁻¹) := by ring
          _ ≤ D*(4*((a-b)/a^3)) := mul_le_mul_of_nonneg_left hratio hD.le
          _ ≤ D*(4*‖A-B‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he.trans hNorm) (by norm_num)) hD.le
          _ ≤ _ := by nlinarith [norm_nonneg (A-B)]
  unfold radialForce
  change ‖χ (a/R) • A-χ (b/R) • B‖≤_
  rw [show χ (a/R) • A-χ (b/R) • B=χ (b/R) • (A-B)+(χ (a/R)-χ (b/R)) • A by rw [smul_sub,sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hχb.1]
  have hh := mul_le_mul_of_nonneg_right hχb.2 (norm_nonneg (A-B))
  nlinarith only [hh,hTerm]

end ChaosF.Proofs
