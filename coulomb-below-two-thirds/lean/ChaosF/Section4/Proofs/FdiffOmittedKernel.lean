module
public import ChaosF.Section4.Proofs.FdiffFarSecant

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- A radial truncation is Lipschitz as a function of the uncut
Coulomb force vector, independently of its radius. This permits using
the same omitted-source budget for the truncated force. -/
theorem fdiff_radial_coulomb (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ,1≤C ∧ ∀ R : ℝ,0<R → ∀ x y : Pos,0<‖x‖ → 0<‖y‖ →
      ‖radialForce χ (CoulombCutoff.coulombKernel 1) R x-
        radialForce χ (CoulombCutoff.coulombKernel 1) R y‖≤C*‖CoulombCutoff.coulombKernel 1 x-CoulombCutoff.coulombKernel 1 y‖ := by
  obtain ⟨L,hL,hder,_⟩ := RepulsiveChaos.outer_cutoff_deriv χ hχ
  have hLip (a b : ℝ) : |χ a-χ b|≤L*|a-b| := by
    have hc : ContDiff ℝ 1 χ := hχ.smooth.of_le (by simp)
    have hd (x : ℝ) (_ : x∈(univ : Set ℝ)) : HasDerivWithinAt χ (deriv χ x) univ x :=
      (hc.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt
    have hh (x : ℝ) (_ : x∈(univ : Set ℝ)) : ‖deriv χ x‖≤L := by simpa using hder x
    simpa [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hh (Set.mem_univ b) (Set.mem_univ a)
  refine ⟨1+2*L,by linarith,?_⟩
  intro R hR x y hx hy
  wlog hxy : ‖x‖≤‖y‖ generalizing x y
  · rw [norm_sub_rev, norm_sub_rev (CoulombCutoff.coulombKernel 1 x) (CoulombCutoff.coulombKernel 1 y)]
    exact this y x hy hx (le_of_not_ge hxy)
  let r := ‖x‖
  let s := ‖y‖
  let K := CoulombCutoff.coulombKernel 1
  let a := χ (r/R)
  let b := χ (s/R)
  have hr : 0<r := hx
  have hs : 0<s := hy
  have hab : r ≤ s := hxy
  have ha := hχ.range (r/R)
  have hKb : ‖K y‖=(s^2)⁻¹ := RepulsiveChaos.norm_coulomb _
  have hKa : ‖K x‖=(r^2)⁻¹ := RepulsiveChaos.norm_coulomb _
  by_cases hsmall : r≤2*R
  swap
  · have ha0 : a=0 := hχ.outer _ ((le_div_iff₀ hR).mpr (by linarith))
    have hb0 : b=0 := hχ.outer _ ((le_div_iff₀ hR).mpr (by linarith))
    change ‖a • K x-b • K y‖≤_
    rw [ha0,hb0,zero_smul,zero_smul,sub_zero,norm_zero]
    positivity
  have habs : |a-b|≤L*(s-r)/R := by
    have h := hLip (r/R) (s/R)
    rw [←sub_div,abs_div,abs_of_pos hR,abs_of_nonpos (sub_nonpos.mpr hab),neg_sub] at h
    simpa [a,b,div_eq_mul_inv,mul_assoc] using h
  have hratio : (s-r)/R*(s^2)⁻¹≤2*((r^2)⁻¹-(s^2)⁻¹) := by
    field_simp [hR.ne',hr.ne',hs.ne']
    have h1 : r^2≤2*R*(s+r) := by nlinarith [mul_le_mul_of_nonneg_right hsmall hr.le,mul_nonneg hR.le hs.le]
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hab)
    nlinarith
  have hn : (r^2)⁻¹-(s^2)⁻¹≤‖K x-K y‖ := by rw [←hKa,←hKb]; exact norm_sub_norm_le _ _
  change ‖a • K x-b • K y‖≤_
  rw [show a • K x-b • K y=a • (K x-K y)+(a-b) • K y by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.1,Real.norm_eq_abs,hKb]
  calc
    _ ≤ ‖K x-K y‖+(L*(s-r)/R)*(s^2)⁻¹ := add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha.2) (mul_le_mul_of_nonneg_right habs (by positivity))
    _ = ‖K x-K y‖+L*((s-r)/R*(s^2)⁻¹) := by ring
    _ ≤ ‖K x-K y‖+L*(2*‖K x-K y‖) := add_le_add_right (mul_le_mul_of_nonneg_left (hratio.trans (mul_le_mul_of_nonneg_left hn (by norm_num))) hL.le) _
    _ = _ := by ring

end ChaosF.Proofs
