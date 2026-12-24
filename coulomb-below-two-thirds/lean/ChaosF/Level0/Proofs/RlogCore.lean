module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.Proofs
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A radial derivative has tangential eigenvalue c and radial eigenvalue b in [0,c].
The operator norm is at most c, without the factor two from a triangle bound. -/
theorem radial_opNorm_le (A : V→L[ℝ] V) (x : V) (c b : ℝ)
    (hb : 0≤ b) (hbc : b≤ c)
    (hzero : x=0 → ∀ w, A w=c•w)
    (hform : x≠0 → ∀ w, A w=c•w + (((b-c)/‖x‖)*‖x‖⁻¹*inner ℝ x w)•x) :
    ‖A‖≤ c := by
  have hc0 := hb.trans hbc
  apply ContinuousLinearMap.opNorm_le_bound _ hc0
  intro w
  by_cases hx : x=0
  · rw [hzero hx w,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc0]
  · have ha := norm_pos_iff.mpr hx
    rw [hform hx w]
    set κ := ((b-c)/‖x‖)*‖x‖⁻¹ with hkdef
    have hk : κ*‖x‖^2=b-c := by rw [hkdef]; field_simp
    have hk0 : κ≤0 := by
      have h : κ*‖x‖^2≤0 := by rw [hk]; linarith
      exact nonpos_of_mul_nonpos_left h (by positivity)
    have hcκ : 0≤2*c+κ*‖x‖^2 := by rw [hk]; linarith
    have hsq :
        ‖c • w + (κ*inner ℝ x w) • x‖^2 =
          (c*‖w‖)^2 + κ*(inner ℝ x w)^2*(2*c+κ*‖x‖^2) := by
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm w x,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
      ring
    have hle : ‖c • w + (κ*inner ℝ x w) • x‖^2 ≤ (c*‖w‖)^2 := by
      rw [hsq]
      have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hk0 (sq_nonneg (inner ℝ x w))) hcκ
      linarith
    nlinarith [norm_nonneg (c • w + (κ*inner ℝ x w) • x),mul_nonneg hc0 (norm_nonneg w)]

theorem rlog_transport_lower_of (ε U d : ℝ) (hε : 0 < ε) (hU : 0 < U) (hd : 0 ≤ d) (x v e : V)
    (hv : U / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * U) (he : ‖e‖ ≤ d)
    (A : V→L[ℝ] V) (J : V)
    (hJ : J=(U^2+‖v‖^2)⁻¹ • v) (hJn : ‖J‖≤1/(2*U))
    (hmain : ‖v‖^2/(ε+‖x‖)≤ inner ℝ v (A v))
    (hAn : ‖A‖≤2*(1+Real.log (1+‖x‖/ε))/(ε+‖x‖)) :
    (1 / 5) / (ε + ‖x‖) -
        d * (2 * (1 + Real.log (1 + ‖x‖ / ε)) / (ε + ‖x‖)) / (2 * U) ≤
      inner ℝ (A (v + e)) J := by
  have hpos : 0<ε+‖x‖ := by positivity
  have hp : 0<U^2+‖v‖^2 := by positivity
  have hq : 1/5≤‖v‖^2/(U^2+‖v‖^2) := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [sq_nonneg (‖v‖-U/2),mul_nonneg hU.le (sub_nonneg.mpr hv.1)]
  have hm' : (1/5)/(ε+‖x‖)≤ inner ℝ (A v) J := by
    rw [hJ,real_inner_smul_right,←real_inner_comm (A v) v,←div_eq_inv_mul]
    calc
      _ ≤ (‖v‖^2/(U^2+‖v‖^2))/(ε+‖x‖) := div_le_div_of_nonneg_right hq hpos.le
      _ = (‖v‖^2/(ε+‖x‖))/(U^2+‖v‖^2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hmain hp.le
  have hE : |inner ℝ (A e) J|≤ d*(2*(1+Real.log (1+‖x‖/ε))/(ε+‖x‖))/(2*U) := by
    calc
      _ ≤ ‖A e‖*‖J‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖A‖*‖e‖)*‖J‖ := by gcongr; exact A.le_opNorm e
      _ ≤ (2*(1+Real.log (1+‖x‖/ε))/(ε+‖x‖)*d)*(1/(2*U)) := by
        apply mul_le_mul
        · exact mul_le_mul hAn he (norm_nonneg _) (le_trans (norm_nonneg _) hAn)
        · exact hJn
        · exact norm_nonneg _
        · exact mul_nonneg (le_trans (norm_nonneg _) hAn) hd
      _ = _ := by ring
  rw [map_add,inner_add_left]
  linarith [neg_abs_le (inner ℝ (A e) J)]

end ChaosF.Proofs
