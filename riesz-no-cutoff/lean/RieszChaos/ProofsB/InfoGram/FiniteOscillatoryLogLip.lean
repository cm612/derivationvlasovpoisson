module

public import RieszChaos.ProofsB.InfoGram.FiniteInitialBounds

/-! # Initial logarithmic Lipschitz bound is linear in the frequency -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped NNReal

theorem fixed_oscillatory_log_lip {M m ell : ℕ} {a L : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ} (H : W1PerturbInput M m ell a C B h)
    {η : ParameterSpace ell} (hη : η∈doubledParameterBox a ell) (hL : 1≤L) :
    ∀ z w,|Real.log (w1PerturbDatum L B h η z)-Real.log (w1PerturbDatum L B h η w)|≤
      ((3+3*|C 1|)*L)*‖z-w‖ := by
  have hL' : 0<L := zero_lt_one.trans_le hL
  let g := w1PerturbDatum L B h η
  let K : NNReal := ⟨(3+3*|C 1|)*L,by positivity⟩
  have hg := (w1_perturb_contDiff H η L).differentiable (by norm_cast)
  have hgp := (w1_perturb_initial_mass H η hη L).2.1
  have hLog : LipschitzWith K (fun z=>Real.log (g z)) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hg.log (fun z=>(hgp z).ne'))
    intro z
    rw [←NNReal.coe_le_coe,coe_nnNorm]
    change _ ≤ (3+3*|C 1|)*L
    have hh := w1_perturb_log_deriv H η hη L z
    rw [abs_of_pos hL'] at hh
    exact hh.trans (by nlinarith [mul_nonneg (abs_nonneg (C 1)) (sub_nonneg.mpr hL),le_abs_self (C 1)])
  intro z w
  have h := hLog.dist_le_mul z w
  rwa [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs] at h

end RieszChaos.ProofsB
