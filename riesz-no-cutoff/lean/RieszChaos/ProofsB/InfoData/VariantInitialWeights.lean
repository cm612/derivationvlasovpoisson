module
public import RieszChaos.ProofsB.InfoData.PerturbPhaseHolderWeight
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

/-- Uniform initial zeroth weighted bound and first weighted bound
linear in L, chosen before the oscillation and frozen blocks.
This enables a common variant existence time comparable to 1/L. -/
theorem w1_variant_initial_weight_constants (M : ℕ) (C : ℕ→ℝ) :
    ∃ A B : ℝ,0≤A ∧ 0≤B ∧ ∀ L : ℝ,1≤L→
    ∀ (m ell : ℕ) (a : ℝ) (b : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C b h→∀ η∈doubledParameterBox a ell,
      ∀ z,‖w1PerturbDatum L b h η z‖≤A*w1PhaseWeight z ∧
        ‖fderiv ℝ (w1PerturbDatum L b h η) z‖≤(B*L)*w1PhaseWeight z := by
  let J := ∫ z : Phase,Real.exp (-japaneseBracket z)
  have hJ : 0<J := MeasureTheory.integral_exp_pos w1_perturb_exp_integrable
  let K := 1+3*C 0
  let D := Real.exp K/(Real.exp (-K)*J)
  let A := D*(Nat.factorial 10:ℝ)
  let B := A*(3+3*|C 1|)
  have hD : 0<D := by unfold D; positivity
  have hA : 0≤A := by unfold A; positivity
  have hB : 0≤B := by unfold B; positivity
  refine ⟨A,B,hA,hB,?_⟩
  intro L hL m ell a b h H η hη z
  let f := w1PerturbDatum L b h η
  let Z := ∫ z,w1PerturbWeight L b h η z
  obtain ⟨hi,hpos,_⟩ := w1_perturb_initial_mass H η hη L
  have hZ : 0<Z := by
    have hp := hpos 0
    change 0<w1PerturbWeight L b h η 0/Z at hp
    exact (div_pos_iff.mp hp).resolve_right
      (fun h=>not_lt_of_gt (Real.exp_pos _) h.1) |>.2
  have hiw : Integrable (w1PerturbWeight L b h η) := by
    have he : w1PerturbWeight L b h η = fun z=>f z*Z := by
      funext z
      change _=w1PerturbWeight L b h η z/Z*Z
      field_simp
    rw [he]
    exact hi.mul_const _
  have hZlow : Real.exp (-K)*J≤Z := by
    unfold Z J
    rw [←integral_const_mul]
    exact integral_mono (w1_perturb_exp_integrable.const_mul _) hiw
      (fun z=>(w1_perturb_weight_bounds H η hη L z).1)
  have hpoint : f z≤D*Real.exp (-japaneseBracket z) := by
    change w1PerturbWeight L b h η z/Z≤_
    calc
      _≤(Real.exp K*Real.exp (-japaneseBracket z))/Z :=
        div_le_div_of_nonneg_right (w1_perturb_weight_bounds H η hη L z).2 hZ.le
      _≤(Real.exp K*Real.exp (-japaneseBracket z))/(Real.exp (-K)*J) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hZlow
      _=_ := by unfold D; ring
  have hzero : ‖f z‖≤A*w1PhaseWeight z := by
    unfold w1PhaseWeight
    rw [Real.norm_eq_abs,abs_of_pos (hpos z),←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos _) _)]
    calc
      _≤(D*Real.exp (-japaneseBracket z))*japaneseBracket z^10 :=
        mul_le_mul_of_nonneg_right hpoint (by positivity)
      _=D*(japaneseBracket z^10*Real.exp (-japaneseBracket z)) := by ring
      _≤_ := mul_le_mul_of_nonneg_left (w1_pow_mul_exp_neg_le_factorial _ (japaneseBracket_pos _).le 10) hD.le
  refine ⟨hzero,?_⟩
  have hfd : DifferentiableAt ℝ f z := (w1_perturb_contDiff H η L).differentiable (by simp) z
  have hlog : ‖fderiv ℝ (fun x=>Real.log (f x)) z‖≤2+L+3*C 1 := by
    simpa [f,abs_of_nonneg (zero_le_one.trans hL)] using w1_perturb_log_deriv H η hη L z
  rw [fderiv.log hfd (hpos z).ne',norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hpos z))] at hlog
  have hdlog : ‖fderiv ℝ f z‖≤(2+L+3*C 1)*f z := by
    rw [←div_eq_inv_mul,div_le_iff₀ (hpos z)] at hlog
    exact hlog
  have hLbound : 2+L+3*C 1≤(3+3*|C 1|)*L := by
    nlinarith [hL,le_abs_self (C 1),mul_nonneg (abs_nonneg (C 1)) (sub_nonneg.mpr hL)]
  have hzn : 0≤f z := (hpos z).le
  have hw : f z≤A*w1PhaseWeight z := by
    have hpos' : 0<f z := hpos z
    simpa only [Real.norm_eq_abs,abs_of_pos hpos'] using hzero
  calc
    _≤((3+3*|C 1|)*L)*f z := hdlog.trans (mul_le_mul_of_nonneg_right hLbound hzn)
    _≤((3+3*|C 1|)*L)*(A*w1PhaseWeight z) := mul_le_mul_of_nonneg_left hw (by positivity)
    _=_ := by unfold B; ring

end RieszChaos.ProofsB
