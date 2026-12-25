module
public import ChaosF.Section5.Proofs.CentralDefectKernel

@[expose] public section
namespace ChaosF.Proofs
open S5 MeasureTheory Set

theorem central_theta_meas {χ : ℝ→ℝ} (hχ : RadialCutoff χ) (ell : ℝ) :
    Measurable (theta χ ell) := by
  have hc : Continuous (chiC χ) :=
    (hχ.smooth.continuous.comp continuous_fst.norm).mul (hχ.smooth.continuous.comp continuous_snd.norm)
  exact (continuous_const.sub ((hc.comp (continuous_const_smul ell⁻¹)).pow 2)).measurable

theorem central_bracket_meas (h : ℝ) : Measurable (bracket h) := by
  unfold bracket
  have hm : Measurable (fun x : Phase=>h • x.1) := ((continuous_const_smul h).comp continuous_fst).measurable
  exact hm.prodMk measurable_snd

theorem central_eval_meas {Ω : Type} [MeasurableSpace Ω] {G : Ω→Phase→L[ℝ]ℝ} {a : Ω→Phase}
    (hG : Measurable G) (ha : Measurable a) : Measurable (fun p=>G p (a p)) := by
  have hm : Continuous (fun p : (Phase→L[ℝ]ℝ)×Phase=>p.1 p.2) := continuous_fst.clm_apply continuous_snd
  exact hm.measurable.comp (hG.prodMk ha)

theorem central_signed_formula_meas (P : Phase→Phase→ℝ) (G : Phase→Phase→Phase→L[ℝ]ℝ)
    (hP : Measurable (Function.uncurry P)) (hG : Measurable (Function.uncurry G))
    (θ : Phase→ℝ) (hθ : Measurable θ) (h tc : ℝ) (test : Bool) :
    Measurable (fun p : Phase×Phase×Phase=>if tc<‖p.2.2‖ then
      if test then (1-θ p.2.2)*(P (p.1+bracket h p.2.2) p.2.1-P p.1 p.2.1-
        (G p.1 p.2.1 p.2.2+G (p.1+bracket h p.2.2) p.2.1 p.2.2)/2)
      else P p.1 p.2.1*θ p.2.2 else 0) := by
  let x := fun p : Phase×Phase×Phase=>p.1
  let y := fun p : Phase×Phase×Phase=>p.2.1
  let a := fun p : Phase×Phase×Phase=>p.2.2
  let z := fun p=>x p+bracket h (a p)
  have hxm : Measurable x := measurable_fst
  have hym : Measurable y := measurable_fst.comp measurable_snd
  have ham : Measurable a := measurable_snd.comp measurable_snd
  have hzm : Measurable z := hxm.add ((central_bracket_meas _).comp ham)
  have h₁ : Measurable (fun p=>P (x p) (y p)) := hP.comp (hxm.prodMk hym)
  have h₂ : Measurable (fun p=>P (z p) (y p)) := hP.comp (hzm.prodMk hym)
  have h₃ : Measurable (fun p=>G (x p) (y p)) := hG.comp (hxm.prodMk hym)
  have h₄ : Measurable (fun p=>G (z p) (y p)) := hG.comp (hzm.prodMk hym)
  have hθa : Measurable (fun p=>θ (a p)) := hθ.comp ham
  apply Measurable.ite (measurableSet_lt measurable_const ham.norm) _ measurable_const
  cases test
  · simp only [Bool.false_eq_true,ite_false]
    change Measurable (fun p=>P (x p) (y p)*θ (a p))
    exact h₁.mul hθa
  · simp only [ite_true]
    exact (measurable_const.sub hθa).mul ((h₂.sub h₁).sub (((central_eval_meas h₃ ham).add (central_eval_meas h₄ ham)).div_const 2))

theorem central_signed_kernel_meas {Q : Piece} {E : Env} {N : ℕ} {t : ℝ}
    (hP : Measurable (Function.uncurry (Q.P E N t)))
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y))
    {χ : ℝ→ℝ} (hχ : RadialCutoff χ) (test : Bool) :
    Measurable (fun p : Phase×Phase×Phase=>centralSignedKernel χ Q E N t test p.1 p.2.1 p.2.2) := by
  have hG := central_piece_G_measurable hP hF
  have hh := central_signed_formula_meas (Q.P E N t) (Q.G E N t) hP hG (theta χ Q.ell)
    (central_theta_meas hχ Q.ell) (scH N) (Q.tc N) test
  simp_rw [centralSignedKernel,central_trap_first_formula hF χ hχ]
  exact hh

theorem central_signed_kernel_bound {Q : Piece} {E : Env} {N : ℕ} {t : ℝ}
    {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C : ℝ} (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    (hell : 0<Q.ell) (W : Phase→Phase→ℝ) (hW : ∀ x y,0≤W x y)
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y))
    (hP : ∀ x y,|Q.P E N t x y|≤W x y)
    (h3 : ∀ x y s,‖s‖≤2*Q.ell→‖iteratedFDeriv ℝ 3 (Q.F E N t x y) s‖≤W x y/Q.ell^3)
    (test : Bool) (x y a : Phase) :
    |centralSignedKernel χ Q E N t test x y a|≤4*W x y*(min 1 (‖a‖^2/Q.ell^2)) := by
  let v := Q.ell⁻¹ • a
  have hv : (centralCapNorm v)^2=min 1 (‖a‖^2/Q.ell^2) := by
    unfold v centralCapNorm
    rw [central_normal_norm hell,←div_pow]
    let u := ‖a‖/Q.ell
    have hu : 0≤u := by unfold u; positivity
    by_cases h : u≤1
    · change (min 1 u)^2=min 1 (u^2)
      rw [min_eq_right h,min_eq_right (pow_le_one₀ hu h)]
    · change (min 1 u)^2=min 1 (u^2)
      rw [min_eq_left (le_of_not_ge h),min_eq_left (one_le_pow₀ (le_of_not_ge h)),one_pow]
  rw [←hv]
  unfold centralSignedKernel
  by_cases he : Q.tc N<‖a‖
  · rw [if_pos he]
    cases test
    · simp only [Bool.false_eq_true,ite_false,abs_mul]
      have heθ : theta χ Q.ell a=theta χ 1 v := by simp [theta,v]
      rw [heθ,abs_of_nonneg (hC.θrange v).1]
      have h := mul_le_mul (hP x y) (central_clip_theta_bound hC v) (hC.θrange v).1 (hW x y)
      exact h.trans (by nlinarith only [show 0≤W x y*(centralCapNorm v)^2 by exact mul_nonneg (hW x y) (sq_nonneg _)])
    · simp only [ite_true]
      have h := central_trap_val hχ hC (Q.F E N t x y) (hF x y) hell (hW x y) (h3 x y) a 0
      rw [smul_zero,central_cap_pair,show centralCapNorm (0:Phase)=0 by simp [centralCapNorm],max_eq_left (central_cap_nonneg v)] at h
      apply h.trans
      rw [pow_succ]
      have hh := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) (hW x y)) (sq_nonneg _) : 0≤4*W x y*centralCapNorm v ^ 2) (central_cap_le_one v)
      nlinarith only [hh]
  · rw [if_neg he,abs_zero]; exact mul_nonneg (mul_nonneg (by norm_num) (hW x y)) (sq_nonneg _)

end ChaosF.Proofs
