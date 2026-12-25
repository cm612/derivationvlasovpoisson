module
public import ChaosF.Section5.Proofs.CentralDefectCentring
public import ChaosF.Section5.Proofs.CentralTrapEnd
public import ChaosF.Section5.Proofs.CentralPieceJets

@[expose] public section
namespace ChaosF.Proofs
open S5 MeasureTheory Set

/-- The two linear, separately centred tests of a single impulse. -/
noncomputable def centralSignedKernel (χ : ℝ→ℝ) (Q : Piece) (E : Env) (N : ℕ) (t : ℝ)
    (test : Bool) (x y a : Phase) : ℝ :=
  if Q.tc N<‖a‖ then
    if test then trap χ Q.ell (Q.F E N t x y) a 0 else Q.P E N t x y*theta χ Q.ell a
  else 0

theorem central_trap_first_formula {Q : Piece} {E : Env} {N : ℕ} {t : ℝ}
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y))
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (ell : ℝ) (x y a : Phase) :
    trap χ ell (Q.F E N t x y) a 0 =
      (1-theta χ ell a)*(Q.P E N t (x+bracket (scH N) a) y-Q.P E N t x y-
        (Q.G E N t x y a+Q.G E N t (x+bracket (scH N) a) y a)/2) := by
  have hθ : theta χ ell 0=0 := by simp [theta,chiC,hχ.inner 0 (by norm_num)]
  have hz : y+bracket (scH N) 0=y := by simp [bracket,Prod.mk_zero_zero]
  have hshift := central_piece_shift_deriv (hF x y) a (0:Phase)
  rw [hz] at hshift
  unfold trap
  rw [hθ,sub_zero,mul_one,central_piece_F_zero,←hshift]
  change _ = _
  rw [show Q.F E N t x y (a,0)=Q.P E N t (x+bracket (scH N) a) y by rw [Piece.F]; exact congrArg (Q.P E N t _) hz]
  rfl

theorem central_signed_kernel_centring {Q : Piece} {E : Env} {N : ℕ} {t : ℝ}
    (μ : Measure Phase) [IsProbabilityMeasure μ]
    (hP : Measurable (Function.uncurry (Q.P E N t)))
    (hPc : ∀ x,∫ y,Q.P E N t x y ∂μ=0)
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y))
    (B : ℝ) (hB : 0≤B) (h_bound : ∀ x y, |Q.P E N t x y|≤B ∧ ‖Q.G E N t x y‖≤B)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (test : Bool) (x a : Phase) :
    ∫ y,centralSignedKernel χ Q E N t test x y a ∂μ=0 := by
  have hGm := central_piece_G_measurable hP hF
  have hGm' (z : Phase) : Measurable (Q.G E N t z) := by
    have hm : Measurable (fun y : Phase=>(z,y)) := measurable_const.prodMk measurable_id
    simpa only [Function.uncurry,Function.comp_def] using hGm.comp hm
  have hPi (z : Phase) : Integrable (Q.P E N t z) μ := (integrable_const B).mono'
    (central_measurable_section _ hP z).aestronglyMeasurable (Filter.Eventually.of_forall fun y=>(h_bound _ _).1)
  have hGi (z : Phase) : Integrable (Q.G E N t z) μ := (integrable_const B).mono'
    (hGm' z).aestronglyMeasurable (Filter.Eventually.of_forall fun y=>(h_bound _ _).2)
  have hGai (z : Phase) : Integrable (fun y=>Q.G E N t z y a) μ :=
    (ContinuousLinearMap.apply ℝ ℝ a).integrable_comp (hGi z)
  have hGc (z : Phase) : ∫ y,Q.G E N t z y a ∂μ=0 := by
    rw [←ContinuousLinearMap.integral_apply (hGi z),central_piece_G_centring μ hP hPc hF B hB h_bound z]
    rfl
  unfold centralSignedKernel
  by_cases he : Q.tc N<‖a‖
  · simp only [he,ite_true]
    cases test
    · simp only [Bool.false_eq_true,ite_false,integral_mul_const,hPc,zero_mul]
    · simp only [ite_true]
      simp_rw [central_trap_first_formula hF χ hχ Q.ell x]
      let z := x+bracket (scH N) a
      have h₁ : Integrable (fun y=>Q.P E N t z y-Q.P E N t x y) μ := (hPi z).sub (hPi x)
      have h₂ : Integrable (fun y=>(Q.G E N t x y a+Q.G E N t z y a)/2) μ := ((hGai x).add (hGai z)).div_const 2
      rw [integral_const_mul]
      change (1-theta χ Q.ell a)*(∫ y,(Q.P E N t z y-Q.P E N t x y)-
        (Q.G E N t x y a+Q.G E N t z y a)/2 ∂μ)=0
      rw [integral_sub h₁ h₂,integral_sub (hPi z) (hPi x),integral_div,integral_add (hGai x) (hGai z),hPc,hPc,hGc,hGc]
      ring
  · simp [he]

end ChaosF.Proofs
