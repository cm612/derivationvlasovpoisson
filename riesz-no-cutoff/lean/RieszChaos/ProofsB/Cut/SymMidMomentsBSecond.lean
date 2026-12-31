module

public import RieszChaos.ProofsB.Cut.SymMidJetsFlow
public import RieszChaos.ProofsB.M3.DriftZero
public import RieszChaos.ProofsB.M3.DriftRows
public import RieszChaos.ProofsB.Mid.MidUniformB
public import RieszChaos.ProofsB.N2.N2Scales

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 600000 in
theorem cut_sym_B_second (D : CutTrial) (R : ℕ→ℝ) (H : cut_sym_data D R)
    {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2-(2:ℝ))
    (hcenter : ∀ N : ℕ,∀ {r t : ℝ},0<r→t∈profileTimeInterval D.T→
      Measurable (Function.uncurry (cut_sym_Q D R N r t)) ∧
      IsSeparatelyCentred (vlasovMeasure D.g t) (cut_sym_Q D R N r t)) :
    UniformShellTimeStarBound K D.T
      (fun z N s => midRawL2 D.g s
        (pairKernelAverage (N := N) (cut_sym_Q D R N ((sc z).r N) s)))
      (fun z N => midSourceB (sc z) N) := by
  intro η hη
  obtain ⟨C,hC,HC⟩ := cut_sym_shell_flow_jets D R H hη
  obtain ⟨A,hA,HA⟩ := mthree_grad_zero_row H.base H.frame (C:=1) zero_le_one
  obtain ⟨J,hJ,HJ⟩ := hsc.h_little
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hJ zero_lt_one
  refine ⟨A*C,by positivity,?_⟩
  filter_upwards [HC,HJ,Hsmall,hsc.r_le_h,hsc.positive_lengths] with N hc hh hsmall hrh hp z hz s hs
  have hs' := profileTimeInterval_subset hs
  have hr := (hp z hz).1
  have hr1 := (hrh z hz).trans ((by simpa only [mul_one] using hh z hz :
    (sc z).h N≤J*(N:ℝ)^(-hsc.delta)).trans (by simpa using hsmall))
  let r := (sc z).r N
  let e := (sc z).d
  let μ := vlasovMeasure D.g s
  let _ : IsProbabilityMeasure μ := H.base.isProbabilityMeasure_vlasovMeasure H.frame hs'
  let Q := cut_sym_Q D R N r s
  obtain ⟨hM,hcent⟩ := hcenter N hr hs'
  let c := C*(N:ℝ)^η
  have hc0 : 0≤c := by unfold c; positivity
  have hpoint (x y : Phase) : |Q x y|≤c*varSupGradBound 2 1 r D.flow.Φ s x y 0 := by
    have H' := (hc r hr s hs 0 (by simp) x.1 y.1).2 0 (by omega) (x.2,y.2)
    simp only [norm_iteratedFDeriv_zero,add_zero,pow_zero,mul_one] at H'
    have he : mthree_major 2 c r D.flow.Φ s x y 0 0=c*varSupGradBound 2 1 r D.flow.Φ s x y 0 := by
      rw [←mthree_major_one hr x y]
      unfold mthree_major
      simp only [add_zero,div_self hr.ne',pow_zero,one_pow,mul_one,one_mul]
      rfl
    rw [←he]
    simpa only [Q,c,Real.norm_eq_abs,mthree_major,pow_zero,mul_one,Prod.mk.eta,
      add_zero,H.frame.characteristics.identity s hs'] using H'
  have hsq : (∫⁻ p : Phase × Phase, ENNReal.ofReal (Q p.1 p.2 ^ 2) ∂(μ.prod μ)) ≤
      ENNReal.ofReal ((A*c)^2 * r^(-1+2*e)) := by
    have hm' : AEMeasurable (fun p : Phase × Phase => ENNReal.ofReal (Q p.1 p.2 ^ 2))
        (μ.prod μ) := (hM.pow_const 2).ennreal_ofReal.aemeasurable
    rw [lintegral_prod _ hm']
    calc
      _ ≤ ∫⁻ _ : Phase, ENNReal.ofReal ((A*c)^2 * r^(-1+2*e)) ∂μ := by
        apply lintegral_mono
        intro x
        refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_).trans
          (by
            have H := mthree_drift_lintegral_scale (sq_nonneg c) (HA e (hd z hz) r s hr hr1 hs x).2
            have ee : c^2*(A^2*r^(-1+2*e))=(A*c)^2*r^(-1+2*e) := by ring
            simpa only [mul_pow,ee] using H)
        rw [← sq_abs]
        simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hpoint x y) 2
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  have hI : Integrable (fun p : Phase × Phase => Q p.1 p.2 ^ 2) (μ.prod μ) :=
    ⟨(hM.pow_const 2).aestronglyMeasurable,
      show (∫⁻ p : Phase × Phase, ‖Q p.1 p.2 ^ 2‖ₑ ∂(μ.prod μ)) < ⊤ from by
        have H (p : Phase × Phase) : ‖Q p.1 p.2 ^ 2‖ₑ = ENNReal.ofReal (Q p.1 p.2 ^ 2) := by
          rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg (Q p.1 p.2))]
        simp_rw [H]
        exact hsq.trans_lt ENNReal.ofReal_lt_top⟩
  let bnd := A*c*midSourceB (sc z) N
  have hR : 0 ≤ bnd := by dsimp [bnd,midSourceB]; positivity
  have hRsq : bnd^2 = (A*c)^2*r^(-1+2*e) := by
    have hh : (r ^ (-(1:ℝ)/2+e)) ^ (2:ℕ) = r^(-1+2*e) := by
      rw [← Real.rpow_natCast (r ^ (-(1:ℝ)/2+e)) 2, ← Real.rpow_mul hr.le]
      congr 1
      norm_num
      ring
    exact (mul_pow _ _ _).trans (congrArg _ hh)
  have hLp := indc_pairAvg_memLp (N := N) μ Q hM hI
  have hnorm := indc_pairAvg_L2 (N := N) μ Q hM hI hcent.2 hcent.1 hR
    (by rw [hRsq]; exact hsq)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by
    unfold midRawL2
    exact Real.sqrt_nonneg _), abs_of_nonneg (show 0 ≤ midSourceB (sc z) N from Real.rpow_nonneg hr.le _)]
  let G : (Fin N → Phase) → ℝ := fun X =>
    (N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then Q (X i) (X j) else 0
  let ν : Measure (Fin N → Phase) := Measure.pi (fun _ => μ)
  have hG : MemLp G 2 ν := hLp
  have hhL2 := mid_real_L2_eq G hG.aestronglyMeasurable
    ((memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hG)
  change Real.sqrt (∫ X, G X ^ 2 ∂ν) ≤ _
  have hR' : bnd = A*C*(N:ℝ)^η*midSourceB (sc z) N := by
    dsimp [bnd,c]
    ring
  rw [← hR']
  exact hhL2.trans_le (ENNReal.toReal_le_of_le_ofReal hR hnorm)

end RieszChaos.ProofsB
