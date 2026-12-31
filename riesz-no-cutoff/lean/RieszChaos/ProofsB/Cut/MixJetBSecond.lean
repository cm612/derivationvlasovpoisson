module

public import RieszChaos.ProofsB.Cut.MixJetCanonicalCenter
public import RieszChaos.ProofsB.Cut.MixJetDriftZero
public import RieszChaos.ProofsB.Mid.MidUniformRawL2

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter RieszChaos
open scoped ENNReal Topology

set_option maxHeartbeats 600000 in
theorem cut_mix_B_second (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2-D.α) :
    UniformShellTimeStarBound K D.T
      (fun z N s => midRawL2 (D.F N) s
        (pairKernelAverage (N := N) (shellSymmetrisedKernel D.α D.χ ((sc z).r N) (D.F N) s)))
      (fun z N => midSourceB (sc z) N) := by
  intro η hη
  obtain ⟨L,hL,HL⟩ := cut_mix_canonical_score_jet D hm ha 3 hη
  obtain ⟨C,hC,HC⟩ := cut_mix_flow_shell_jets D hm ha
    (cut_mix_canonical_field_jet D hm (m := 4) (by omega)) ⟨L,hL,HL⟩
  obtain ⟨A,hA,HA⟩ := cut_mix_grad_zero_row D hm
    (fun N hN => cut_mix_canonical_measure_preserving D hm N hN)
  obtain ⟨J,hJ,HJ⟩ := cut_mix_density_bracket D hm 8
  obtain ⟨H,hH,HH⟩ := hsc.h_little
  have Hlim : Tendsto (fun N : ℕ => H*(N:ℝ)^(-hsc.delta)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hsc.delta_pos).comp tendsto_natCast_atTop_atTop))
  have He : ∀ᶠ N : ℕ in atTop, H*(N:ℝ)^(-hsc.delta) ≤ 1 :=
    (Hlim.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ h => h.le)
  refine ⟨A*C,by positivity,?_⟩
  filter_upwards [HH,He,hsc.r_le_h,hsc.positive_lengths,eventually_ge_atTop (2:ℕ)] with
    N hh he hrh hp hN z hz s hs
  have hN₁ : 1 ≤ N := by omega
  have hs' := profileTimeInterval_subset hs
  have hr := (hp z hz).1
  have hr1 := (hrh z hz).trans ((hh z hz).trans (by simpa using he))
  let r := (sc z).r N
  let e := (sc z).d
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN₁ s hs'
  let Q := shellSymmetrisedKernel D.α D.χ r (D.F N) s
  obtain ⟨B,hB,hcd,hpos,hD,_⟩ := cut_mix_slice_ratios D hm N hN₁ s hs'
  have hscore := (HL N hN s hs').1.continuous
  rw [ha N] at hscore
  have hS : ∀ w, ‖velocityScore (D.F N) s w‖ ≤ L*(N:ℝ)^η := by
    intro w
    simpa only [ha N,norm_iteratedFDeriv_zero] using (HL N hN s hs').2 0 (by omega) w
  have hD' (w : Phase) : ‖fderiv ℝ (D.F N s) w‖ ≤ (B*J)*japaneseBracket w^(-(8:ℝ)) := by
    rw [mul_assoc]
    exact (hD w).trans (mul_le_mul_of_nonneg_left (HJ N s hs' w).2 hB)
  have hc := cut_mix_shell_center D hm hN₁ hs' hr hcd hpos (mul_nonneg hB hJ) hD' hscore hS
  have hM : Measurable (Function.uncurry Q) := by
    have hK := (mthree_kernel_smooth (α := D.α) D.hχ hr).continuous
    obtain ⟨_,_,HF⟩ := cut_mix_shell_field_jets D hm
    have hF := (HF N hN₁ r hr s hs').1.continuous
    exact ((hscore.measurable.comp measurable_fst).inner
      ((hK.measurable.comp (measurable_fst.fst.sub measurable_snd.fst)).sub
        (hF.measurable.comp measurable_fst.fst))).add
      ((hscore.measurable.comp measurable_snd).inner
        ((hK.measurable.comp (measurable_snd.fst.sub measurable_fst.fst)).sub
          (hF.measurable.comp measurable_snd.fst)))
  let c := C*(N:ℝ)^η
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hpoint (x y : Phase) : |Q x y| ≤ varSupGradBound D.α c r D.flow.Φ s x y 0 := by
    have H := (HC N hN r hr s hs 0 (by simp) x.1 y.1).2 0 (by omega) (x.2,y.2)
    simp only [norm_iteratedFDeriv_zero,add_zero,pow_zero,mul_one] at H
    have he : mthree_major D.α c r D.flow.Φ s x y 0 0 =
        varSupGradBound D.α c r D.flow.Φ s x y 0 := by
      rw [mthree_major_zero hr, varSupGradBound, add_zero]
      dsimp [mthree_spatial_bound]
      ring
    rw [← he]
    simpa only [Q,c,Real.norm_eq_abs,mthree_major,pow_zero,mul_one,Prod.mk.eta,
      add_zero,D.frame.characteristics.identity s hs'] using H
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
          ((HA N hN₁ c hc0 e (hd z hz) r s hr hr1 hs x).2)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpoint x y) 2
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  have hI : Integrable (fun p : Phase × Phase => Q p.1 p.2 ^ 2) (μ.prod μ) :=
    ⟨(hM.pow_const 2).aestronglyMeasurable,
      show (∫⁻ p : Phase × Phase, ‖Q p.1 p.2 ^ 2‖ₑ ∂(μ.prod μ)) < ⊤ from by
        have H (p : Phase × Phase) : ‖Q p.1 p.2 ^ 2‖ₑ = ENNReal.ofReal (Q p.1 p.2 ^ 2) := by
          rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg (Q p.1 p.2))]
        simp_rw [H]
        exact hsq.trans_lt ENNReal.ofReal_lt_top⟩
  let R := A*c*midSourceB (sc z) N
  have hR : 0 ≤ R := by dsimp [R,midSourceB]; positivity
  have hRsq : R^2 = (A*c)^2*r^(-1+2*e) := by
    have hh : (r ^ (-(1:ℝ)/2+e)) ^ (2:ℕ) = r^(-1+2*e) := by
      rw [← Real.rpow_natCast (r ^ (-(1:ℝ)/2+e)) 2, ← Real.rpow_mul hr.le]
      congr 1
      norm_num
      ring
    exact (mul_pow _ _ _).trans (congrArg _ hh)
  have hLp := indc_pairAvg_memLp (N := N) μ Q hM hI
  have hnorm := indc_pairAvg_L2 (N := N) μ Q hM hI hc.2 hc.1 hR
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
  have hR' : R = A*C*(N:ℝ)^η*midSourceB (sc z) N := by
    dsimp [R,c]
    ring
  rw [← hR']
  exact hhL2.trans_le (ENNReal.toReal_le_of_le_ofReal hR hnorm)

end RieszChaos.ProofsB
